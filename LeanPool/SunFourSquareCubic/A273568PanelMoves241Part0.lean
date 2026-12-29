/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Panels

/-! # Rotation certificate entries -/

@[expose] public section

namespace Sun273568.Panels

/-- Rotation entry 0 in the panel certificates modulo 241. -/
def e241_0 : Entry := ⟨((3615,0,0),(0,0,-3615),(0,3615,0)),0,0,0⟩
/-- Rotation entry 1 in the panel certificates modulo 241. -/
def e241_1 : Entry := ⟨((0,0,-3615),(-3615,0,0),(0,-3615,0)),0,0,0⟩
/-- Rotation entry 2 in the panel certificates modulo 241. -/
def e241_2 : Entry := ⟨((2410,-1205,2410),(-1205,2410,2410),(2410,2410,-1205)),1,0,0⟩
/-- Rotation entry 3 in the panel certificates modulo 241. -/
def e241_3 : Entry := ⟨((2410,-2410,-1205),(1205,2410,-2410),(2410,1205,2410)),3,0,0⟩
/-- Rotation entry 4 in the panel certificates modulo 241. -/
def e241_4 : Entry := ⟨((1205,2410,2410),(-2410,-1205,2410),(2410,-2410,1205)),4,0,0⟩
/-- Rotation entry 5 in the panel certificates modulo 241. -/
def e241_5 : Entry := ⟨((2169,2892,0),(-2892,2169,0),(0,0,3615)),0,1,0⟩
/-- Rotation entry 6 in the panel certificates modulo 241. -/
def e241_6 : Entry := ⟨((2169,0,2892),(0,-3615,0),(2892,0,-2169)),0,2,0⟩
/-- Rotation entry 7 in the panel certificates modulo 241. -/
def e241_7 : Entry := ⟨((2892,2169,0),(-2169,2892,0),(0,0,-3615)),0,4,0⟩
/-- Rotation entry 8 in the panel certificates modulo 241. -/
def e241_8 : Entry := ⟨((3615,0,0),(0,-2169,-2892),(0,-2892,2169)),0,5,0⟩
/-- Rotation entry 9 in the panel certificates modulo 241. -/
def e241_9 : Entry := ⟨((1205,-2410,2410),(482,-2410,-2651),(3374,1205,-482)),2,3,0⟩
/-- Rotation entry 10 in the panel certificates modulo 241. -/
def e241_10 : Entry := ⟨((1205,3374,-482),(-2410,1205,2410),(-2410,482,-2651)),2,6,0⟩
/-- Rotation entry 11 in the panel certificates modulo 241. -/
def e241_11 : Entry := ⟨((2410,-2410,-1205),(2410,1205,2410),(1205,2410,-2410)),3,0,0⟩
/-- Rotation entry 12 in the panel certificates modulo 241. -/
def e241_12 : Entry := ⟨((0,-2892,-2169),(0,-2169,2892),(3615,0,0)),0,6,0⟩
/-- Rotation entry 13 in the panel certificates modulo 241. -/
def e241_13 : Entry := ⟨((482,2410,-2651),(-3374,1205,482),(1205,2410,2410)),4,3,0⟩
/-- Rotation entry 14 in the panel certificates modulo 241. -/
def e241_14 : Entry := ⟨((-1205,2410,-2410),(-2410,-2410,-1205),(2410,-1205,-2410)),2,0,0⟩
/-- Rotation entry 15 in the panel certificates modulo 241. -/
def e241_15 : Entry := ⟨((2410,-2410,1205),(-2410,-2651,-482),(1205,-482,-3374)),4,6,0⟩
/-- Rotation entry 16 in the panel certificates modulo 241. -/
def e241_16 : Entry := ⟨((-3615,0,0),(0,0,-3615),(0,3615,0)),0,0,0⟩
/-- Rotation entry 17 in the panel certificates modulo 241. -/
def e241_17 : Entry := ⟨((0,0,-3615),(3615,0,0),(0,-3615,0)),0,0,0⟩
/-- Rotation entry 18 in the panel certificates modulo 241. -/
def e241_18 : Entry := ⟨((-1205,2410,2410),(2410,-1205,2410),(-2410,-2410,1205)),1,0,0⟩
/-- Rotation entry 19 in the panel certificates modulo 241. -/
def e241_19 : Entry := ⟨((-2410,-2410,-1205),(-1205,2410,-2410),(-2410,1205,2410)),2,0,0⟩
/-- Rotation entry 20 in the panel certificates modulo 241. -/
def e241_20 : Entry := ⟨((-2410,-1205,2410),(1205,2410,2410),(-2410,2410,-1205)),4,0,0⟩
/-- Rotation entry 21 in the panel certificates modulo 241. -/
def e241_21 : Entry := ⟨((-2892,2169,0),(2169,2892,0),(0,0,-3615)),0,1,0⟩
/-- Rotation entry 22 in the panel certificates modulo 241. -/
def e241_22 : Entry := ⟨((-2169,0,2892),(0,-3615,0),(-2892,0,-2169)),0,3,0⟩
/-- Rotation entry 23 in the panel certificates modulo 241. -/
def e241_23 : Entry := ⟨((-2169,2892,0),(2892,2169,0),(0,0,3615)),0,4,0⟩
/-- Rotation entry 24 in the panel certificates modulo 241. -/
def e241_24 : Entry := ⟨((-3615,0,0),(0,-2169,-2892),(0,-2892,2169)),0,5,0⟩
/-- Rotation entry 25 in the panel certificates modulo 241. -/
def e241_25 : Entry := ⟨((-1205,-2410,2410),(-482,-2410,-2651),(-3374,1205,-482)),3,2,0⟩
/-- Rotation entry 26 in the panel certificates modulo 241. -/
def e241_26 : Entry := ⟨((-1205,3374,-482),(2410,1205,2410),(2410,482,-2651)),3,6,0⟩
/-- Rotation entry 27 in the panel certificates modulo 241. -/
def e241_27 : Entry := ⟨((-2410,-2410,-1205),(-2410,1205,2410),(-1205,2410,-2410)),2,0,0⟩
/-- Rotation entry 28 in the panel certificates modulo 241. -/
def e241_28 : Entry := ⟨((0,-2892,-2169),(0,-2169,2892),(-3615,0,0)),0,6,0⟩
/-- Rotation entry 29 in the panel certificates modulo 241. -/
def e241_29 : Entry := ⟨((-482,2410,-2651),(3374,1205,482),(-1205,2410,2410)),1,2,0⟩
/-- Rotation entry 30 in the panel certificates modulo 241. -/
def e241_30 : Entry := ⟨((1205,2410,-2410),(2410,-2410,-1205),(-2410,-1205,-2410)),3,0,0⟩
/-- Rotation entry 31 in the panel certificates modulo 241. -/
def e241_31 : Entry := ⟨((-2410,-2410,1205),(2410,-2651,-482),(-1205,-482,-3374)),1,6,0⟩
/-- Rotation entry 32 in the panel certificates modulo 241. -/
def e241_32 : Entry := ⟨((2410,2410,-1205),(1205,-2410,-2410),(-2410,1205,-2410)),1,0,0⟩
/-- Rotation entry 33 in the panel certificates modulo 241. -/
def e241_33 : Entry := ⟨((-2410,2410,-1205),(-1205,-2410,-2410),(2410,1205,-2410)),4,0,0⟩
/-- Rotation entry 34 in the panel certificates modulo 241. -/
def e241_34 : Entry := ⟨((1205,-2410,-2410),(2410,2410,-1205),(2410,-1205,2410)),1,0,0⟩
/-- Rotation entry 35 in the panel certificates modulo 241. -/
def e241_35 : Entry := ⟨((-1205,-2410,-2410),(-2410,2410,-1205),(-2410,-1205,2410)),4,0,0⟩
/-- Rotation entry 36 in the panel certificates modulo 241. -/
def e241_36 : Entry := ⟨((0,-3615,0),(-2169,0,2892),(2892,0,2169)),0,3,0⟩
/-- Rotation entry 37 in the panel certificates modulo 241. -/
def e241_37 : Entry := ⟨((1800,-3135,0),(0,0,-3615),(3135,1800,0)),0,0,1⟩
/-- Rotation entry 38 in the panel certificates modulo 241. -/
def e241_38 : Entry := ⟨((3135,0,-1800),(1800,0,3135),(0,-3615,0)),0,0,3⟩
/-- Rotation entry 39 in the panel certificates modulo 241. -/
def e241_39 : Entry := ⟨((-1800,-3135,0),(0,0,-3615),(-3135,1800,0)),0,0,4⟩
/-- Rotation entry 40 in the panel certificates modulo 241. -/
def e241_40 : Entry := ⟨((-2265,-2520,-1260),(1260,540,-3345),(2520,-2535,540)),0,0,5⟩
/-- Rotation entry 41 in the panel certificates modulo 241. -/
def e241_41 : Entry := ⟨((1260,540,3345),(-2520,2535,540),(-2265,-2520,1260)),0,0,6⟩
/-- Rotation entry 42 in the panel certificates modulo 241. -/
def e241_42 : Entry := ⟨((2265,1260,2520),(-2520,-540,2535),(1260,-3345,540)),0,0,7⟩
/-- Rotation entry 43 in the panel certificates modulo 241. -/
def e241_43 : Entry := ⟨((-2265,-1260,2520),(-1260,3345,540),(2520,540,2535)),0,0,8⟩
/-- Rotation entry 44 in the panel certificates modulo 241. -/
def e241_44 : Entry := ⟨((2265,-1260,2520),(1260,3345,540),(-2520,540,2535)),0,0,9⟩
/-- Rotation entry 45 in the panel certificates modulo 241. -/
def e241_45 : Entry := ⟨((2520,-540,2535),(-2265,1260,2520),(1260,3345,-540)),0,0,10⟩
/-- Rotation entry 46 in the panel certificates modulo 241. -/
def e241_46 : Entry := ⟨((-1260,540,3345),(2520,2535,540),(2265,-2520,1260)),0,0,11⟩
/-- Rotation entry 47 in the panel certificates modulo 241. -/
def e241_47 : Entry := ⟨((2265,-2520,-1260),(-1260,540,-3345),(-2520,-2535,540)),0,0,12⟩
/-- Rotation entry 48 in the panel certificates modulo 241. -/
def e241_48 : Entry := ⟨((-2340,-1080,2535),(1455,2340,2340),(2340,-2535,1080)),0,0,13⟩
/-- Rotation entry 49 in the panel certificates modulo 241. -/
def e241_49 : Entry := ⟨((2340,1080,2535),(1455,2340,-2340),(2340,-2535,-1080)),0,0,14⟩
/-- Rotation entry 50 in the panel certificates modulo 241. -/
def e241_50 : Entry := ⟨((2340,-1080,2535),(-1455,2340,2340),(-2340,-2535,1080)),0,0,16⟩
/-- Rotation entry 51 in the panel certificates modulo 241. -/
def e241_51 : Entry := ⟨((3240,-1185,1080),(705,3240,1440),(1440,1080,-3135)),0,0,17⟩
/-- Rotation entry 52 in the panel certificates modulo 241. -/
def e241_52 : Entry := ⟨((1440,-3135,1080),(705,1440,3240),(-3240,-1080,1185)),0,0,19⟩
/-- Rotation entry 53 in the panel certificates modulo 241. -/
def e241_53 : Entry := ⟨((-705,-1440,3240),(3240,1080,1185),(1440,-3135,-1080)),0,0,20⟩
/-- Rotation entry 54 in the panel certificates modulo 241. -/
def e241_54 : Entry := ⟨((705,-1440,3240),(-3240,1080,1185),(-1440,-3135,-1080)),0,0,21⟩
/-- Rotation entry 55 in the panel certificates modulo 241. -/
def e241_55 : Entry := ⟨((-1440,-3135,1080),(-705,1440,3240),(3240,-1080,1185)),0,0,22⟩
/-- Rotation entry 56 in the panel certificates modulo 241. -/
def e241_56 : Entry := ⟨((1440,-1080,-3135),(3240,1185,1080),(705,-3240,1440)),0,0,23⟩
/-- Rotation entry 57 in the panel certificates modulo 241. -/
def e241_57 : Entry := ⟨((1440,-1080,3135),(-705,3240,1440),(3240,1185,-1080)),0,0,24⟩
/-- Rotation entry 58 in the panel certificates modulo 241. -/
def e241_58 : Entry := ⟨((1185,-3240,-1080),(-3240,-705,-1440),(1080,1440,-3135)),0,0,25⟩
/-- Rotation entry 59 in the panel certificates modulo 241. -/
def e241_59 : Entry := ⟨((1185,-3240,1080),(-1080,-1440,-3135),(-3240,-705,1440)),0,0,26⟩
/-- Rotation entry 60 in the panel certificates modulo 241. -/
def e241_60 : Entry := ⟨((1185,-1080,3240),(3240,1440,-705),(1080,-3135,-1440)),0,0,28⟩
/-- Rotation entry 61 in the panel certificates modulo 241. -/
def e241_61 : Entry := ⟨((-1185,-1080,3240),(-3240,1440,-705),(-1080,-3135,-1440)),0,0,29⟩
/-- Rotation entry 62 in the panel certificates modulo 241. -/
def e241_62 : Entry := ⟨((3240,-1440,-705),(1080,3135,-1440),(-1185,-1080,-3240)),0,0,30⟩
/-- Rotation entry 63 in the panel certificates modulo 241. -/
def e241_63 : Entry := ⟨((-1185,-3240,1080),(1080,-1440,-3135),(3240,-705,1440)),0,0,31⟩
/-- Rotation entry 64 in the panel certificates modulo 241. -/
def e241_64 : Entry := ⟨((3240,-705,-1440),(-1185,-3240,-1080),(1080,-1440,3135)),0,0,32⟩
/-- Rotation entry 65 in the panel certificates modulo 241. -/
def e241_65 : Entry := ⟨((2535,-2520,-540),(-2520,-2265,-1260),(-540,-1260,3345)),0,0,33⟩
/-- Rotation entry 66 in the panel certificates modulo 241. -/
def e241_66 : Entry := ⟨((540,1260,3345),(2520,2265,-1260),(2535,-2520,540)),0,0,34⟩
/-- Rotation entry 67 in the panel certificates modulo 241. -/
def e241_67 : Entry := ⟨((2535,-2340,-1080),(1080,2340,-2535),(2340,1455,2340)),0,0,35⟩
/-- Rotation entry 68 in the panel certificates modulo 241. -/
def e241_68 : Entry := ⟨((-2340,-1455,2340),(-2535,2340,-1080),(-1080,-2340,-2535)),0,0,36⟩
/-- Rotation entry 69 in the panel certificates modulo 241. -/
def e241_69 : Entry := ⟨((2535,-1080,-2340),(-2340,-2340,-1455),(1080,-2535,2340)),0,0,37⟩
/-- Rotation entry 70 in the panel certificates modulo 241. -/
def e241_70 : Entry := ⟨((-2340,-2340,1455),(2535,-1080,2340),(1080,-2535,-2340)),0,0,38⟩
/-- Rotation entry 71 in the panel certificates modulo 241. -/
def e241_71 : Entry := ⟨((540,-3345,-1260),(-2535,540,-2520),(2520,1260,-2265)),0,0,40⟩
/-- Rotation entry 72 in the panel certificates modulo 241. -/
def e241_72 : Entry := ⟨((-540,-3345,-1260),(2535,540,-2520),(-2520,1260,-2265)),0,0,41⟩
/-- Rotation entry 73 in the panel certificates modulo 241. -/
def e241_73 : Entry := ⟨((2535,540,2520),(2520,-1260,-2265),(-540,-3345,1260)),0,0,42⟩
/-- Rotation entry 74 in the panel certificates modulo 241. -/
def e241_74 : Entry := ⟨((2340,-2340,1455),(2535,1080,-2340),(-1080,-2535,-2340)),0,0,43⟩
/-- Rotation entry 75 in the panel certificates modulo 241. -/
def e241_75 : Entry := ⟨((-1080,-2535,2340),(2535,1080,2340),(2340,-2340,-1455)),0,0,44⟩
/-- Rotation entry 76 in the panel certificates modulo 241. -/
def e241_76 : Entry := ⟨((2340,-1455,2340),(2535,2340,-1080),(1080,-2340,-2535)),0,0,45⟩
/-- Rotation entry 77 in the panel certificates modulo 241. -/
def e241_77 : Entry := ⟨((1080,-2340,2535),(-2340,1455,2340),(-2535,-2340,-1080)),0,0,46⟩
/-- Rotation entry 78 in the panel certificates modulo 241. -/
def e241_78 : Entry := ⟨((-2535,-2520,-540),(2520,-2265,-1260),(540,-1260,3345)),0,0,48⟩
/-- Rotation entry 79 in the panel certificates modulo 241. -/
def e241_79 : Entry := ⟨((-1080,-3240,1185),(-3135,1440,1080),(1440,705,3240)),0,0,49⟩
/-- Rotation entry 80 in the panel certificates modulo 241. -/
def e241_80 : Entry := ⟨((3135,-1440,1080),(1440,705,-3240),(1080,3240,1185)),0,0,50⟩
/-- Rotation entry 81 in the panel certificates modulo 241. -/
def e241_81 : Entry := ⟨((-1440,-3240,-705),(-3135,1080,1440),(-1080,1185,-3240)),0,0,51⟩
/-- Rotation entry 82 in the panel certificates modulo 241. -/
def e241_82 : Entry := ⟨((1080,-1185,-3240),(-3135,1080,-1440),(-1440,-3240,705)),0,0,52⟩
/-- Rotation entry 83 in the panel certificates modulo 241. -/
def e241_83 : Entry := ⟨((-1080,-1185,-3240),(3135,1080,-1440),(1440,-3240,705)),0,0,53⟩
/-- Rotation entry 84 in the panel certificates modulo 241. -/
def e241_84 : Entry := ⟨((1440,-3240,-705),(3135,1080,1440),(1080,1185,-3240)),0,0,54⟩
/-- Rotation entry 85 in the panel certificates modulo 241. -/
def e241_85 : Entry := ⟨((1080,-3240,1185),(3135,1440,1080),(-1440,705,3240)),0,0,56⟩
/-- Rotation entry 86 in the panel certificates modulo 241. -/
def e241_86 : Entry := ⟨((-1260,-2265,-2520),(-540,-2520,2535),(3345,-1260,-540)),0,0,57⟩
/-- Rotation entry 87 in the panel certificates modulo 241. -/
def e241_87 : Entry := ⟨((3345,-540,-1260),(1260,2520,2265),(540,-2535,2520)),0,0,59⟩
/-- Rotation entry 88 in the panel certificates modulo 241. -/
def e241_88 : Entry := ⟨((-1260,-2520,2265),(-3345,540,-1260),(-540,2535,2520)),0,0,60⟩
/-- Rotation entry 89 in the panel certificates modulo 241. -/
def e241_89 : Entry := ⟨((1260,-2520,2265),(3345,540,-1260),(540,2535,2520)),0,0,61⟩
/-- Rotation entry 90 in the panel certificates modulo 241. -/
def e241_90 : Entry := ⟨((-540,-2535,2520),(-3345,-540,-1260),(1260,-2520,-2265)),0,0,62⟩
/-- Rotation entry 91 in the panel certificates modulo 241. -/
def e241_91 : Entry := ⟨((1260,-2265,2520),(-3345,-1260,540),(540,-2520,-2535)),0,0,63⟩
/-- Rotation entry 92 in the panel certificates modulo 241. -/
def e241_92 : Entry := ⟨((540,-2520,2535),(3345,1260,540),(1260,-2265,-2520)),0,0,64⟩
/-- Rotation entry 93 in the panel certificates modulo 241. -/
def e241_93 : Entry := ⟨((0,-3135,-1800),(3615,0,0),(0,-1800,3135)),0,0,65⟩
/-- Rotation entry 94 in the panel certificates modulo 241. -/
def e241_94 : Entry := ⟨((3615,0,0),(0,3135,-1800),(0,1800,3135)),0,0,66⟩
/-- Rotation entry 95 in the panel certificates modulo 241. -/
def e241_95 : Entry := ⟨((1860,-2745,1440),(1980,-240,-3015),(2385,2340,1380)),0,0,67⟩
/-- Rotation entry 96 in the panel certificates modulo 241. -/
def e241_96 : Entry := ⟨((-2385,-1860,1980),(1380,1440,3015),(2340,-2745,240)),0,0,68⟩
/-- Rotation entry 97 in the panel certificates modulo 241. -/
def e241_97 : Entry := ⟨((1380,-3015,1440),(-2340,240,2745),(-2385,-1980,-1860)),0,0,69⟩
/-- Rotation entry 98 in the panel certificates modulo 241. -/
def e241_98 : Entry := ⟨((2385,-1980,-1860),(1380,3015,-1440),(2340,240,2745)),0,0,72⟩
/-- Rotation entry 99 in the panel certificates modulo 241. -/
def e241_99 : Entry := ⟨((2385,-1860,1980),(-1380,1440,3015),(-2340,-2745,240)),0,0,73⟩
/-- Rotation entry 100 in the panel certificates modulo 241. -/
def e241_100 : Entry := ⟨((-1860,-2745,1440),(-1980,-240,-3015),(-2385,2340,1380)),0,0,74⟩
/-- Rotation entry 101 in the panel certificates modulo 241. -/
def e241_101 : Entry := ⟨((-1260,300,3375),(1575,3240,300),(3000,-1575,1260)),0,0,75⟩
/-- Rotation entry 102 in the panel certificates modulo 241. -/
def e241_102 : Entry := ⟨((-1575,-1260,-3000),(-3240,300,1575),(300,-3375,1260)),0,0,77⟩
/-- Rotation entry 103 in the panel certificates modulo 241. -/
def e241_103 : Entry := ⟨((1260,-3375,300),(3000,1260,1575),(1575,300,-3240)),0,0,78⟩
/-- Rotation entry 104 in the panel certificates modulo 241. -/
def e241_104 : Entry := ⟨((-1260,-3375,300),(-3000,1260,1575),(-1575,300,-3240)),0,0,79⟩
/-- Rotation entry 105 in the panel certificates modulo 241. -/
def e241_105 : Entry := ⟨((1575,-1260,-3000),(3240,300,1575),(-300,-3375,1260)),0,0,80⟩
/-- Rotation entry 106 in the panel certificates modulo 241. -/
def e241_106 : Entry := ⟨((1260,300,3375),(-1575,3240,300),(-3000,-1575,1260)),0,0,82⟩
/-- Rotation entry 107 in the panel certificates modulo 241. -/
def e241_107 : Entry := ⟨((3060,-495,1860),(1920,540,-3015),(-135,-3540,-720)),0,0,83⟩
/-- Rotation entry 108 in the panel certificates modulo 241. -/
def e241_108 : Entry := ⟨((-135,-3060,1920),(-720,-1860,-3015),(-3540,495,540)),0,0,84⟩
/-- Rotation entry 109 in the panel certificates modulo 241. -/
def e241_109 : Entry := ⟨((720,-3015,1860),(-3540,-540,495),(135,1920,3060)),0,0,85⟩
/-- Rotation entry 110 in the panel certificates modulo 241. -/
def e241_110 : Entry := ⟨((-135,-720,3540),(3060,1860,495),(1920,-3015,-540)),0,0,86⟩
/-- Rotation entry 111 in the panel certificates modulo 241. -/
def e241_111 : Entry := ⟨((135,-720,3540),(-3060,1860,495),(-1920,-3015,-540)),0,0,87⟩
/-- Rotation entry 112 in the panel certificates modulo 241. -/
def e241_112 : Entry := ⟨((-720,-3015,1860),(135,-1920,-3060),(-3540,540,-495)),0,0,88⟩
/-- Rotation entry 113 in the panel certificates modulo 241. -/
def e241_113 : Entry := ⟨((135,-3540,-720),(-3060,-495,1860),(1920,-540,3015)),0,0,90⟩
/-- Rotation entry 114 in the panel certificates modulo 241. -/
def e241_114 : Entry := ⟨((495,-3540,-540),(1860,720,-3015),(3060,135,1920)),0,0,91⟩
/-- Rotation entry 115 in the panel certificates modulo 241. -/
def e241_115 : Entry := ⟨((-540,-1920,-3015),(3540,135,-720),(495,-3060,1860)),0,0,92⟩
/-- Rotation entry 116 in the panel certificates modulo 241. -/
def e241_116 : Entry := ⟨((495,-1860,-3060),(-3540,-720,-135),(540,-3015,1920)),0,0,93⟩
/-- Rotation entry 117 in the panel certificates modulo 241. -/
def e241_117 : Entry := ⟨((495,-540,3540),(3060,1920,-135),(1860,-3015,-720)),0,0,94⟩
/-- Rotation entry 118 in the panel certificates modulo 241. -/
def e241_118 : Entry := ⟨((-495,-540,3540),(-3060,1920,-135),(-1860,-3015,-720)),0,0,95⟩
/-- Rotation entry 119 in the panel certificates modulo 241. -/
def e241_119 : Entry := ⟨((-495,-1860,-3060),(3540,-720,-135),(-540,-3015,1920)),0,0,96⟩
/-- Rotation entry 120 in the panel certificates modulo 241. -/
def e241_120 : Entry := ⟨((540,-1920,-3015),(495,3060,-1860),(3540,-135,720)),0,0,97⟩
/-- Rotation entry 121 in the panel certificates modulo 241. -/
def e241_121 : Entry := ⟨((-495,-3540,-540),(-1860,720,-3015),(-3060,135,1920)),0,0,98⟩
/-- Rotation entry 122 in the panel certificates modulo 241. -/
def e241_122 : Entry := ⟨((1575,-3240,300),(3000,1575,1260),(1260,300,-3375)),0,0,99⟩
/-- Rotation entry 123 in the panel certificates modulo 241. -/
def e241_123 : Entry := ⟨((3000,-1260,1575),(1575,-300,-3240),(1260,3375,300)),0,0,101⟩
/-- Rotation entry 124 in the panel certificates modulo 241. -/
def e241_124 : Entry := ⟨((-1575,-3240,300),(-3000,1575,1260),(-1260,300,-3375)),0,0,102⟩
/-- Rotation entry 125 in the panel certificates modulo 241. -/
def e241_125 : Entry := ⟨((-1440,-1380,3015),(-2745,2340,-240),(-1860,-2385,-1980)),0,0,103⟩
/-- Rotation entry 126 in the panel certificates modulo 241. -/
def e241_126 : Entry := ⟨((2745,-1860,1440),(2340,2385,-1380),(240,-1980,-3015)),0,0,104⟩
/-- Rotation entry 127 in the panel certificates modulo 241. -/
def e241_127 : Entry := ⟨((-240,-3015,1980),(-2745,1440,1860),(2340,1380,2385)),0,0,105⟩
/-- Rotation entry 128 in the panel certificates modulo 241. -/
def e241_128 : Entry := ⟨((1440,-3015,-1380),(1860,1980,-2385),(2745,240,2340)),0,0,106⟩
/-- Rotation entry 129 in the panel certificates modulo 241. -/
def e241_129 : Entry := ⟨((-1440,-3015,-1380),(-1860,1980,-2385),(2745,-240,-2340)),0,0,107⟩
/-- Rotation entry 130 in the panel certificates modulo 241. -/
def e241_130 : Entry := ⟨((240,-3015,1980),(2745,1440,1860),(-2340,1380,2385)),0,0,108⟩
/-- Rotation entry 131 in the panel certificates modulo 241. -/
def e241_131 : Entry := ⟨((-2745,-1860,1440),(-2340,2385,-1380),(-240,-1980,-3015)),0,0,109⟩
/-- Rotation entry 132 in the panel certificates modulo 241. -/
def e241_132 : Entry := ⟨((1440,-1380,3015),(2745,2340,-240),(1860,-2385,-1980)),0,0,110⟩
/-- Rotation entry 133 in the panel certificates modulo 241. -/
def e241_133 : Entry := ⟨((-1440,-1860,2745),(-3015,1980,-240),(-1380,-2385,-2340)),0,0,111⟩
/-- Rotation entry 134 in the panel certificates modulo 241. -/
def e241_134 : Entry := ⟨((-1980,-2385,1860),(240,-2340,-2745),(3015,-1380,1440)),0,0,112⟩
/-- Rotation entry 135 in the panel certificates modulo 241. -/
def e241_135 : Entry := ⟨((-1860,-3060,495),(-720,-135,-3540),(3015,-1920,-540)),0,0,113⟩
/-- Rotation entry 136 in the panel certificates modulo 241. -/
def e241_136 : Entry := ⟨((3015,-720,1860),(-1920,-135,3060),(-540,-3540,-495)),0,0,114⟩
/-- Rotation entry 137 in the panel certificates modulo 241. -/
def e241_137 : Entry := ⟨((3015,-1860,-720),(-540,495,-3540),(-1920,-3060,-135)),0,0,115⟩
/-- Rotation entry 138 in the panel certificates modulo 241. -/
def e241_138 : Entry := ⟨((3015,-540,1920),(-1860,495,3060),(720,3540,-135)),0,0,116⟩
/-- Rotation entry 139 in the panel certificates modulo 241. -/
def e241_139 : Entry := ⟨((3015,-1440,-1380),(240,2745,-2340),(-1980,-1860,-2385)),0,0,117⟩
/-- Rotation entry 140 in the panel certificates modulo 241. -/
def e241_140 : Entry := ⟨((3015,240,1980),(1380,2340,-2385),(1440,-2745,-1860)),0,0,118⟩
/-- Rotation entry 141 in the panel certificates modulo 241. -/
def e241_141 : Entry := ⟨((-3015,-540,1920),(1860,495,3060),(720,-3540,135)),0,0,121⟩
/-- Rotation entry 142 in the panel certificates modulo 241. -/
def e241_142 : Entry := ⟨((-3015,-1860,-720),(540,495,-3540),(1920,-3060,-135)),0,0,122⟩
/-- Rotation entry 143 in the panel certificates modulo 241. -/
def e241_143 : Entry := ⟨((-3015,-720,1860),(1920,-135,3060),(540,-3540,-495)),0,0,123⟩
/-- Rotation entry 144 in the panel certificates modulo 241. -/
def e241_144 : Entry := ⟨((1860,-3060,495),(720,-135,-3540),(-3015,-1920,-540)),0,0,124⟩
/-- Rotation entry 145 in the panel certificates modulo 241. -/
def e241_145 : Entry := ⟨((1440,-1860,2745),(3015,1980,-240),(1380,-2385,-2340)),0,0,126⟩
/-- Rotation entry 146 in the panel certificates modulo 241. -/
def e241_146 : Entry := ⟨((3375,-1260,300),(300,1575,3240),(-1260,-3000,1575)),0,0,127⟩
/-- Rotation entry 147 in the panel certificates modulo 241. -/
def e241_147 : Entry := ⟨((-1260,-1575,3000),(-300,3240,1575),(-3375,300,-1260)),0,0,128⟩
/-- Rotation entry 148 in the panel certificates modulo 241. -/
def e241_148 : Entry := ⟨((-1260,-3000,-1575),(-3375,1260,300),(-300,-1575,3240)),0,0,129⟩
/-- Rotation entry 149 in the panel certificates modulo 241. -/
def e241_149 : Entry := ⟨((-300,-3240,1575),(-3375,-300,-1260),(1260,-1575,-3000)),0,0,130⟩
/-- Rotation entry 150 in the panel certificates modulo 241. -/
def e241_150 : Entry := ⟨((3375,-300,-1260),(-300,3240,-1575),(1260,1575,3000)),0,0,131⟩
/-- Rotation entry 151 in the panel certificates modulo 241. -/
def e241_151 : Entry := ⟨((300,-1575,3240),(-3375,-1260,-300),(-1260,3000,1575)),0,0,132⟩
/-- Rotation entry 152 in the panel certificates modulo 241. -/
def e241_152 : Entry := ⟨((1260,-1575,3000),(300,3240,1575),(3375,300,-1260)),0,0,133⟩
/-- Rotation entry 153 in the panel certificates modulo 241. -/
def e241_153 : Entry := ⟨((-3375,-1260,300),(-300,1575,3240),(1260,-3000,1575)),0,0,134⟩
/-- Rotation entry 154 in the panel certificates modulo 241. -/
def e241_154 : Entry := ⟨((1980,-2385,-1860),(3015,1380,1440),(-240,-2340,2745)),0,0,135⟩
/-- Rotation entry 155 in the panel certificates modulo 241. -/
def e241_155 : Entry := ⟨((1380,-2385,2340),(-1440,1860,2745),(-3015,-1980,-240)),0,0,136⟩
/-- Rotation entry 156 in the panel certificates modulo 241. -/
def e241_156 : Entry := ⟨((-1920,135,3060),(-3015,-720,-1860),(540,-3540,495)),0,0,137⟩
/-- Rotation entry 157 in the panel certificates modulo 241. -/
def e241_157 : Entry := ⟨((1860,-3060,-495),(3015,1920,-540),(720,-135,3540)),0,0,138⟩
/-- Rotation entry 158 in the panel certificates modulo 241. -/
def e241_158 : Entry := ⟨((1920,-3060,135),(540,495,3540),(3015,1860,-720)),0,0,140⟩
/-- Rotation entry 159 in the panel certificates modulo 241. -/
def e241_159 : Entry := ⟨((1380,-2340,-2385),(1440,2745,-1860),(3015,-240,1980)),0,0,141⟩
/-- Rotation entry 160 in the panel certificates modulo 241. -/
def e241_160 : Entry := ⟨((1980,-1860,2385),(-240,2745,2340),(3015,1440,-1380)),0,0,142⟩
/-- Rotation entry 161 in the panel certificates modulo 241. -/
def e241_161 : Entry := ⟨((3015,-1440,1380),(1980,1860,-2385),(-240,-2745,-2340)),0,0,143⟩
/-- Rotation entry 162 in the panel certificates modulo 241. -/
def e241_162 : Entry := ⟨((-540,495,3540),(-1920,-3060,135),(3015,-1860,720)),0,0,145⟩
/-- Rotation entry 163 in the panel certificates modulo 241. -/
def e241_163 : Entry := ⟨((-720,-3540,-135),(-3015,540,1920),(1860,-495,3060)),0,0,146⟩
/-- Rotation entry 164 in the panel certificates modulo 241. -/
def e241_164 : Entry := ⟨((-1860,-3060,-495),(-3015,1920,-540),(-720,-135,3540)),0,0,147⟩
/-- Rotation entry 165 in the panel certificates modulo 241. -/
def e241_165 : Entry := ⟨((3015,-720,-1860),(540,3540,-495),(1920,135,3060)),0,0,148⟩
/-- Rotation entry 166 in the panel certificates modulo 241. -/
def e241_166 : Entry := ⟨((-1380,-2385,2340),(1440,1860,2745),(3015,-1980,-240)),0,0,149⟩
/-- Rotation entry 167 in the panel certificates modulo 241. -/
def e241_167 : Entry := ⟨((-1980,-2385,-1860),(-3015,1380,1440),(240,-2340,2745)),0,0,150⟩
/-- Rotation entry 168 in the panel certificates modulo 241. -/
def e241_168 : Entry := ⟨((-240,-1980,3015),(2745,1860,1440),(2340,-2385,-1380)),0,0,151⟩
/-- Rotation entry 169 in the panel certificates modulo 241. -/
def e241_169 : Entry := ⟨((-2745,-2340,-240),(1440,-1380,-3015),(1860,-2385,1980)),0,0,152⟩
/-- Rotation entry 170 in the panel certificates modulo 241. -/
def e241_170 : Entry := ⟨((2745,-240,2340),(1440,3015,-1380),(1860,-1980,-2385)),0,0,153⟩
/-- Rotation entry 171 in the panel certificates modulo 241. -/
def e241_171 : Entry := ⟨((2340,-1380,2385),(-240,3015,1980),(2745,1440,-1860)),0,0,154⟩
/-- Rotation entry 172 in the panel certificates modulo 241. -/
def e241_172 : Entry := ⟨((1860,1980,2385),(2745,240,-2340),(1440,-3015,1380)),0,0,156⟩
/-- Rotation entry 173 in the panel certificates modulo 241. -/
def e241_173 : Entry := ⟨((2745,-2340,-240),(-1440,-1380,-3015),(-1860,-2385,1980)),0,0,157⟩
/-- Rotation entry 174 in the panel certificates modulo 241. -/
def e241_174 : Entry := ⟨((-2340,-2385,-1380),(240,-1980,3015),(2745,-1860,-1440)),0,0,158⟩
/-- Rotation entry 175 in the panel certificates modulo 241. -/
def e241_175 : Entry := ⟨((3240,-1575,-300),(300,1260,-3375),(-1575,-3000,-1260)),0,0,159⟩
/-- Rotation entry 176 in the panel certificates modulo 241. -/
def e241_176 : Entry := ⟨((1575,-1260,3000),(300,3375,1260),(3240,300,-1575)),0,0,161⟩
/-- Rotation entry 177 in the panel certificates modulo 241. -/
def e241_177 : Entry := ⟨((-3240,-1575,-300),(-300,1260,-3375),(1575,-3000,-1260)),0,0,162⟩
/-- Rotation entry 178 in the panel certificates modulo 241. -/
def e241_178 : Entry := ⟨((3540,-135,-720),(540,-1920,3015),(-495,-3060,-1860)),0,0,163⟩
/-- Rotation entry 179 in the panel certificates modulo 241. -/
def e241_179 : Entry := ⟨((-495,-3540,540),(-3060,135,-1920),(1860,-720,-3015)),0,0,164⟩
/-- Rotation entry 180 in the panel certificates modulo 241. -/
def e241_180 : Entry := ⟨((3060,-1920,-135),(-495,-540,-3540),(1860,3015,-720)),0,0,165⟩
/-- Rotation entry 181 in the panel certificates modulo 241. -/
def e241_181 : Entry := ⟨((-495,-1860,3060),(-3540,720,-135),(-540,-3015,-1920)),0,0,166⟩
/-- Rotation entry 182 in the panel certificates modulo 241. -/
def e241_182 : Entry := ⟨((495,-1860,3060),(3540,720,-135),(540,-3015,-1920)),0,0,167⟩
/-- Rotation entry 183 in the panel certificates modulo 241. -/
def e241_183 : Entry := ⟨((495,-540,-3540),(-3060,-1920,-135),(1860,-3015,720)),0,0,168⟩
/-- Rotation entry 184 in the panel certificates modulo 241. -/
def e241_184 : Entry := ⟨((495,-3540,540),(3060,135,-1920),(-1860,-720,-3015)),0,0,169⟩
/-- Rotation entry 185 in the panel certificates modulo 241. -/
def e241_185 : Entry := ⟨((3540,135,720),(-495,3060,1860),(-540,-1920,3015)),0,0,170⟩
/-- Rotation entry 186 in the panel certificates modulo 241. -/
def e241_186 : Entry := ⟨((-135,720,3540),(-1920,-3015,540),(3060,-1860,495)),0,0,173⟩
/-- Rotation entry 187 in the panel certificates modulo 241. -/
def e241_187 : Entry := ⟨((135,-1920,3060),(-3540,540,495),(-720,-3015,-1860)),0,0,174⟩
/-- Rotation entry 188 in the panel certificates modulo 241. -/
def e241_188 : Entry := ⟨((-135,-1920,3060),(3540,540,495),(720,-3015,-1860)),0,0,175⟩
/-- Rotation entry 189 in the panel certificates modulo 241. -/
def e241_189 : Entry := ⟨((1920,-3015,540),(135,720,3540),(3060,1860,-495)),0,0,176⟩
/-- Rotation entry 190 in the panel certificates modulo 241. -/
def e241_190 : Entry := ⟨((1920,540,3015),(3060,-495,-1860),(-135,-3540,720)),0,0,177⟩
/-- Rotation entry 191 in the panel certificates modulo 241. -/
def e241_191 : Entry := ⟨((3540,-495,540),(135,3060,1920),(720,1860,-3015)),0,0,178⟩
/-- Rotation entry 192 in the panel certificates modulo 241. -/
def e241_192 : Entry := ⟨((-2340,-2745,-240),(-2385,1860,1980),(-1380,1440,-3015)),0,0,179⟩
/-- Rotation entry 193 in the panel certificates modulo 241. -/
def e241_193 : Entry := ⟨((2385,-2340,1380),(-1980,-240,3015),(-1860,-2745,-1440)),0,0,180⟩
/-- Rotation entry 194 in the panel certificates modulo 241. -/
def e241_194 : Entry := ⟨((-1980,-3015,-240),(-2385,1380,2340),(-1860,1440,-2745)),0,0,181⟩
/-- Rotation entry 195 in the panel certificates modulo 241. -/
def e241_195 : Entry := ⟨((2385,-1980,1860),(1380,3015,1440),(-2340,-240,2745)),0,0,182⟩
/-- Rotation entry 196 in the panel certificates modulo 241. -/
def e241_196 : Entry := ⟨((-2385,-1980,1860),(-1380,3015,1440),(2340,-240,2745)),0,0,183⟩
/-- Rotation entry 197 in the panel certificates modulo 241. -/
def e241_197 : Entry := ⟨((1980,-3015,-240),(2385,1380,2340),(1860,1440,-2745)),0,0,184⟩
/-- Rotation entry 198 in the panel certificates modulo 241. -/
def e241_198 : Entry := ⟨((-2385,-2340,1380),(1980,-240,3015),(1860,-2745,-1440)),0,0,185⟩
/-- Rotation entry 199 in the panel certificates modulo 241. -/
def e241_199 : Entry := ⟨((2340,-2745,-240),(2385,1860,1980),(1380,1440,-3015)),0,0,186⟩
/-- Rotation entry 200 in the panel certificates modulo 241. -/
def e241_200 : Entry := ⟨((135,-3600,-300),(-2700,-300,2385),(-2400,135,-2700)),0,0,187⟩
/-- Rotation entry 201 in the panel certificates modulo 241. -/
def e241_201 : Entry := ⟨((135,-2400,2700),(300,2700,2385),(-3600,135,300)),0,0,188⟩
/-- Rotation entry 202 in the panel certificates modulo 241. -/
def e241_202 : Entry := ⟨((300,-2385,2700),(-3600,-300,135),(135,-2700,-2400)),0,0,189⟩
/-- Rotation entry 203 in the panel certificates modulo 241. -/
def e241_203 : Entry := ⟨((2400,-2700,-135),(-2700,-2385,-300),(135,300,-3600)),0,0,191⟩
/-- Rotation entry 204 in the panel certificates modulo 241. -/
def e241_204 : Entry := ⟨((-135,-2400,2700),(-3600,-135,-300),(300,-2700,-2385)),0,0,193⟩
/-- Rotation entry 205 in the panel certificates modulo 241. -/
def e241_205 : Entry := ⟨((2400,135,-2700),(2700,-300,2385),(-135,-3600,-300)),0,0,194⟩
/-- Rotation entry 206 in the panel certificates modulo 241. -/
def e241_206 : Entry := ⟨((2385,-2700,-300),(2700,2400,-135),(-300,135,-3600)),0,0,195⟩
/-- Rotation entry 207 in the panel certificates modulo 241. -/
def e241_207 : Entry := ⟨((-300,-3600,-135),(2700,-135,-2400),(-2385,300,-2700)),0,0,196⟩
/-- Rotation entry 208 in the panel certificates modulo 241. -/
def e241_208 : Entry := ⟨((2385,300,-2700),(-2700,-135,-2400),(300,-3600,-135)),0,0,197⟩
/-- Rotation entry 209 in the panel certificates modulo 241. -/
def e241_209 : Entry := ⟨((-2385,-2700,-300),(-2700,2400,-135),(300,135,-3600)),0,0,198⟩
/-- Rotation entry 210 in the panel certificates modulo 241. -/
def e241_210 : Entry := ⟨((2385,300,2700),(-300,3600,-135),(2700,135,-2400)),0,0,199⟩
/-- Rotation entry 211 in the panel certificates modulo 241. -/
def e241_211 : Entry := ⟨((300,135,3600),(-2700,2400,135),(-2385,-2700,300)),0,0,200⟩
/-- Rotation entry 212 in the panel certificates modulo 241. -/
def e241_212 : Entry := ⟨((-300,135,3600),(2700,2400,135),(2385,-2700,300)),0,0,201⟩
/-- Rotation entry 213 in the panel certificates modulo 241. -/
def e241_213 : Entry := ⟨((2385,-300,-2700),(-2700,135,-2400),(-300,-3600,135)),0,0,202⟩
/-- Rotation entry 214 in the panel certificates modulo 241. -/
def e241_214 : Entry := ⟨((2400,135,2700),(135,3600,-300),(-2700,300,2385)),0,0,204⟩
/-- Rotation entry 215 in the panel certificates modulo 241. -/
def e241_215 : Entry := ⟨((135,300,3600),(2700,2385,-300),(2400,-2700,135)),0,0,205⟩
/-- Rotation entry 216 in the panel certificates modulo 241. -/
def e241_216 : Entry := ⟨((3600,-300,-135),(300,2385,2700),(135,2700,-2400)),0,0,206⟩
/-- Rotation entry 217 in the panel certificates modulo 241. -/
def e241_217 : Entry := ⟨((2700,-2385,300),(-135,300,3600),(2400,2700,-135)),0,0,208⟩
/-- Rotation entry 218 in the panel certificates modulo 241. -/
def e241_218 : Entry := ⟨((2400,-135,-2700),(2700,300,2385),(135,-3600,300)),0,0,209⟩
/-- Rotation entry 219 in the panel certificates modulo 241. -/
def e241_219 : Entry := ⟨((3600,-135,300),(-135,2400,2700),(-300,-2700,2385)),0,0,210⟩
/-- Rotation entry 220 in the panel certificates modulo 241. -/
def e241_220 : Entry := ⟨((3060,-1785,720),(1455,1260,-3060),(-1260,-2880,-1785)),0,0,212⟩
/-- Rotation entry 221 in the panel certificates modulo 241. -/
def e241_221 : Entry := ⟨((1455,-1260,3060),(-3060,-1785,720),(-1260,2880,1785)),0,0,213⟩
/-- Rotation entry 222 in the panel certificates modulo 241. -/
def e241_222 : Entry := ⟨((1260,1455,3060),(-2880,-1260,1785),(1785,-3060,720)),0,0,215⟩
/-- Rotation entry 223 in the panel certificates modulo 241. -/
def e241_223 : Entry := ⟨((720,-3060,-1785),(-1785,1260,-2880),(3060,1455,-1260)),0,0,216⟩
/-- Rotation entry 224 in the panel certificates modulo 241. -/
def e241_224 : Entry := ⟨((3060,1260,1455),(720,1785,-3060),(1785,-2880,-1260)),0,0,217⟩
/-- Rotation entry 225 in the panel certificates modulo 241. -/
def e241_225 : Entry := ⟨((1785,720,3060),(2880,-1785,-1260),(-1260,-3060,1455)),0,0,218⟩
/-- Rotation entry 226 in the panel certificates modulo 241. -/
def e241_226 : Entry := ⟨((1785,-720,-3060),(-2880,-1785,-1260),(1260,-3060,1455)),0,0,219⟩
/-- Rotation entry 227 in the panel certificates modulo 241. -/
def e241_227 : Entry := ⟨((3060,-1260,-1455),(1785,2880,1260),(-720,1785,-3060)),0,0,220⟩
/-- Rotation entry 228 in the panel certificates modulo 241. -/
def e241_228 : Entry := ⟨((-720,-3060,-1785),(1785,1260,-2880),(-3060,1455,-1260)),0,0,221⟩
/-- Rotation entry 229 in the panel certificates modulo 241. -/
def e241_229 : Entry := ⟨((2880,-1260,1785),(1785,3060,-720),(-1260,1455,3060)),0,0,222⟩
/-- Rotation entry 230 in the panel certificates modulo 241. -/
def e241_230 : Entry := ⟨((1785,1260,2880),(3060,-1455,-1260),(-720,-3060,1785)),0,0,223⟩
/-- Rotation entry 231 in the panel certificates modulo 241. -/
def e241_231 : Entry := ⟨((-1785,-3060,-720),(2880,-1260,-1785),(1260,-1455,3060)),0,0,224⟩
/-- Rotation entry 232 in the panel certificates modulo 241. -/
def e241_232 : Entry := ⟨((1785,-720,3060),(-1260,3060,1455),(-2880,-1785,1260)),0,0,225⟩
/-- Rotation entry 233 in the panel certificates modulo 241. -/
def e241_233 : Entry := ⟨((3060,-1260,1455),(-720,1785,3060),(-1785,-2880,1260)),0,0,226⟩
/-- Rotation entry 234 in the panel certificates modulo 241. -/
def e241_234 : Entry := ⟨((1785,-2880,1260),(-3060,-1260,1455),(-720,-1785,-3060)),0,0,227⟩
/-- Rotation entry 235 in the panel certificates modulo 241. -/
def e241_235 : Entry := ⟨((-1785,-720,3060),(-1260,-3060,-1455),(2880,-1785,1260)),0,0,228⟩
/-- Rotation entry 236 in the panel certificates modulo 241. -/
def e241_236 : Entry := ⟨((1785,-3060,-720),(-2880,-1260,-1785),(-1260,-1455,3060)),0,0,229⟩
/-- Rotation entry 237 in the panel certificates modulo 241. -/
def e241_237 : Entry := ⟨((1785,-1260,-2880),(-3060,-1455,-1260),(720,-3060,1785)),0,0,230⟩
/-- Rotation entry 238 in the panel certificates modulo 241. -/
def e241_238 : Entry := ⟨((1260,-2880,1785),(-1455,1260,3060),(3060,1785,720)),0,0,231⟩
/-- Rotation entry 239 in the panel certificates modulo 241. -/
def e241_239 : Entry := ⟨((1455,-3060,1260),(3060,720,-1785),(-1260,-1785,-2880)),0,0,232⟩
/-- Rotation entry 240 in the panel certificates modulo 241. -/
def e241_240 : Entry := ⟨((-1455,-3060,1260),(-3060,720,-1785),(1260,-1785,-2880)),0,0,233⟩
/-- Rotation entry 241 in the panel certificates modulo 241. -/
def e241_241 : Entry := ⟨((1455,1260,3060),(1260,2880,-1785),(3060,-1785,-720)),0,0,234⟩
/-- Rotation entry 242 in the panel certificates modulo 241. -/
def e241_242 : Entry := ⟨((3600,240,-225),(-240,225,-3600),(225,-3600,-240)),0,0,235⟩
/-- Rotation entry 243 in the panel certificates modulo 241. -/
def e241_243 : Entry := ⟨((3600,-225,-240),(225,-240,3600),(-240,-3600,-225)),0,0,236⟩
/-- Rotation entry 244 in the panel certificates modulo 241. -/
def e241_244 : Entry := ⟨((-240,-225,3600),(225,3600,240),(3600,-240,225)),0,0,238⟩
/-- Rotation entry 245 in the panel certificates modulo 241. -/
def e241_245 : Entry := ⟨((240,-3600,225),(-3600,-225,240),(-225,-240,-3600)),0,0,239⟩
/-- Rotation entry 246 in the panel certificates modulo 241. -/
def e241_246 : Entry := ⟨((240,225,3600),(225,3600,-240),(3600,-240,-225)),0,0,240⟩
/-- Rotation entry 247 in the panel certificates modulo 241. -/
def e241_247 : Entry := ⟨((-240,-3600,225),(-3600,225,-240),(225,-240,-3600)),0,0,242⟩
/-- Rotation entry 248 in the panel certificates modulo 241. -/
def e241_248 : Entry := ⟨((155,-2410,-2690),(-1490,2410,-2245),(3290,1205,-890)),2,0,2⟩
/-- Rotation entry 249 in the panel certificates modulo 241. -/
def e241_249 : Entry := ⟨((1750,-3125,-490),(2635,1750,-1750),(1750,490,3125)),2,0,15⟩
/-- Rotation entry 250 in the panel certificates modulo 241. -/
def e241_250 : Entry := ⟨((-2170,-2290,1765),(-2885,1570,-1510),(190,-2315,-2770)),2,0,39⟩
/-- Rotation entry 251 in the panel certificates modulo 241. -/
def e241_251 : Entry := ⟨((170,-3610,85),(-2890,-85,2170),(2165,170,2890)),2,0,47⟩
/-- Rotation entry 252 in the panel certificates modulo 241. -/
def e241_252 : Entry := ⟨((-1850,-2885,-1150),(-2725,2150,-1010),(-1490,-350,3275)),2,0,55⟩
/-- Rotation entry 253 in the panel certificates modulo 241. -/
def e241_253 : Entry := ⟨((-2290,-1570,-2315),(-1765,-1510,2770),(2170,-2885,-190)),2,0,71⟩
/-- Rotation entry 254 in the panel certificates modulo 241. -/
def e241_254 : Entry := ⟨((1210,-2630,2165),(-2330,-2315,-1510),(-2485,890,2470)),2,0,76⟩
/-- Rotation entry 255 in the panel certificates modulo 241. -/
def e241_255 : Entry := ⟨((2885,-1930,-1010),(2030,2990,85),(-790,635,-3470)),2,0,89⟩
/-- Rotation entry 256 in the panel certificates modulo 241. -/
def e241_256 : Entry := ⟨((2315,-1510,-2330),(-890,2470,-2485),(2630,2165,1210)),2,0,100⟩
/-- Rotation entry 257 in the panel certificates modulo 241. -/
def e241_257 : Entry := ⟨((2450,-2635,-350),(2510,2450,-875),(875,350,3490)),2,0,119⟩
/-- Rotation entry 258 in the panel certificates modulo 241. -/
def e241_258 : Entry := ⟨((2830,-1490,1685),(610,3115,1730),(-2165,-1070,2690)),2,0,120⟩
/-- Rotation entry 259 in the panel certificates modulo 241. -/
def e241_259 : Entry := ⟨((3410,110,1195),(-155,3610,110),(-1190,-155,3410)),2,0,125⟩
/-- Rotation entry 260 in the panel certificates modulo 241. -/
def e241_260 : Entry := ⟨((-3010,-1870,715),(-1870,2165,-2210),(715,-2210,-2770)),2,0,139⟩
/-- Rotation entry 261 in the panel certificates modulo 241. -/
def e241_261 : Entry := ⟨((2885,-190,2170),(-1510,-2770,1765),(1570,-2315,-2290)),2,0,144⟩
/-- Rotation entry 262 in the panel certificates modulo 241. -/
def e241_262 : Entry := ⟨((485,-610,-3530),(3470,965,310),(890,-3430,715)),2,0,155⟩
/-- Rotation entry 263 in the panel certificates modulo 241. -/
def e241_263 : Entry := ⟨((-2485,-2470,-890),(2330,-1510,-2315),(1210,-2165,2630)),2,0,160⟩
/-- Rotation entry 264 in the panel certificates modulo 241. -/
def e241_264 : Entry := ⟨((2795,110,2290),(2210,-1090,-2645),(-610,-3445,910)),2,0,171⟩
/-- Rotation entry 265 in the panel certificates modulo 241. -/
def e241_265 : Entry := ⟨((3365,-1210,-530),(170,1835,-3110),(1310,2870,1765)),2,0,172⟩
/-- Rotation entry 266 in the panel certificates modulo 241. -/
def e241_266 : Entry := ⟨((2590,805,2390),(-245,3490,-910),(2510,-490,-2555)),2,0,190⟩
/-- Rotation entry 267 in the panel certificates modulo 241. -/
def e241_267 : Entry := ⟨((2645,-910,2290),(2210,-610,-2795),(1090,3445,110)),2,0,203⟩
/-- Rotation entry 268 in the panel certificates modulo 241. -/
def e241_268 : Entry := ⟨((2555,-490,-2510),(2390,-805,2590),(-910,-3490,-245)),2,0,207⟩
/-- Rotation entry 269 in the panel certificates modulo 241. -/
def e241_269 : Entry := ⟨((1490,-3115,-1070),(-2830,-610,-2165),(1685,1730,-2690)),2,0,211⟩
/-- Rotation entry 270 in the panel certificates modulo 241. -/
def e241_270 : Entry := ⟨((715,310,3530),(890,3470,-485),(3430,-965,-610)),2,0,214⟩
/-- Rotation entry 271 in the panel certificates modulo 241. -/
def e241_271 : Entry := ⟨((-2315,-2630,890),(-1510,2165,2470),(2330,-1210,2485)),2,0,237⟩
/-- Rotation entry 272 in the panel certificates modulo 241. -/
def e241_272 : Entry := ⟨((2635,-1190,-2170),(2170,2635,1190),(-1190,2170,-2635)),2,0,241⟩
/-- Rotation entry 273 in the panel certificates modulo 241. -/
def e241_273 : Entry := ⟨((1080,-3135,1440),(996,1728,3015),(3303,504,-1380)),0,1,27⟩
/-- Rotation entry 274 in the panel certificates modulo 241. -/
def e241_274 : Entry := ⟨((999,-2568,2340),(3432,351,-1080),(540,2520,2535)),0,1,58⟩
/-- Rotation entry 275 in the panel certificates modulo 241. -/
def e241_275 : Entry := ⟨((-2385,-1380,2340),(468,-3276,-1455),(2676,-657,2340)),0,1,70⟩
/-- Rotation entry 276 in the panel certificates modulo 241. -/
def e241_276 : Entry := ⟨((1575,-3000,1260),(-2184,63,2880),(-2412,-2016,-1785)),0,1,81⟩
/-- Rotation entry 277 in the panel certificates modulo 241. -/
def e241_277 : Entry := ⟨((-321,-3528,720),(-3600,300,-135),(-72,729,3540)),0,1,192⟩
/-- Rotation entry 278 in the panel certificates modulo 241. -/
def e241_278 : Entry := ⟨((3240,-1185,-1080),(1428,3240,729),(729,-1080,3372)),0,2,18⟩
/-- Rotation entry 279 in the panel certificates modulo 241. -/
def e241_279 : Entry := ⟨((1881,1800,2508),(2892,0,-2169),(1080,-3135,1440)),0,2,27⟩
/-- Rotation entry 280 in the panel certificates modulo 241. -/
def e241_280 : Entry := ⟨((2961,1380,1548),(300,2385,-2700),(2052,-2340,-1839)),0,2,192⟩
/-- Rotation entry 281 in the panel certificates modulo 241. -/
def e241_281 : Entry := ⟨((1440,1080,3135),(-2508,-1881,1800),(2169,-2892,0)),0,4,18⟩
/-- Rotation entry 282 in the panel certificates modulo 241. -/
def e241_282 : Entry := ⟨((1185,-1080,-3240),(1944,3033,-300),(2808,-1644,1575)),0,4,27⟩
/-- Rotation entry 283 in the panel certificates modulo 241. -/
def e241_283 : Entry := ⟨((-1332,-3324,495),(-3345,1260,-540),(-324,657,3540)),0,4,58⟩
/-- Rotation entry 284 in the panel certificates modulo 241. -/
def e241_284 : Entry := ⟨((1980,-3015,240),(-57,-324,-3600),(3024,1968,-225)),0,4,70⟩
/-- Rotation entry 285 in the panel certificates modulo 241. -/
def e241_285 : Entry := ⟨((1575,-3000,1260),(-1704,-1953,-2520),(-2772,-504,2265)),0,4,81⟩
/-- Rotation entry 286 in the panel certificates modulo 241. -/
def e241_286 : Entry := ⟨((-1440,-1080,-3135),(3015,996,-1728),(1380,-3303,504)),0,6,18⟩
/-- Rotation entry 287 in the panel certificates modulo 241. -/
def e241_287 : Entry := ⟨((3240,1440,705),(300,1017,-3456),(1575,-3156,-792)),0,6,27⟩
/-- Rotation entry 288 in the panel certificates modulo 241. -/
def e241_288 : Entry := ⟨((-1260,-2265,2520),(-1575,2772,1704),(-3000,-504,-1953)),0,6,58⟩
/-- Rotation entry 289 in the panel certificates modulo 241. -/
def e241_289 : Entry := ⟨((2700,-1548,1839),(2385,1380,-2340),(-300,-2961,-2052)),0,6,70⟩
/-- Rotation entry 290 in the panel certificates modulo 241. -/
def e241_290 : Entry := ⟨((-3240,-1575,300),(-705,792,-3456),(1440,-3156,-1017)),0,6,81⟩
/-- Rotation entry 291 in the panel certificates modulo 241. -/
def e241_291 : Entry := ⟨((362,-1765,-3134),(-3250,-1510,475),(1541,-2770,1738)),2,2,58⟩
/-- Rotation entry 292 in the panel certificates modulo 241. -/
def e241_292 : Entry := ⟨((3530,-610,-485),(181,2830,-2242),(758,2165,2794)),2,2,70⟩
/-- Rotation entry 293 in the panel certificates modulo 241. -/
def e241_293 : Entry := ⟨((2410,1205,2410),(2410,-2410,-1205),(-1205,-2410,2410)),3,0,0⟩
/-- Rotation entry 294 in the panel certificates modulo 241. -/
def e241_294 : Entry := ⟨((-3374,-482,1205),(482,2651,2410),(1205,-2410,2410)),2,1,0⟩
/-- Rotation entry 295 in the panel certificates modulo 241. -/
def e241_295 : Entry := ⟨((-482,-3374,1205),(2410,-1205,-2410),(-2651,-482,-2410)),2,4,0⟩
/-- Rotation entry 296 in the panel certificates modulo 241. -/
def e241_296 : Entry := ⟨((-1185,-3240,-1080),(3240,-705,-1440),(-1080,1440,-3135)),0,0,32⟩
/-- Rotation entry 297 in the panel certificates modulo 241. -/
def e241_297 : Entry := ⟨((-2535,540,2520),(-2520,-1260,-2265),(540,-3345,1260)),0,0,39⟩
/-- Rotation entry 298 in the panel certificates modulo 241. -/
def e241_298 : Entry := ⟨((-3015,-1440,1380),(-1980,1860,-2385),(240,-2745,-2340)),0,0,142⟩
/-- Rotation entry 299 in the panel certificates modulo 241. -/
def e241_299 : Entry := ⟨((-1575,-1260,3000),(-300,3375,1260),(-3240,300,-1575)),0,0,160⟩
/-- Rotation entry 300 in the panel certificates modulo 241. -/
def e241_300 : Entry := ⟨((-1920,540,3015),(-3060,-495,-1860),(135,-3540,720)),0,0,172⟩
/-- Rotation entry 301 in the panel certificates modulo 241. -/
def e241_301 : Entry := ⟨((135,-2400,2700),(3600,-135,-300),(-300,-2700,-2385)),0,0,188⟩
/-- Rotation entry 302 in the panel certificates modulo 241. -/
def e241_302 : Entry := ⟨((-300,-2385,2700),(3600,-300,135),(-135,-2700,-2400)),0,0,192⟩
/-- Rotation entry 303 in the panel certificates modulo 241. -/
def e241_303 : Entry := ⟨((300,-3600,-135),(-2700,-135,-2400),(2385,300,-2700)),0,0,197⟩
/-- Rotation entry 304 in the panel certificates modulo 241. -/
def e241_304 : Entry := ⟨((-135,300,3600),(-2700,2385,-300),(-2400,-2700,135)),0,0,208⟩
/-- Rotation entry 305 in the panel certificates modulo 241. -/
def e241_305 : Entry := ⟨((3060,-1785,720),(-1455,-1260,3060),(-1260,-2880,-1785)),0,0,212⟩
/-- Rotation entry 306 in the panel certificates modulo 241. -/
def e241_306 : Entry := ⟨((-3060,-1260,1455),(720,1785,3060),(1785,-2880,1260)),0,0,227⟩
/-- Rotation entry 307 in the panel certificates modulo 241. -/
def e241_307 : Entry := ⟨((240,-225,3600),(-225,3600,240),(-3600,-240,225)),0,0,235⟩
/-- Rotation entry 308 in the panel certificates modulo 241. -/
def e241_308 : Entry := ⟨((240,-3600,225),(3600,225,-240),(-225,-240,-3600)),0,0,239⟩
/-- Rotation entry 309 in the panel certificates modulo 241. -/
def e241_309 : Entry := ⟨((-1190,-155,3410),(-155,3610,110),(3410,110,1195)),2,0,125⟩
/-- Rotation entry 310 in the panel certificates modulo 241. -/
def e241_310 : Entry := ⟨((-1630,-1435,2890),(-3190,230,-1685),(485,-3310,-1370)),2,0,131⟩
/-- Rotation entry 311 in the panel certificates modulo 241. -/
def e241_311 : Entry := ⟨((-1510,-2770,1765),(2885,-190,2170),(1570,-2315,-2290)),2,0,144⟩
/-- Rotation entry 312 in the panel certificates modulo 241. -/
def e241_312 : Entry := ⟨((-2001,-1980,-2268),(-2700,2385,300),(-1332,-1860,2799)),0,2,190⟩
/-- Rotation entry 313 in the panel certificates modulo 241. -/
def e241_313 : Entry := ⟨((3540,729,-72),(-135,300,-3600),(720,-3528,-321)),0,6,190⟩
/-- Rotation entry 314 in the panel certificates modulo 241. -/
def e241_314 : Entry := ⟨((923,-3250,-1286),(-1930,635,-2990),(-2914,-1450,1573)),2,2,81⟩
/-- Rotation entry 315 in the panel certificates modulo 241. -/
def e241_315 : Entry := ⟨((-300,-1260,-3375),(1575,3000,-1260),(3240,-1575,300)),0,0,76⟩
/-- Rotation entry 316 in the panel certificates modulo 241. -/
def e241_316 : Entry := ⟨((720,-135,-3540),(3015,1920,540),(1860,-3060,495)),0,0,124⟩
/-- Rotation entry 317 in the panel certificates modulo 241. -/
def e241_317 : Entry := ⟨((3375,-1260,-300),(-300,-1575,3240),(-1260,-3000,-1575)),0,0,129⟩
/-- Rotation entry 318 in the panel certificates modulo 241. -/
def e241_318 : Entry := ⟨((-1380,-2340,-2385),(-1440,2745,-1860),(-3015,-240,1980)),0,0,144⟩
/-- Rotation entry 319 in the panel certificates modulo 241. -/
def e241_319 : Entry := ⟨((-300,-2385,2700),(3600,-300,135),(135,2700,2400)),0,0,192⟩
/-- Rotation entry 320 in the panel certificates modulo 241. -/
def e241_320 : Entry := ⟨((-1260,-2880,1785),(1455,1260,3060),(-3060,1785,720)),0,0,234⟩
/-- Rotation entry 321 in the panel certificates modulo 241. -/
def e241_321 : Entry := ⟨((2315,-1510,-2330),(2630,2165,1210),(-890,2470,-2485)),2,0,100⟩
/-- Rotation entry 322 in the panel certificates modulo 241. -/
def e241_322 : Entry := ⟨((3445,-110,-1090),(-610,2795,-2210),(-910,-2290,-2645)),2,0,191⟩
/-- Rotation entry 323 in the panel certificates modulo 241. -/
def e241_323 : Entry := ⟨((1728,-1596,-2745),(705,3240,-1440),(-3096,-153,-1860)),0,1,18⟩
/-- Rotation entry 324 in the panel certificates modulo 241. -/
def e241_324 : Entry := ⟨((2169,-2508,1440),(0,-1800,-3135),(2892,1881,-1080)),0,1,66⟩
/-- Rotation entry 325 in the panel certificates modulo 241. -/
def e241_325 : Entry := ⟨((0,-3135,1800),(2892,1080,1881),(-2169,1440,2508)),0,2,66⟩
/-- Rotation entry 326 in the panel certificates modulo 241. -/
def e241_326 : Entry := ⟨((792,240,-3519),(-2919,-1980,-792),(1980,-3015,240)),0,2,70⟩
/-- Rotation entry 327 in the panel certificates modulo 241. -/
def e241_327 : Entry := ⟨((0,-1800,-3135),(-2169,-2508,1440),(2892,-1881,1080)),0,4,66⟩
/-- Rotation entry 328 in the panel certificates modulo 241. -/
def e241_328 : Entry := ⟨((0,-3588,-441),(0,441,-3588),(-3615,0,0)),0,6,66⟩
/-- Rotation entry 329 in the panel certificates modulo 241. -/
def e241_329 : Entry := ⟨((0,0,3615),(-2892,2169,0),(2169,2892,0)),0,1,0⟩
/-- Rotation entry 330 in the panel certificates modulo 241. -/
def e241_330 : Entry := ⟨((-2340,-2340,1455),(-2535,1080,-2340),(1080,-2535,-2340)),0,0,38⟩
/-- Rotation entry 331 in the panel certificates modulo 241. -/
def e241_331 : Entry := ⟨((-1440,-3240,705),(-1080,1185,3240),(-3135,1080,-1440)),0,0,52⟩
/-- Rotation entry 332 in the panel certificates modulo 241. -/
def e241_332 : Entry := ⟨((-540,-2520,2535),(-3345,1260,540),(-1260,-2265,-2520)),0,0,57⟩
/-- Rotation entry 333 in the panel certificates modulo 241. -/
def e241_333 : Entry := ⟨((540,-1920,-3015),(-3540,135,-720),(-495,-3060,1860)),0,0,97⟩
/-- Rotation entry 334 in the panel certificates modulo 241. -/
def e241_334 : Entry := ⟨((-2340,-1380,2385),(240,3015,1980),(-2745,1440,-1860)),0,0,155⟩
/-- Rotation entry 335 in the panel certificates modulo 241. -/
def e241_335 : Entry := ⟨((240,-1980,3015),(-2745,1860,1440),(-2340,-2385,-1380)),0,0,158⟩
/-- Rotation entry 336 in the panel certificates modulo 241. -/
def e241_336 : Entry := ⟨((540,-1920,3015),(3540,-135,-720),(495,3060,1860)),0,0,163⟩
/-- Rotation entry 337 in the panel certificates modulo 241. -/
def e241_337 : Entry := ⟨((-1860,-2745,-1440),(-2385,2340,-1380),(-1980,-240,3015)),0,0,180⟩
/-- Rotation entry 338 in the panel certificates modulo 241. -/
def e241_338 : Entry := ⟨((2700,-300,2385),(2400,135,-2700),(135,3600,300)),0,0,194⟩
/-- Rotation entry 339 in the panel certificates modulo 241. -/
def e241_339 : Entry := ⟨((3290,1205,-890),(155,-2410,-2690),(1490,-2410,2245)),2,0,2⟩
/-- Rotation entry 340 in the panel certificates modulo 241. -/
def e241_340 : Entry := ⟨((-2795,-2210,-610),(2290,-2645,-910),(110,-1090,3445)),2,0,202⟩
/-- Rotation entry 341 in the panel certificates modulo 241. -/
def e241_341 : Entry := ⟨((1310,-310,3355),(2590,2395,-790),(2155,-2690,-1090)),2,0,206⟩
/-- Rotation entry 342 in the panel certificates modulo 241. -/
def e241_342 : Entry := ⟨((2390,-805,2590),(2555,-490,-2510),(910,3490,245)),2,0,207⟩
/-- Rotation entry 343 in the panel certificates modulo 241. -/
def e241_343 : Entry := ⟨((3115,-1070,1490),(1730,2690,-1685),(610,-2165,-2830)),2,0,220⟩
/-- Rotation entry 344 in the panel certificates modulo 241. -/
def e241_344 : Entry := ⟨((-3000,-1260,1575),(-504,-2265,-2772),(1953,-2520,1704)),0,2,100⟩
/-- Rotation entry 345 in the panel certificates modulo 241. -/
def e241_345 : Entry := ⟨((324,-3600,57),(3015,240,-1980),(-1968,-225,-3024)),0,2,144⟩
/-- Rotation entry 346 in the panel certificates modulo 241. -/
def e241_346 : Entry := ⟨((2700,-2385,-300),(1332,1860,-2799),(2001,1980,2268)),0,2,190⟩
/-- Rotation entry 347 in the panel certificates modulo 241. -/
def e241_347 : Entry := ⟨((1260,-3375,-300),(3060,996,1647),(-1455,-828,3204)),0,6,100⟩
/-- Rotation entry 348 in the panel certificates modulo 241. -/
def e241_348 : Entry := ⟨((1440,-2745,1860),(3240,1596,-153),(-705,1728,3096)),0,6,144⟩
/-- Rotation entry 349 in the panel certificates modulo 241. -/
def e241_349 : Entry := ⟨((-135,-2700,-2400),(2400,1728,-2079),(-2700,1671,-1728)),0,6,192⟩
/-- Rotation entry 350 in the panel certificates modulo 241. -/
def e241_350 : Entry := ⟨((-1490,-3290,155),(581,-430,-3542),(3242,-1435,706)),2,2,192⟩
/-- Rotation entry 351 in the panel certificates modulo 241. -/
def e241_351 : Entry := ⟨((965,-2590,-2330),(610,2506,-2533),(3430,283,1106)),2,6,18⟩
/-- Rotation entry 352 in the panel certificates modulo 241. -/
def e241_352 : Entry := ⟨((-1210,-3403,154),(-2485,770,-2510),(2330,-946,-2597)),2,6,27⟩
/-- Rotation entry 353 in the panel certificates modulo 241. -/
def e241_353 : Entry := ⟨((2892,2169,0),(0,0,3615),(2169,-2892,0)),0,4,0⟩
/-- Rotation entry 354 in the panel certificates modulo 241. -/
def e241_354 : Entry := ⟨((2265,-2520,-1260),(-2520,-2535,540),(-1260,540,-3345)),0,0,12⟩
/-- Rotation entry 355 in the panel certificates modulo 241. -/
def e241_355 : Entry := ⟨((2535,-1080,2340),(-2340,-2340,1455),(-1080,2535,2340)),0,0,38⟩
/-- Rotation entry 356 in the panel certificates modulo 241. -/
def e241_356 : Entry := ⟨((1860,-2745,1440),(-2385,-2340,-1380),(-1980,240,3015)),0,0,67⟩
/-- Rotation entry 357 in the panel certificates modulo 241. -/
def e241_357 : Entry := ⟨((1980,-3015,240),(-2385,-1380,2340),(1860,1440,2745)),0,0,70⟩
/-- Rotation entry 358 in the panel certificates modulo 241. -/
def e241_358 : Entry := ⟨((1860,-1440,-2745),(1980,3015,-240),(-2385,1380,-2340)),0,0,71⟩
/-- Rotation entry 359 in the panel certificates modulo 241. -/
def e241_359 : Entry := ⟨((135,-1920,-3060),(-720,-3015,1860),(3540,-540,495)),0,0,88⟩
/-- Rotation entry 360 in the panel certificates modulo 241. -/
def e241_360 : Entry := ⟨((1575,-300,-3240),(-3000,1260,-1575),(-1260,-3375,-300)),0,0,101⟩
/-- Rotation entry 361 in the panel certificates modulo 241. -/
def e241_361 : Entry := ⟨((3015,1380,-1440),(240,2340,2745),(1980,-2385,1860)),0,0,125⟩
/-- Rotation entry 362 in the panel certificates modulo 241. -/
def e241_362 : Entry := ⟨((1685,230,3190),(-1370,3310,485),(2890,1435,-1630)),2,0,75⟩
/-- Rotation entry 363 in the panel certificates modulo 241. -/
def e241_363 : Entry := ⟨((657,-324,3540),(3324,1332,-495),(1260,-3345,-540)),0,1,8⟩
/-- Rotation entry 364 in the panel certificates modulo 241. -/
def e241_364 : Entry := ⟨((-1056,-3015,1692),(-2367,1920,1944),(-2520,-540,-2535)),0,2,8⟩
/-- Rotation entry 365 in the panel certificates modulo 241. -/
def e241_365 : Entry := ⟨((300,-1260,-3375),(684,3345,-1188),(3537,-540,516)),0,2,81⟩
/-- Rotation entry 366 in the panel certificates modulo 241. -/
def e241_366 : Entry := ⟨((-715,-3430,-890),(310,-965,3470),(3530,-610,-485)),2,0,70⟩
/-- Rotation entry 367 in the panel certificates modulo 241. -/
def e241_367 : Entry := ⟨((-1953,-1704,2520),(504,2772,2265),(-3000,1575,-1260)),0,1,75⟩
/-- Rotation entry 368 in the panel certificates modulo 241. -/
def e241_368 : Entry := ⟨((-1575,-3240,-300),(792,-705,3456),(3156,-1440,-1017)),0,2,75⟩
/-- Rotation entry 369 in the panel certificates modulo 241. -/
def e241_369 : Entry := ⟨((-2410,1205,2410),(-2410,-2410,-1205),(1205,-2410,2410)),2,0,0⟩
/-- Rotation entry 370 in the panel certificates modulo 241. -/
def e241_370 : Entry := ⟨((-2892,2169,0),(0,0,3615),(-2169,-2892,0)),0,1,0⟩
/-- Rotation entry 371 in the panel certificates modulo 241. -/
def e241_371 : Entry := ⟨((0,-3615,0),(2169,0,2892),(-2892,0,2169)),0,2,0⟩
/-- Rotation entry 372 in the panel certificates modulo 241. -/
def e241_372 : Entry := ⟨((-3135,0,-1800),(-1800,0,3135),(0,-3615,0)),0,0,2⟩
/-- Rotation entry 373 in the panel certificates modulo 241. -/
def e241_373 : Entry := ⟨((-2520,-540,2535),(2265,1260,2520),(-1260,3345,-540)),0,0,7⟩
/-- Rotation entry 374 in the panel certificates modulo 241. -/
def e241_374 : Entry := ⟨((-2265,1260,2520),(2520,-540,2535),(-1260,-3345,540)),0,0,10⟩
/-- Rotation entry 375 in the panel certificates modulo 241. -/
def e241_375 : Entry := ⟨((-2340,1080,2535),(-1455,2340,-2340),(-2340,-2535,-1080)),0,0,15⟩
/-- Rotation entry 376 in the panel certificates modulo 241. -/
def e241_376 : Entry := ⟨((-1440,-1080,3135),(705,3240,1440),(-3240,1185,-1080)),0,0,17⟩
/-- Rotation entry 377 in the panel certificates modulo 241. -/
def e241_377 : Entry := ⟨((-1440,-1080,-3135),(-3240,1185,1080),(-705,-3240,1440)),0,0,18⟩
/-- Rotation entry 378 in the panel certificates modulo 241. -/
def e241_378 : Entry := ⟨((-3240,-1185,1080),(-705,3240,1440),(-1440,1080,-3135)),0,0,24⟩
/-- Rotation entry 379 in the panel certificates modulo 241. -/
def e241_379 : Entry := ⟨((-3240,-1440,-705),(-1080,3135,-1440),(1185,-1080,-3240)),0,0,27⟩
/-- Rotation entry 380 in the panel certificates modulo 241. -/
def e241_380 : Entry := ⟨((-1080,-2340,2535),(2340,1455,2340),(2535,-2340,-1080)),0,0,35⟩
/-- Rotation entry 381 in the panel certificates modulo 241. -/
def e241_381 : Entry := ⟨((1080,-2535,2340),(-2535,1080,2340),(-2340,-2340,-1455)),0,0,37⟩
/-- Rotation entry 382 in the panel certificates modulo 241. -/
def e241_382 : Entry := ⟨((-2535,-1080,2340),(2340,-2340,1455),(1080,2535,2340)),0,0,43⟩
/-- Rotation entry 383 in the panel certificates modulo 241. -/
def e241_383 : Entry := ⟨((-2535,-1080,-2340),(2340,-2340,-1455),(-1080,-2535,2340)),0,0,44⟩
/-- Rotation entry 384 in the panel certificates modulo 241. -/
def e241_384 : Entry := ⟨((-2535,-2340,-1080),(-1080,2340,-2535),(-2340,1455,2340)),0,0,46⟩
/-- Rotation entry 385 in the panel certificates modulo 241. -/
def e241_385 : Entry := ⟨((-540,1260,3345),(-2520,2265,-1260),(-2535,-2520,540)),0,0,47⟩
/-- Rotation entry 386 in the panel certificates modulo 241. -/
def e241_386 : Entry := ⟨((-3135,-1440,1080),(-1440,705,-3240),(-1080,3240,1185)),0,0,55⟩
/-- Rotation entry 387 in the panel certificates modulo 241. -/
def e241_387 : Entry := ⟨((-1260,-2265,2520),(3345,-1260,540),(-540,-2520,-2535)),0,0,58⟩
/-- Rotation entry 388 in the panel certificates modulo 241. -/
def e241_388 : Entry := ⟨((540,-2535,2520),(3345,-540,-1260),(-1260,-2520,-2265)),0,0,59⟩
/-- Rotation entry 389 in the panel certificates modulo 241. -/
def e241_389 : Entry := ⟨((-3345,-540,-1260),(-1260,2520,2265),(-540,-2535,2520)),0,0,62⟩
/-- Rotation entry 390 in the panel certificates modulo 241. -/
def e241_390 : Entry := ⟨((1260,-2265,-2520),(540,-2520,2535),(-3345,-1260,-540)),0,0,64⟩
/-- Rotation entry 391 in the panel certificates modulo 241. -/
def e241_391 : Entry := ⟨((-3615,0,0),(0,3135,-1800),(0,1800,3135)),0,0,66⟩
/-- Rotation entry 392 in the panel certificates modulo 241. -/
def e241_392 : Entry := ⟨((-2385,-1980,-1860),(-1380,3015,-1440),(-2340,240,2745)),0,0,69⟩
/-- Rotation entry 393 in the panel certificates modulo 241. -/
def e241_393 : Entry := ⟨((-1860,-1440,-2745),(-1980,3015,-240),(2385,1380,-2340)),0,0,70⟩
/-- Rotation entry 394 in the panel certificates modulo 241. -/
def e241_394 : Entry := ⟨((-1380,-3015,1440),(2340,240,2745),(2385,-1980,-1860)),0,0,72⟩
/-- Rotation entry 395 in the panel certificates modulo 241. -/
def e241_395 : Entry := ⟨((300,-1260,-3375),(-1575,3000,-1260),(-3240,-1575,300)),0,0,81⟩
/-- Rotation entry 396 in the panel certificates modulo 241. -/
def e241_396 : Entry := ⟨((-135,-3540,-720),(3060,-495,1860),(-1920,-540,3015)),0,0,83⟩
/-- Rotation entry 397 in the panel certificates modulo 241. -/
def e241_397 : Entry := ⟨((-135,-1920,-3060),(720,-3015,1860),(-3540,-540,495)),0,0,85⟩
/-- Rotation entry 398 in the panel certificates modulo 241. -/
def e241_398 : Entry := ⟨((-720,-3015,1860),(3540,-540,495),(-135,1920,3060)),0,0,88⟩
/-- Rotation entry 399 in the panel certificates modulo 241. -/
def e241_399 : Entry := ⟨((135,-3060,1920),(720,-1860,-3015),(3540,495,540)),0,0,89⟩
/-- Rotation entry 400 in the panel certificates modulo 241. -/
def e241_400 : Entry := ⟨((-3060,-495,1860),(-1920,540,-3015),(135,-3540,-720)),0,0,90⟩
/-- Rotation entry 401 in the panel certificates modulo 241. -/
def e241_401 : Entry := ⟨((-540,-1920,-3015),(-495,3060,-1860),(-3540,-135,720)),0,0,92⟩
/-- Rotation entry 402 in the panel certificates modulo 241. -/
def e241_402 : Entry := ⟨((-1575,-300,-3240),(3000,1260,-1575),(1260,-3375,-300)),0,0,100⟩
/-- Rotation entry 403 in the panel certificates modulo 241. -/
def e241_403 : Entry := ⟨((-720,-135,-3540),(-3015,1920,540),(-1860,-3060,495)),0,0,113⟩
/-- Rotation entry 404 in the panel certificates modulo 241. -/
def e241_404 : Entry := ⟨((3015,-540,1920),(-1860,495,3060),(-720,-3540,135)),0,0,116⟩
/-- Rotation entry 405 in the panel certificates modulo 241. -/
def e241_405 : Entry := ⟨((-3015,240,1980),(-1380,2340,-2385),(-1440,-2745,-1860)),0,0,119⟩
/-- Rotation entry 406 in the panel certificates modulo 241. -/
def e241_406 : Entry := ⟨((-3015,-1440,-1380),(-240,2745,-2340),(1980,-1860,-2385)),0,0,120⟩
/-- Rotation entry 407 in the panel certificates modulo 241. -/
def e241_407 : Entry := ⟨((-3015,-540,1920),(1860,495,3060),(-720,3540,-135)),0,0,121⟩
/-- Rotation entry 408 in the panel certificates modulo 241. -/
def e241_408 : Entry := ⟨((1980,-2385,1860),(-240,-2340,-2745),(-3015,-1380,1440)),0,0,125⟩
/-- Rotation entry 409 in the panel certificates modulo 241. -/
def e241_409 : Entry := ⟨((-300,-1575,3240),(3375,-1260,-300),(1260,3000,1575)),0,0,129⟩
/-- Rotation entry 410 in the panel certificates modulo 241. -/
def e241_410 : Entry := ⟨((-3375,-300,-1260),(300,3240,-1575),(-1260,1575,3000)),0,0,130⟩
/-- Rotation entry 411 in the panel certificates modulo 241. -/
def e241_411 : Entry := ⟨((300,-3240,1575),(3375,-300,-1260),(-1260,-1575,-3000)),0,0,131⟩
/-- Rotation entry 412 in the panel certificates modulo 241. -/
def e241_412 : Entry := ⟨((-3375,-1260,-300),(300,-1575,3240),(1260,-3000,-1575)),0,0,132⟩
/-- Rotation entry 413 in the panel certificates modulo 241. -/
def e241_413 : Entry := ⟨((-3015,-720,-1860),(-540,3540,-495),(-1920,135,3060)),0,0,137⟩
/-- Rotation entry 414 in the panel certificates modulo 241. -/
def e241_414 : Entry := ⟨((720,-3540,-135),(3015,540,1920),(-1860,-495,3060)),0,0,139⟩
/-- Rotation entry 415 in the panel certificates modulo 241. -/
def e241_415 : Entry := ⟨((540,495,3540),(1920,-3060,135),(-3015,-1860,720)),0,0,140⟩
/-- Rotation entry 416 in the panel certificates modulo 241. -/
def e241_416 : Entry := ⟨((-1920,-3060,135),(-540,495,3540),(-3015,1860,-720)),0,0,145⟩
/-- Rotation entry 417 in the panel certificates modulo 241. -/
def e241_417 : Entry := ⟨((1920,135,3060),(3015,-720,-1860),(-540,-3540,495)),0,0,148⟩
/-- Rotation entry 418 in the panel certificates modulo 241. -/
def e241_418 : Entry := ⟨((2340,-2385,-1380),(-240,-1980,3015),(-2745,-1860,-1440)),0,0,151⟩
/-- Rotation entry 419 in the panel certificates modulo 241. -/
def e241_419 : Entry := ⟨((-1860,1980,2385),(-2745,240,-2340),(-1440,-3015,1380)),0,0,153⟩
/-- Rotation entry 420 in the panel certificates modulo 241. -/
def e241_420 : Entry := ⟨((-2745,-240,2340),(-1440,3015,-1380),(-1860,-1980,-2385)),0,0,156⟩
/-- Rotation entry 421 in the panel certificates modulo 241. -/
def e241_421 : Entry := ⟨((-3540,135,720),(495,3060,1860),(540,-1920,3015)),0,0,163⟩
/-- Rotation entry 422 in the panel certificates modulo 241. -/
def e241_422 : Entry := ⟨((-495,-540,-3540),(3060,-1920,-135),(-1860,-3015,720)),0,0,165⟩
/-- Rotation entry 423 in the panel certificates modulo 241. -/
def e241_423 : Entry := ⟨((-3060,-1920,-135),(495,-540,-3540),(-1860,3015,-720)),0,0,168⟩
/-- Rotation entry 424 in the panel certificates modulo 241. -/
def e241_424 : Entry := ⟨((-3540,-135,-720),(-540,-1920,3015),(495,-3060,-1860)),0,0,170⟩
/-- Rotation entry 425 in the panel certificates modulo 241. -/
def e241_425 : Entry := ⟨((-3540,-495,540),(-135,3060,1920),(-720,1860,-3015)),0,0,171⟩
/-- Rotation entry 426 in the panel certificates modulo 241. -/
def e241_426 : Entry := ⟨((-1920,-3015,540),(-135,720,3540),(-3060,1860,-495)),0,0,173⟩
/-- Rotation entry 427 in the panel certificates modulo 241. -/
def e241_427 : Entry := ⟨((135,720,3540),(1920,-3015,540),(-3060,-1860,495)),0,0,176⟩
/-- Rotation entry 428 in the panel certificates modulo 241. -/
def e241_428 : Entry := ⟨((-2400,135,-2700),(-2700,-300,2385),(135,-3600,-300)),0,0,187⟩
/-- Rotation entry 429 in the panel certificates modulo 241. -/
def e241_429 : Entry := ⟨((-2400,-2700,-135),(2700,-2385,-300),(-135,300,-3600)),0,0,190⟩
/-- Rotation entry 430 in the panel certificates modulo 241. -/
def e241_430 : Entry := ⟨((-135,-3600,-300),(2700,-300,2385),(2400,135,-2700)),0,0,194⟩
/-- Rotation entry 431 in the panel certificates modulo 241. -/
def e241_431 : Entry := ⟨((-2385,300,-2700),(2700,-135,-2400),(-300,-3600,-135)),0,0,196⟩
/-- Rotation entry 432 in the panel certificates modulo 241. -/
def e241_432 : Entry := ⟨((-2385,-300,-2700),(2700,135,-2400),(300,-3600,135)),0,0,199⟩
/-- Rotation entry 433 in the panel certificates modulo 241. -/
def e241_433 : Entry := ⟨((-2385,300,2700),(300,3600,-135),(-2700,135,-2400)),0,0,202⟩
/-- Rotation entry 434 in the panel certificates modulo 241. -/
def e241_434 : Entry := ⟨((-3600,-135,300),(135,2400,2700),(300,-2700,2385)),0,0,203⟩
/-- Rotation entry 435 in the panel certificates modulo 241. -/
def e241_435 : Entry := ⟨((-2400,-135,-2700),(-2700,300,2385),(-135,-3600,300)),0,0,204⟩
/-- Rotation entry 436 in the panel certificates modulo 241. -/
def e241_436 : Entry := ⟨((-2700,-2385,300),(135,300,3600),(-2400,2700,-135)),0,0,205⟩
/-- Rotation entry 437 in the panel certificates modulo 241. -/
def e241_437 : Entry := ⟨((-3600,-300,-135),(-300,2385,2700),(-135,2700,-2400)),0,0,207⟩
/-- Rotation entry 438 in the panel certificates modulo 241. -/
def e241_438 : Entry := ⟨((-2400,135,2700),(-135,3600,-300),(2700,300,2385)),0,0,209⟩
/-- Rotation entry 439 in the panel certificates modulo 241. -/
def e241_439 : Entry := ⟨((-1455,-1260,3060),(3060,-1785,720),(1260,2880,1785)),0,0,212⟩
/-- Rotation entry 440 in the panel certificates modulo 241. -/
def e241_440 : Entry := ⟨((-3060,-1785,720),(-1455,1260,-3060),(1260,-2880,-1785)),0,0,213⟩
/-- Rotation entry 441 in the panel certificates modulo 241. -/
def e241_441 : Entry := ⟨((-2880,-1260,1785),(-1785,3060,-720),(1260,1455,3060)),0,0,215⟩
/-- Rotation entry 442 in the panel certificates modulo 241. -/
def e241_442 : Entry := ⟨((-3060,-1260,-1455),(-1785,2880,1260),(720,1785,-3060)),0,0,217⟩
/-- Rotation entry 443 in the panel certificates modulo 241. -/
def e241_443 : Entry := ⟨((-1785,720,3060),(-2880,-1785,-1260),(1260,-3060,1455)),0,0,219⟩
/-- Rotation entry 444 in the panel certificates modulo 241. -/
def e241_444 : Entry := ⟨((-3060,1260,1455),(-720,1785,-3060),(-1785,-2880,-1260)),0,0,220⟩
/-- Rotation entry 445 in the panel certificates modulo 241. -/
def e241_445 : Entry := ⟨((-1260,1455,3060),(2880,-1260,1785),(-1785,-3060,720)),0,0,222⟩
/-- Rotation entry 446 in the panel certificates modulo 241. -/
def e241_446 : Entry := ⟨((-1785,-1260,-2880),(3060,-1455,-1260),(-720,-3060,1785)),0,0,223⟩
/-- Rotation entry 447 in the panel certificates modulo 241. -/
def e241_447 : Entry := ⟨((1785,-720,3060),(1260,-3060,-1455),(-2880,-1785,1260)),0,0,225⟩
/-- Rotation entry 448 in the panel certificates modulo 241. -/
def e241_448 : Entry := ⟨((-1785,-2880,1260),(3060,-1260,1455),(720,-1785,-3060)),0,0,226⟩
/-- Rotation entry 449 in the panel certificates modulo 241. -/
def e241_449 : Entry := ⟨((-1785,-720,3060),(1260,3060,1455),(2880,-1785,1260)),0,0,228⟩
/-- Rotation entry 450 in the panel certificates modulo 241. -/
def e241_450 : Entry := ⟨((-1785,1260,2880),(-3060,-1455,-1260),(720,-3060,1785)),0,0,230⟩
/-- Rotation entry 451 in the panel certificates modulo 241. -/
def e241_451 : Entry := ⟨((-3600,-225,-240),(225,240,-3600),(240,-3600,-225)),0,0,237⟩
/-- Rotation entry 452 in the panel certificates modulo 241. -/
def e241_452 : Entry := ⟨((-3600,240,-225),(240,225,-3600),(-225,-3600,-240)),0,0,238⟩
/-- Rotation entry 453 in the panel certificates modulo 241. -/
def e241_453 : Entry := ⟨((-240,225,3600),(-225,3600,-240),(-3600,-240,-225)),0,0,241⟩
/-- Rotation entry 454 in the panel certificates modulo 241. -/
def e241_454 : Entry := ⟨((-240,-3600,225),(3600,-225,240),(225,-240,-3600)),0,0,242⟩
/-- Rotation entry 455 in the panel certificates modulo 241. -/
def e241_455 : Entry := ⟨((-155,-2410,-2690),(1490,2410,-2245),(-3290,1205,-890)),3,0,3⟩
/-- Rotation entry 456 in the panel certificates modulo 241. -/
def e241_456 : Entry := ⟨((-1750,-3125,-490),(-2635,1750,-1750),(-1750,490,3125)),3,0,14⟩
/-- Rotation entry 457 in the panel certificates modulo 241. -/
def e241_457 : Entry := ⟨((-170,-3610,85),(2890,-85,2170),(-2165,170,2890)),3,0,34⟩
/-- Rotation entry 458 in the panel certificates modulo 241. -/
def e241_458 : Entry := ⟨((2170,-2290,1765),(2885,1570,-1510),(-190,-2315,-2770)),3,0,42⟩
/-- Rotation entry 459 in the panel certificates modulo 241. -/
def e241_459 : Entry := ⟨((1850,-2885,-1150),(2725,2150,-1010),(1490,-350,3275)),3,0,50⟩
/-- Rotation entry 460 in the panel certificates modulo 241. -/
def e241_460 : Entry := ⟨((715,-3430,-890),(-310,-965,3470),(-3530,-610,-485)),3,0,71⟩
/-- Rotation entry 461 in the panel certificates modulo 241. -/
def e241_461 : Entry := ⟨((-2885,-1930,-1010),(-2030,2990,85),(790,635,-3470)),3,0,84⟩
/-- Rotation entry 462 in the panel certificates modulo 241. -/
def e241_462 : Entry := ⟨((-2315,-1510,-2330),(-2630,2165,1210),(890,2470,-2485)),3,0,101⟩
/-- Rotation entry 463 in the panel certificates modulo 241. -/
def e241_463 : Entry := ⟨((-3410,110,1195),(155,3610,110),(1190,-155,3410)),3,0,112⟩
/-- Rotation entry 464 in the panel certificates modulo 241. -/
def e241_464 : Entry := ⟨((-2830,-1490,1685),(-610,3115,1730),(2165,-1070,2690)),3,0,117⟩
/-- Rotation entry 465 in the panel certificates modulo 241. -/
def e241_465 : Entry := ⟨((-2450,-2635,-350),(-2510,2450,-875),(-875,350,3490)),3,0,118⟩
/-- Rotation entry 466 in the panel certificates modulo 241. -/
def e241_466 : Entry := ⟨((3010,-1870,715),(1870,2165,-2210),(-715,-2210,-2770)),3,0,146⟩
/-- Rotation entry 467 in the panel certificates modulo 241. -/
def e241_467 : Entry := ⟨((-485,-610,-3530),(-3470,965,310),(-890,-3430,715)),3,0,154⟩
/-- Rotation entry 468 in the panel certificates modulo 241. -/
def e241_468 : Entry := ⟨((2485,-2470,-890),(-2330,-1510,-2315),(-1210,-2165,2630)),3,0,161⟩
/-- Rotation entry 469 in the panel certificates modulo 241. -/
def e241_469 : Entry := ⟨((-3365,-1210,-530),(-170,1835,-3110),(-1310,2870,1765)),3,0,177⟩
/-- Rotation entry 470 in the panel certificates modulo 241. -/
def e241_470 : Entry := ⟨((-2795,110,2290),(-2210,-1090,-2645),(610,-3445,910)),3,0,178⟩
/-- Rotation entry 471 in the panel certificates modulo 241. -/
def e241_471 : Entry := ⟨((-2555,-490,-2510),(-2390,-805,2590),(910,-3490,-245)),3,0,206⟩
/-- Rotation entry 472 in the panel certificates modulo 241. -/
def e241_472 : Entry := ⟨((-2645,-910,2290),(-2210,-610,-2795),(-1090,3445,110)),3,0,210⟩
/-- Rotation entry 473 in the panel certificates modulo 241. -/
def e241_473 : Entry := ⟨((-715,310,3530),(-890,3470,-485),(-3430,-965,-610)),3,0,211⟩
/-- Rotation entry 474 in the panel certificates modulo 241. -/
def e241_474 : Entry := ⟨((-1490,-3115,-1070),(2830,-610,-2165),(-1685,1730,-2690)),3,0,214⟩
/-- Rotation entry 475 in the panel certificates modulo 241. -/
def e241_475 : Entry := ⟨((2315,-2630,890),(1510,2165,2470),(-2330,-1210,2485)),3,0,236⟩
/-- Rotation entry 476 in the panel certificates modulo 241. -/
def e241_476 : Entry := ⟨((-2635,-1190,-2170),(-2170,2635,1190),(1190,2170,-2635)),3,0,240⟩
/-- Rotation entry 477 in the panel certificates modulo 241. -/
def e241_477 : Entry := ⟨((-3240,-1185,-1080),(-1428,3240,729),(-729,-1080,3372)),0,3,23⟩
/-- Rotation entry 478 in the panel certificates modulo 241. -/
def e241_478 : Entry := ⟨((-1881,1800,2508),(-2892,0,-2169),(-1080,-3135,1440)),0,3,30⟩
/-- Rotation entry 479 in the panel certificates modulo 241. -/
def e241_479 : Entry := ⟨((-300,-1260,-3375),(-684,3345,-1188),(-3537,-540,516)),0,3,76⟩
/-- Rotation entry 480 in the panel certificates modulo 241. -/
def e241_480 : Entry := ⟨((1575,-3240,-300),(-792,-705,3456),(-3156,-1440,-1017)),0,3,82⟩
/-- Rotation entry 481 in the panel certificates modulo 241. -/
def e241_481 : Entry := ⟨((2001,-1980,-2268),(2700,2385,300),(1332,-1860,2799)),0,3,191⟩
/-- Rotation entry 482 in the panel certificates modulo 241. -/
def e241_482 : Entry := ⟨((-1728,-1596,-2745),(-705,3240,-1440),(3096,-153,-1860)),0,4,23⟩
/-- Rotation entry 483 in the panel certificates modulo 241. -/
def e241_483 : Entry := ⟨((-1080,-3135,1440),(-996,1728,3015),(-3303,504,-1380)),0,4,30⟩
/-- Rotation entry 484 in the panel certificates modulo 241. -/
def e241_484 : Entry := ⟨((-999,-2568,2340),(-3432,351,-1080),(-540,2520,2535)),0,4,63⟩
/-- Rotation entry 485 in the panel certificates modulo 241. -/
def e241_485 : Entry := ⟨((-1575,-3000,1260),(2184,63,2880),(2412,-2016,-1785)),0,4,76⟩
/-- Rotation entry 486 in the panel certificates modulo 241. -/
def e241_486 : Entry := ⟨((1953,-1704,2520),(-504,2772,2265),(3000,1575,-1260)),0,4,82⟩
/-- Rotation entry 487 in the panel certificates modulo 241. -/
def e241_487 : Entry := ⟨((1440,-1080,-3135),(-3015,996,-1728),(-1380,-3303,504)),0,6,23⟩
/-- Rotation entry 488 in the panel certificates modulo 241. -/
def e241_488 : Entry := ⟨((-3240,1440,705),(-300,1017,-3456),(-1575,-3156,-792)),0,6,30⟩
/-- Rotation entry 489 in the panel certificates modulo 241. -/
def e241_489 : Entry := ⟨((1260,-2265,2520),(1575,2772,1704),(3000,-504,-1953)),0,6,63⟩
/-- Rotation entry 490 in the panel certificates modulo 241. -/
def e241_490 : Entry := ⟨((3240,-1575,300),(705,792,-3456),(-1440,-3156,-1017)),0,6,76⟩
/-- Rotation entry 491 in the panel certificates modulo 241. -/
def e241_491 : Entry := ⟨((-3540,729,-72),(135,300,-3600),(-720,-3528,-321)),0,6,191⟩
/-- Rotation entry 492 in the panel certificates modulo 241. -/
def e241_492 : Entry := ⟨((-2265,-2520,-1260),(2520,-2535,540),(1260,540,-3345)),0,0,5⟩
/-- Rotation entry 493 in the panel certificates modulo 241. -/
def e241_493 : Entry := ⟨((-3240,-705,-1440),(1185,-3240,-1080),(-1080,-1440,3135)),0,0,25⟩
/-- Rotation entry 494 in the panel certificates modulo 241. -/
def e241_494 : Entry := ⟨((-1980,-3015,240),(2385,-1380,2340),(-1860,1440,2745)),0,0,71⟩
/-- Rotation entry 495 in the panel certificates modulo 241. -/
def e241_495 : Entry := ⟨((-1860,-2745,1440),(2385,-2340,-1380),(1980,240,3015)),0,0,74⟩
/-- Rotation entry 496 in the panel certificates modulo 241. -/
def e241_496 : Entry := ⟨((-3015,1380,-1440),(-240,2340,2745),(-1980,-2385,1860)),0,0,112⟩
/-- Rotation entry 497 in the panel certificates modulo 241. -/
def e241_497 : Entry := ⟨((-1980,-1860,2385),(240,2745,2340),(-3015,1440,-1380)),0,0,143⟩
/-- Rotation entry 498 in the panel certificates modulo 241. -/
def e241_498 : Entry := ⟨((-1785,-720,-3060),(2880,-1785,-1260),(-1260,-3060,1455)),0,0,218⟩
/-- Rotation entry 499 in the panel certificates modulo 241. -/
def e241_499 : Entry := ⟨((-1455,1260,3060),(-1260,2880,-1785),(-3060,-1785,-720)),0,0,231⟩
/-- Rotation entry 500 in the panel certificates modulo 241. -/
def e241_500 : Entry := ⟨((-1685,230,3190),(1370,3310,485),(-2890,1435,-1630)),3,0,82⟩
/-- Rotation entry 501 in the panel certificates modulo 241. -/
def e241_501 : Entry := ⟨((-2885,-190,2170),(1510,-2770,1765),(-1570,-2315,-2290)),3,0,141⟩
/-- Rotation entry 502 in the panel certificates modulo 241. -/
def e241_502 : Entry := ⟨((-2590,805,2390),(245,3490,-910),(-2510,-490,-2555)),3,0,191⟩
/-- Rotation entry 503 in the panel certificates modulo 241. -/
def e241_503 : Entry := ⟨((1056,-3015,1692),(2367,1920,1944),(2520,-540,-2535)),0,3,9⟩
/-- Rotation entry 504 in the panel certificates modulo 241. -/
def e241_504 : Entry := ⟨((-657,-324,3540),(-3324,1332,-495),(-1260,-3345,-540)),0,4,9⟩
/-- Rotation entry 505 in the panel certificates modulo 241. -/
def e241_505 : Entry := ⟨((0,0,3615),(2892,2169,0),(-2169,2892,0)),0,4,0⟩
/-- Rotation entry 506 in the panel certificates modulo 241. -/
def e241_506 : Entry := ⟨((482,-3374,1205),(-2410,-1205,-2410),(2651,-482,-2410)),3,1,0⟩
/-- Rotation entry 507 in the panel certificates modulo 241. -/
def e241_507 : Entry := ⟨((1440,-3240,705),(1080,1185,3240),(3135,1080,-1440)),0,0,53⟩
/-- Rotation entry 508 in the panel certificates modulo 241. -/
def e241_508 : Entry := ⟨((720,-3015,1860),(-135,-1920,-3060),(3540,540,-495)),0,0,85⟩
/-- Rotation entry 509 in the panel certificates modulo 241. -/
def e241_509 : Entry := ⟨((-3000,-1260,1575),(-1575,-300,-3240),(-1260,3375,300)),0,0,100⟩
/-- Rotation entry 510 in the panel certificates modulo 241. -/
def e241_510 : Entry := ⟨((1260,-3000,-1575),(3375,1260,300),(300,-1575,3240)),0,0,132⟩
/-- Rotation entry 511 in the panel certificates modulo 241. -/
def e241_511 : Entry := ⟨((-540,-1920,3015),(-3540,-135,-720),(-495,3060,1860)),0,0,170⟩
/-- Rotation entry 512 in the panel certificates modulo 241. -/
def e241_512 : Entry := ⟨((1860,-2745,-1440),(2385,2340,-1380),(1980,-240,3015)),0,0,185⟩
/-- Rotation entry 513 in the panel certificates modulo 241. -/
def e241_513 : Entry := ⟨((-2700,-300,2385),(-2400,135,-2700),(-135,3600,300)),0,0,187⟩
/-- Rotation entry 514 in the panel certificates modulo 241. -/
def e241_514 : Entry := ⟨((-135,-2400,2700),(-300,2700,2385),(3600,135,300)),0,0,193⟩
/-- Rotation entry 515 in the panel certificates modulo 241. -/
def e241_515 : Entry := ⟨((-3290,1205,-890),(-155,-2410,-2690),(-1490,-2410,2245)),3,0,3⟩
/-- Rotation entry 516 in the panel certificates modulo 241. -/
def e241_516 : Entry := ⟨((2290,-1570,-2315),(1765,-1510,2770),(-2170,-2885,-190)),3,0,70⟩
/-- Rotation entry 517 in the panel certificates modulo 241. -/
def e241_517 : Entry := ⟨((-1210,-2630,2165),(2330,-2315,-1510),(2485,890,2470)),3,0,81⟩
/-- Rotation entry 518 in the panel certificates modulo 241. -/
def e241_518 : Entry := ⟨((1190,-155,3410),(155,3610,110),(-3410,110,1195)),3,0,112⟩
/-- Rotation entry 519 in the panel certificates modulo 241. -/
def e241_519 : Entry := ⟨((1630,-1435,2890),(3190,230,-1685),(-485,-3310,-1370)),3,0,130⟩
/-- Rotation entry 520 in the panel certificates modulo 241. -/
def e241_520 : Entry := ⟨((2795,-2210,-610),(-2290,-2645,-910),(-110,-1090,3445)),3,0,199⟩
/-- Rotation entry 521 in the panel certificates modulo 241. -/
def e241_521 : Entry := ⟨((-2390,-805,2590),(-2555,-490,-2510),(-910,3490,245)),3,0,206⟩
/-- Rotation entry 522 in the panel certificates modulo 241. -/
def e241_522 : Entry := ⟨((-1310,-310,3355),(-2590,2395,-790),(-2155,-2690,-1090)),3,0,207⟩
/-- Rotation entry 523 in the panel certificates modulo 241. -/
def e241_523 : Entry := ⟨((-3115,-1070,1490),(-1730,2690,-1685),(-610,-2165,-2830)),3,0,217⟩
/-- Rotation entry 524 in the panel certificates modulo 241. -/
def e241_524 : Entry := ⟨((0,-3135,1800),(-2892,1080,1881),(2169,1440,2508)),0,3,66⟩
/-- Rotation entry 525 in the panel certificates modulo 241. -/
def e241_525 : Entry := ⟨((3000,-1260,1575),(504,-2265,-2772),(-1953,-2520,1704)),0,3,101⟩
/-- Rotation entry 526 in the panel certificates modulo 241. -/
def e241_526 : Entry := ⟨((-324,-3600,57),(-3015,240,-1980),(1968,-225,-3024)),0,3,141⟩
/-- Rotation entry 527 in the panel certificates modulo 241. -/
def e241_527 : Entry := ⟨((-2700,-2385,-300),(-1332,1860,-2799),(-2001,1980,2268)),0,3,191⟩
/-- Rotation entry 528 in the panel certificates modulo 241. -/
def e241_528 : Entry := ⟨((-2700,-1548,1839),(-2385,1380,-2340),(300,-2961,-2052)),0,6,71⟩
/-- Rotation entry 529 in the panel certificates modulo 241. -/
def e241_529 : Entry := ⟨((-1260,-3375,-300),(-3060,996,1647),(1455,-828,3204)),0,6,101⟩
/-- Rotation entry 530 in the panel certificates modulo 241. -/
def e241_530 : Entry := ⟨((-1440,-2745,1860),(-3240,1596,-153),(705,1728,3096)),0,6,141⟩
/-- Rotation entry 531 in the panel certificates modulo 241. -/
def e241_531 : Entry := ⟨((135,-2700,-2400),(-2400,1728,-2079),(2700,1671,-1728)),0,6,189⟩
/-- Rotation entry 532 in the panel certificates modulo 241. -/
def e241_532 : Entry := ⟨((-362,-1765,-3134),(3250,-1510,475),(-1541,-2770,1738)),3,3,63⟩
/-- Rotation entry 533 in the panel certificates modulo 241. -/
def e241_533 : Entry := ⟨((-3530,-610,-485),(-181,2830,-2242),(-758,2165,2794)),3,3,71⟩
/-- Rotation entry 534 in the panel certificates modulo 241. -/
def e241_534 : Entry := ⟨((-923,-3250,-1286),(1930,635,-2990),(2914,-1450,1573)),3,3,76⟩
/-- Rotation entry 535 in the panel certificates modulo 241. -/
def e241_535 : Entry := ⟨((1490,-3290,155),(-581,-430,-3542),(-3242,-1435,706)),3,3,189⟩
/-- Rotation entry 536 in the panel certificates modulo 241. -/
def e241_536 : Entry := ⟨((-965,-2590,-2330),(-610,2506,-2533),(-3430,283,1106)),3,6,23⟩
/-- Rotation entry 537 in the panel certificates modulo 241. -/
def e241_537 : Entry := ⟨((1210,-3403,154),(2485,770,-2510),(-2330,-946,-2597)),3,6,30⟩
/-- Rotation entry 538 in the panel certificates modulo 241. -/
def e241_538 : Entry := ⟨((-3445,-110,-1090),(610,2795,-2210),(910,-2290,-2645)),3,0,190⟩
/-- Rotation entry 539 in the panel certificates modulo 241. -/
def e241_539 : Entry := ⟨((-1440,1080,3135),(2508,-1881,1800),(-2169,-2892,0)),0,1,23⟩
/-- Rotation entry 540 in the panel certificates modulo 241. -/
def e241_540 : Entry := ⟨((-1185,-1080,-3240),(-1944,3033,-300),(-2808,-1644,1575)),0,1,30⟩
/-- Rotation entry 541 in the panel certificates modulo 241. -/
def e241_541 : Entry := ⟨((1332,-3324,495),(3345,1260,-540),(324,657,3540)),0,1,63⟩
/-- Rotation entry 542 in the panel certificates modulo 241. -/
def e241_542 : Entry := ⟨((0,-1800,-3135),(2169,-2508,1440),(-2892,-1881,1080)),0,1,66⟩
/-- Rotation entry 543 in the panel certificates modulo 241. -/
def e241_543 : Entry := ⟨((-1980,-3015,240),(57,-324,-3600),(-3024,1968,-225)),0,1,71⟩
/-- Rotation entry 544 in the panel certificates modulo 241. -/
def e241_544 : Entry := ⟨((-1575,-3000,1260),(1704,-1953,-2520),(2772,-504,2265)),0,1,76⟩
/-- Rotation entry 545 in the panel certificates modulo 241. -/
def e241_545 : Entry := ⟨((-792,240,-3519),(2919,-1980,-792),(-1980,-3015,240)),0,3,71⟩
/-- Rotation entry 546 in the panel certificates modulo 241. -/
def e241_546 : Entry := ⟨((-2169,-2508,1440),(0,-1800,-3135),(-2892,1881,-1080)),0,4,66⟩
/-- Rotation entry 547 in the panel certificates modulo 241. -/
def e241_547 : Entry := ⟨((2385,-1380,2340),(-468,-3276,-1455),(-2676,-657,2340)),0,4,71⟩
/-- Rotation entry 548 in the panel certificates modulo 241. -/
def e241_548 : Entry := ⟨((3374,-482,1205),(-482,2651,2410),(-1205,-2410,2410)),3,4,0⟩
/-- Rotation entry 549 in the panel certificates modulo 241. -/
def e241_549 : Entry := ⟨((-2315,-1510,-2330),(890,2470,-2485),(-2630,2165,1210)),3,0,101⟩
/-- Rotation entry 550 in the panel certificates modulo 241. -/
def e241_550 : Entry := ⟨((1510,-2770,1765),(-2885,-190,2170),(-1570,-2315,-2290)),3,0,141⟩
/-- Rotation entry 551 in the panel certificates modulo 241. -/
def e241_551 : Entry := ⟨((-2961,1380,1548),(-300,2385,-2700),(-2052,-2340,-1839)),0,3,189⟩
/-- Rotation entry 552 in the panel certificates modulo 241. -/
def e241_552 : Entry := ⟨((321,-3528,720),(3600,300,-135),(72,729,3540)),0,4,189⟩
/-- Rotation entry 553 in the panel certificates modulo 241. -/
def e241_553 : Entry := ⟨((-2410,482,2651),(-2410,1205,-2410),(1205,3374,482)),1,5,0⟩
/-- Rotation entry 554 in the panel certificates modulo 241. -/
def e241_554 : Entry := ⟨((2410,482,2651),(2410,1205,-2410),(-1205,3374,482)),4,5,0⟩
/-- Rotation entry 555 in the panel certificates modulo 241. -/
def e241_555 : Entry := ⟨((-1800,3135,0),(0,0,-3615),(3135,1800,0)),0,0,1⟩
/-- Rotation entry 556 in the panel certificates modulo 241. -/
def e241_556 : Entry := ⟨((-1800,0,3135),(-3135,0,-1800),(0,3615,0)),0,0,2⟩
/-- Rotation entry 557 in the panel certificates modulo 241. -/
def e241_557 : Entry := ⟨((1800,0,3135),(3135,0,-1800),(0,3615,0)),0,0,3⟩
/-- Rotation entry 558 in the panel certificates modulo 241. -/
def e241_558 : Entry := ⟨((1800,3135,0),(0,0,-3615),(-3135,1800,0)),0,0,4⟩
/-- Rotation entry 559 in the panel certificates modulo 241. -/
def e241_559 : Entry := ⟨((-2520,-540,2535),(-1260,3345,-540),(2265,1260,2520)),0,0,7⟩
/-- Rotation entry 560 in the panel certificates modulo 241. -/
def e241_560 : Entry := ⟨((2520,-540,2535),(1260,3345,-540),(-2265,1260,2520)),0,0,10⟩
/-- Rotation entry 561 in the panel certificates modulo 241. -/
def e241_561 : Entry := ⟨((-2340,2535,-1080),(-2340,-1080,2535),(1455,2340,2340)),0,0,13⟩
/-- Rotation entry 562 in the panel certificates modulo 241. -/
def e241_562 : Entry := ⟨((2340,1080,2535),(1455,2340,-2340),(-2340,2535,1080)),0,0,14⟩
/-- Rotation entry 563 in the panel certificates modulo 241. -/
def e241_563 : Entry := ⟨((-2340,1080,2535),(-1455,2340,-2340),(2340,2535,1080)),0,0,15⟩
/-- Rotation entry 564 in the panel certificates modulo 241. -/
def e241_564 : Entry := ⟨((2340,2535,-1080),(2340,-1080,2535),(-1455,2340,2340)),0,0,16⟩
/-- Rotation entry 565 in the panel certificates modulo 241. -/
def e241_565 : Entry := ⟨((705,3240,1440),(3240,-1185,1080),(-1440,-1080,3135)),0,0,17⟩
/-- Rotation entry 566 in the panel certificates modulo 241. -/
def e241_566 : Entry := ⟨((705,3240,-1440),(-3240,1185,1080),(1440,1080,3135)),0,0,18⟩
/-- Rotation entry 567 in the panel certificates modulo 241. -/
def e241_567 : Entry := ⟨((705,1440,3240),(1440,-3135,1080),(-3240,-1080,1185)),0,0,19⟩
/-- Rotation entry 568 in the panel certificates modulo 241. -/
def e241_568 : Entry := ⟨((3240,1080,1185),(-705,-1440,3240),(-1440,3135,1080)),0,0,20⟩
/-- Rotation entry 569 in the panel certificates modulo 241. -/
def e241_569 : Entry := ⟨((-3240,1080,1185),(705,-1440,3240),(1440,3135,1080)),0,0,21⟩
/-- Rotation entry 570 in the panel certificates modulo 241. -/
def e241_570 : Entry := ⟨((-705,1440,3240),(-1440,-3135,1080),(3240,-1080,1185)),0,0,22⟩
/-- Rotation entry 571 in the panel certificates modulo 241. -/
def e241_571 : Entry := ⟨((-705,3240,-1440),(3240,1185,1080),(-1440,1080,3135)),0,0,23⟩
/-- Rotation entry 572 in the panel certificates modulo 241. -/
def e241_572 : Entry := ⟨((-705,3240,1440),(-3240,-1185,1080),(1440,-1080,3135)),0,0,24⟩
/-- Rotation entry 573 in the panel certificates modulo 241. -/
def e241_573 : Entry := ⟨((-1185,3240,-1080),(-1080,-1440,-3135),(-3240,-705,1440)),0,0,26⟩
/-- Rotation entry 574 in the panel certificates modulo 241. -/
def e241_574 : Entry := ⟨((-1185,1080,3240),(-1080,3135,-1440),(3240,1440,705)),0,0,27⟩
/-- Rotation entry 575 in the panel certificates modulo 241. -/
def e241_575 : Entry := ⟨((-1080,3135,1440),(-3240,-1440,705),(1185,-1080,3240)),0,0,28⟩
/-- Rotation entry 576 in the panel certificates modulo 241. -/
def e241_576 : Entry := ⟨((1080,3135,1440),(3240,-1440,705),(-1185,-1080,3240)),0,0,29⟩
/-- Rotation entry 577 in the panel certificates modulo 241. -/
def e241_577 : Entry := ⟨((1080,3135,-1440),(3240,-1440,-705),(1185,1080,3240)),0,0,30⟩
/-- Rotation entry 578 in the panel certificates modulo 241. -/
def e241_578 : Entry := ⟨((1185,3240,-1080),(1080,-1440,-3135),(3240,-705,1440)),0,0,31⟩
/-- Rotation entry 579 in the panel certificates modulo 241. -/
def e241_579 : Entry := ⟨((-2535,2520,540),(-540,-1260,3345),(2520,2265,1260)),0,0,33⟩
/-- Rotation entry 580 in the panel certificates modulo 241. -/
def e241_580 : Entry := ⟨((2520,2265,-1260),(-2535,2520,-540),(540,1260,3345)),0,0,34⟩
/-- Rotation entry 581 in the panel certificates modulo 241. -/
def e241_581 : Entry := ⟨((2340,1455,2340),(-1080,-2340,2535),(-2535,2340,1080)),0,0,35⟩
/-- Rotation entry 582 in the panel certificates modulo 241. -/
def e241_582 : Entry := ⟨((-2535,2340,-1080),(-2340,-1455,2340),(1080,2340,2535)),0,0,36⟩
/-- Rotation entry 583 in the panel certificates modulo 241. -/
def e241_583 : Entry := ⟨((-2535,1080,2340),(1080,-2535,2340),(2340,2340,1455)),0,0,37⟩
/-- Rotation entry 584 in the panel certificates modulo 241. -/
def e241_584 : Entry := ⟨((2535,1080,2340),(-1080,-2535,2340),(-2340,2340,1455)),0,0,44⟩
/-- Rotation entry 585 in the panel certificates modulo 241. -/
def e241_585 : Entry := ⟨((2535,2340,-1080),(2340,-1455,2340),(-1080,2340,2535)),0,0,45⟩
/-- Rotation entry 586 in the panel certificates modulo 241. -/
def e241_586 : Entry := ⟨((-2340,1455,2340),(1080,-2340,2535),(2535,2340,1080)),0,0,46⟩
/-- Rotation entry 587 in the panel certificates modulo 241. -/
def e241_587 : Entry := ⟨((-2520,2265,-1260),(2535,2520,-540),(-540,1260,3345)),0,0,47⟩
/-- Rotation entry 588 in the panel certificates modulo 241. -/
def e241_588 : Entry := ⟨((2535,2520,540),(540,-1260,3345),(-2520,2265,1260)),0,0,48⟩
/-- Rotation entry 589 in the panel certificates modulo 241. -/
def e241_589 : Entry := ⟨((-3135,1440,1080),(-1080,-3240,1185),(-1440,-705,-3240)),0,0,49⟩
/-- Rotation entry 590 in the panel certificates modulo 241. -/
def e241_590 : Entry := ⟨((-3135,1080,1440),(-1440,-3240,-705),(1080,-1185,3240)),0,0,51⟩
/-- Rotation entry 591 in the panel certificates modulo 241. -/
def e241_591 : Entry := ⟨((-1080,1185,3240),(-1440,-3240,705),(3135,-1080,1440)),0,0,52⟩
/-- Rotation entry 592 in the panel certificates modulo 241. -/
def e241_592 : Entry := ⟨((1080,1185,3240),(1440,-3240,705),(-3135,-1080,1440)),0,0,53⟩
/-- Rotation entry 593 in the panel certificates modulo 241. -/
def e241_593 : Entry := ⟨((3135,1080,1440),(1440,-3240,-705),(-1080,-1185,3240)),0,0,54⟩
/-- Rotation entry 594 in the panel certificates modulo 241. -/
def e241_594 : Entry := ⟨((-1080,3240,1185),(3135,1440,-1080),(-1440,705,-3240)),0,0,55⟩
/-- Rotation entry 595 in the panel certificates modulo 241. -/
def e241_595 : Entry := ⟨((3135,1440,1080),(1080,-3240,1185),(1440,-705,-3240)),0,0,56⟩
/-- Rotation entry 596 in the panel certificates modulo 241. -/
def e241_596 : Entry := ⟨((-3345,1260,540),(-540,-2520,2535),(1260,2265,2520)),0,0,57⟩
/-- Rotation entry 597 in the panel certificates modulo 241. -/
def e241_597 : Entry := ⟨((3345,-1260,540),(-1260,-2265,2520),(540,2520,2535)),0,0,58⟩
/-- Rotation entry 598 in the panel certificates modulo 241. -/
def e241_598 : Entry := ⟨((1260,2520,2265),(3345,-540,-1260),(-540,2535,-2520)),0,0,59⟩
/-- Rotation entry 599 in the panel certificates modulo 241. -/
def e241_599 : Entry := ⟨((-540,2535,2520),(1260,2520,-2265),(-3345,540,-1260)),0,0,60⟩
/-- Rotation entry 600 in the panel certificates modulo 241. -/
def e241_600 : Entry := ⟨((540,2535,2520),(-1260,2520,-2265),(3345,540,-1260)),0,0,61⟩
/-- Rotation entry 601 in the panel certificates modulo 241. -/
def e241_601 : Entry := ⟨((-1260,2520,2265),(-3345,-540,-1260),(540,2535,-2520)),0,0,62⟩
/-- Rotation entry 602 in the panel certificates modulo 241. -/
def e241_602 : Entry := ⟨((-3345,-1260,540),(1260,-2265,2520),(-540,2520,2535)),0,0,63⟩
/-- Rotation entry 603 in the panel certificates modulo 241. -/
def e241_603 : Entry := ⟨((3345,1260,540),(540,-2520,2535),(-1260,2265,2520)),0,0,64⟩
/-- Rotation entry 604 in the panel certificates modulo 241. -/
def e241_604 : Entry := ⟨((1380,1440,3015),(-2385,-1860,1980),(-2340,2745,-240)),0,0,68⟩
/-- Rotation entry 605 in the panel certificates modulo 241. -/
def e241_605 : Entry := ⟨((-2340,240,2745),(1380,-3015,1440),(2385,1980,1860)),0,0,69⟩
/-- Rotation entry 606 in the panel certificates modulo 241. -/
def e241_606 : Entry := ⟨((-1980,3015,-240),(-1860,-1440,-2745),(-2385,-1380,2340)),0,0,70⟩
/-- Rotation entry 607 in the panel certificates modulo 241. -/
def e241_607 : Entry := ⟨((1980,3015,-240),(1860,-1440,-2745),(2385,-1380,2340)),0,0,71⟩
/-- Rotation entry 608 in the panel certificates modulo 241. -/
def e241_608 : Entry := ⟨((2340,240,2745),(-1380,-3015,1440),(-2385,1980,1860)),0,0,72⟩
/-- Rotation entry 609 in the panel certificates modulo 241. -/
def e241_609 : Entry := ⟨((-1380,1440,3015),(2385,-1860,1980),(2340,2745,-240)),0,0,73⟩
/-- Rotation entry 610 in the panel certificates modulo 241. -/
def e241_610 : Entry := ⟨((1575,3000,-1260),(-300,-1260,-3375),(-3240,1575,-300)),0,0,76⟩
/-- Rotation entry 611 in the panel certificates modulo 241. -/
def e241_611 : Entry := ⟨((-3240,300,1575),(-1575,-1260,-3000),(-300,3375,-1260)),0,0,77⟩
/-- Rotation entry 612 in the panel certificates modulo 241. -/
def e241_612 : Entry := ⟨((3000,1260,1575),(-1260,3375,-300),(-1575,-300,3240)),0,0,78⟩
/-- Rotation entry 613 in the panel certificates modulo 241. -/
def e241_613 : Entry := ⟨((-3000,1260,1575),(1260,3375,-300),(1575,-300,3240)),0,0,79⟩
/-- Rotation entry 614 in the panel certificates modulo 241. -/
def e241_614 : Entry := ⟨((3240,300,1575),(1575,-1260,-3000),(300,3375,-1260)),0,0,80⟩
/-- Rotation entry 615 in the panel certificates modulo 241. -/
def e241_615 : Entry := ⟨((-1575,3000,-1260),(300,-1260,-3375),(3240,1575,-300)),0,0,81⟩
/-- Rotation entry 616 in the panel certificates modulo 241. -/
def e241_616 : Entry := ⟨((720,1860,3015),(3540,-495,-540),(135,3060,-1920)),0,0,84⟩
/-- Rotation entry 617 in the panel certificates modulo 241. -/
def e241_617 : Entry := ⟨((3060,1860,495),(-135,-720,3540),(-1920,3015,540)),0,0,86⟩
/-- Rotation entry 618 in the panel certificates modulo 241. -/
def e241_618 : Entry := ⟨((-720,1860,3015),(-3540,-495,-540),(-135,3060,-1920)),0,0,89⟩
/-- Rotation entry 619 in the panel certificates modulo 241. -/
def e241_619 : Entry := ⟨((3060,135,1920),(1860,720,-3015),(495,-3540,-540)),0,0,91⟩
/-- Rotation entry 620 in the panel certificates modulo 241. -/
def e241_620 : Entry := ⟨((-495,1860,3060),(-540,3015,-1920),(-3540,-720,-135)),0,0,93⟩
/-- Rotation entry 621 in the panel certificates modulo 241. -/
def e241_621 : Entry := ⟨((495,1860,3060),(540,3015,-1920),(3540,-720,-135)),0,0,96⟩
/-- Rotation entry 622 in the panel certificates modulo 241. -/
def e241_622 : Entry := ⟨((-3060,135,1920),(-1860,720,-3015),(-495,-3540,-540)),0,0,98⟩
/-- Rotation entry 623 in the panel certificates modulo 241. -/
def e241_623 : Entry := ⟨((3000,1575,1260),(1575,-3240,300),(-1260,-300,3375)),0,0,99⟩
/-- Rotation entry 624 in the panel certificates modulo 241. -/
def e241_624 : Entry := ⟨((-3000,1575,1260),(-1575,-3240,300),(1260,-300,3375)),0,0,102⟩
/-- Rotation entry 625 in the panel certificates modulo 241. -/
def e241_625 : Entry := ⟨((-2745,2340,-240),(-1440,-1380,3015),(1860,2385,1980)),0,0,103⟩
/-- Rotation entry 626 in the panel certificates modulo 241. -/
def e241_626 : Entry := ⟨((2340,2385,-1380),(2745,-1860,1440),(-240,1980,3015)),0,0,104⟩
/-- Rotation entry 627 in the panel certificates modulo 241. -/
def e241_627 : Entry := ⟨((-2745,1440,1860),(-240,-3015,1980),(-2340,-1380,-2385)),0,0,105⟩
/-- Rotation entry 628 in the panel certificates modulo 241. -/
def e241_628 : Entry := ⟨((2745,1440,1860),(240,-3015,1980),(2340,-1380,-2385)),0,0,108⟩
/-- Rotation entry 629 in the panel certificates modulo 241. -/
def e241_629 : Entry := ⟨((-2340,2385,-1380),(-2745,-1860,1440),(240,1980,3015)),0,0,109⟩
/-- Rotation entry 630 in the panel certificates modulo 241. -/
def e241_630 : Entry := ⟨((2745,2340,-240),(1440,-1380,3015),(-1860,2385,1980)),0,0,110⟩
/-- Rotation entry 631 in the panel certificates modulo 241. -/
def e241_631 : Entry := ⟨((-3015,1980,-240),(-1440,-1860,2745),(1380,2385,2340)),0,0,111⟩
/-- Rotation entry 632 in the panel certificates modulo 241. -/
def e241_632 : Entry := ⟨((-240,2340,2745),(-3015,1380,-1440),(1980,2385,-1860)),0,0,112⟩
/-- Rotation entry 633 in the panel certificates modulo 241. -/
def e241_633 : Entry := ⟨((-3015,1920,540),(-720,-135,-3540),(1860,3060,-495)),0,0,113⟩
/-- Rotation entry 634 in the panel certificates modulo 241. -/
def e241_634 : Entry := ⟨((-1920,-135,3060),(3015,-720,1860),(540,3540,495)),0,0,114⟩
/-- Rotation entry 635 in the panel certificates modulo 241. -/
def e241_635 : Entry := ⟨((240,2745,-2340),(3015,-1440,-1380),(1980,1860,2385)),0,0,117⟩
/-- Rotation entry 636 in the panel certificates modulo 241. -/
def e241_636 : Entry := ⟨((1440,2745,1860),(-1380,2340,-2385),(3015,-240,-1980)),0,0,119⟩
/-- Rotation entry 637 in the panel certificates modulo 241. -/
def e241_637 : Entry := ⟨((1920,-135,3060),(-3015,-720,1860),(-540,3540,495)),0,0,123⟩
/-- Rotation entry 638 in the panel certificates modulo 241. -/
def e241_638 : Entry := ⟨((3015,1920,540),(720,-135,-3540),(-1860,3060,-495)),0,0,124⟩
/-- Rotation entry 639 in the panel certificates modulo 241. -/
def e241_639 : Entry := ⟨((240,2340,2745),(3015,1380,-1440),(-1980,2385,-1860)),0,0,125⟩
/-- Rotation entry 640 in the panel certificates modulo 241. -/
def e241_640 : Entry := ⟨((3015,1980,-240),(1440,-1860,2745),(-1380,2385,2340)),0,0,126⟩
/-- Rotation entry 641 in the panel certificates modulo 241. -/
def e241_641 : Entry := ⟨((3375,-1260,300),(-1260,-3000,1575),(300,1575,3240)),0,0,127⟩
/-- Rotation entry 642 in the panel certificates modulo 241. -/
def e241_642 : Entry := ⟨((-300,3240,1575),(1260,1575,-3000),(3375,-300,1260)),0,0,128⟩
/-- Rotation entry 643 in the panel certificates modulo 241. -/
def e241_643 : Entry := ⟨((300,3240,1575),(-1260,1575,-3000),(-3375,-300,1260)),0,0,133⟩
/-- Rotation entry 644 in the panel certificates modulo 241. -/
def e241_644 : Entry := ⟨((-300,1575,3240),(-3375,-1260,300),(-1260,3000,-1575)),0,0,134⟩
/-- Rotation entry 645 in the panel certificates modulo 241. -/
def e241_645 : Entry := ⟨((3015,1380,1440),(1980,-2385,-1860),(240,2340,-2745)),0,0,135⟩
/-- Rotation entry 646 in the panel certificates modulo 241. -/
def e241_646 : Entry := ⟨((-1380,2385,-2340),(3015,1980,240),(-1440,1860,2745)),0,0,136⟩
/-- Rotation entry 647 in the panel certificates modulo 241. -/
def e241_647 : Entry := ⟨((3015,540,1920),(720,-3540,-135),(1860,495,-3060)),0,0,139⟩
/-- Rotation entry 648 in the panel certificates modulo 241. -/
def e241_648 : Entry := ⟨((3015,1860,-720),(-1920,3060,-135),(540,495,3540)),0,0,140⟩
/-- Rotation entry 649 in the panel certificates modulo 241. -/
def e241_649 : Entry := ⟨((1980,1860,-2385),(3015,-1440,1380),(240,2745,2340)),0,0,143⟩
/-- Rotation entry 650 in the panel certificates modulo 241. -/
def e241_650 : Entry := ⟨((-3015,1860,-720),(1920,3060,-135),(-540,495,3540)),0,0,145⟩
/-- Rotation entry 651 in the panel certificates modulo 241. -/
def e241_651 : Entry := ⟨((-3015,540,1920),(-720,-3540,-135),(-1860,495,-3060)),0,0,146⟩
/-- Rotation entry 652 in the panel certificates modulo 241. -/
def e241_652 : Entry := ⟨((1380,2385,-2340),(-3015,1980,240),(1440,1860,2745)),0,0,149⟩
/-- Rotation entry 653 in the panel certificates modulo 241. -/
def e241_653 : Entry := ⟨((-3015,1380,1440),(-1980,-2385,-1860),(-240,2340,-2745)),0,0,150⟩
/-- Rotation entry 654 in the panel certificates modulo 241. -/
def e241_654 : Entry := ⟨((2745,1860,1440),(-240,-1980,3015),(-2340,2385,1380)),0,0,151⟩
/-- Rotation entry 655 in the panel certificates modulo 241. -/
def e241_655 : Entry := ⟨((1440,3015,-1380),(2745,-240,2340),(-1860,1980,2385)),0,0,153⟩
/-- Rotation entry 656 in the panel certificates modulo 241. -/
def e241_656 : Entry := ⟨((-240,3015,1980),(-2340,1380,-2385),(-2745,-1440,1860)),0,0,154⟩
/-- Rotation entry 657 in the panel certificates modulo 241. -/
def e241_657 : Entry := ⟨((240,3015,1980),(2340,1380,-2385),(2745,-1440,1860)),0,0,155⟩
/-- Rotation entry 658 in the panel certificates modulo 241. -/
def e241_658 : Entry := ⟨((-1440,3015,-1380),(-2745,-240,2340),(1860,1980,2385)),0,0,156⟩
/-- Rotation entry 659 in the panel certificates modulo 241. -/
def e241_659 : Entry := ⟨((-2745,1860,1440),(240,-1980,3015),(2340,2385,1380)),0,0,158⟩
/-- Rotation entry 660 in the panel certificates modulo 241. -/
def e241_660 : Entry := ⟨((495,3060,1860),(-3540,135,720),(-540,1920,-3015)),0,0,163⟩
/-- Rotation entry 661 in the panel certificates modulo 241. -/
def e241_661 : Entry := ⟨((-3060,1920,135),(1860,3015,-720),(495,540,3540)),0,0,165⟩
/-- Rotation entry 662 in the panel certificates modulo 241. -/
def e241_662 : Entry := ⟨((540,3015,1920),(3540,-720,135),(-495,-1860,3060)),0,0,166⟩
/-- Rotation entry 663 in the panel certificates modulo 241. -/
def e241_663 : Entry := ⟨((-540,3015,1920),(-3540,-720,135),(495,-1860,3060)),0,0,167⟩
/-- Rotation entry 664 in the panel certificates modulo 241. -/
def e241_664 : Entry := ⟨((3060,1920,135),(-1860,3015,-720),(-495,540,3540)),0,0,168⟩
/-- Rotation entry 665 in the panel certificates modulo 241. -/
def e241_665 : Entry := ⟨((1860,720,3015),(-3060,-135,1920),(495,-3540,540)),0,0,169⟩
/-- Rotation entry 666 in the panel certificates modulo 241. -/
def e241_666 : Entry := ⟨((-495,3060,1860),(3540,135,720),(540,1920,-3015)),0,0,170⟩
/-- Rotation entry 667 in the panel certificates modulo 241. -/
def e241_667 : Entry := ⟨((-135,3060,1920),(-3540,-495,540),(720,-1860,3015)),0,0,171⟩
/-- Rotation entry 668 in the panel certificates modulo 241. -/
def e241_668 : Entry := ⟨((-135,3540,-720),(1920,-540,-3015),(3060,495,1860)),0,0,172⟩
/-- Rotation entry 669 in the panel certificates modulo 241. -/
def e241_669 : Entry := ⟨((-3540,540,495),(-135,1920,-3060),(720,3015,1860)),0,0,174⟩
/-- Rotation entry 670 in the panel certificates modulo 241. -/
def e241_670 : Entry := ⟨((3540,540,495),(-135,-1920,3060),(-720,3015,1860)),0,0,175⟩
/-- Rotation entry 671 in the panel certificates modulo 241. -/
def e241_671 : Entry := ⟨((135,3540,-720),(-1920,-540,-3015),(-3060,495,1860)),0,0,177⟩
/-- Rotation entry 672 in the panel certificates modulo 241. -/
def e241_672 : Entry := ⟨((3540,-495,540),(720,1860,-3015),(135,3060,1920)),0,0,178⟩
/-- Rotation entry 673 in the panel certificates modulo 241. -/
def e241_673 : Entry := ⟨((-2385,1860,1980),(-2340,-2745,-240),(1380,-1440,3015)),0,0,179⟩
/-- Rotation entry 674 in the panel certificates modulo 241. -/
def e241_674 : Entry := ⟨((-1980,-240,3015),(2385,-2340,1380),(1860,2745,1440)),0,0,180⟩
/-- Rotation entry 675 in the panel certificates modulo 241. -/
def e241_675 : Entry := ⟨((-2385,1380,2340),(-1980,-3015,-240),(1860,-1440,2745)),0,0,181⟩
/-- Rotation entry 676 in the panel certificates modulo 241. -/
def e241_676 : Entry := ⟨((2385,-1980,1860),(-2340,-240,2745),(1380,3015,1440)),0,0,182⟩
/-- Rotation entry 677 in the panel certificates modulo 241. -/
def e241_677 : Entry := ⟨((-2385,-1980,1860),(2340,-240,2745),(-1380,3015,1440)),0,0,183⟩
/-- Rotation entry 678 in the panel certificates modulo 241. -/
def e241_678 : Entry := ⟨((2385,1380,2340),(1980,-3015,-240),(-1860,-1440,2745)),0,0,184⟩
/-- Rotation entry 679 in the panel certificates modulo 241. -/
def e241_679 : Entry := ⟨((1980,-240,3015),(-2385,-2340,1380),(-1860,2745,1440)),0,0,185⟩
/-- Rotation entry 680 in the panel certificates modulo 241. -/
def e241_680 : Entry := ⟨((2385,1860,1980),(2340,-2745,-240),(-1380,-1440,3015)),0,0,186⟩
/-- Rotation entry 681 in the panel certificates modulo 241. -/
def e241_681 : Entry := ⟨((-2700,-300,2385),(135,-3600,-300),(2400,-135,2700)),0,0,187⟩
/-- Rotation entry 682 in the panel certificates modulo 241. -/
def e241_682 : Entry := ⟨((3600,-135,-300),(135,-2400,2700),(300,2700,2385)),0,0,188⟩
/-- Rotation entry 683 in the panel certificates modulo 241. -/
def e241_683 : Entry := ⟨((300,-2385,2700),(-3600,-300,135),(-135,2700,2400)),0,0,189⟩
/-- Rotation entry 684 in the panel certificates modulo 241. -/
def e241_684 : Entry := ⟨((-2700,2385,300),(-135,300,-3600),(-2400,-2700,-135)),0,0,190⟩
/-- Rotation entry 685 in the panel certificates modulo 241. -/
def e241_685 : Entry := ⟨((2700,2385,300),(135,300,-3600),(2400,-2700,-135)),0,0,191⟩
/-- Rotation entry 686 in the panel certificates modulo 241. -/
def e241_686 : Entry := ⟨((-3600,-135,-300),(-135,-2400,2700),(-300,2700,2385)),0,0,193⟩
/-- Rotation entry 687 in the panel certificates modulo 241. -/
def e241_687 : Entry := ⟨((2700,-300,2385),(-135,-3600,-300),(-2400,-135,2700)),0,0,194⟩
/-- Rotation entry 688 in the panel certificates modulo 241. -/
def e241_688 : Entry := ⟨((2700,2400,-135),(2385,-2700,-300),(300,-135,3600)),0,0,195⟩
/-- Rotation entry 689 in the panel certificates modulo 241. -/
def e241_689 : Entry := ⟨((-2700,2400,-135),(-2385,-2700,-300),(-300,-135,3600)),0,0,198⟩
/-- Rotation entry 690 in the panel certificates modulo 241. -/
def e241_690 : Entry := ⟨((300,135,3600),(2700,-2400,-135),(-2385,-2700,300)),0,0,200⟩
/-- Rotation entry 691 in the panel certificates modulo 241. -/
def e241_691 : Entry := ⟨((-300,135,3600),(-2700,-2400,-135),(2385,-2700,300)),0,0,201⟩
/-- Rotation entry 692 in the panel certificates modulo 241. -/
def e241_692 : Entry := ⟨((300,3600,-135),(-2385,300,2700),(2700,-135,2400)),0,0,202⟩
/-- Rotation entry 693 in the panel certificates modulo 241. -/
def e241_693 : Entry := ⟨((135,2400,2700),(-3600,-135,300),(300,-2700,2385)),0,0,203⟩
/-- Rotation entry 694 in the panel certificates modulo 241. -/
def e241_694 : Entry := ⟨((135,300,3600),(-2700,-2385,300),(2400,-2700,135)),0,0,205⟩
/-- Rotation entry 695 in the panel certificates modulo 241. -/
def e241_695 : Entry := ⟨((300,2385,2700),(135,2700,-2400),(-3600,300,135)),0,0,206⟩
/-- Rotation entry 696 in the panel certificates modulo 241. -/
def e241_696 : Entry := ⟨((-300,2385,2700),(-135,2700,-2400),(3600,300,135)),0,0,207⟩
/-- Rotation entry 697 in the panel certificates modulo 241. -/
def e241_697 : Entry := ⟨((-135,2400,2700),(3600,-135,300),(-300,-2700,2385)),0,0,210⟩
/-- Rotation entry 698 in the panel certificates modulo 241. -/
def e241_698 : Entry := ⟨((-3060,720,1785),(-1260,1785,-2880),(1455,3060,1260)),0,0,211⟩
/-- Rotation entry 699 in the panel certificates modulo 241. -/
def e241_699 : Entry := ⟨((3060,720,1785),(1260,1785,-2880),(-1455,3060,1260)),0,0,214⟩
/-- Rotation entry 700 in the panel certificates modulo 241. -/
def e241_700 : Entry := ⟨((-720,3060,1785),(-1785,1260,-2880),(3060,1455,-1260)),0,0,216⟩
/-- Rotation entry 701 in the panel certificates modulo 241. -/
def e241_701 : Entry := ⟨((-1785,2880,1260),(-3060,-1260,-1455),(-720,-1785,3060)),0,0,217⟩
/-- Rotation entry 702 in the panel certificates modulo 241. -/
def e241_702 : Entry := ⟨((1785,2880,1260),(3060,-1260,-1455),(720,-1785,3060)),0,0,220⟩
/-- Rotation entry 703 in the panel certificates modulo 241. -/
def e241_703 : Entry := ⟨((720,3060,1785),(1785,1260,-2880),(-3060,1455,-1260)),0,0,221⟩
/-- Rotation entry 704 in the panel certificates modulo 241. -/
def e241_704 : Entry := ⟨((-2880,1260,1785),(-1260,1455,-3060),(1785,3060,720)),0,0,224⟩
/-- Rotation entry 705 in the panel certificates modulo 241. -/
def e241_705 : Entry := ⟨((3060,-1260,1455),(-1785,-2880,1260),(-720,1785,3060)),0,0,226⟩
/-- Rotation entry 706 in the panel certificates modulo 241. -/
def e241_706 : Entry := ⟨((720,1785,3060),(-3060,-1260,1455),(-1785,2880,-1260)),0,0,227⟩
/-- Rotation entry 707 in the panel certificates modulo 241. -/
def e241_707 : Entry := ⟨((2880,1260,1785),(1260,1455,-3060),(-1785,3060,720)),0,0,229⟩
/-- Rotation entry 708 in the panel certificates modulo 241. -/
def e241_708 : Entry := ⟨((-1455,1260,3060),(1260,-2880,1785),(-3060,-1785,-720)),0,0,231⟩
/-- Rotation entry 709 in the panel certificates modulo 241. -/
def e241_709 : Entry := ⟨((1260,1785,2880),(-3060,-720,1785),(1455,-3060,1260)),0,0,232⟩
/-- Rotation entry 710 in the panel certificates modulo 241. -/
def e241_710 : Entry := ⟨((1455,1260,3060),(-1260,-2880,1785),(3060,-1785,-720)),0,0,234⟩
/-- Rotation entry 711 in the panel certificates modulo 241. -/
def e241_711 : Entry := ⟨((225,-240,3600),(3600,-225,-240),(240,3600,225)),0,0,236⟩
/-- Rotation entry 712 in the panel certificates modulo 241. -/
def e241_712 : Entry := ⟨((-225,-240,3600),(-3600,-225,-240),(-240,3600,225)),0,0,237⟩
/-- Rotation entry 713 in the panel certificates modulo 241. -/
def e241_713 : Entry := ⟨((3600,225,-240),(240,-3600,225),(225,240,3600)),0,0,239⟩
/-- Rotation entry 714 in the panel certificates modulo 241. -/
def e241_714 : Entry := ⟨((240,225,3600),(3600,-240,-225),(225,3600,-240)),0,0,240⟩
/-- Rotation entry 715 in the panel certificates modulo 241. -/
def e241_715 : Entry := ⟨((-240,225,3600),(-3600,-240,-225),(-225,3600,-240)),0,0,241⟩
/-- Rotation entry 716 in the panel certificates modulo 241. -/
def e241_716 : Entry := ⟨((3600,-225,240),(-240,-3600,225),(-225,240,3600)),0,0,242⟩
/-- Rotation entry 717 in the panel certificates modulo 241. -/
def e241_717 : Entry := ⟨((-590,3190,-1595),(1595,-1210,-3010),(3190,1195,1210)),1,0,6⟩
/-- Rotation entry 718 in the panel certificates modulo 241. -/
def e241_718 : Entry := ⟨((-170,-2165,2890),(3610,-170,85),(85,2890,2170)),1,0,11⟩
/-- Rotation entry 719 in the panel certificates modulo 241. -/
def e241_719 : Entry := ⟨((1835,-1570,2690),(-2590,965,2330),(1730,3110,635)),1,0,25⟩
/-- Rotation entry 720 in the panel certificates modulo 241. -/
def e241_720 : Entry := ⟨((-1045,590,3410),(-3310,-1210,-805),(1010,-3355,890)),1,0,32⟩
/-- Rotation entry 721 in the panel certificates modulo 241. -/
def e241_721 : Entry := ⟨((1195,1210,3190),(3190,-1595,-590),(1210,3010,-1595)),1,0,41⟩
/-- Rotation entry 722 in the panel certificates modulo 241. -/
def e241_722 : Entry := ⟨((-2410,2690,155),(-2410,-2245,1490),(1205,890,3290)),1,0,65⟩
/-- Rotation entry 723 in the panel certificates modulo 241. -/
def e241_723 : Entry := ⟨((-310,3470,965),(-715,890,-3430),(3530,485,-610)),1,0,67⟩
/-- Rotation entry 724 in the panel certificates modulo 241. -/
def e241_724 : Entry := ⟨((1765,2770,1510),(2170,190,-2885),(2290,-2315,1570)),1,0,74⟩
/-- Rotation entry 725 in the panel certificates modulo 241. -/
def e241_725 : Entry := ⟨((635,-1930,2990),(790,-2885,-2030),(3470,1010,-85)),1,0,75⟩
/-- Rotation entry 726 in the panel certificates modulo 241. -/
def e241_726 : Entry := ⟨((530,3110,-1765),(3365,170,1310),(-1210,1835,2870)),1,0,82⟩
/-- Rotation entry 727 in the panel certificates modulo 241. -/
def e241_727 : Entry := ⟨((2390,2555,-910),(2590,-2510,-245),(805,490,3490)),1,0,83⟩
/-- Rotation entry 728 in the panel certificates modulo 241. -/
def e241_728 : Entry := ⟨((3365,-1210,530),(1310,2870,-1765),(170,1835,3110)),1,0,90⟩
/-- Rotation entry 729 in the panel certificates modulo 241. -/
def e241_729 : Entry := ⟨((-1285,770,3290),(-2590,-2485,-430),(-2170,2510,-1435)),1,0,106⟩
/-- Rotation entry 730 in the panel certificates modulo 241. -/
def e241_730 : Entry := ⟨((-1765,3110,530),(2870,1835,-1210),(-1310,-170,-3365)),1,0,130⟩
/-- Rotation entry 731 in the panel certificates modulo 241. -/
def e241_731 : Entry := ⟨((2165,-1210,2630),(1510,-2330,-2315),(-2470,-2485,890)),1,0,131⟩
/-- Rotation entry 732 in the panel certificates modulo 241. -/
def e241_732 : Entry := ⟨((530,3365,-1210),(1765,-1310,-2870),(3110,170,1835)),1,0,138⟩
/-- Rotation entry 733 in the panel certificates modulo 241. -/
def e241_733 : Entry := ⟨((-875,-350,3490),(-2450,2635,-350),(-2510,-2450,-875)),1,0,141⟩
/-- Rotation entry 734 in the panel certificates modulo 241. -/
def e241_734 : Entry := ⟨((-2830,1490,1685),(-2165,-1070,-2690),(-610,-3115,1730)),1,0,142⟩
/-- Rotation entry 735 in the panel certificates modulo 241. -/
def e241_735 : Entry := ⟨((965,3470,-310),(610,-485,-3530),(-3430,890,-715)),1,0,144⟩
/-- Rotation entry 736 in the panel certificates modulo 241. -/
def e241_736 : Entry := ⟨((715,2770,-2210),(3010,715,1870),(-1870,2210,2165)),1,0,147⟩
/-- Rotation entry 737 in the panel certificates modulo 241. -/
def e241_737 : Entry := ⟨((-1195,110,3410),(110,-3610,155),(3410,155,1190)),1,0,157⟩
/-- Rotation entry 738 in the panel certificates modulo 241. -/
def e241_738 : Entry := ⟨((-2330,-2315,1510),(2485,-890,2470),(-1210,2630,2165)),1,0,159⟩
/-- Rotation entry 739 in the panel certificates modulo 241. -/
def e241_739 : Entry := ⟨((1835,2870,-1210),(-170,-1310,-3365),(-3110,1765,-530)),1,0,161⟩
/-- Rotation entry 740 in the panel certificates modulo 241. -/
def e241_740 : Entry := ⟨((2885,-790,2030),(1010,3470,-85),(-1930,635,2990)),1,0,162⟩
/-- Rotation entry 741 in the panel certificates modulo 241. -/
def e241_741 : Entry := ⟨((-1930,2885,1010),(2990,2030,-85),(-635,790,-3470)),1,0,164⟩
/-- Rotation entry 742 in the panel certificates modulo 241. -/
def e241_742 : Entry := ⟨((-110,1090,3445),(-2795,-2210,610),(2290,-2645,910)),1,0,196⟩
/-- Rotation entry 743 in the panel certificates modulo 241. -/
def e241_743 : Entry := ⟨((310,-1310,3355),(-2690,2155,1090),(2395,2590,790)),1,0,197⟩
/-- Rotation entry 744 in the panel certificates modulo 241. -/
def e241_744 : Entry := ⟨((2170,2635,-1190),(1190,-2170,-2635),(2635,-1190,2170)),1,0,235⟩
/-- Rotation entry 745 in the panel certificates modulo 241. -/
def e241_745 : Entry := ⟨((2315,890,2630),(-1510,-2470,2165),(2330,-2485,-1210)),1,0,238⟩
/-- Rotation entry 746 in the panel certificates modulo 241. -/
def e241_746 : Entry := ⟨((170,-2165,2890),(-3610,-170,85),(-85,2890,2170)),4,0,6⟩
/-- Rotation entry 747 in the panel certificates modulo 241. -/
def e241_747 : Entry := ⟨((590,3190,-1595),(-1595,-1210,-3010),(-3190,1195,1210)),4,0,11⟩
/-- Rotation entry 748 in the panel certificates modulo 241. -/
def e241_748 : Entry := ⟨((1045,590,3410),(3310,-1210,-805),(-1010,-3355,890)),4,0,25⟩
/-- Rotation entry 749 in the panel certificates modulo 241. -/
def e241_749 : Entry := ⟨((-1835,-1570,2690),(2590,965,2330),(-1730,3110,635)),4,0,32⟩
/-- Rotation entry 750 in the panel certificates modulo 241. -/
def e241_750 : Entry := ⟨((-1195,1210,3190),(-3190,-1595,-590),(-1210,3010,-1595)),4,0,40⟩
/-- Rotation entry 751 in the panel certificates modulo 241. -/
def e241_751 : Entry := ⟨((2410,2690,155),(2410,-2245,1490),(-1205,890,3290)),4,0,65⟩
/-- Rotation entry 752 in the panel certificates modulo 241. -/
def e241_752 : Entry := ⟨((-1765,2770,1510),(-2170,190,-2885),(-2290,-2315,1570)),4,0,67⟩
/-- Rotation entry 753 in the panel certificates modulo 241. -/
def e241_753 : Entry := ⟨((310,3470,965),(715,890,-3430),(-3530,485,-610)),4,0,74⟩
/-- Rotation entry 754 in the panel certificates modulo 241. -/
def e241_754 : Entry := ⟨((-530,3110,-1765),(-3365,170,1310),(1210,1835,2870)),4,0,75⟩
/-- Rotation entry 755 in the panel certificates modulo 241. -/
def e241_755 : Entry := ⟨((-635,-1930,2990),(-790,-2885,-2030),(-3470,1010,-85)),4,0,82⟩
/-- Rotation entry 756 in the panel certificates modulo 241. -/
def e241_756 : Entry := ⟨((-3365,-1210,530),(-1310,2870,-1765),(-170,1835,3110)),4,0,83⟩
/-- Rotation entry 757 in the panel certificates modulo 241. -/
def e241_757 : Entry := ⟨((-2390,2555,-910),(-2590,-2510,-245),(-805,490,3490)),4,0,90⟩
/-- Rotation entry 758 in the panel certificates modulo 241. -/
def e241_758 : Entry := ⟨((1285,770,3290),(2590,-2485,-430),(2170,2510,-1435)),4,0,107⟩
/-- Rotation entry 759 in the panel certificates modulo 241. -/
def e241_759 : Entry := ⟨((-475,3550,490),(-3250,-635,1450),(-1510,250,-3275)),4,0,120⟩
/-- Rotation entry 760 in the panel certificates modulo 241. -/
def e241_760 : Entry := ⟨((1765,3110,530),(-2870,1835,-1210),(1310,-170,-3365)),4,0,131⟩
/-- Rotation entry 761 in the panel certificates modulo 241. -/
def e241_761 : Entry := ⟨((-715,2770,-2210),(-3010,715,1870),(1870,2210,2165)),4,0,138⟩
/-- Rotation entry 762 in the panel certificates modulo 241. -/
def e241_762 : Entry := ⟨((-965,3470,-310),(-610,-485,-3530),(3430,890,-715)),4,0,141⟩
/-- Rotation entry 763 in the panel certificates modulo 241. -/
def e241_763 : Entry := ⟨((-2485,2590,430),(-2510,-2170,-1435),(-770,-1285,3290)),4,0,142⟩
/-- Rotation entry 764 in the panel certificates modulo 241. -/
def e241_764 : Entry := ⟨((2450,2635,-350),(875,-350,3490),(-2510,2450,875)),4,0,144⟩
/-- Rotation entry 765 in the panel certificates modulo 241. -/
def e241_765 : Entry := ⟨((-530,3365,-1210),(-1765,-1310,-2870),(-3110,170,1835)),4,0,147⟩
/-- Rotation entry 766 in the panel certificates modulo 241. -/
def e241_766 : Entry := ⟨((1195,110,3410),(-110,-3610,155),(-3410,155,1190)),4,0,152⟩
/-- Rotation entry 767 in the panel certificates modulo 241. -/
def e241_767 : Entry := ⟨((-2885,-790,2030),(-1010,3470,-85),(1930,635,2990)),4,0,159⟩
/-- Rotation entry 768 in the panel certificates modulo 241. -/
def e241_768 : Entry := ⟨((2330,-2315,1510),(-2485,-890,2470),(1210,2630,2165)),4,0,162⟩
/-- Rotation entry 769 in the panel certificates modulo 241. -/
def e241_769 : Entry := ⟨((1750,2510,1925),(3115,-1750,-550),(550,1925,-3010)),4,0,164⟩
/-- Rotation entry 770 in the panel certificates modulo 241. -/
def e241_770 : Entry := ⟨((-310,-1310,3355),(2690,2155,1090),(-2395,2590,790)),4,0,196⟩
/-- Rotation entry 771 in the panel certificates modulo 241. -/
def e241_771 : Entry := ⟨((110,1090,3445),(2795,-2210,610),(-2290,-2645,910)),4,0,197⟩
/-- Rotation entry 772 in the panel certificates modulo 241. -/
def e241_772 : Entry := ⟨((-890,3470,485),(3430,965,-610),(-715,310,-3530)),4,0,233⟩
/-- Rotation entry 773 in the panel certificates modulo 241. -/
def e241_773 : Entry := ⟨((-2315,890,2630),(1510,-2470,2165),(-2330,-2485,-1210)),4,0,235⟩
/-- Rotation entry 774 in the panel certificates modulo 241. -/
def e241_774 : Entry := ⟨((-1260,-540,3345),(-3375,516,-1188),(300,3537,684)),0,6,5⟩
/-- Rotation entry 775 in the panel certificates modulo 241. -/
def e241_775 : Entry := ⟨((1260,-540,3345),(3375,516,-1188),(-300,3537,684)),0,6,12⟩
/-- Rotation entry 776 in the panel certificates modulo 241. -/
def e241_776 : Entry := ⟨((1080,3432,-351),(-2535,540,-2520),(2340,-999,-2568)),0,6,40⟩
/-- Rotation entry 777 in the panel certificates modulo 241. -/
def e241_777 : Entry := ⟨((-1080,3432,-351),(2535,540,-2520),(-2340,-999,-2568)),0,6,41⟩
/-- Rotation entry 778 in the panel certificates modulo 241. -/
def e241_778 : Entry := ⟨((2535,1944,-1692),(2520,-2367,1056),(540,1920,3015)),0,6,92⟩
/-- Rotation entry 779 in the panel certificates modulo 241. -/
def e241_779 : Entry := ⟨((-2535,1944,-1692),(-2520,-2367,1056),(-540,1920,3015)),0,6,97⟩
/-- Rotation entry 780 in the panel certificates modulo 241. -/
def e241_780 : Entry := ⟨((-1260,3375,300),(1455,828,-3204),(3060,996,1647)),0,6,100⟩
/-- Rotation entry 781 in the panel certificates modulo 241. -/
def e241_781 : Entry := ⟨((-1440,3015,1380),(3135,1728,-504),(1080,-996,3303)),0,6,106⟩
/-- Rotation entry 782 in the panel certificates modulo 241. -/
def e241_782 : Entry := ⟨((1440,3015,1380),(-3135,1728,-504),(-1080,-996,3303)),0,6,107⟩
/-- Rotation entry 783 in the panel certificates modulo 241. -/
def e241_783 : Entry := ⟨((-3015,1860,720),(720,2232,-2751),(1860,2151,2232)),0,6,115⟩
/-- Rotation entry 784 in the panel certificates modulo 241. -/
def e241_784 : Entry := ⟨((3015,1440,1380),(-1380,3312,-441),(-1440,-159,3312)),0,6,120⟩
/-- Rotation entry 785 in the panel certificates modulo 241. -/
def e241_785 : Entry := ⟨((3015,1860,720),(-720,2232,-2751),(-1860,2151,2232)),0,6,122⟩
/-- Rotation entry 786 in the panel certificates modulo 241. -/
def e241_786 : Entry := ⟨((1860,-2385,1980),(3060,1044,-1617),(495,2508,2556)),0,6,152⟩
/-- Rotation entry 787 in the panel certificates modulo 241. -/
def e241_787 : Entry := ⟨((-1860,-2385,1980),(-3060,1044,-1617),(-495,2508,2556)),0,6,157⟩
/-- Rotation entry 788 in the panel certificates modulo 241. -/
def e241_788 : Entry := ⟨((1080,3033,-1644),(-3240,300,-1575),(-1185,1944,2808)),0,6,160⟩
/-- Rotation entry 789 in the panel certificates modulo 241. -/
def e241_789 : Entry := ⟨((-1080,3033,-1644),(3240,300,-1575),(1185,1944,2808)),0,6,161⟩
/-- Rotation entry 790 in the panel certificates modulo 241. -/
def e241_790 : Entry := ⟨((1380,2961,-1548),(-2340,2052,1839),(2385,300,2700)),0,6,199⟩
/-- Rotation entry 791 in the panel certificates modulo 241. -/
def e241_791 : Entry := ⟨((-2635,-1190,2170),(-2450,806,-2533),(-350,3317,1394)),4,6,238⟩
/-- Rotation entry 792 in the panel certificates modulo 241. -/
def e241_792 : Entry := ⟨((0,-2169,2892),(0,-2892,-2169),(3615,0,0)),0,6,0⟩
/-- Rotation entry 793 in the panel certificates modulo 241. -/
def e241_793 : Entry := ⟨((-1080,3135,-1440),(-3240,-1440,-705),(-1185,1080,3240)),0,0,27⟩
/-- Rotation entry 794 in the panel certificates modulo 241. -/
def e241_794 : Entry := ⟨((1185,1080,3240),(1080,3135,-1440),(-3240,1440,705)),0,0,30⟩
/-- Rotation entry 795 in the panel certificates modulo 241. -/
def e241_795 : Entry := ⟨((1080,3240,1185),(-3135,1440,-1080),(1440,705,-3240)),0,0,50⟩
/-- Rotation entry 796 in the panel certificates modulo 241. -/
def e241_796 : Entry := ⟨((-3060,1860,495),(-135,720,-3540),(1920,3015,540)),0,0,87⟩
/-- Rotation entry 797 in the panel certificates modulo 241. -/
def e241_797 : Entry := ⟨((-1440,2745,1860),(1380,2340,-2385),(-3015,-240,-1980)),0,0,118⟩
/-- Rotation entry 798 in the panel certificates modulo 241. -/
def e241_798 : Entry := ⟨((-240,2745,-2340),(-3015,-1440,-1380),(-1980,1860,2385)),0,0,120⟩
/-- Rotation entry 799 in the panel certificates modulo 241. -/
def e241_799 : Entry := ⟨((300,1575,3240),(3375,-1260,300),(1260,3000,-1575)),0,0,127⟩
/-- Rotation entry 800 in the panel certificates modulo 241. -/
def e241_800 : Entry := ⟨((-3375,-1260,300),(1260,-3000,1575),(-300,1575,3240)),0,0,134⟩
/-- Rotation entry 801 in the panel certificates modulo 241. -/
def e241_801 : Entry := ⟨((-1980,1860,-2385),(-3015,-1440,1380),(-240,2745,2340)),0,0,142⟩
/-- Rotation entry 802 in the panel certificates modulo 241. -/
def e241_802 : Entry := ⟨((-1860,720,3015),(3060,-135,1920),(-495,-3540,540)),0,0,164⟩
/-- Rotation entry 803 in the panel certificates modulo 241. -/
def e241_803 : Entry := ⟨((-3540,-495,540),(-720,1860,-3015),(-135,3060,1920)),0,0,171⟩
/-- Rotation entry 804 in the panel certificates modulo 241. -/
def e241_804 : Entry := ⟨((135,3060,1920),(3540,-495,540),(-720,-1860,3015)),0,0,178⟩
/-- Rotation entry 805 in the panel certificates modulo 241. -/
def e241_805 : Entry := ⟨((-300,3600,-135),(2385,300,2700),(-2700,-135,2400)),0,0,199⟩
/-- Rotation entry 806 in the panel certificates modulo 241. -/
def e241_806 : Entry := ⟨((-135,300,3600),(2700,-2385,300),(-2400,-2700,135)),0,0,208⟩
/-- Rotation entry 807 in the panel certificates modulo 241. -/
def e241_807 : Entry := ⟨((-720,1785,3060),(3060,-1260,1455),(1785,2880,-1260)),0,0,226⟩
/-- Rotation entry 808 in the panel certificates modulo 241. -/
def e241_808 : Entry := ⟨((-3060,-1260,1455),(1785,-2880,1260),(720,1785,3060)),0,0,227⟩
/-- Rotation entry 809 in the panel certificates modulo 241. -/
def e241_809 : Entry := ⟨((-1260,1785,2880),(3060,-720,1785),(-1455,-3060,1260)),0,0,233⟩
/-- Rotation entry 810 in the panel certificates modulo 241. -/
def e241_810 : Entry := ⟨((-3600,-225,240),(240,-3600,225),(225,240,3600)),0,0,239⟩
/-- Rotation entry 811 in the panel certificates modulo 241. -/
def e241_811 : Entry := ⟨((-3600,225,-240),(-240,-3600,225),(-225,240,3600)),0,0,242⟩
/-- Rotation entry 812 in the panel certificates modulo 241. -/
def e241_812 : Entry := ⟨((475,3550,490),(3250,-635,1450),(1510,250,-3275)),1,0,117⟩
/-- Rotation entry 813 in the panel certificates modulo 241. -/
def e241_813 : Entry := ⟨((-2450,2635,-350),(875,350,-3490),(2510,2450,875)),1,0,141⟩
/-- Rotation entry 814 in the panel certificates modulo 241. -/
def e241_814 : Entry := ⟨((2485,2590,430),(2510,-2170,-1435),(770,-1285,3290)),1,0,143⟩
/-- Rotation entry 815 in the panel certificates modulo 241. -/
def e241_815 : Entry := ⟨((-1750,2510,1925),(-3115,-1750,-550),(-550,1925,-3010)),1,0,169⟩
/-- Rotation entry 816 in the panel certificates modulo 241. -/
def e241_816 : Entry := ⟨((890,3470,485),(-3430,965,-610),(715,310,-3530)),1,0,232⟩
/-- Rotation entry 817 in the panel certificates modulo 241. -/
def e241_817 : Entry := ⟨((-2165,-1210,2630),(-1510,-2330,-2315),(2470,-2485,890)),4,0,130⟩
/-- Rotation entry 818 in the panel certificates modulo 241. -/
def e241_818 : Entry := ⟨((2830,1490,1685),(2165,-1070,-2690),(610,-3115,1730)),4,0,143⟩
/-- Rotation entry 819 in the panel certificates modulo 241. -/
def e241_819 : Entry := ⟨((875,-350,3490),(2450,2635,-350),(2510,-2450,-875)),4,0,144⟩
/-- Rotation entry 820 in the panel certificates modulo 241. -/
def e241_820 : Entry := ⟨((-1835,2870,-1210),(170,-1310,-3365),(3110,1765,-530)),4,0,160⟩
/-- Rotation entry 821 in the panel certificates modulo 241. -/
def e241_821 : Entry := ⟨((1930,2885,1010),(-2990,2030,-85),(635,790,-3470)),4,0,169⟩
/-- Rotation entry 822 in the panel certificates modulo 241. -/
def e241_822 : Entry := ⟨((-2170,2635,-1190),(-1190,-2170,-2635),(-2635,-1190,2170)),4,0,238⟩
/-- Rotation entry 823 in the panel certificates modulo 241. -/
def e241_823 : Entry := ⟨((1260,3375,300),(-1455,828,-3204),(-3060,996,1647)),0,6,101⟩
/-- Rotation entry 824 in the panel certificates modulo 241. -/
def e241_824 : Entry := ⟨((-3015,1440,1380),(1380,3312,-441),(1440,-159,3312)),0,6,117⟩
/-- Rotation entry 825 in the panel certificates modulo 241. -/
def e241_825 : Entry := ⟨((-1380,2961,-1548),(2340,2052,1839),(-2385,300,2700)),0,6,202⟩
/-- Rotation entry 826 in the panel certificates modulo 241. -/
def e241_826 : Entry := ⟨((2635,-1190,2170),(2450,806,-2533),(350,3317,1394)),1,6,235⟩
/-- Rotation entry 827 in the panel certificates modulo 241. -/
def e241_827 : Entry := ⟨((0,-2169,2892),(0,-2892,-2169),(-3615,0,0)),0,6,0⟩
/-- Rotation entry 828 in the panel certificates modulo 241. -/
def e241_828 : Entry := ⟨((2410,482,-2651),(-1205,3374,-482),(-2410,-1205,-2410)),3,6,0⟩
/-- Rotation entry 829 in the panel certificates modulo 241. -/
def e241_829 : Entry := ⟨((-2410,482,-2651),(1205,3374,-482),(2410,-1205,-2410)),2,6,0⟩
/-- Rotation entry 830 in the panel certificates modulo 241. -/
def e241_830 : Entry := ⟨((-2651,-2410,482),(-482,1205,3374),(2410,-2410,1205)),4,2,0⟩
/-- Rotation entry 831 in the panel certificates modulo 241. -/
def e241_831 : Entry := ⟨((3240,1185,1080),(-705,3240,-1440),(1440,-1080,-3135)),0,0,23⟩
/-- Rotation entry 832 in the panel certificates modulo 241. -/
def e241_832 : Entry := ⟨((2535,-540,-2520),(-540,3345,-1260),(-2520,-1260,-2265)),0,0,39⟩
/-- Rotation entry 833 in the panel certificates modulo 241. -/
def e241_833 : Entry := ⟨((2535,540,-2520),(-540,-3345,-1260),(2520,-1260,2265)),0,0,41⟩
/-- Rotation entry 834 in the panel certificates modulo 241. -/
def e241_834 : Entry := ⟨((2340,-2340,1455),(-2535,-1080,2340),(-1080,-2535,-2340)),0,0,43⟩
/-- Rotation entry 835 in the panel certificates modulo 241. -/
def e241_835 : Entry := ⟨((2520,-2265,-1260),(-2535,-2520,-540),(-540,1260,-3345)),0,0,48⟩
/-- Rotation entry 836 in the panel certificates modulo 241. -/
def e241_836 : Entry := ⟨((1440,-3240,-705),(-1080,-1185,3240),(-3135,-1080,-1440)),0,0,54⟩
/-- Rotation entry 837 in the panel certificates modulo 241. -/
def e241_837 : Entry := ⟨((2385,-1380,2340),(-1980,-3015,240),(1860,-1440,-2745)),0,0,71⟩
/-- Rotation entry 838 in the panel certificates modulo 241. -/
def e241_838 : Entry := ⟨((300,-3375,1260),(-1575,-1260,-3000),(3240,-300,-1575)),0,0,77⟩
/-- Rotation entry 839 in the panel certificates modulo 241. -/
def e241_839 : Entry := ⟨((1575,-3240,-300),(-3000,-1575,1260),(1260,300,3375)),0,0,82⟩
/-- Rotation entry 840 in the panel certificates modulo 241. -/
def e241_840 : Entry := ⟨((3540,-720,-135),(-495,-1860,-3060),(540,3015,-1920)),0,0,96⟩
/-- Rotation entry 841 in the panel certificates modulo 241. -/
def e241_841 : Entry := ⟨((2745,1860,-1440),(-240,-1980,-3015),(2340,-2385,1380)),0,0,109⟩
/-- Rotation entry 842 in the panel certificates modulo 241. -/
def e241_842 : Entry := ⟨((1860,495,3060),(-3015,-540,1920),(720,-3540,135)),0,0,121⟩
/-- Rotation entry 843 in the panel certificates modulo 241. -/
def e241_843 : Entry := ⟨((1920,-135,3060),(-540,3540,495),(-3015,-720,1860)),0,0,123⟩
/-- Rotation entry 844 in the panel certificates modulo 241. -/
def e241_844 : Entry := ⟨((1260,-3000,1575),(-3375,-1260,300),(300,-1575,-3240)),0,0,134⟩
/-- Rotation entry 845 in the panel certificates modulo 241. -/
def e241_845 : Entry := ⟨((3015,1920,-540),(-720,135,-3540),(1860,-3060,-495)),0,0,138⟩
/-- Rotation entry 846 in the panel certificates modulo 241. -/
def e241_846 : Entry := ⟨((3240,1575,300),(-300,1260,-3375),(1575,-3000,-1260)),0,0,162⟩
/-- Rotation entry 847 in the panel certificates modulo 241. -/
def e241_847 : Entry := ⟨((2700,-2400,135),(300,135,-3600),(-2385,-2700,-300)),0,0,198⟩
/-- Rotation entry 848 in the panel certificates modulo 241. -/
def e241_848 : Entry := ⟨((2700,-2400,-135),(300,135,3600),(2385,2700,-300)),0,0,200⟩
/-- Rotation entry 849 in the panel certificates modulo 241. -/
def e241_849 : Entry := ⟨((3060,720,1785),(-1455,3060,1260),(1260,1785,-2880)),0,0,214⟩
/-- Rotation entry 850 in the panel certificates modulo 241. -/
def e241_850 : Entry := ⟨((2880,-1785,-1260),(1785,720,3060),(1260,3060,-1455)),0,0,218⟩
/-- Rotation entry 851 in the panel certificates modulo 241. -/
def e241_851 : Entry := ⟨((3060,-1455,-1260),(1785,1260,2880),(720,3060,-1785)),0,0,223⟩
/-- Rotation entry 852 in the panel certificates modulo 241. -/
def e241_852 : Entry := ⟨((3275,-490,1450),(-1510,-475,3250),(250,3550,635)),2,0,6⟩
/-- Rotation entry 853 in the panel certificates modulo 241. -/
def e241_853 : Entry := ⟨((2770,190,2315),(-1510,2885,1570),(1765,2170,-2290)),2,0,11⟩
/-- Rotation entry 854 in the panel certificates modulo 241. -/
def e241_854 : Entry := ⟨((790,-2030,2885),(-635,-2990,-1930),(3470,-85,-1010)),2,0,78⟩
/-- Rotation entry 855 in the panel certificates modulo 241. -/
def e241_855 : Entry := ⟨((-1010,-3470,-85),(1930,-635,2990),(2885,-790,-2030)),2,0,81⟩
/-- Rotation entry 856 in the panel certificates modulo 241. -/
def e241_856 : Entry := ⟨((3445,910,-610),(-1090,2645,-2210),(110,-2290,-2795)),2,0,95⟩
/-- Rotation entry 857 in the panel certificates modulo 241. -/
def e241_857 : Entry := ⟨((-2470,-2485,-890),(2165,-1210,-2630),(1510,-2330,2315)),2,0,128⟩
/-- Rotation entry 858 in the panel certificates modulo 241. -/
def e241_858 : Entry := ⟨((3470,-790,-635),(-85,2030,-2990),(1010,2885,1930)),2,0,137⟩
/-- Rotation entry 859 in the panel certificates modulo 241. -/
def e241_859 : Entry := ⟨((1210,-2165,2630),(-2330,1510,2315),(2485,2470,890)),2,0,160⟩
/-- Rotation entry 860 in the panel certificates modulo 241. -/
def e241_860 : Entry := ⟨((2690,1070,-2165),(1685,1490,2830),(1730,-3115,610)),2,0,179⟩
/-- Rotation entry 861 in the panel certificates modulo 241. -/
def e241_861 : Entry := ⟨((-875,-2510,2450),(-3490,875,-350),(-350,-2450,-2635)),2,0,181⟩
/-- Rotation entry 862 in the panel certificates modulo 241. -/
def e241_862 : Entry := ⟨((2210,-610,-2795),(2645,-910,2290),(-1090,-3445,-110)),2,0,203⟩
/-- Rotation entry 863 in the panel certificates modulo 241. -/
def e241_863 : Entry := ⟨((3470,890,-485),(-965,3430,-610),(310,715,3530)),2,0,221⟩
/-- Rotation entry 864 in the panel certificates modulo 241. -/
def e241_864 : Entry := ⟨((3432,-999,-540),(351,2568,-2520),(-1080,-2340,-2535)),0,1,36⟩
/-- Rotation entry 865 in the panel certificates modulo 241. -/
def e241_865 : Entry := ⟨((2919,792,-1980),(1980,240,3015),(792,-3519,-240)),0,1,74⟩
/-- Rotation entry 866 in the panel certificates modulo 241. -/
def e241_866 : Entry := ⟨((2745,-2340,240),(2352,2736,-225),(36,-327,-3600)),0,1,103⟩
/-- Rotation entry 867 in the panel certificates modulo 241. -/
def e241_867 : Entry := ⟨((3528,729,-300),(-720,3540,135),(321,-72,3600)),0,1,139⟩
/-- Rotation entry 868 in the panel certificates modulo 241. -/
def e241_868 : Entry := ⟨((2088,-1191,2700),(-2241,1512,2400),(1920,3060,-135)),0,1,145⟩
/-- Rotation entry 869 in the panel certificates modulo 241. -/
def e241_869 : Entry := ⟨((3372,1296,-135),(135,-720,-3540),(1296,-3297,720)),0,1,173⟩
/-- Rotation entry 870 in the panel certificates modulo 241. -/
def e241_870 : Entry := ⟨((-1800,-3135,0),(1881,-1080,-2892),(2508,-1440,2169)),0,2,4⟩
/-- Rotation entry 871 in the panel certificates modulo 241. -/
def e241_871 : Entry := ⟨((2892,0,-2169),(0,3615,0),(-2169,0,-2892)),0,2,0⟩
/-- Rotation entry 872 in the panel certificates modulo 241. -/
def e241_872 : Entry := ⟨((-540,-1260,3345),(-2535,2520,540),(-2520,-2265,-1260)),0,0,33⟩
/-- Rotation entry 873 in the panel certificates modulo 241. -/
def e241_873 : Entry := ⟨((-1080,-2340,-2535),(-2535,2340,-1080),(-2340,-1455,2340)),0,0,36⟩
/-- Rotation entry 874 in the panel certificates modulo 241. -/
def e241_874 : Entry := ⟨((0,-3135,-1800),(-3615,0,0),(0,-1800,3135)),0,0,65⟩
/-- Rotation entry 875 in the panel certificates modulo 241. -/
def e241_875 : Entry := ⟨((-1440,-1380,-3015),(1860,2385,-1980),(2745,-2340,-240)),0,0,157⟩
/-- Rotation entry 876 in the panel certificates modulo 241. -/
def e241_876 : Entry := ⟨((2340,-240,2745),(-2385,-1980,1860),(1380,-3015,-1440)),0,0,183⟩
/-- Rotation entry 877 in the panel certificates modulo 241. -/
def e241_877 : Entry := ⟨((3600,-240,-225),(240,225,3600),(-225,-3600,240)),0,0,240⟩
/-- Rotation entry 878 in the panel certificates modulo 241. -/
def e241_878 : Entry := ⟨((3550,250,635),(-490,3275,1450),(475,1510,-3250)),2,0,34⟩
/-- Rotation entry 879 in the panel certificates modulo 241. -/
def e241_879 : Entry := ⟨((3310,-1010,-1045),(-805,890,-3410),(-1210,-3355,-590)),2,0,109⟩
/-- Rotation entry 880 in the panel certificates modulo 241. -/
def e241_880 : Entry := ⟨((-1925,-2510,-1750),(550,1750,-3115),(3010,-1925,-550)),2,0,123⟩
/-- Rotation entry 881 in the panel certificates modulo 241. -/
def e241_881 : Entry := ⟨((2170,-2510,-1435),(2590,2485,-430),(1285,-770,3290)),2,0,156⟩
/-- Rotation entry 882 in the panel certificates modulo 241. -/
def e241_882 : Entry := ⟨((805,-2390,-2590),(-490,2555,-2510),(3490,910,245)),2,0,196⟩
/-- Rotation entry 883 in the panel certificates modulo 241. -/
def e241_883 : Entry := ⟨((3445,1090,110),(-910,2645,2290),(610,-2210,2795)),2,0,204⟩
/-- Rotation entry 884 in the panel certificates modulo 241. -/
def e241_884 : Entry := ⟨((3430,-965,-610),(890,3470,-485),(715,310,3530)),2,0,214⟩
/-- Rotation entry 885 in the panel certificates modulo 241. -/
def e241_885 : Entry := ⟨((1150,-650,3365),(-1675,2990,1150),(2990,1925,-650)),2,0,228⟩
/-- Rotation entry 886 in the panel certificates modulo 241. -/
def e241_886 : Entry := ⟨((-650,-1925,2990),(-1150,2990,1675),(-3365,-650,-1150)),2,0,232⟩
/-- Rotation entry 887 in the panel certificates modulo 241. -/
def e241_887 : Entry := ⟨((3430,610,965),(-715,3530,310),(890,485,-3470)),2,0,234⟩
/-- Rotation entry 888 in the panel certificates modulo 241. -/
def e241_888 : Entry := ⟨((2165,-1510,2470),(2630,2315,-890),(-1210,2330,2485)),2,0,238⟩
/-- Rotation entry 889 in the panel certificates modulo 241. -/
def e241_889 : Entry := ⟨((-3321,-1428,0),(0,0,3615),(1428,-3321,0)),0,1,4⟩
/-- Rotation entry 890 in the panel certificates modulo 241. -/
def e241_890 : Entry := ⟨((2772,-1704,1575),(2265,2520,-1260),(-504,1953,3000)),0,1,6⟩
/-- Rotation entry 891 in the panel certificates modulo 241. -/
def e241_891 : Entry := ⟨((3000,-1575,1260),(1953,1704,-2520),(-504,-2772,-2265)),0,1,75⟩
/-- Rotation entry 892 in the panel certificates modulo 241. -/
def e241_892 : Entry := ⟨((-3372,-1296,135),(135,-720,-3540),(1296,-3297,720)),0,1,173⟩
/-- Rotation entry 893 in the panel certificates modulo 241. -/
def e241_893 : Entry := ⟨((1881,-1080,-2892),(1800,3135,0),(-2508,1440,-2169)),0,2,4⟩
/-- Rotation entry 894 in the panel certificates modulo 241. -/
def e241_894 : Entry := ⟨((1332,-2700,2001),(-2799,300,2268),(1860,2385,1980)),0,2,103⟩
/-- Rotation entry 895 in the panel certificates modulo 241. -/
def e241_895 : Entry := ⟨((1692,-2535,-1944),(3015,540,1920),(1056,2520,-2367)),0,2,139⟩
/-- Rotation entry 896 in the panel certificates modulo 241. -/
def e241_896 : Entry := ⟨((1728,-540,3129),(-2529,1920,1728),(1920,3015,-540)),0,2,173⟩
/-- Rotation entry 897 in the panel certificates modulo 241. -/
def e241_897 : Entry := ⟨((-2265,-2520,1260),(-2520,1089,-2352),(1260,-2352,-2439)),0,6,6⟩
/-- Rotation entry 898 in the panel certificates modulo 241. -/
def e241_898 : Entry := ⟨((2265,-2520,1260),(2520,1089,-2352),(-1260,-2352,-2439)),0,6,11⟩
/-- Rotation entry 899 in the panel certificates modulo 241. -/
def e241_899 : Entry := ⟨((-300,-2052,2961),(-2385,2340,1380),(-2700,-1839,-1548)),0,6,74⟩
/-- Rotation entry 900 in the panel certificates modulo 241. -/
def e241_900 : Entry := ⟨((3015,540,1920),(1692,-2535,-1944),(-1056,-2520,2367)),0,2,139⟩
/-- Rotation entry 901 in the panel certificates modulo 241. -/
def e241_901 : Entry := ⟨((-2410,-1205,2410),(-482,3374,1205),(2651,-482,2410)),4,1,0⟩
/-- Rotation entry 902 in the panel certificates modulo 241. -/
def e241_902 : Entry := ⟨((-540,-3345,-1260),(-2520,1260,-2265),(2535,540,-2520)),0,0,41⟩
/-- Rotation entry 903 in the panel certificates modulo 241. -/
def e241_903 : Entry := ⟨((3060,-1455,-1260),(-1785,-1260,-2880),(720,3060,-1785)),0,0,223⟩
/-- Rotation entry 904 in the panel certificates modulo 241. -/
def e241_904 : Entry := ⟨((2170,190,2885),(-1765,-2770,1510),(2290,-2315,-1570)),2,0,180⟩
/-- Rotation entry 905 in the panel certificates modulo 241. -/
def e241_905 : Entry := ⟨((3290,-1205,-890),(1490,2410,2245),(155,2410,-2690)),4,0,2⟩
/-- Rotation entry 906 in the panel certificates modulo 241. -/
def e241_906 : Entry := ⟨((890,-3290,-1205),(-2245,-1490,2410),(-2690,155,-2410)),4,0,4⟩
/-- Rotation entry 907 in the panel certificates modulo 241. -/
def e241_907 : Entry := ⟨((3190,-1210,-1195),(-590,1595,-3190),(-1595,-3010,-1210)),4,0,8⟩
/-- Rotation entry 908 in the panel certificates modulo 241. -/
def e241_908 : Entry := ⟨((3310,-1435,230),(-485,-1630,-3190),(-1370,-2890,1685)),4,0,15⟩
/-- Rotation entry 909 in the panel certificates modulo 241. -/
def e241_909 : Entry := ⟨((1210,-3310,-805),(3355,1010,890),(590,1045,-3410)),4,0,18⟩
/-- Rotation entry 910 in the panel certificates modulo 241. -/
def e241_910 : Entry := ⟨((-2165,-2890,170),(-2890,2170,85),(-170,-85,-3610)),4,0,39⟩
/-- Rotation entry 911 in the panel certificates modulo 241. -/
def e241_911 : Entry := ⟨((1195,-3190,-1210),(1210,1595,-3010),(3190,590,1595)),4,0,47⟩
/-- Rotation entry 912 in the panel certificates modulo 241. -/
def e241_912 : Entry := ⟨((-890,-3355,1010),(-3410,590,-1045),(805,-1210,-3310)),4,0,55⟩
/-- Rotation entry 913 in the panel certificates modulo 241. -/
def e241_913 : Entry := ⟨((-2315,-2770,-190),(2290,-1765,-2170),(1570,-1510,2885)),4,0,58⟩
/-- Rotation entry 914 in the panel certificates modulo 241. -/
def e241_914 : Entry := ⟨((3490,875,350),(-350,2450,-2635),(875,-2510,-2450)),4,0,70⟩
/-- Rotation entry 915 in the panel certificates modulo 241. -/
def e241_915 : Entry := ⟨((170,-3365,-1310),(1835,1210,-2870),(3110,-530,1765)),4,0,81⟩
/-- Rotation entry 916 in the panel certificates modulo 241. -/
def e241_916 : Entry := ⟨((1925,550,3010),(-1750,3115,550),(-2510,-1750,1925)),4,0,89⟩
/-- Rotation entry 917 in the panel certificates modulo 241. -/
def e241_917 : Entry := ⟨((490,-3490,-805),(2555,910,-2390),(2510,-245,2590)),4,0,96⟩
/-- Rotation entry 918 in the panel certificates modulo 241. -/
def e241_918 : Entry := ⟨((-530,-1765,3110),(1210,2870,1835),(-3365,1310,170)),4,0,100⟩
/-- Rotation entry 919 in the panel certificates modulo 241. -/
def e241_919 : Entry := ⟨((245,-2510,2590),(-910,-2555,-2390),(-3490,490,805)),4,0,139⟩
/-- Rotation entry 920 in the panel certificates modulo 241. -/
def e241_920 : Entry := ⟨((-2635,-2450,-350),(350,-875,3490),(2450,-2510,-875)),4,0,155⟩
/-- Rotation entry 921 in the panel certificates modulo 241. -/
def e241_921 : Entry := ⟨((170,-1310,-3365),(3110,1765,-530),(1835,-2870,1210)),4,0,160⟩
/-- Rotation entry 922 in the panel certificates modulo 241. -/
def e241_922 : Entry := ⟨((2690,-2330,-635),(-1570,-965,-3110),(1835,2590,-1730)),4,0,171⟩
/-- Rotation entry 923 in the panel certificates modulo 241. -/
def e241_923 : Entry := ⟨((1490,-1850,2725),(3275,1150,-1010),(-350,2885,2150)),4,0,172⟩
/-- Rotation entry 924 in the panel certificates modulo 241. -/
def e241_924 : Entry := ⟨((-1450,-635,3250),(-3275,-250,-1510),(490,-3550,-475)),4,0,179⟩
/-- Rotation entry 925 in the panel certificates modulo 241. -/
def e241_925 : Entry := ⟨((875,-2450,-2510),(350,2635,-2450),(3490,350,875)),4,0,180⟩
/-- Rotation entry 926 in the panel certificates modulo 241. -/
def e241_926 : Entry := ⟨((2690,-890,2245),(-2410,-1205,2410),(155,-3290,-1490)),4,0,190⟩
/-- Rotation entry 927 in the panel certificates modulo 241. -/
def e241_927 : Entry := ⟨((2510,-2555,490),(2590,2390,-805),(245,910,3490)),4,0,194⟩
/-- Rotation entry 928 in the panel certificates modulo 241. -/
def e241_928 : Entry := ⟨((1490,-3290,-155),(-2245,-890,-2690),(-2410,-1205,2410)),4,0,207⟩
/-- Rotation entry 929 in the panel certificates modulo 241. -/
def e241_929 : Entry := ⟨((3365,-650,1150),(650,-1925,-2990),(-1150,-2990,1675)),4,0,211⟩
/-- Rotation entry 930 in the panel certificates modulo 241. -/
def e241_930 : Entry := ⟨((-1210,-2330,2485),(-2630,2315,890),(2165,1510,2470)),4,0,241⟩
/-- Rotation entry 931 in the panel certificates modulo 241. -/
def e241_931 : Entry := ⟨((3024,-1968,225),(1980,3015,-240),(-57,324,3600)),0,1,71⟩
/-- Rotation entry 932 in the panel certificates modulo 241. -/
def e241_932 : Entry := ⟨((3156,1233,-1260),(495,1860,3060),(1692,-2844,1455)),0,1,96⟩
/-- Rotation entry 933 in the panel certificates modulo 241. -/
def e241_933 : Entry := ⟨((-495,-3060,-1860),(-2508,-1044,2385),(2556,-1617,1980)),0,1,163⟩
/-- Rotation entry 934 in the panel certificates modulo 241. -/
def e241_934 : Entry := ⟨((-2001,-2268,1980),(1332,-2799,-1860),(2700,-300,2385)),0,1,194⟩
/-- Rotation entry 935 in the panel certificates modulo 241. -/
def e241_935 : Entry := ⟨((-2268,-2745,-624),(1224,-240,-3393),(2535,-2340,1080)),0,2,36⟩
/-- Rotation entry 936 in the panel certificates modulo 241. -/
def e241_936 : Entry := ⟨((3156,-1260,1233),(-1692,-1455,2844),(495,3060,1860)),0,2,163⟩
/-- Rotation entry 937 in the panel certificates modulo 241. -/
def e241_937 : Entry := ⟨((2241,1920,2088),(-2400,-135,2700),(1512,-3060,1191)),0,2,194⟩
/-- Rotation entry 938 in the panel certificates modulo 241. -/
def e241_938 : Entry := ⟨((-720,-3060,-1785),(3264,135,-1548),(1377,-1920,2736)),0,2,221⟩
/-- Rotation entry 939 in the panel certificates modulo 241. -/
def e241_939 : Entry := ⟨((-351,-3432,1080),(-2520,-540,-2535),(2568,-999,-2340)),0,4,8⟩
/-- Rotation entry 940 in the panel certificates modulo 241. -/
def e241_940 : Entry := ⟨((-2340,-1455,2340),(-657,3276,1380),(2676,-468,2385)),0,4,36⟩
/-- Rotation entry 941 in the panel certificates modulo 241. -/
def e241_941 : Entry := ⟨((72,-321,3600),(-729,-3528,-300),(3540,-720,-135)),0,4,96⟩
/-- Rotation entry 942 in the panel certificates modulo 241. -/
def e241_942 : Entry := ⟨((-240,-1980,-3015),(792,2919,-1980),(3519,-792,240)),0,4,109⟩
/-- Rotation entry 943 in the panel certificates modulo 241. -/
def e241_943 : Entry := ⟨((-2961,-2052,-300),(1548,-1839,-2700),(1380,-2340,2385)),0,4,119⟩
/-- Rotation entry 944 in the panel certificates modulo 241. -/
def e241_944 : Entry := ⟨((3393,-624,-1080),(-240,2745,-2340),(-1224,-2268,-2535)),0,4,120⟩
/-- Rotation entry 945 in the panel certificates modulo 241. -/
def e241_945 : Entry := ⟨((-1860,-495,3060),(1233,3156,1260),(2844,-1692,1455)),0,4,139⟩
/-- Rotation entry 946 in the panel certificates modulo 241. -/
def e241_946 : Entry := ⟨((1728,-2529,-1920),(-3129,-1728,-540),(-540,1920,-3015)),0,4,163⟩
/-- Rotation entry 947 in the panel certificates modulo 241. -/
def e241_947 : Entry := ⟨((-159,-288,3600),(-3600,300,-135),(-288,-3591,-300)),0,4,192⟩
/-- Rotation entry 948 in the panel certificates modulo 241. -/
def e241_948 : Entry := ⟨((1839,-2052,-2340),(1548,2961,-1380),(-2700,300,-2385)),0,4,194⟩
/-- Rotation entry 949 in the panel certificates modulo 241. -/
def e241_949 : Entry := ⟨((300,-2700,2385),(-2268,-2001,-1980),(2799,-1332,-1860)),0,4,203⟩
/-- Rotation entry 950 in the panel certificates modulo 241. -/
def e241_950 : Entry := ⟨((408,-3519,720),(-1881,408,3060),(3060,720,1785)),0,4,214⟩
/-- Rotation entry 951 in the panel certificates modulo 241. -/
def e241_951 : Entry := ⟨((3060,-1455,1260),(-996,828,3375),(-1647,-3204,300)),0,4,221⟩
/-- Rotation entry 952 in the panel certificates modulo 241. -/
def e241_952 : Entry := ⟨((3600,225,240),(36,2352,-2745),(-327,2736,2340)),0,4,237⟩
/-- Rotation entry 953 in the panel certificates modulo 241. -/
def e241_953 : Entry := ⟨((225,-3600,240),(-2352,36,2745),(-2736,-327,-2340)),0,4,241⟩
/-- Rotation entry 954 in the panel certificates modulo 241. -/
def e241_954 : Entry := ⟨((3135,-1800,0),(1080,1881,2892),(-1440,-2508,2169)),0,6,4⟩
/-- Rotation entry 955 in the panel certificates modulo 241. -/
def e241_955 : Entry := ⟨((1440,-3156,-1017),(3240,1575,-300),(-705,792,-3456)),0,6,81⟩
/-- Rotation entry 956 in the panel certificates modulo 241. -/
def e241_956 : Entry := ⟨((-540,-3015,1920),(2520,1056,2367),(-2535,1692,1944)),0,6,96⟩
/-- Rotation entry 957 in the panel certificates modulo 241. -/
def e241_957 : Entry := ⟨((310,715,3530),(-3355,1346,22),(-1310,-3278,779)),2,6,221⟩
/-- Rotation entry 958 in the panel certificates modulo 241. -/
def e241_958 : Entry := ⟨((300,1260,3375),(1575,3000,-1260),(3240,-1575,300)),0,0,76⟩
/-- Rotation entry 959 in the panel certificates modulo 241. -/
def e241_959 : Entry := ⟨((2700,-2385,-300),(-2400,-2700,-135),(135,-300,3600)),0,0,190⟩
/-- Rotation entry 960 in the panel certificates modulo 241. -/
def e241_960 : Entry := ⟨((-550,-3115,1750),(-3010,-550,-1925),(1925,-1750,-2510)),2,0,140⟩
/-- Rotation entry 961 in the panel certificates modulo 241. -/
def e241_961 : Entry := ⟨((1210,-3310,-805),(3355,1010,890),(-590,-1045,3410)),4,0,18⟩
/-- Rotation entry 962 in the panel certificates modulo 241. -/
def e241_962 : Entry := ⟨((-910,-245,3490),(-2555,2510,-490),(-2390,-2590,-805)),4,0,203⟩
/-- Rotation entry 963 in the panel certificates modulo 241. -/
def e241_963 : Entry := ⟨((2165,1510,2470),(-2630,2315,890),(-1210,-2330,2485)),4,0,241⟩
/-- Rotation entry 964 in the panel certificates modulo 241. -/
def e241_964 : Entry := ⟨((2961,-2052,300),(1548,1839,-2700),(-1380,-2340,-2385)),0,1,144⟩
/-- Rotation entry 965 in the panel certificates modulo 241. -/
def e241_965 : Entry := ⟨((2745,-1440,1860),(1212,-1584,-3015),(-2016,-2913,720)),0,1,155⟩
/-- Rotation entry 966 in the panel certificates modulo 241. -/
def e241_966 : Entry := ⟨((2241,1512,2400),(-2088,-1191,2700),(1920,-3060,135)),0,4,140⟩
/-- Rotation entry 967 in the panel certificates modulo 241. -/
def e241_967 : Entry := ⟨((540,-1920,3015),(3129,1728,540),(1728,-2529,-1920)),0,4,163⟩
/-- Rotation entry 968 in the panel certificates modulo 241. -/
def e241_968 : Entry := ⟨((-468,-3276,1455),(-2676,-657,-2340),(-2385,1380,2340)),0,4,181⟩
/-- Rotation entry 969 in the panel certificates modulo 241. -/
def e241_969 : Entry := ⟨((-240,-3015,-1980),(225,1968,-3024),(-3600,324,-57)),0,6,155⟩
/-- Rotation entry 970 in the panel certificates modulo 241. -/
def e241_970 : Entry := ⟨((-1570,-3067,-1094),(1835,170,-3110),(2690,-1906,1483)),2,6,163⟩
/-- Rotation entry 971 in the panel certificates modulo 241. -/
def e241_971 : Entry := ⟨((3135,0,-1800),(-1800,0,-3135),(0,-3615,0)),0,0,3⟩
/-- Rotation entry 972 in the panel certificates modulo 241. -/
def e241_972 : Entry := ⟨((540,-1260,3345),(2535,2520,540),(2520,-2265,-1260)),0,0,48⟩
/-- Rotation entry 973 in the panel certificates modulo 241. -/
def e241_973 : Entry := ⟨((1860,-1440,2745),(2385,-1380,-2340),(-1980,-3015,-240)),0,0,181⟩
/-- Rotation entry 974 in the panel certificates modulo 241. -/
def e241_974 : Entry := ⟨((-1435,-2890,1630),(-3310,1370,-485),(230,1685,3190)),2,0,162⟩
/-- Rotation entry 975 in the panel certificates modulo 241. -/
def e241_975 : Entry := ⟨((-635,-3470,-790),(-1930,1010,-2885),(-2990,85,2030)),2,0,168⟩
/-- Rotation entry 976 in the panel certificates modulo 241. -/
def e241_976 : Entry := ⟨((2290,-2645,-910),(-2795,-2210,-610),(-110,1090,-3445)),2,0,202⟩
/-- Rotation entry 977 in the panel certificates modulo 241. -/
def e241_977 : Entry := ⟨((-1090,-3445,-110),(2210,-610,-2795),(-2645,910,-2290)),2,0,203⟩
/-- Rotation entry 978 in the panel certificates modulo 241. -/
def e241_978 : Entry := ⟨((2590,-2390,-805),(-245,910,-3490),(-2510,-2555,-490)),2,0,209⟩
/-- Rotation entry 979 in the panel certificates modulo 241. -/
def e241_979 : Entry := ⟨((-650,-3365,-1150),(1925,650,-2990),(2990,-1150,1675)),2,0,223⟩
/-- Rotation entry 980 in the panel certificates modulo 241. -/
def e241_980 : Entry := ⟨((-1490,-2410,-2245),(155,2410,-2690),(3290,-1205,-890)),4,0,2⟩
/-- Rotation entry 981 in the panel certificates modulo 241. -/
def e241_981 : Entry := ⟨((-2410,-1490,2245),(-2410,-155,-2690),(1205,-3290,-890)),4,0,66⟩
/-- Rotation entry 982 in the panel certificates modulo 241. -/
def e241_982 : Entry := ⟨((-3355,-590,1210),(1010,1045,3310),(890,-3410,805)),4,0,71⟩
/-- Rotation entry 983 in the panel certificates modulo 241. -/
def e241_983 : Entry := ⟨((230,-1685,3190),(-1435,2890,1630),(-3310,-1370,-485)),4,0,76⟩
/-- Rotation entry 984 in the panel certificates modulo 241. -/
def e241_984 : Entry := ⟨((2165,-2690,-1070),(-2830,-1685,-1490),(610,1730,-3115)),4,0,125⟩
/-- Rotation entry 985 in the panel certificates modulo 241. -/
def e241_985 : Entry := ⟨((3115,-610,1730),(1490,2830,-1685),(1070,-2165,-2690)),4,0,156⟩
/-- Rotation entry 986 in the panel certificates modulo 241. -/
def e241_986 : Entry := ⟨((-1090,-2690,2155),(-3355,310,-1310),(-790,2395,2590)),4,0,191⟩
/-- Rotation entry 987 in the panel certificates modulo 241. -/
def e241_987 : Entry := ⟨((2690,310,2395),(2155,1310,-2590),(1090,-3355,-790)),4,0,220⟩
/-- Rotation entry 988 in the panel certificates modulo 241. -/
def e241_988 : Entry := ⟨((2155,-2590,1310),(2690,2395,310),(1090,-790,-3355)),4,0,223⟩
/-- Rotation entry 989 in the panel certificates modulo 241. -/
def e241_989 : Entry := ⟨((-1800,0,3135),(-2508,-2169,-1440),(1881,-2892,1080)),0,1,2⟩
/-- Rotation entry 990 in the panel certificates modulo 241. -/
def e241_990 : Entry := ⟨((2676,-657,2340),(-468,3276,1455),(2385,1380,-2340)),0,1,70⟩
/-- Rotation entry 991 in the panel certificates modulo 241. -/
def e241_991 : Entry := ⟨((-2412,-2016,-1785),(-2184,63,2880),(1575,-3000,1260)),0,1,81⟩
/-- Rotation entry 992 in the panel certificates modulo 241. -/
def e241_992 : Entry := ⟨((720,-3540,-135),(-321,72,-3600),(-3528,-729,300)),0,1,139⟩
/-- Rotation entry 993 in the panel certificates modulo 241. -/
def e241_993 : Entry := ⟨((2736,-2352,225),(-327,-36,3600),(2340,2745,240)),0,1,179⟩
/-- Rotation entry 994 in the panel certificates modulo 241. -/
def e241_994 : Entry := ⟨((1728,-1671,2700),(-2079,1728,2400),(2400,2700,135)),0,1,190⟩
/-- Rotation entry 995 in the panel certificates modulo 241. -/
def e241_995 : Entry := ⟨((-2241,-2088,1920),(-2400,2700,135),(-1512,-1191,-3060)),0,1,191⟩
/-- Rotation entry 996 in the panel certificates modulo 241. -/
def e241_996 : Entry := ⟨((1332,-2799,-1860),(-2700,300,-2385),(-2001,-2268,1980)),0,1,194⟩
/-- Rotation entry 997 in the panel certificates modulo 241. -/
def e241_997 : Entry := ⟨((3600,300,135),(-159,288,3600),(288,-3591,300)),0,1,207⟩
/-- Rotation entry 998 in the panel certificates modulo 241. -/
def e241_998 : Entry := ⟨((-2052,-2340,1839),(-2961,1380,-1548),(-300,2385,2700)),0,2,207⟩
/-- Rotation entry 999 in the panel certificates modulo 241. -/
def e241_999 : Entry := ⟨((2412,-2016,-1785),(2184,63,2880),(-1575,-3000,1260)),0,4,76⟩
/-- Rotation entry 1000 in the panel certificates modulo 241. -/
def e241_1000 : Entry := ⟨((-2772,-504,2265),(-1704,-1953,-2520),(1575,-3000,1260)),0,4,81⟩
/-- Rotation entry 1001 in the panel certificates modulo 241. -/
def e241_1001 : Entry := ⟨((3540,-720,-135),(-72,321,-3600),(-729,-3528,-300)),0,4,96⟩
/-- Rotation entry 1002 in the panel certificates modulo 241. -/
def e241_1002 : Entry := ⟨((-516,-3537,-540),(-3375,300,1260),(1188,-684,3345)),0,4,131⟩
/-- Rotation entry 1003 in the panel certificates modulo 241. -/
def e241_1003 : Entry := ⟨((1440,-2745,1860),(-2913,-2016,-720),(-1584,1212,3015)),0,4,144⟩
/-- Rotation entry 1004 in the panel certificates modulo 241. -/
def e241_1004 : Entry := ⟨((-540,495,3540),(3564,348,495),(273,-3564,540)),0,4,145⟩
/-- Rotation entry 1005 in the panel certificates modulo 241. -/
def e241_1005 : Entry := ⟨((-2340,-1380,2385),(1839,1548,2700),(2052,-2961,300)),0,4,155⟩
/-- Rotation entry 1006 in the panel certificates modulo 241. -/
def e241_1006 : Entry := ⟨((2367,-1056,2520),(1920,3015,-540),(1944,-1692,-2535)),0,4,173⟩
/-- Rotation entry 1007 in the panel certificates modulo 241. -/
def e241_1007 : Entry := ⟨((1380,-1440,3015),(3312,159,-1440),(-441,-3312,-1380)),0,4,179⟩
/-- Rotation entry 1008 in the panel certificates modulo 241. -/
def e241_1008 : Entry := ⟨((2241,-2088,1920),(2400,2700,135),(1512,-1191,-3060)),0,4,190⟩
/-- Rotation entry 1009 in the panel certificates modulo 241. -/
def e241_1009 : Entry := ⟨((2400,-2700,-135),(-2079,-1728,-2400),(-1728,-1671,2700)),0,4,191⟩
/-- Rotation entry 1010 in the panel certificates modulo 241. -/
def e241_1010 : Entry := ⟨((3591,-288,300),(300,3600,-135),(288,-159,-3600)),0,4,202⟩
/-- Rotation entry 1011 in the panel certificates modulo 241. -/
def e241_1011 : Entry := ⟨((2001,-2268,-1980),(-2700,-300,-2385),(1332,2799,-1860)),0,4,209⟩
/-- Rotation entry 1012 in the panel certificates modulo 241. -/
def e241_1012 : Entry := ⟨((-3345,-1332,-324),(540,-495,-3540),(1260,-3324,657)),0,6,145⟩
/-- Rotation entry 1013 in the panel certificates modulo 241. -/
def e241_1013 : Entry := ⟨((1440,1584,2913),(-2745,-1212,2016),(1860,-3015,720)),0,6,168⟩
/-- Rotation entry 1014 in the panel certificates modulo 241. -/
def e241_1014 : Entry := ⟨((-2340,-2745,-240),(-1080,624,3393),(2535,-2268,1224)),0,6,179⟩
/-- Rotation entry 1015 in the panel certificates modulo 241. -/
def e241_1015 : Entry := ⟨((720,-321,3528),(135,3600,300),(3540,-72,-729)),0,6,194⟩
/-- Rotation entry 1016 in the panel certificates modulo 241. -/
def e241_1016 : Entry := ⟨((-135,-2700,2400),(-1920,2088,2241),(-3060,-1191,-1512)),0,6,206⟩
/-- Rotation entry 1017 in the panel certificates modulo 241. -/
def e241_1017 : Entry := ⟨((135,-2700,2400),(1920,2088,2241),(3060,-1191,-1512)),0,6,207⟩
/-- Rotation entry 1018 in the panel certificates modulo 241. -/
def e241_1018 : Entry := ⟨((1850,-2725,-1490),(-2998,-1114,-1685),(811,2098,-2830)),2,1,96⟩
/-- Rotation entry 1019 in the panel certificates modulo 241. -/
def e241_1019 : Entry := ⟨((2101,-2882,590),(-2630,-2165,-1210),(1318,274,-3355)),2,1,100⟩
/-- Rotation entry 1020 in the panel certificates modulo 241. -/
def e241_1020 : Entry := ⟨((1094,155,3442),(-3445,110,1090),(-58,-3610,181)),2,2,191⟩
/-- Rotation entry 1021 in the panel certificates modulo 241. -/
def e241_1021 : Entry := ⟨((434,-1387,3310),(-430,3290,1435),(3563,566,-230)),2,4,27⟩
/-- Rotation entry 1022 in the panel certificates modulo 241. -/
def e241_1022 : Entry := ⟨((-38,-266,3605),(-2170,2885,190),(-2891,-2162,-190)),2,4,71⟩
/-- Rotation entry 1023 in the panel certificates modulo 241. -/
def e241_1023 : Entry := ⟨((3493,826,-430),(-274,2507,2590),(890,-2470,2485)),2,4,100⟩
/-- Rotation entry 1024 in the panel certificates modulo 241. -/
def e241_1024 : Entry := ⟨((1285,-3374,182),(-3290,-1205,890),(-770,-482,-3499)),2,6,2⟩
/-- Rotation entry 1025 in the panel certificates modulo 241. -/
def e241_1025 : Entry := ⟨((3478,-454,875),(379,3578,350),(-910,-245,3490)),4,4,203⟩
/-- Rotation entry 1026 in the panel certificates modulo 241. -/
def e241_1026 : Entry := ⟨((-2395,-2690,310),(922,-421,3470),(2546,-2378,-965)),4,4,214⟩
/-- Rotation entry 1027 in the panel certificates modulo 241. -/
def e241_1027 : Entry := ⟨((2630,-890,-2315),(1006,3467,-190),(2267,-506,2770)),4,4,237⟩
/-- Rotation entry 1028 in the panel certificates modulo 241. -/
def e241_1028 : Entry := ⟨((890,-2485,2470),(-2315,-2330,-1510),(-2630,1210,2165)),2,0,82⟩
/-- Rotation entry 1029 in the panel certificates modulo 241. -/
def e241_1029 : Entry := ⟨((2241,-1512,-2400),(2088,-1191,2700),(-1920,-3060,135)),0,1,145⟩
/-- Rotation entry 1030 in the panel certificates modulo 241. -/
def e241_1030 : Entry := ⟨((540,1260,3345),(-3537,-300,684),(516,-3375,1188)),0,2,34⟩
/-- Rotation entry 1031 in the panel certificates modulo 241. -/
def e241_1031 : Entry := ⟨((-1056,-1692,3015),(-2367,-1944,-1920),(2520,-2535,-540)),0,4,6⟩
/-- Rotation entry 1032 in the panel certificates modulo 241. -/
def e241_1032 : Entry := ⟨((-2520,-2265,1260),(1953,-504,3000),(1704,-2772,-1575)),0,4,34⟩
/-- Rotation entry 1033 in the panel certificates modulo 241. -/
def e241_1033 : Entry := ⟨((-2016,-2412,1785),(-3000,1575,-1260),(63,-2184,-2880)),0,4,75⟩
/-- Rotation entry 1034 in the panel certificates modulo 241. -/
def e241_1034 : Entry := ⟨((2880,-1785,-1260),(-1785,-720,-3060),(1260,3060,-1455)),0,0,218⟩
/-- Rotation entry 1035 in the panel certificates modulo 241. -/
def e241_1035 : Entry := ⟨((-1510,-475,3250),(3275,-490,1450),(-250,-3550,-635)),2,0,6⟩
/-- Rotation entry 1036 in the panel certificates modulo 241. -/
def e241_1036 : Entry := ⟨((2410,-2690,155),(-1205,-890,3290),(2410,2245,1490)),2,0,66⟩
/-- Rotation entry 1037 in the panel certificates modulo 241. -/
def e241_1037 : Entry := ⟨((-2590,-2485,430),(-1285,770,-3290),(-2170,2510,1435)),2,0,156⟩
/-- Rotation entry 1038 in the panel certificates modulo 241. -/
def e241_1038 : Entry := ⟨((910,-2645,-2290),(3445,1090,110),(-610,2210,-2795)),2,0,204⟩
/-- Rotation entry 1039 in the panel certificates modulo 241. -/
def e241_1039 : Entry := ⟨((3530,-715,310),(485,890,-3470),(-610,-3430,-965)),2,0,215⟩
/-- Rotation entry 1040 in the panel certificates modulo 241. -/
def e241_1040 : Entry := ⟨((-1925,-2990,650),(-2990,1675,-1150),(-650,1150,3365)),2,0,217⟩
/-- Rotation entry 1041 in the panel certificates modulo 241. -/
def e241_1041 : Entry := ⟨((2016,-2412,1785),(3000,1575,-1260),(63,2184,2880)),0,1,82⟩
/-- Rotation entry 1042 in the panel certificates modulo 241. -/
def e241_1042 : Entry := ⟨((-3264,-1377,720),(135,-1920,-3060),(1548,-2736,1785)),0,1,88⟩
/-- Rotation entry 1043 in the panel certificates modulo 241. -/
def e241_1043 : Entry := ⟨((3591,288,-300),(-288,-159,-3600),(300,-3600,135)),0,1,199⟩
/-- Rotation entry 1044 in the panel certificates modulo 241. -/
def e241_1044 : Entry := ⟨((-1644,-1080,3033),(-2808,-1185,-1944),(1575,-3240,-300)),0,2,82⟩
/-- Rotation entry 1045 in the panel certificates modulo 241. -/
def e241_1045 : Entry := ⟨((-657,-1260,3324),(-3540,540,-495),(-324,-3345,-1332)),0,2,88⟩
/-- Rotation entry 1046 in the panel certificates modulo 241. -/
def e241_1046 : Entry := ⟨((1671,-2700,1728),(-2700,-135,2400),(1728,2400,2079)),0,2,199⟩
/-- Rotation entry 1047 in the panel certificates modulo 241. -/
def e241_1047 : Entry := ⟨((2913,-1584,-1440),(720,3015,-1860),(2016,1212,2745)),0,4,88⟩
/-- Rotation entry 1048 in the panel certificates modulo 241. -/
def e241_1048 : Entry := ⟨((-540,-1260,-3345),(3540,-657,-324),(-495,-3324,1332)),0,6,34⟩
/-- Rotation entry 1049 in the panel certificates modulo 241. -/
def e241_1049 : Entry := ⟨((-2170,-2635,-1190),(-2822,2254,155),(629,1022,-3410)),2,1,241⟩
/-- Rotation entry 1050 in the panel certificates modulo 241. -/
def e241_1050 : Entry := ⟨((3542,155,706),(-430,3290,1435),(-581,-1490,3242)),2,2,27⟩
/-- Rotation entry 1051 in the panel certificates modulo 241. -/
def e241_1051 : Entry := ⟨((1440,-3135,1080),(705,1440,3240),(3240,1080,-1185)),0,0,19⟩
/-- Rotation entry 1052 in the panel certificates modulo 241. -/
def e241_1052 : Entry := ⟨((1440,705,3240),(1080,3240,-1185),(-3135,1440,1080)),0,0,49⟩
/-- Rotation entry 1053 in the panel certificates modulo 241. -/
def e241_1053 : Entry := ⟨((1920,-3015,540),(-3060,-1860,495),(-135,-720,-3540)),0,0,176⟩
/-- Rotation entry 1054 in the panel certificates modulo 241. -/
def e241_1054 : Entry := ⟨((-1490,-3275,350),(-1850,1150,2885),(-2725,1010,-2150)),2,0,53⟩
/-- Rotation entry 1055 in the panel certificates modulo 241. -/
def e241_1055 : Entry := ⟨((2725,-2150,1010),(-1850,-2885,-1150),(1490,350,-3275)),2,0,55⟩
/-- Rotation entry 1056 in the panel certificates modulo 241. -/
def e241_1056 : Entry := ⟨((3010,-1595,-1210),(1210,3190,-1195),(1595,590,3190)),2,0,63⟩
/-- Rotation entry 1057 in the panel certificates modulo 241. -/
def e241_1057 : Entry := ⟨((2315,-2770,190),(1570,1510,2885),(2290,1765,-2170)),2,0,64⟩
/-- Rotation entry 1058 in the panel certificates modulo 241. -/
def e241_1058 : Entry := ⟨((2630,2165,1210),(2315,-1510,-2330),(890,-2470,2485)),2,0,100⟩
/-- Rotation entry 1059 in the panel certificates modulo 241. -/
def e241_1059 : Entry := ⟨((1285,-2590,-2170),(770,2485,-2510),(3290,430,1435)),4,0,53⟩
/-- Rotation entry 1060 in the panel certificates modulo 241. -/
def e241_1060 : Entry := ⟨((85,-3610,170),(-2170,85,2890),(-2890,-170,-2165)),4,0,63⟩
/-- Rotation entry 1061 in the panel certificates modulo 241. -/
def e241_1061 : Entry := ⟨((635,250,3550),(3250,-1510,-475),(-1450,-3275,490)),4,0,64⟩
/-- Rotation entry 1062 in the panel certificates modulo 241. -/
def e241_1062 : Entry := ⟨((-910,-245,3490),(-2555,2510,-490),(2390,2590,805)),4,0,203⟩
/-- Rotation entry 1063 in the panel certificates modulo 241. -/
def e241_1063 : Entry := ⟨((-790,1090,3355),(-2395,-2690,310),(2590,-2155,1310)),4,0,214⟩
/-- Rotation entry 1064 in the panel certificates modulo 241. -/
def e241_1064 : Entry := ⟨((-2556,-1980,1617),(-2508,2385,-1044),(495,1860,3060)),0,2,96⟩
/-- Rotation entry 1065 in the panel certificates modulo 241. -/
def e241_1065 : Entry := ⟨((1575,-3000,-1260),(-2772,-504,-2265),(-1704,-1953,2520)),0,4,162⟩
/-- Rotation entry 1066 in the panel certificates modulo 241. -/
def e241_1066 : Entry := ⟨((3135,0,1800),(-1440,2169,2508),(1080,2892,-1881)),0,6,2⟩
/-- Rotation entry 1067 in the panel certificates modulo 241. -/
def e241_1067 : Entry := ⟨((240,-2745,2340),(1980,-1860,-2385),(-3015,-1440,-1380)),0,0,120⟩
/-- Rotation entry 1068 in the panel certificates modulo 241. -/
def e241_1068 : Entry := ⟨((-805,1210,3310),(3410,-590,1045),(-890,-3355,1010)),4,0,55⟩
/-- Rotation entry 1069 in the panel certificates modulo 241. -/
def e241_1069 : Entry := ⟨((-2410,-1205,2410),(-1490,3290,155),(-2245,-890,-2690)),4,0,207⟩
/-- Rotation entry 1070 in the panel certificates modulo 241. -/
def e241_1070 : Entry := ⟨((-2700,-2385,-300),(2400,-2700,-135),(-135,-300,3600)),0,0,191⟩
/-- Rotation entry 1071 in the panel certificates modulo 241. -/
def e241_1071 : Entry := ⟨((-1765,-1510,2770),(-2290,-1570,-2315),(-2170,2885,190)),2,0,71⟩
/-- Rotation entry 1072 in the panel certificates modulo 241. -/
def e241_1072 : Entry := ⟨((0,-3615,0),(3588,0,-441),(441,0,3588)),0,2,2⟩
/-- Rotation entry 1073 in the panel certificates modulo 241. -/
def e241_1073 : Entry := ⟨((-2169,1440,2508),(2892,1080,1881),(0,-3135,1800)),0,2,66⟩
/-- Rotation entry 1074 in the panel certificates modulo 241. -/
def e241_1074 : Entry := ⟨((-300,-3375,1260),(1575,-1260,-3000),(-3240,-300,-1575)),0,0,80⟩
/-- Rotation entry 1075 in the panel certificates modulo 241. -/
def e241_1075 : Entry := ⟨((3600,-225,-240),(-225,240,-3600),(-240,-3600,-225)),0,0,236⟩
/-- Rotation entry 1076 in the panel certificates modulo 241. -/
def e241_1076 : Entry := ⟨((-890,-1205,3290),(-2690,2410,155),(2245,2410,1490)),2,0,3⟩
/-- Rotation entry 1077 in the panel certificates modulo 241. -/
def e241_1077 : Entry := ⟨((2510,-2485,-770),(2170,2590,-1285),(1435,430,3290)),2,0,23⟩
/-- Rotation entry 1078 in the panel certificates modulo 241. -/
def e241_1078 : Entry := ⟨((-3275,-1490,350),(-1010,2725,2150),(1150,-1850,2885)),2,0,30⟩
/-- Rotation entry 1079 in the panel certificates modulo 241. -/
def e241_1079 : Entry := ⟨((2485,-2510,770),(-430,-1435,-3290),(-2590,-2170,1285)),2,0,32⟩
/-- Rotation entry 1080 in the panel certificates modulo 241. -/
def e241_1080 : Entry := ⟨((-1435,230,3310),(2890,-1685,1370),(-1630,-3190,-485)),2,0,44⟩
/-- Rotation entry 1081 in the panel certificates modulo 241. -/
def e241_1081 : Entry := ⟨((-1750,-2635,1750),(490,1750,3125),(-3125,1750,-490)),2,0,46⟩
/-- Rotation entry 1082 in the panel certificates modulo 241. -/
def e241_1082 : Entry := ⟨((1730,-610,3115),(2690,2165,-1070),(1685,-2830,-1490)),2,0,69⟩
/-- Rotation entry 1083 in the panel certificates modulo 241. -/
def e241_1083 : Entry := ⟨((2830,-1490,1685),(-610,-3115,-1730),(-2165,-1070,2690)),2,0,120⟩
/-- Rotation entry 1084 in the panel certificates modulo 241. -/
def e241_1084 : Entry := ⟨((590,-1210,3355),(3410,-805,-890),(-1045,-3310,-1010)),2,0,141⟩
/-- Rotation entry 1085 in the panel certificates modulo 241. -/
def e241_1085 : Entry := ⟨((1925,-550,3010),(1750,3115,-550),(2510,-1750,-1925)),2,0,178⟩
/-- Rotation entry 1086 in the panel certificates modulo 241. -/
def e241_1086 : Entry := ⟨((-2410,-2410,-1205),(-2690,2245,890),(-155,-1490,3290)),2,0,187⟩
/-- Rotation entry 1087 in the panel certificates modulo 241. -/
def e241_1087 : Entry := ⟨((-310,1310,3355),(2395,2590,-790),(2690,-2155,1090)),2,0,199⟩
/-- Rotation entry 1088 in the panel certificates modulo 241. -/
def e241_1088 : Entry := ⟨((2245,-2410,1490),(-890,1205,3290),(2690,2410,-155)),4,0,3⟩
/-- Rotation entry 1089 in the panel certificates modulo 241. -/
def e241_1089 : Entry := ⟨((-2590,-2330,-965),(1730,-635,-3110),(1835,-2690,1570)),4,0,30⟩
/-- Rotation entry 1090 in the panel certificates modulo 241. -/
def e241_1090 : Entry := ⟨((-5,-3610,-190),(-190,190,-3605),(3610,5,-190)),4,0,44⟩
/-- Rotation entry 1091 in the panel certificates modulo 241. -/
def e241_1091 : Entry := ⟨((1190,-3410,-155),(-3410,-1195,110),(-155,110,-3610)),4,0,117⟩
/-- Rotation entry 1092 in the panel certificates modulo 241. -/
def e241_1092 : Entry := ⟨((-3250,-635,1450),(-475,3550,490),(1510,-250,3275)),4,0,120⟩
/-- Rotation entry 1093 in the panel certificates modulo 241. -/
def e241_1093 : Entry := ⟨((790,635,3470),(2885,1930,-1010),(2030,-2990,85)),4,0,178⟩
/-- Rotation entry 1094 in the panel certificates modulo 241. -/
def e241_1094 : Entry := ⟨((-490,-2555,-2510),(-3490,910,-245),(-805,-2390,2590)),4,0,199⟩
/-- Rotation entry 1095 in the panel certificates modulo 241. -/
def e241_1095 : Entry := ⟨((-790,1090,3355),(2395,2690,-310),(2590,-2155,1310)),4,0,214⟩
/-- Rotation entry 1096 in the panel certificates modulo 241. -/
def e241_1096 : Entry := ⟨((3470,-485,-890),(965,610,3430),(-310,-3530,715)),4,0,217⟩
/-- Rotation entry 1097 in the panel certificates modulo 241. -/
def e241_1097 : Entry := ⟨((2340,-2535,-1080),(-999,540,-3432),(-2568,-2520,351)),0,2,14⟩
/-- Rotation entry 1098 in the panel certificates modulo 241. -/
def e241_1098 : Entry := ⟨((-1080,-1440,3135),(-3303,1380,-504),(996,3015,1728)),0,2,25⟩
/-- Rotation entry 1099 in the panel certificates modulo 241. -/
def e241_1099 : Entry := ⟨((2520,-2265,1260),(2352,1260,-2439),(-1089,-2520,-2352)),0,2,47⟩
/-- Rotation entry 1100 in the panel certificates modulo 241. -/
def e241_1100 : Entry := ⟨((-3204,-1455,828),(-1647,3060,-996),(300,1260,3375)),0,2,76⟩
/-- Rotation entry 1101 in the panel certificates modulo 241. -/
def e241_1101 : Entry := ⟨((996,-1080,3303),(1728,3135,504),(3015,-1440,-1380)),0,2,117⟩
/-- Rotation entry 1102 in the panel certificates modulo 241. -/
def e241_1102 : Entry := ⟨((1044,-2385,-2508),(-3060,-1860,495),(1617,-1980,2556)),0,2,176⟩
/-- Rotation entry 1103 in the panel certificates modulo 241. -/
def e241_1103 : Entry := ⟨((-2241,-1920,-2088),(-2400,-135,2700),(1512,-3060,1191)),0,2,194⟩
/-- Rotation entry 1104 in the panel certificates modulo 241. -/
def e241_1104 : Entry := ⟨((-1455,-2340,2340),(468,2385,2676),(-3276,1380,-657)),0,3,14⟩
/-- Rotation entry 1105 in the panel certificates modulo 241. -/
def e241_1105 : Entry := ⟨((153,-1860,3096),(-1596,2745,1728),(-3240,-1440,-705)),0,3,27⟩
/-- Rotation entry 1106 in the panel certificates modulo 241. -/
def e241_1106 : Entry := ⟨((1080,-1440,3135),(-3303,-1380,504),(-996,3015,1728)),0,3,32⟩
/-- Rotation entry 1107 in the panel certificates modulo 241. -/
def e241_1107 : Entry := ⟨((-3393,-240,1224),(624,2745,2268),(1080,-2340,2535)),0,3,46⟩
/-- Rotation entry 1108 in the panel certificates modulo 241. -/
def e241_1108 : Entry := ⟨((-327,-3600,36),(2340,-240,-2745),(2736,-225,2352)),0,3,69⟩
/-- Rotation entry 1109 in the panel certificates modulo 241. -/
def e241_1109 : Entry := ⟨((153,-3240,1596),(-3096,705,1728),(-1860,-1440,-2745)),0,3,70⟩
/-- Rotation entry 1110 in the panel certificates modulo 241. -/
def e241_1110 : Entry := ⟨((1860,-3015,720),(2151,1860,2232),(-2232,-720,2751)),0,3,168⟩
/-- Rotation entry 1111 in the panel certificates modulo 241. -/
def e241_1111 : Entry := ⟨((720,-1860,3015),(-2913,1440,1584),(2016,2745,1212)),0,3,171⟩
/-- Rotation entry 1112 in the panel certificates modulo 241. -/
def e241_1112 : Entry := ⟨((-1728,-540,3129),(-1920,3015,-540),(2529,1920,1728)),0,3,176⟩
/-- Rotation entry 1113 in the panel certificates modulo 241. -/
def e241_1113 : Entry := ⟨((2241,-1920,-2088),(2400,-135,2700),(-1512,-3060,1191)),0,3,187⟩
/-- Rotation entry 1114 in the panel certificates modulo 241. -/
def e241_1114 : Entry := ⟨((2700,-135,2400),(1728,-2400,-2079),(-1671,-2700,1728)),0,3,202⟩
/-- Rotation entry 1115 in the panel certificates modulo 241. -/
def e241_1115 : Entry := ⟨((2052,-2340,1839),(2961,1380,-1548),(300,2385,2700)),0,3,206⟩
/-- Rotation entry 1116 in the panel certificates modulo 241. -/
def e241_1116 : Entry := ⟨((-225,-240,3600),(-2736,-2340,-327),(2352,-2745,-36)),0,3,237⟩
/-- Rotation entry 1117 in the panel certificates modulo 241. -/
def e241_1117 : Entry := ⟨((1380,441,3312),(3015,1380,-1440),(1440,-3312,-159)),0,6,125⟩
/-- Rotation entry 1118 in the panel certificates modulo 241. -/
def e241_1118 : Entry := ⟨((3345,-1332,-324),(-540,-495,-3540),(-1260,-3324,657)),0,6,140⟩
/-- Rotation entry 1119 in the panel certificates modulo 241. -/
def e241_1119 : Entry := ⟨((1738,-2410,-2059),(3166,1205,1262),(-155,-2410,2690)),4,3,2⟩
/-- Rotation entry 1120 in the panel certificates modulo 241. -/
def e241_1120 : Entry := ⟨((1570,-3226,443),(1510,1157,3074),(2885,1150,-1850)),4,6,23⟩
/-- Rotation entry 1121 in the panel certificates modulo 241. -/
def e241_1121 : Entry := ⟨((1510,-2770,-1765),(-475,1738,-3134),(-3250,-1541,-362)),4,6,119⟩
/-- Rotation entry 1122 in the panel certificates modulo 241. -/
def e241_1122 : Entry := ⟨((-1440,705,3240),(-1080,3240,-1185),(3135,1440,1080)),0,0,56⟩
/-- Rotation entry 1123 in the panel certificates modulo 241. -/
def e241_1123 : Entry := ⟨((-300,1260,3375),(-1575,3000,-1260),(-3240,-1575,300)),0,0,81⟩
/-- Rotation entry 1124 in the panel certificates modulo 241. -/
def e241_1124 : Entry := ⟨((-1440,-3015,-1380),(-1860,1980,-2385),(-2745,240,2340)),0,0,107⟩
/-- Rotation entry 1125 in the panel certificates modulo 241. -/
def e241_1125 : Entry := ⟨((-2340,1380,2385),(2745,1440,1860),(240,-3015,1980)),0,0,108⟩
/-- Rotation entry 1126 in the panel certificates modulo 241. -/
def e241_1126 : Entry := ⟨((-240,-2745,2340),(-1980,-1860,-2385),(3015,-1440,-1380)),0,0,117⟩
/-- Rotation entry 1127 in the panel certificates modulo 241. -/
def e241_1127 : Entry := ⟨((-1860,-1440,2745),(-2385,-1380,-2340),(1980,-3015,-240)),0,0,184⟩
/-- Rotation entry 1128 in the panel certificates modulo 241. -/
def e241_1128 : Entry := ⟨((300,2385,2700),(3600,-300,-135),(-135,-2700,2400)),0,0,206⟩
/-- Rotation entry 1129 in the panel certificates modulo 241. -/
def e241_1129 : Entry := ⟨((-300,2385,2700),(-3600,-300,-135),(135,-2700,2400)),0,0,207⟩
/-- Rotation entry 1130 in the panel certificates modulo 241. -/
def e241_1130 : Entry := ⟨((-2885,-1150,1850),(-350,3275,1490),(-2150,1010,-2725)),4,0,23⟩
/-- Rotation entry 1131 in the panel certificates modulo 241. -/
def e241_1131 : Entry := ⟨((-1685,-2890,1370),(230,1435,3310),(-3190,1630,-485)),4,0,37⟩
/-- Rotation entry 1132 in the panel certificates modulo 241. -/
def e241_1132 : Entry := ⟨((-1850,-1150,2885),(-2725,-1010,-2150),(1490,-3275,-350)),4,0,51⟩
/-- Rotation entry 1133 in the panel certificates modulo 241. -/
def e241_1133 : Entry := ⟨((-1835,170,3110),(1210,3365,530),(-2870,1310,-1765)),4,0,92⟩
/-- Rotation entry 1134 in the panel certificates modulo 241. -/
def e241_1134 : Entry := ⟨((-1150,-3275,-1010),(-1850,1490,-2725),(-2885,350,2150)),4,0,97⟩
/-- Rotation entry 1135 in the panel certificates modulo 241. -/
def e241_1135 : Entry := ⟨((-590,-3355,-1210),(1045,1010,-3310),(3410,-890,805)),4,0,136⟩
/-- Rotation entry 1136 in the panel certificates modulo 241. -/
def e241_1136 : Entry := ⟨((-1925,-3010,-550),(-2510,1925,-1750),(-1750,550,3115)),4,0,175⟩
/-- Rotation entry 1137 in the panel certificates modulo 241. -/
def e241_1137 : Entry := ⟨((1435,-2170,2510),(3290,1285,-770),(430,-2590,-2485)),4,0,186⟩
/-- Rotation entry 1138 in the panel certificates modulo 241. -/
def e241_1138 : Entry := ⟨((610,2210,2795),(3445,-1090,110),(-910,-2645,2290)),4,0,187⟩
/-- Rotation entry 1139 in the panel certificates modulo 241. -/
def e241_1139 : Entry := ⟨((1205,2410,2410),(-3290,1490,155),(-890,-2245,2690)),4,0,202⟩
/-- Rotation entry 1140 in the panel certificates modulo 241. -/
def e241_1140 : Entry := ⟨((650,-3365,1150),(2990,1150,1675),(1925,-650,-2990)),4,0,216⟩
/-- Rotation entry 1141 in the panel certificates modulo 241. -/
def e241_1141 : Entry := ⟨((-1730,1685,2690),(3115,1490,1070),(610,-2830,2165)),4,0,221⟩
/-- Rotation entry 1142 in the panel certificates modulo 241. -/
def e241_1142 : Entry := ⟨((790,-3355,-1090),(2590,1310,-2155),(2395,-310,2690)),4,0,231⟩
/-- Rotation entry 1143 in the panel certificates modulo 241. -/
def e241_1143 : Entry := ⟨((-1017,300,3456),(-1440,3240,-705),(3156,1575,792)),0,3,53⟩
/-- Rotation entry 1144 in the panel certificates modulo 241. -/
def e241_1144 : Entry := ⟨((-729,-3240,-1428),(1080,1185,-3240),(3372,-1080,729)),0,3,54⟩
/-- Rotation entry 1145 in the panel certificates modulo 241. -/
def e241_1145 : Entry := ⟨((441,1380,3312),(1380,3015,-1440),(3312,-1440,159)),0,3,72⟩
/-- Rotation entry 1146 in the panel certificates modulo 241. -/
def e241_1146 : Entry := ⟨((-684,-3345,-1188),(3537,-540,-516),(300,-1260,3375)),0,3,162⟩
/-- Rotation entry 1147 in the panel certificates modulo 241. -/
def e241_1147 : Entry := ⟨((1968,-3015,-324),(-3024,-1980,57),(225,-240,3600)),0,3,236⟩
/-- Rotation entry 1148 in the panel certificates modulo 241. -/
def e241_1148 : Entry := ⟨((-1380,504,3303),(-1440,3135,-1080),(3015,1728,996)),0,6,19⟩
/-- Rotation entry 1149 in the panel certificates modulo 241. -/
def e241_1149 : Entry := ⟨((1260,-672,3321),(-1785,2880,1260),(2880,2079,-672)),0,6,217⟩
/-- Rotation entry 1150 in the panel certificates modulo 241. -/
def e241_1150 : Entry := ⟨((-2162,-190,2891),(-2885,-190,-2170),(-266,3605,38)),4,3,119⟩
/-- Rotation entry 1151 in the panel certificates modulo 241. -/
def e241_1151 : Entry := ⟨((2651,-2410,482),(482,1205,3374),(-2410,-2410,1205)),1,3,0⟩
/-- Rotation entry 1152 in the panel certificates modulo 241. -/
def e241_1152 : Entry := ⟨((-1575,-3240,-300),(3000,-1575,1260),(-1260,300,3375)),0,0,75⟩
/-- Rotation entry 1153 in the panel certificates modulo 241. -/
def e241_1153 : Entry := ⟨((2340,1380,2385),(-2745,1440,1860),(-240,-3015,1980)),0,0,105⟩
/-- Rotation entry 1154 in the panel certificates modulo 241. -/
def e241_1154 : Entry := ⟨((-3310,-1435,230),(485,-1630,-3190),(1370,-2890,1685)),1,0,14⟩
/-- Rotation entry 1155 in the panel certificates modulo 241. -/
def e241_1155 : Entry := ⟨((2885,-1150,1850),(350,3275,1490),(2150,1010,-2725)),1,0,18⟩
/-- Rotation entry 1156 in the panel certificates modulo 241. -/
def e241_1156 : Entry := ⟨((-1210,-3310,-805),(-3355,1010,890),(590,-1045,3410)),1,0,23⟩
/-- Rotation entry 1157 in the panel certificates modulo 241. -/
def e241_1157 : Entry := ⟨((5,-3610,-190),(190,190,-3605),(-3610,5,-190)),1,0,37⟩
/-- Rotation entry 1158 in the panel certificates modulo 241. -/
def e241_1158 : Entry := ⟨((1685,-2890,1370),(-230,1435,3310),(3190,1630,-485)),1,0,44⟩
/-- Rotation entry 1159 in the panel certificates modulo 241. -/
def e241_1159 : Entry := ⟨((805,1210,3310),(-3410,-590,1045),(890,-3355,1010)),1,0,50⟩
/-- Rotation entry 1160 in the panel certificates modulo 241. -/
def e241_1160 : Entry := ⟨((1850,-1150,2885),(2725,-1010,-2150),(-1490,-3275,-350)),1,0,54⟩
/-- Rotation entry 1161 in the panel certificates modulo 241. -/
def e241_1161 : Entry := ⟨((2315,-2770,-190),(-2290,-1765,-2170),(-1570,-1510,2885)),1,0,63⟩
/-- Rotation entry 1162 in the panel certificates modulo 241. -/
def e241_1162 : Entry := ⟨((2410,-1490,2245),(2410,-155,-2690),(-1205,-3290,-890)),1,0,66⟩
/-- Rotation entry 1163 in the panel certificates modulo 241. -/
def e241_1163 : Entry := ⟨((3355,-590,1210),(-1010,1045,3310),(-890,-3410,805)),1,0,70⟩
/-- Rotation entry 1164 in the panel certificates modulo 241. -/
def e241_1164 : Entry := ⟨((1150,-3275,-1010),(1850,1490,-2725),(2885,350,2150)),1,0,92⟩
/-- Rotation entry 1165 in the panel certificates modulo 241. -/
def e241_1165 : Entry := ⟨((-490,-3490,-805),(-2555,910,-2390),(-2510,-245,2590)),1,0,93⟩
/-- Rotation entry 1166 in the panel certificates modulo 241. -/
def e241_1166 : Entry := ⟨((1835,170,3110),(-1210,3365,530),(2870,1310,-1765)),1,0,97⟩
/-- Rotation entry 1167 in the panel certificates modulo 241. -/
def e241_1167 : Entry := ⟨((590,-3355,-1210),(-1045,1010,-3310),(-3410,-890,805)),1,0,149⟩
/-- Rotation entry 1168 in the panel certificates modulo 241. -/
def e241_1168 : Entry := ⟨((-790,635,3470),(2885,-1930,1010),(-2030,-2990,85)),1,0,171⟩
/-- Rotation entry 1169 in the panel certificates modulo 241. -/
def e241_1169 : Entry := ⟨((1925,-3010,-550),(2510,1925,-1750),(1750,550,3115)),1,0,174⟩
/-- Rotation entry 1170 in the panel certificates modulo 241. -/
def e241_1170 : Entry := ⟨((-1435,-2170,2510),(-3290,1285,-770),(-430,-2590,-2485)),1,0,179⟩
/-- Rotation entry 1171 in the panel certificates modulo 241. -/
def e241_1171 : Entry := ⟨((1450,-635,3250),(3275,-250,-1510),(-490,-3550,-475)),1,0,186⟩
/-- Rotation entry 1172 in the panel certificates modulo 241. -/
def e241_1172 : Entry := ⟨((-610,2210,2795),(-3445,-1090,110),(910,-2645,2290)),1,0,194⟩
/-- Rotation entry 1173 in the panel certificates modulo 241. -/
def e241_1173 : Entry := ⟨((-1205,2410,2410),(3290,1490,155),(890,-2245,2690)),1,0,199⟩
/-- Rotation entry 1174 in the panel certificates modulo 241. -/
def e241_1174 : Entry := ⟨((790,1090,3355),(-2395,2690,-310),(-2590,-2155,1310)),1,0,211⟩
/-- Rotation entry 1175 in the panel certificates modulo 241. -/
def e241_1175 : Entry := ⟨((-3365,-650,1150),(-650,-1925,-2990),(1150,-2990,1675)),1,0,214⟩
/-- Rotation entry 1176 in the panel certificates modulo 241. -/
def e241_1176 : Entry := ⟨((1730,1685,2690),(-3115,1490,1070),(-610,-2830,2165)),1,0,216⟩
/-- Rotation entry 1177 in the panel certificates modulo 241. -/
def e241_1177 : Entry := ⟨((-2690,310,2395),(-2155,1310,-2590),(-1090,-3355,-790)),1,0,217⟩
/-- Rotation entry 1178 in the panel certificates modulo 241. -/
def e241_1178 : Entry := ⟨((-650,-3365,1150),(-2990,1150,1675),(-1925,-650,-2990)),1,0,221⟩
/-- Rotation entry 1179 in the panel certificates modulo 241. -/
def e241_1179 : Entry := ⟨((-790,-3355,-1090),(-2590,1310,-2155),(-2395,-310,2690)),1,0,234⟩
/-- Rotation entry 1180 in the panel certificates modulo 241. -/
def e241_1180 : Entry := ⟨((-153,-1860,3096),(1596,2745,1728),(3240,-1440,-705)),0,2,30⟩
/-- Rotation entry 1181 in the panel certificates modulo 241. -/
def e241_1181 : Entry := ⟨((3393,-240,1224),(-624,2745,2268),(-1080,-2340,2535)),0,2,35⟩
/-- Rotation entry 1182 in the panel certificates modulo 241. -/
def e241_1182 : Entry := ⟨((729,-3240,-1428),(-1080,1185,-3240),(-3372,-1080,729)),0,2,51⟩
/-- Rotation entry 1183 in the panel certificates modulo 241. -/
def e241_1183 : Entry := ⟨((1017,300,3456),(1440,3240,-705),(-3156,1575,792)),0,2,52⟩
/-- Rotation entry 1184 in the panel certificates modulo 241. -/
def e241_1184 : Entry := ⟨((-441,1380,3312),(-1380,3015,-1440),(-3312,-1440,159)),0,2,69⟩
/-- Rotation entry 1185 in the panel certificates modulo 241. -/
def e241_1185 : Entry := ⟨((-153,-3240,1596),(3096,705,1728),(1860,-1440,-2745)),0,2,71⟩
/-- Rotation entry 1186 in the panel certificates modulo 241. -/
def e241_1186 : Entry := ⟨((327,-3600,36),(-2340,-240,-2745),(-2736,-225,2352)),0,2,72⟩
/-- Rotation entry 1187 in the panel certificates modulo 241. -/
def e241_1187 : Entry := ⟨((684,-3345,-1188),(-3537,-540,-516),(-300,-1260,3375)),0,2,159⟩
/-- Rotation entry 1188 in the panel certificates modulo 241. -/
def e241_1188 : Entry := ⟨((-1860,-3015,720),(-2151,1860,2232),(2232,-720,2751)),0,2,165⟩
/-- Rotation entry 1189 in the panel certificates modulo 241. -/
def e241_1189 : Entry := ⟨((1728,-540,3129),(1920,3015,-540),(-2529,1920,1728)),0,2,173⟩
/-- Rotation entry 1190 in the panel certificates modulo 241. -/
def e241_1190 : Entry := ⟨((-720,-1860,3015),(2913,1440,1584),(-2016,2745,1212)),0,2,178⟩
/-- Rotation entry 1191 in the panel certificates modulo 241. -/
def e241_1191 : Entry := ⟨((-1968,-3015,-324),(3024,-1980,57),(-225,-240,3600)),0,2,237⟩
/-- Rotation entry 1192 in the panel certificates modulo 241. -/
def e241_1192 : Entry := ⟨((1380,504,3303),(1440,3135,-1080),(-3015,1728,996)),0,6,22⟩
/-- Rotation entry 1193 in the panel certificates modulo 241. -/
def e241_1193 : Entry := ⟨((-1260,-672,3321),(1785,2880,1260),(-2880,2079,-672)),0,6,220⟩
/-- Rotation entry 1194 in the panel certificates modulo 241. -/
def e241_1194 : Entry := ⟨((2162,-190,2891),(2885,-190,-2170),(266,3605,38)),1,2,118⟩
/-- Rotation entry 1195 in the panel certificates modulo 241. -/
def e241_1195 : Entry := ⟨((-1440,-3135,1080),(-705,1440,3240),(-3240,1080,-1185)),0,0,22⟩
/-- Rotation entry 1196 in the panel certificates modulo 241. -/
def e241_1196 : Entry := ⟨((-2245,-2410,1490),(890,1205,3290),(-2690,2410,-155)),1,0,2⟩
/-- Rotation entry 1197 in the panel certificates modulo 241. -/
def e241_1197 : Entry := ⟨((2590,-2330,-965),(-1730,-635,-3110),(-1835,-2690,1570)),1,0,27⟩
/-- Rotation entry 1198 in the panel certificates modulo 241. -/
def e241_1198 : Entry := ⟨((-1195,-3190,-1210),(-1210,1595,-3010),(-3190,590,1595)),1,0,34⟩
/-- Rotation entry 1199 in the panel certificates modulo 241. -/
def e241_1199 : Entry := ⟨((-170,-3365,-1310),(-1835,1210,-2870),(-3110,-530,1765)),1,0,76⟩
/-- Rotation entry 1200 in the panel certificates modulo 241. -/
def e241_1200 : Entry := ⟨((-230,-1685,3190),(1435,2890,1630),(3310,-1370,-485)),1,0,81⟩
/-- Rotation entry 1201 in the panel certificates modulo 241. -/
def e241_1201 : Entry := ⟨((530,-1765,3110),(-1210,2870,1835),(3365,1310,170)),1,0,101⟩
/-- Rotation entry 1202 in the panel certificates modulo 241. -/
def e241_1202 : Entry := ⟨((3250,-635,1450),(475,3550,490),(-1510,-250,3275)),1,0,117⟩
/-- Rotation entry 1203 in the panel certificates modulo 241. -/
def e241_1203 : Entry := ⟨((-1190,-3410,-155),(3410,-1195,110),(155,110,-3610)),1,0,120⟩
/-- Rotation entry 1204 in the panel certificates modulo 241. -/
def e241_1204 : Entry := ⟨((-3115,-610,1730),(-1490,2830,-1685),(-1070,-2165,-2690)),1,0,153⟩
/-- Rotation entry 1205 in the panel certificates modulo 241. -/
def e241_1205 : Entry := ⟨((-2510,-2555,490),(-2590,2390,-805),(-245,910,3490)),1,0,187⟩
/-- Rotation entry 1206 in the panel certificates modulo 241. -/
def e241_1206 : Entry := ⟨((490,-2555,-2510),(3490,910,-245),(805,-2390,2590)),1,0,202⟩
/-- Rotation entry 1207 in the panel certificates modulo 241. -/
def e241_1207 : Entry := ⟨((2410,-1205,2410),(1490,3290,155),(2245,-890,-2690)),1,0,206⟩
/-- Rotation entry 1208 in the panel certificates modulo 241. -/
def e241_1208 : Entry := ⟨((-3470,-485,-890),(-965,610,3430),(310,-3530,715)),1,0,220⟩
/-- Rotation entry 1209 in the panel certificates modulo 241. -/
def e241_1209 : Entry := ⟨((890,-1205,3290),(2690,2410,155),(-2245,2410,1490)),3,0,2⟩
/-- Rotation entry 1210 in the panel certificates modulo 241. -/
def e241_1210 : Entry := ⟨((-2510,-2485,-770),(-2170,2590,-1285),(-1435,430,3290)),3,0,18⟩
/-- Rotation entry 1211 in the panel certificates modulo 241. -/
def e241_1211 : Entry := ⟨((-2485,-2510,770),(430,-1435,-3290),(2590,-2170,1285)),3,0,25⟩
/-- Rotation entry 1212 in the panel certificates modulo 241. -/
def e241_1212 : Entry := ⟨((3275,-1490,350),(1010,2725,2150),(-1150,-1850,2885)),3,0,27⟩
/-- Rotation entry 1213 in the panel certificates modulo 241. -/
def e241_1213 : Entry := ⟨((1750,-2635,1750),(-490,1750,3125),(3125,1750,-490)),3,0,35⟩
/-- Rotation entry 1214 in the panel certificates modulo 241. -/
def e241_1214 : Entry := ⟨((1435,230,3310),(-2890,-1685,1370),(1630,-3190,-485)),3,0,37⟩
/-- Rotation entry 1215 in the panel certificates modulo 241. -/
def e241_1215 : Entry := ⟨((-3010,-1595,-1210),(-1210,3190,-1195),(-1595,590,3190)),3,0,58⟩
/-- Rotation entry 1216 in the panel certificates modulo 241. -/
def e241_1216 : Entry := ⟨((1765,-1510,2770),(2290,-1570,-2315),(2170,2885,190)),3,0,70⟩
/-- Rotation entry 1217 in the panel certificates modulo 241. -/
def e241_1217 : Entry := ⟨((-1730,-610,3115),(-2690,2165,-1070),(-1685,-2830,-1490)),3,0,72⟩
/-- Rotation entry 1218 in the panel certificates modulo 241. -/
def e241_1218 : Entry := ⟨((-2830,-1490,1685),(610,-3115,-1730),(2165,-1070,2690)),3,0,117⟩
/-- Rotation entry 1219 in the panel certificates modulo 241. -/
def e241_1219 : Entry := ⟨((-590,-1210,3355),(-3410,-805,-890),(1045,-3310,-1010)),3,0,144⟩
/-- Rotation entry 1220 in the panel certificates modulo 241. -/
def e241_1220 : Entry := ⟨((550,-3115,1750),(3010,-550,-1925),(-1925,-1750,-2510)),3,0,145⟩
/-- Rotation entry 1221 in the panel certificates modulo 241. -/
def e241_1221 : Entry := ⟨((2590,-2485,430),(1285,770,-3290),(2170,2510,1435)),3,0,153⟩
/-- Rotation entry 1222 in the panel certificates modulo 241. -/
def e241_1222 : Entry := ⟨((635,-3470,-790),(1930,1010,-2885),(2990,85,2030)),3,0,165⟩
/-- Rotation entry 1223 in the panel certificates modulo 241. -/
def e241_1223 : Entry := ⟨((-1925,-550,3010),(-1750,3115,-550),(-2510,-1750,-1925)),3,0,171⟩
/-- Rotation entry 1224 in the panel certificates modulo 241. -/
def e241_1224 : Entry := ⟨((2410,-2410,-1205),(2690,2245,890),(155,-1490,3290)),3,0,194⟩
/-- Rotation entry 1225 in the panel certificates modulo 241. -/
def e241_1225 : Entry := ⟨((310,1310,3355),(-2395,2590,-790),(-2690,-2155,1090)),3,0,202⟩
/-- Rotation entry 1226 in the panel certificates modulo 241. -/
def e241_1226 : Entry := ⟨((1925,-2990,650),(2990,1675,-1150),(650,1150,3365)),3,0,220⟩
/-- Rotation entry 1227 in the panel certificates modulo 241. -/
def e241_1227 : Entry := ⟨((1455,-2340,2340),(-468,2385,2676),(3276,1380,-657)),0,2,15⟩
/-- Rotation entry 1228 in the panel certificates modulo 241. -/
def e241_1228 : Entry := ⟨((-2700,-135,2400),(-1728,-2400,-2079),(1671,-2700,1728)),0,2,199⟩
/-- Rotation entry 1229 in the panel certificates modulo 241. -/
def e241_1229 : Entry := ⟨((225,-240,3600),(2736,-2340,-327),(-2352,-2745,-36)),0,2,236⟩
/-- Rotation entry 1230 in the panel certificates modulo 241. -/
def e241_1230 : Entry := ⟨((0,-3615,0),(-3588,0,-441),(-441,0,3588)),0,3,3⟩
/-- Rotation entry 1231 in the panel certificates modulo 241. -/
def e241_1231 : Entry := ⟨((-2340,-2535,-1080),(999,540,-3432),(2568,-2520,351)),0,3,15⟩
/-- Rotation entry 1232 in the panel certificates modulo 241. -/
def e241_1232 : Entry := ⟨((1080,-1440,3135),(3303,1380,-504),(-996,3015,1728)),0,3,32⟩
/-- Rotation entry 1233 in the panel certificates modulo 241. -/
def e241_1233 : Entry := ⟨((-2520,-2265,1260),(-2352,1260,-2439),(1089,-2520,-2352)),0,3,34⟩
/-- Rotation entry 1234 in the panel certificates modulo 241. -/
def e241_1234 : Entry := ⟨((2169,1440,2508),(-2892,1080,1881),(0,-3135,1800)),0,3,66⟩
/-- Rotation entry 1235 in the panel certificates modulo 241. -/
def e241_1235 : Entry := ⟨((3204,-1455,828),(1647,3060,-996),(-300,1260,3375)),0,3,81⟩
/-- Rotation entry 1236 in the panel certificates modulo 241. -/
def e241_1236 : Entry := ⟨((-996,-1080,3303),(-1728,3135,504),(-3015,-1440,-1380)),0,3,120⟩
/-- Rotation entry 1237 in the panel certificates modulo 241. -/
def e241_1237 : Entry := ⟨((-1044,-2385,-2508),(3060,-1860,495),(-1617,-1980,2556)),0,3,173⟩
/-- Rotation entry 1238 in the panel certificates modulo 241. -/
def e241_1238 : Entry := ⟨((-1728,-540,3129),(2529,1920,1728),(-1920,3015,-540)),0,3,176⟩
/-- Rotation entry 1239 in the panel certificates modulo 241. -/
def e241_1239 : Entry := ⟨((-1380,441,3312),(-3015,1380,-1440),(-1440,-3312,-159)),0,6,112⟩
/-- Rotation entry 1240 in the panel certificates modulo 241. -/
def e241_1240 : Entry := ⟨((-1738,-2410,-2059),(-3166,1205,1262),(155,-2410,2690)),1,2,3⟩
/-- Rotation entry 1241 in the panel certificates modulo 241. -/
def e241_1241 : Entry := ⟨((-1570,-3226,443),(-1510,1157,3074),(2885,-1150,1850)),1,6,18⟩
/-- Rotation entry 1242 in the panel certificates modulo 241. -/
def e241_1242 : Entry := ⟨((-1510,-2770,-1765),(475,1738,-3134),(3250,-1541,-362)),1,6,118⟩
/-- Rotation entry 1243 in the panel certificates modulo 241. -/
def e241_1243 : Entry := ⟨((-3135,0,-1800),(1800,0,-3135),(0,-3615,0)),0,0,2⟩
/-- Rotation entry 1244 in the panel certificates modulo 241. -/
def e241_1244 : Entry := ⟨((-2590,-2390,-805),(245,910,-3490),(2510,-2555,-490)),3,0,204⟩
/-- Rotation entry 1245 in the panel certificates modulo 241. -/
def e241_1245 : Entry := ⟨((2340,-2745,-240),(1080,624,3393),(-2535,-2268,1224)),0,6,186⟩
/-- Rotation entry 1246 in the panel certificates modulo 241. -/
def e241_1246 : Entry := ⟨((-1920,-3015,540),(3060,-1860,495),(135,-720,-3540)),0,0,173⟩
/-- Rotation entry 1247 in the panel certificates modulo 241. -/
def e241_1247 : Entry := ⟨((-85,-3610,170),(2170,85,2890),(2890,-170,-2165)),1,0,58⟩
/-- Rotation entry 1248 in the panel certificates modulo 241. -/
def e241_1248 : Entry := ⟨((-2165,-2690,-1070),(2830,-1685,-1490),(-610,1730,-3115)),1,0,112⟩
/-- Rotation entry 1249 in the panel certificates modulo 241. -/
def e241_1249 : Entry := ⟨((-245,-2510,2590),(910,-2555,-2390),(3490,490,805)),1,0,146⟩
/-- Rotation entry 1250 in the panel certificates modulo 241. -/
def e241_1250 : Entry := ⟨((-2690,-2330,-635),(1570,-965,-3110),(-1835,2590,-1730)),1,0,178⟩
/-- Rotation entry 1251 in the panel certificates modulo 241. -/
def e241_1251 : Entry := ⟨((910,-245,3490),(2555,2510,-490),(-2390,2590,805)),1,0,210⟩
/-- Rotation entry 1252 in the panel certificates modulo 241. -/
def e241_1252 : Entry := ⟨((2961,-2052,-300),(-1548,-1839,-2700),(-1380,-2340,2385)),0,1,118⟩
/-- Rotation entry 1253 in the panel certificates modulo 241. -/
def e241_1253 : Entry := ⟨((-2241,1512,2400),(2088,-1191,2700),(-1920,-3060,135)),0,1,145⟩
/-- Rotation entry 1254 in the panel certificates modulo 241. -/
def e241_1254 : Entry := ⟨((159,-288,3600),(3600,300,-135),(288,-3591,-300)),0,1,189⟩
/-- Rotation entry 1255 in the panel certificates modulo 241. -/
def e241_1255 : Entry := ⟨((-3591,-288,300),(-300,3600,-135),(-288,-159,-3600)),0,1,199⟩
/-- Rotation entry 1256 in the panel certificates modulo 241. -/
def e241_1256 : Entry := ⟨((-3135,0,1800),(1440,2169,2508),(-1080,2892,-1881)),0,6,3⟩
/-- Rotation entry 1257 in the panel certificates modulo 241. -/
def e241_1257 : Entry := ⟨((-1440,1584,2913),(2745,-1212,2016),(-1860,-3015,720)),0,6,165⟩
/-- Rotation entry 1258 in the panel certificates modulo 241. -/
def e241_1258 : Entry := ⟨((540,-3345,-1260),(2520,1260,-2265),(-2535,540,-2520)),0,0,40⟩
/-- Rotation entry 1259 in the panel certificates modulo 241. -/
def e241_1259 : Entry := ⟨((-1920,-135,3060),(540,3540,495),(3015,-720,1860)),0,0,114⟩
/-- Rotation entry 1260 in the panel certificates modulo 241. -/
def e241_1260 : Entry := ⟨((-2700,-2400,135),(-300,135,-3600),(2385,-2700,-300)),0,0,195⟩
/-- Rotation entry 1261 in the panel certificates modulo 241. -/
def e241_1261 : Entry := ⟨((890,-3355,1010),(3410,590,-1045),(-805,-1210,-3310)),1,0,50⟩
/-- Rotation entry 1262 in the panel certificates modulo 241. -/
def e241_1262 : Entry := ⟨((-1285,-2590,-2170),(-770,2485,-2510),(-3290,430,1435)),1,0,52⟩
/-- Rotation entry 1263 in the panel certificates modulo 241. -/
def e241_1263 : Entry := ⟨((-635,250,3550),(-3250,-1510,-475),(1450,-3275,490)),1,0,57⟩
/-- Rotation entry 1264 in the panel certificates modulo 241. -/
def e241_1264 : Entry := ⟨((-1925,550,3010),(1750,3115,550),(2510,-1750,1925)),1,0,84⟩
/-- Rotation entry 1265 in the panel certificates modulo 241. -/
def e241_1265 : Entry := ⟨((2635,-2450,-350),(-350,-875,3490),(-2450,-2510,-875)),1,0,154⟩
/-- Rotation entry 1266 in the panel certificates modulo 241. -/
def e241_1266 : Entry := ⟨((-1490,-3290,-155),(2245,-890,-2690),(2410,-1205,2410)),1,0,206⟩
/-- Rotation entry 1267 in the panel certificates modulo 241. -/
def e241_1267 : Entry := ⟨((-2725,-2150,1010),(1850,-2885,-1150),(-1490,350,-3275)),3,0,50⟩
/-- Rotation entry 1268 in the panel certificates modulo 241. -/
def e241_1268 : Entry := ⟨((1490,-3275,350),(1850,1150,2885),(2725,1010,-2150)),3,0,52⟩
/-- Rotation entry 1269 in the panel certificates modulo 241. -/
def e241_1269 : Entry := ⟨((-2315,-2770,190),(-1570,1510,2885),(-2290,1765,-2170)),3,0,57⟩
/-- Rotation entry 1270 in the panel certificates modulo 241. -/
def e241_1270 : Entry := ⟨((-2630,2165,1210),(-2315,-1510,-2330),(-890,-2470,2485)),3,0,101⟩
/-- Rotation entry 1271 in the panel certificates modulo 241. -/
def e241_1271 : Entry := ⟨((1435,-2890,1630),(3310,1370,-485),(-230,1685,3190)),3,0,159⟩
/-- Rotation entry 1272 in the panel certificates modulo 241. -/
def e241_1272 : Entry := ⟨((-2290,-2645,-910),(2795,-2210,-610),(110,1090,-3445)),3,0,199⟩
/-- Rotation entry 1273 in the panel certificates modulo 241. -/
def e241_1273 : Entry := ⟨((-3393,-624,-1080),(240,2745,-2340),(1224,-2268,-2535)),0,1,117⟩
/-- Rotation entry 1274 in the panel certificates modulo 241. -/
def e241_1274 : Entry := ⟨((516,-3537,-540),(3375,300,1260),(-1188,-684,3345)),0,1,130⟩
/-- Rotation entry 1275 in the panel certificates modulo 241. -/
def e241_1275 : Entry := ⟨((-1575,-3000,-1260),(2772,-504,-2265),(1704,-1953,2520)),0,1,159⟩
/-- Rotation entry 1276 in the panel certificates modulo 241. -/
def e241_1276 : Entry := ⟨((-2001,-2268,-1980),(2700,-300,-2385),(-1332,2799,-1860)),0,1,204⟩
/-- Rotation entry 1277 in the panel certificates modulo 241. -/
def e241_1277 : Entry := ⟨((2556,-1980,1617),(2508,2385,-1044),(-495,1860,3060)),0,3,93⟩
/-- Rotation entry 1278 in the panel certificates modulo 241. -/
def e241_1278 : Entry := ⟨((-3015,540,1920),(-1692,-2535,-1944),(1056,-2520,2367)),0,3,146⟩
/-- Rotation entry 1279 in the panel certificates modulo 241. -/
def e241_1279 : Entry := ⟨((240,-3015,-1980),(-225,1968,-3024),(3600,324,-57)),0,6,154⟩
/-- Rotation entry 1280 in the panel certificates modulo 241. -/
def e241_1280 : Entry := ⟨((-2880,-1785,-1260),(1785,-720,-3060),(-1260,3060,-1455)),0,0,219⟩
/-- Rotation entry 1281 in the panel certificates modulo 241. -/
def e241_1281 : Entry := ⟨((-3600,-240,-225),(-240,225,3600),(225,-3600,240)),0,0,241⟩
/-- Rotation entry 1282 in the panel certificates modulo 241. -/
def e241_1282 : Entry := ⟨((1510,-475,3250),(-3275,-490,1450),(250,-3550,-635)),3,0,11⟩
/-- Rotation entry 1283 in the panel certificates modulo 241. -/
def e241_1283 : Entry := ⟨((-2410,-2690,155),(1205,-890,3290),(-2410,2245,1490)),3,0,66⟩
/-- Rotation entry 1284 in the panel certificates modulo 241. -/
def e241_1284 : Entry := ⟨((-910,-2645,-2290),(-3445,1090,110),(610,2210,-2795)),3,0,209⟩
/-- Rotation entry 1285 in the panel certificates modulo 241. -/
def e241_1285 : Entry := ⟨((1090,-3445,-110),(-2210,-610,-2795),(2645,910,-2290)),3,0,210⟩
/-- Rotation entry 1286 in the panel certificates modulo 241. -/
def e241_1286 : Entry := ⟨((-3430,-965,-610),(-890,3470,-485),(-715,310,3530)),3,0,211⟩
/-- Rotation entry 1287 in the panel certificates modulo 241. -/
def e241_1287 : Entry := ⟨((-3530,-715,310),(-485,890,-3470),(610,-3430,-965)),3,0,222⟩
/-- Rotation entry 1288 in the panel certificates modulo 241. -/
def e241_1288 : Entry := ⟨((650,-3365,-1150),(-1925,650,-2990),(-2990,-1150,1675)),3,0,230⟩
/-- Rotation entry 1289 in the panel certificates modulo 241. -/
def e241_1289 : Entry := ⟨((351,-3432,1080),(2520,-540,-2535),(-2568,-999,-2340)),0,1,9⟩
/-- Rotation entry 1290 in the panel certificates modulo 241. -/
def e241_1290 : Entry := ⟨((2520,-2265,1260),(-1953,-504,3000),(-1704,-2772,-1575)),0,1,47⟩
/-- Rotation entry 1291 in the panel certificates modulo 241. -/
def e241_1291 : Entry := ⟨((2772,-504,2265),(1704,-1953,-2520),(-1575,-3000,1260)),0,1,76⟩
/-- Rotation entry 1292 in the panel certificates modulo 241. -/
def e241_1292 : Entry := ⟨((-2913,-1584,-1440),(-720,3015,-1860),(-2016,1212,2745)),0,1,85⟩
/-- Rotation entry 1293 in the panel certificates modulo 241. -/
def e241_1293 : Entry := ⟨((-225,-3600,240),(2352,36,2745),(2736,-327,-2340)),0,1,240⟩
/-- Rotation entry 1294 in the panel certificates modulo 241. -/
def e241_1294 : Entry := ⟨((-540,1260,3345),(3537,-300,684),(-516,-3375,1188)),0,3,47⟩
/-- Rotation entry 1295 in the panel certificates modulo 241. -/
def e241_1295 : Entry := ⟨((1644,-1080,3033),(2808,-1185,-1944),(-1575,-3240,-300)),0,3,75⟩
/-- Rotation entry 1296 in the panel certificates modulo 241. -/
def e241_1296 : Entry := ⟨((657,-1260,3324),(3540,540,-495),(324,-3345,-1332)),0,3,85⟩
/-- Rotation entry 1297 in the panel certificates modulo 241. -/
def e241_1297 : Entry := ⟨((-1671,-2700,1728),(2700,-135,2400),(-1728,2400,2079)),0,3,202⟩
/-- Rotation entry 1298 in the panel certificates modulo 241. -/
def e241_1298 : Entry := ⟨((-2676,-657,2340),(468,3276,1455),(-2385,1380,-2340)),0,4,71⟩
/-- Rotation entry 1299 in the panel certificates modulo 241. -/
def e241_1299 : Entry := ⟨((-3000,-1575,1260),(-1953,1704,-2520),(504,-2772,-2265)),0,4,82⟩
/-- Rotation entry 1300 in the panel certificates modulo 241. -/
def e241_1300 : Entry := ⟨((3264,-1377,720),(-135,-1920,-3060),(-1548,-2736,1785)),0,4,85⟩
/-- Rotation entry 1301 in the panel certificates modulo 241. -/
def e241_1301 : Entry := ⟨((-1728,-1671,2700),(2079,1728,2400),(-2400,2700,135)),0,4,191⟩
/-- Rotation entry 1302 in the panel certificates modulo 241. -/
def e241_1302 : Entry := ⟨((-3591,288,-300),(288,-159,-3600),(-300,-3600,135)),0,4,202⟩
/-- Rotation entry 1303 in the panel certificates modulo 241. -/
def e241_1303 : Entry := ⟨((540,-1260,-3345),(-3540,-657,-324),(495,-3324,1332)),0,6,47⟩
/-- Rotation entry 1304 in the panel certificates modulo 241. -/
def e241_1304 : Entry := ⟨((-3542,155,706),(430,3290,1435),(581,-1490,3242)),3,3,30⟩
/-- Rotation entry 1305 in the panel certificates modulo 241. -/
def e241_1305 : Entry := ⟨((2170,-2635,-1190),(2822,2254,155),(-629,1022,-3410)),3,4,240⟩
/-- Rotation entry 1306 in the panel certificates modulo 241. -/
def e241_1306 : Entry := ⟨((-2520,-2265,-1260),(2535,-2520,-540),(540,1260,-3345)),0,0,33⟩
/-- Rotation entry 1307 in the panel certificates modulo 241. -/
def e241_1307 : Entry := ⟨((-2700,-2400,-135),(-300,135,3600),(-2385,2700,-300)),0,0,201⟩
/-- Rotation entry 1308 in the panel certificates modulo 241. -/
def e241_1308 : Entry := ⟨((-3060,-1455,-1260),(1785,-1260,-2880),(-720,3060,-1785)),0,0,230⟩
/-- Rotation entry 1309 in the panel certificates modulo 241. -/
def e241_1309 : Entry := ⟨((-890,-2485,2470),(2315,-2330,-1510),(2630,1210,2165)),3,0,75⟩
/-- Rotation entry 1310 in the panel certificates modulo 241. -/
def e241_1310 : Entry := ⟨((2470,-2485,-890),(-2165,-1210,-2630),(-1510,-2330,2315)),3,0,133⟩
/-- Rotation entry 1311 in the panel certificates modulo 241. -/
def e241_1311 : Entry := ⟨((-2170,-2510,-1435),(-2590,2485,-430),(-1285,-770,3290)),3,0,153⟩
/-- Rotation entry 1312 in the panel certificates modulo 241. -/
def e241_1312 : Entry := ⟨((-3445,1090,110),(910,2645,2290),(-610,-2210,2795)),3,0,209⟩
/-- Rotation entry 1313 in the panel certificates modulo 241. -/
def e241_1313 : Entry := ⟨((1056,-1692,3015),(2367,-1944,-1920),(-2520,-2535,-540)),0,1,11⟩
/-- Rotation entry 1314 in the panel certificates modulo 241. -/
def e241_1314 : Entry := ⟨((540,495,3540),(-3564,348,495),(-273,-3564,540)),0,1,140⟩
/-- Rotation entry 1315 in the panel certificates modulo 241. -/
def e241_1315 : Entry := ⟨((-2367,-1056,2520),(-1920,3015,-540),(-1944,-1692,-2535)),0,1,176⟩
/-- Rotation entry 1316 in the panel certificates modulo 241. -/
def e241_1316 : Entry := ⟨((-2772,-1704,1575),(-2265,2520,-1260),(504,1953,3000)),0,4,11⟩
/-- Rotation entry 1317 in the panel certificates modulo 241. -/
def e241_1317 : Entry := ⟨((-2241,-1512,-2400),(-2088,-1191,2700),(1920,-3060,135)),0,4,140⟩
/-- Rotation entry 1318 in the panel certificates modulo 241. -/
def e241_1318 : Entry := ⟨((3372,-1296,135),(-135,-720,-3540),(-1296,-3297,720)),0,4,176⟩
/-- Rotation entry 1319 in the panel certificates modulo 241. -/
def e241_1319 : Entry := ⟨((2410,-1205,2410),(482,3374,1205),(-2651,-482,2410)),1,4,0⟩
/-- Rotation entry 1320 in the panel certificates modulo 241. -/
def e241_1320 : Entry := ⟨((1490,-2410,-2245),(-155,2410,-2690),(-3290,-1205,-890)),1,0,3⟩
/-- Rotation entry 1321 in the panel certificates modulo 241. -/
def e241_1321 : Entry := ⟨((2165,-2890,170),(2890,2170,85),(170,-85,-3610)),1,0,42⟩
/-- Rotation entry 1322 in the panel certificates modulo 241. -/
def e241_1322 : Entry := ⟨((-170,-1310,-3365),(-3110,1765,-530),(-1835,-2870,1210)),1,0,161⟩
/-- Rotation entry 1323 in the panel certificates modulo 241. -/
def e241_1323 : Entry := ⟨((-1490,-1850,2725),(-3275,1150,-1010),(350,2885,2150)),1,0,177⟩
/-- Rotation entry 1324 in the panel certificates modulo 241. -/
def e241_1324 : Entry := ⟨((1090,-2690,2155),(3355,310,-1310),(790,2395,2590)),1,0,190⟩
/-- Rotation entry 1325 in the panel certificates modulo 241. -/
def e241_1325 : Entry := ⟨((-2690,-890,2245),(2410,-1205,2410),(-155,-3290,-1490)),1,0,191⟩
/-- Rotation entry 1326 in the panel certificates modulo 241. -/
def e241_1326 : Entry := ⟨((-2155,-2590,1310),(-2690,2395,310),(-1090,-790,-3355)),1,0,230⟩
/-- Rotation entry 1327 in the panel certificates modulo 241. -/
def e241_1327 : Entry := ⟨((1210,-2330,2485),(2630,2315,890),(-2165,1510,2470)),1,0,240⟩
/-- Rotation entry 1328 in the panel certificates modulo 241. -/
def e241_1328 : Entry := ⟨((-3540,-720,-135),(72,321,-3600),(729,-3528,-300)),0,1,93⟩
/-- Rotation entry 1329 in the panel certificates modulo 241. -/
def e241_1329 : Entry := ⟨((-1440,-2745,1860),(2913,-2016,-720),(1584,1212,3015)),0,1,141⟩
/-- Rotation entry 1330 in the panel certificates modulo 241. -/
def e241_1330 : Entry := ⟨((1860,-495,3060),(-1233,3156,1260),(-2844,-1692,1455)),0,1,146⟩
/-- Rotation entry 1331 in the panel certificates modulo 241. -/
def e241_1331 : Entry := ⟨((2340,-1380,2385),(-1839,1548,2700),(-2052,-2961,300)),0,1,154⟩
/-- Rotation entry 1332 in the panel certificates modulo 241. -/
def e241_1332 : Entry := ⟨((-1380,-1440,3015),(-3312,159,-1440),(441,-3312,-1380)),0,1,186⟩
/-- Rotation entry 1333 in the panel certificates modulo 241. -/
def e241_1333 : Entry := ⟨((-2400,-2700,-135),(2079,-1728,-2400),(1728,-1671,2700)),0,1,190⟩
/-- Rotation entry 1334 in the panel certificates modulo 241. -/
def e241_1334 : Entry := ⟨((1800,0,3135),(2508,-2169,-1440),(-1881,-2892,1080)),0,4,3⟩
/-- Rotation entry 1335 in the panel certificates modulo 241. -/
def e241_1335 : Entry := ⟨((-3024,-1968,225),(-1980,3015,-240),(57,324,3600)),0,4,70⟩
/-- Rotation entry 1336 in the panel certificates modulo 241. -/
def e241_1336 : Entry := ⟨((-2088,-1191,2700),(2241,1512,2400),(-1920,3060,-135)),0,4,140⟩
/-- Rotation entry 1337 in the panel certificates modulo 241. -/
def e241_1337 : Entry := ⟨((-2961,-2052,300),(-1548,1839,-2700),(1380,-2340,-2385)),0,4,141⟩
/-- Rotation entry 1338 in the panel certificates modulo 241. -/
def e241_1338 : Entry := ⟨((-720,-3540,-135),(321,72,-3600),(3528,-729,300)),0,4,146⟩
/-- Rotation entry 1339 in the panel certificates modulo 241. -/
def e241_1339 : Entry := ⟨((-2745,-1440,1860),(-1212,-1584,-3015),(2016,-2913,720)),0,4,154⟩
/-- Rotation entry 1340 in the panel certificates modulo 241. -/
def e241_1340 : Entry := ⟨((-2736,-2352,225),(327,-36,3600),(-2340,2745,240)),0,4,186⟩
/-- Rotation entry 1341 in the panel certificates modulo 241. -/
def e241_1341 : Entry := ⟨((-1332,-2799,-1860),(2700,300,-2385),(2001,-2268,1980)),0,4,187⟩
/-- Rotation entry 1342 in the panel certificates modulo 241. -/
def e241_1342 : Entry := ⟨((-3600,300,135),(-159,-288,-3600),(-288,-3591,300)),0,4,206⟩
/-- Rotation entry 1343 in the panel certificates modulo 241. -/
def e241_1343 : Entry := ⟨((540,-3015,1920),(-2520,1056,2367),(-2535,-1692,-1944)),0,6,93⟩
/-- Rotation entry 1344 in the panel certificates modulo 241. -/
def e241_1344 : Entry := ⟨((-720,-321,3528),(-135,3600,300),(-3540,-72,-729)),0,6,187⟩
/-- Rotation entry 1345 in the panel certificates modulo 241. -/
def e241_1345 : Entry := ⟨((-3478,-454,875),(-379,3578,350),(910,-245,3490)),1,1,210⟩
/-- Rotation entry 1346 in the panel certificates modulo 241. -/
def e241_1346 : Entry := ⟨((2395,-2690,310),(-922,-421,3470),(-2546,-2378,-965)),1,1,211⟩
/-- Rotation entry 1347 in the panel certificates modulo 241. -/
def e241_1347 : Entry := ⟨((-2630,-890,-2315),(-1006,3467,-190),(-2267,-506,2770)),1,1,236⟩
/-- Rotation entry 1348 in the panel certificates modulo 241. -/
def e241_1348 : Entry := ⟨((-434,-1387,3310),(430,3290,1435),(-3563,566,-230)),3,1,30⟩
/-- Rotation entry 1349 in the panel certificates modulo 241. -/
def e241_1349 : Entry := ⟨((38,-266,3605),(2170,2885,190),(2891,-2162,-190)),3,1,70⟩
/-- Rotation entry 1350 in the panel certificates modulo 241. -/
def e241_1350 : Entry := ⟨((-3493,826,-430),(274,2507,2590),(-890,-2470,2485)),3,1,101⟩
/-- Rotation entry 1351 in the panel certificates modulo 241. -/
def e241_1351 : Entry := ⟨((-1150,-1010,3275),(-3211,-890,-1402),(1198,-3355,-614)),3,3,93⟩
/-- Rotation entry 1352 in the panel certificates modulo 241. -/
def e241_1352 : Entry := ⟨((-1094,155,3442),(3445,110,1090),(58,-3610,181)),3,3,190⟩
/-- Rotation entry 1353 in the panel certificates modulo 241. -/
def e241_1353 : Entry := ⟨((-2101,-2882,590),(2630,-2165,-1210),(-1318,274,-3355)),3,4,101⟩
/-- Rotation entry 1354 in the panel certificates modulo 241. -/
def e241_1354 : Entry := ⟨((-1285,-3374,182),(3290,-1205,890),(770,-482,-3499)),3,6,3⟩
/-- Rotation entry 1355 in the panel certificates modulo 241. -/
def e241_1355 : Entry := ⟨((-1860,495,3060),(3015,-540,1920),(-720,-3540,135)),0,0,116⟩
/-- Rotation entry 1356 in the panel certificates modulo 241. -/
def e241_1356 : Entry := ⟨((-3240,1575,300),(300,1260,-3375),(-1575,-3000,-1260)),0,0,159⟩
/-- Rotation entry 1357 in the panel certificates modulo 241. -/
def e241_1357 : Entry := ⟨((-3060,720,1785),(1455,3060,1260),(-1260,1785,-2880)),0,0,211⟩
/-- Rotation entry 1358 in the panel certificates modulo 241. -/
def e241_1358 : Entry := ⟨((-3290,-1205,-890),(-1490,2410,2245),(-155,2410,-2690)),1,0,3⟩
/-- Rotation entry 1359 in the panel certificates modulo 241. -/
def e241_1359 : Entry := ⟨((-3490,875,350),(350,2450,-2635),(-875,-2510,-2450)),1,0,71⟩
/-- Rotation entry 1360 in the panel certificates modulo 241. -/
def e241_1360 : Entry := ⟨((-875,-2450,-2510),(-350,2635,-2450),(-3490,350,875)),1,0,185⟩
/-- Rotation entry 1361 in the panel certificates modulo 241. -/
def e241_1361 : Entry := ⟨((910,-245,3490),(2555,2510,-490),(2390,-2590,-805)),1,0,210⟩
/-- Rotation entry 1362 in the panel certificates modulo 241. -/
def e241_1362 : Entry := ⟨((-2165,1510,2470),(2630,2315,890),(1210,-2330,2485)),1,0,240⟩
/-- Rotation entry 1363 in the panel certificates modulo 241. -/
def e241_1363 : Entry := ⟨((-3310,-1010,-1045),(805,890,-3410),(1210,-3355,-590)),3,0,104⟩
/-- Rotation entry 1364 in the panel certificates modulo 241. -/
def e241_1364 : Entry := ⟨((875,-2510,2450),(3490,875,-350),(350,-2450,-2635)),3,0,184⟩
/-- Rotation entry 1365 in the panel certificates modulo 241. -/
def e241_1365 : Entry := ⟨((-2170,190,2885),(-1765,2770,-1510),(-2290,-2315,-1570)),3,0,185⟩
/-- Rotation entry 1366 in the panel certificates modulo 241. -/
def e241_1366 : Entry := ⟨((-2690,1070,-2165),(-1685,1490,2830),(-1730,-3115,610)),3,0,186⟩
/-- Rotation entry 1367 in the panel certificates modulo 241. -/
def e241_1367 : Entry := ⟨((2340,-1455,2340),(657,3276,1380),(-2676,-468,2385)),0,1,45⟩
/-- Rotation entry 1368 in the panel certificates modulo 241. -/
def e241_1368 : Entry := ⟨((240,-1980,-3015),(-792,2919,-1980),(-3519,-792,240)),0,1,104⟩
/-- Rotation entry 1369 in the panel certificates modulo 241. -/
def e241_1369 : Entry := ⟨((-540,-1920,3015),(-3129,1728,540),(-1728,-2529,-1920)),0,1,170⟩
/-- Rotation entry 1370 in the panel certificates modulo 241. -/
def e241_1370 : Entry := ⟨((468,-3276,1455),(2676,-657,-2340),(2385,1380,2340)),0,1,184⟩
/-- Rotation entry 1371 in the panel certificates modulo 241. -/
def e241_1371 : Entry := ⟨((-3060,-1455,1260),(996,828,3375),(1647,-3204,300)),0,1,216⟩
/-- Rotation entry 1372 in the panel certificates modulo 241. -/
def e241_1372 : Entry := ⟨((-3600,225,240),(-36,2352,-2745),(327,2736,2340)),0,1,236⟩
/-- Rotation entry 1373 in the panel certificates modulo 241. -/
def e241_1373 : Entry := ⟨((2268,-2745,-624),(-1224,-240,-3393),(-2535,-2340,1080)),0,3,45⟩
/-- Rotation entry 1374 in the panel certificates modulo 241. -/
def e241_1374 : Entry := ⟨((720,-3060,-1785),(-3264,135,-1548),(-1377,-1920,2736)),0,3,216⟩
/-- Rotation entry 1375 in the panel certificates modulo 241. -/
def e241_1375 : Entry := ⟨((-3432,-999,-540),(-351,2568,-2520),(1080,-2340,-2535)),0,4,45⟩
/-- Rotation entry 1376 in the panel certificates modulo 241. -/
def e241_1376 : Entry := ⟨((-3156,1233,-1260),(-495,1860,3060),(-1692,-2844,1455)),0,4,93⟩
/-- Rotation entry 1377 in the panel certificates modulo 241. -/
def e241_1377 : Entry := ⟨((-3528,729,-300),(720,3540,135),(-321,-72,3600)),0,4,146⟩
/-- Rotation entry 1378 in the panel certificates modulo 241. -/
def e241_1378 : Entry := ⟨((495,-3060,-1860),(2508,-1044,2385),(-2556,-1617,1980)),0,4,170⟩
/-- Rotation entry 1379 in the panel certificates modulo 241. -/
def e241_1379 : Entry := ⟨((-1440,-3156,-1017),(-3240,1575,-300),(705,792,-3456)),0,6,76⟩
/-- Rotation entry 1380 in the panel certificates modulo 241. -/
def e241_1380 : Entry := ⟨((1570,-3067,-1094),(-1835,170,-3110),(-2690,-1906,1483)),3,6,170⟩
/-- Rotation entry 1381 in the panel certificates modulo 241. -/
def e241_1381 : Entry := ⟨((-310,715,3530),(3355,1346,22),(1310,-3278,779)),3,6,216⟩
/-- Rotation entry 1382 in the panel certificates modulo 241. -/
def e241_1382 : Entry := ⟨((-890,-3290,-1205),(2245,-1490,2410),(2690,155,-2410)),1,0,1⟩
/-- Rotation entry 1383 in the panel certificates modulo 241. -/
def e241_1383 : Entry := ⟨((-3190,-1210,-1195),(590,1595,-3190),(1595,-3010,-1210)),1,0,9⟩
/-- Rotation entry 1384 in the panel certificates modulo 241. -/
def e241_1384 : Entry := ⟨((-1210,-3310,-805),(-3355,1010,890),(-590,1045,-3410)),1,0,23⟩
/-- Rotation entry 1385 in the panel certificates modulo 241. -/
def e241_1385 : Entry := ⟨((-72,-321,3600),(729,-3528,-300),(-3540,-720,-135)),0,1,93⟩
/-- Rotation entry 1386 in the panel certificates modulo 241. -/
def e241_1386 : Entry := ⟨((-1728,-2529,-1920),(3129,-1728,-540),(540,1920,-3015)),0,1,170⟩
/-- Rotation entry 1387 in the panel certificates modulo 241. -/
def e241_1387 : Entry := ⟨((-1839,-2052,-2340),(-1548,2961,-1380),(2700,300,-2385)),0,1,187⟩
/-- Rotation entry 1388 in the panel certificates modulo 241. -/
def e241_1388 : Entry := ⟨((-300,-2700,2385),(2268,-2001,-1980),(-2799,-1332,-1860)),0,1,210⟩
/-- Rotation entry 1389 in the panel certificates modulo 241. -/
def e241_1389 : Entry := ⟨((-408,-3519,720),(1881,408,3060),(-3060,720,1785)),0,1,211⟩
/-- Rotation entry 1390 in the panel certificates modulo 241. -/
def e241_1390 : Entry := ⟨((1800,-3135,0),(-1881,-1080,-2892),(-2508,-1440,2169)),0,3,1⟩
/-- Rotation entry 1391 in the panel certificates modulo 241. -/
def e241_1391 : Entry := ⟨((-3156,-1260,1233),(1692,-1455,2844),(-495,3060,1860)),0,3,170⟩
/-- Rotation entry 1392 in the panel certificates modulo 241. -/
def e241_1392 : Entry := ⟨((3321,-1428,0),(0,0,3615),(-1428,-3321,0)),0,4,1⟩
/-- Rotation entry 1393 in the panel certificates modulo 241. -/
def e241_1393 : Entry := ⟨((2001,-2268,1980),(-1332,-2799,-1860),(-2700,-300,2385)),0,4,187⟩
/-- Rotation entry 1394 in the panel certificates modulo 241. -/
def e241_1394 : Entry := ⟨((-3135,-1800,0),(-1080,1881,2892),(1440,-2508,2169)),0,6,1⟩
/-- Rotation entry 1395 in the panel certificates modulo 241. -/
def e241_1395 : Entry := ⟨((-2535,-540,-2520),(540,3345,-1260),(2520,-1260,-2265)),0,0,42⟩
/-- Rotation entry 1396 in the panel certificates modulo 241. -/
def e241_1396 : Entry := ⟨((1080,-2340,-2535),(2535,2340,-1080),(2340,-1455,2340)),0,0,45⟩
/-- Rotation entry 1397 in the panel certificates modulo 241. -/
def e241_1397 : Entry := ⟨((-1260,-3000,1575),(3375,-1260,300),(-300,-1575,-3240)),0,0,127⟩
/-- Rotation entry 1398 in the panel certificates modulo 241. -/
def e241_1398 : Entry := ⟨((-3015,1920,-540),(720,135,-3540),(-1860,-3060,-495)),0,0,147⟩
/-- Rotation entry 1399 in the panel certificates modulo 241. -/
def e241_1399 : Entry := ⟨((-2770,190,2315),(1510,2885,1570),(-1765,2170,-2290)),3,0,6⟩
/-- Rotation entry 1400 in the panel certificates modulo 241. -/
def e241_1400 : Entry := ⟨((-3470,-790,-635),(85,2030,-2990),(-1010,2885,1930)),3,0,148⟩
/-- Rotation entry 1401 in the panel certificates modulo 241. -/
def e241_1401 : Entry := ⟨((-2210,-610,-2795),(-2645,-910,2290),(1090,-3445,-110)),3,0,210⟩
/-- Rotation entry 1402 in the panel certificates modulo 241. -/
def e241_1402 : Entry := ⟨((-2919,792,-1980),(-1980,240,3015),(-792,-3519,-240)),0,4,67⟩
/-- Rotation entry 1403 in the panel certificates modulo 241. -/
def e241_1403 : Entry := ⟨((300,-2052,2961),(2385,2340,1380),(2700,-1839,-1548)),0,6,67⟩
/-- Rotation entry 1404 in the panel certificates modulo 241. -/
def e241_1404 : Entry := ⟨((-2385,-1380,2340),(1980,-3015,240),(-1860,-1440,-2745)),0,0,70⟩
/-- Rotation entry 1405 in the panel certificates modulo 241. -/
def e241_1405 : Entry := ⟨((1440,-1380,-3015),(-1860,2385,-1980),(-2745,-2340,-240)),0,0,152⟩
/-- Rotation entry 1406 in the panel certificates modulo 241. -/
def e241_1406 : Entry := ⟨((-2340,-240,2745),(2385,-1980,1860),(-1380,-3015,-1440)),0,0,182⟩
/-- Rotation entry 1407 in the panel certificates modulo 241. -/
def e241_1407 : Entry := ⟨((-3550,250,635),(490,3275,1450),(-475,1510,-3250)),3,0,47⟩
/-- Rotation entry 1408 in the panel certificates modulo 241. -/
def e241_1408 : Entry := ⟨((1010,-3470,-85),(-1930,-635,2990),(-2885,-790,-2030)),3,0,76⟩
/-- Rotation entry 1409 in the panel certificates modulo 241. -/
def e241_1409 : Entry := ⟨((-3445,910,-610),(1090,2645,-2210),(-110,-2290,-2795)),3,0,94⟩
/-- Rotation entry 1410 in the panel certificates modulo 241. -/
def e241_1410 : Entry := ⟨((1925,-2510,-1750),(-550,1750,-3115),(-3010,-1925,-550)),3,0,114⟩
/-- Rotation entry 1411 in the panel certificates modulo 241. -/
def e241_1411 : Entry := ⟨((-805,-2390,-2590),(490,2555,-2510),(-3490,910,245)),3,0,197⟩
/-- Rotation entry 1412 in the panel certificates modulo 241. -/
def e241_1412 : Entry := ⟨((-1150,-650,3365),(1675,2990,1150),(-2990,1925,-650)),3,0,225⟩
/-- Rotation entry 1413 in the panel certificates modulo 241. -/
def e241_1413 : Entry := ⟨((-3430,610,965),(715,3530,310),(-890,485,-3470)),3,0,231⟩
/-- Rotation entry 1414 in the panel certificates modulo 241. -/
def e241_1414 : Entry := ⟨((650,-1925,2990),(1150,2990,1675),(3365,-650,-1150)),3,0,233⟩
/-- Rotation entry 1415 in the panel certificates modulo 241. -/
def e241_1415 : Entry := ⟨((-2165,-1510,2470),(-2630,2315,-890),(1210,2330,2485)),3,0,235⟩
/-- Rotation entry 1416 in the panel certificates modulo 241. -/
def e241_1416 : Entry := ⟨((-1881,-1080,-2892),(-1800,3135,0),(2508,1440,-2169)),0,3,1⟩
/-- Rotation entry 1417 in the panel certificates modulo 241. -/
def e241_1417 : Entry := ⟨((-1332,-2700,2001),(2799,300,2268),(-1860,2385,1980)),0,3,110⟩
/-- Rotation entry 1418 in the panel certificates modulo 241. -/
def e241_1418 : Entry := ⟨((-1692,-2535,-1944),(-3015,540,1920),(-1056,2520,-2367)),0,3,146⟩
/-- Rotation entry 1419 in the panel certificates modulo 241. -/
def e241_1419 : Entry := ⟨((-2745,-2340,240),(-2352,2736,-225),(-36,-327,-3600)),0,4,110⟩
/-- Rotation entry 1420 in the panel certificates modulo 241. -/
def e241_1420 : Entry := ⟨((-2892,0,-2169),(0,3615,0),(2169,0,-2892)),0,3,0⟩
/-- Rotation entry 1421 in the panel certificates modulo 241. -/
def e241_1421 : Entry := ⟨((-3240,1185,1080),(705,3240,-1440),(-1440,-1080,-3135)),0,0,18⟩
/-- Rotation entry 1422 in the panel certificates modulo 241. -/
def e241_1422 : Entry := ⟨((-2535,540,-2520),(540,-3345,-1260),(-2520,-1260,2265)),0,0,40⟩
/-- Rotation entry 1423 in the panel certificates modulo 241. -/
def e241_1423 : Entry := ⟨((-1440,-3240,-705),(1080,-1185,3240),(3135,-1080,-1440)),0,0,51⟩
/-- Rotation entry 1424 in the panel certificates modulo 241. -/
def e241_1424 : Entry := ⟨((-3540,-720,-135),(495,-1860,-3060),(-540,3015,-1920)),0,0,93⟩
/-- Rotation entry 1425 in the panel certificates modulo 241. -/
def e241_1425 : Entry := ⟨((-2745,1860,-1440),(240,-1980,-3015),(-2340,-2385,1380)),0,0,104⟩
/-- Rotation entry 1426 in the panel certificates modulo 241. -/
def e241_1426 : Entry := ⟨((-3275,-490,1450),(1510,-475,3250),(-250,3550,635)),3,0,11⟩
/-- Rotation entry 1427 in the panel certificates modulo 241. -/
def e241_1427 : Entry := ⟨((-790,-2030,2885),(635,-2990,-1930),(-3470,-85,-1010)),3,0,79⟩
/-- Rotation entry 1428 in the panel certificates modulo 241. -/
def e241_1428 : Entry := ⟨((-1210,-2165,2630),(2330,1510,2315),(-2485,2470,890)),3,0,161⟩
/-- Rotation entry 1429 in the panel certificates modulo 241. -/
def e241_1429 : Entry := ⟨((-3470,890,-485),(965,3430,-610),(-310,715,3530)),3,0,216⟩
/-- Rotation entry 1430 in the panel certificates modulo 241. -/
def e241_1430 : Entry := ⟨((1056,-2520,2367),(1692,2535,1944),(3015,-540,-1920)),0,3,146⟩
/-- Rotation entry 1431 in the panel certificates modulo 241. -/
def e241_1431 : Entry := ⟨((2520,-2535,540),(-2265,-2520,-1260),(-1260,-540,3345)),0,0,5⟩
/-- Rotation entry 1432 in the panel certificates modulo 241. -/
def e241_1432 : Entry := ⟨((-2520,-2535,540),(2265,-2520,-1260),(1260,-540,3345)),0,0,12⟩
/-- Rotation entry 1433 in the panel certificates modulo 241. -/
def e241_1433 : Entry := ⟨((2340,-1080,2535),(2340,2535,-1080),(1455,-2340,-2340)),0,0,16⟩
/-- Rotation entry 1434 in the panel certificates modulo 241. -/
def e241_1434 : Entry := ⟨((540,2520,2535),(1260,2265,-2520),(-3345,1260,-540)),0,0,58⟩
/-- Rotation entry 1435 in the panel certificates modulo 241. -/
def e241_1435 : Entry := ⟨((-2340,-2745,240),(-1380,1440,3015),(2385,-1860,1980)),0,0,73⟩
/-- Rotation entry 1436 in the panel certificates modulo 241. -/
def e241_1436 : Entry := ⟨((1575,-3240,300),(1260,300,-3375),(3000,1575,1260)),0,0,99⟩
/-- Rotation entry 1437 in the panel certificates modulo 241. -/
def e241_1437 : Entry := ⟨((240,-2340,2745),(-3015,1380,1440),(-1980,-2385,-1860)),0,0,150⟩
/-- Rotation entry 1438 in the panel certificates modulo 241. -/
def e241_1438 : Entry := ⟨((3060,-1860,495),(-1920,-3015,540),(-135,720,3540)),0,0,173⟩
/-- Rotation entry 1439 in the panel certificates modulo 241. -/
def e241_1439 : Entry := ⟨((-3060,-1860,495),(1920,-3015,540),(135,720,3540)),0,0,176⟩
/-- Rotation entry 1440 in the panel certificates modulo 241. -/
def e241_1440 : Entry := ⟨((-2385,1860,1980),(2340,2745,240),(1380,-1440,3015)),0,0,179⟩
/-- Rotation entry 1441 in the panel certificates modulo 241. -/
def e241_1441 : Entry := ⟨((2385,1860,1980),(-2340,2745,240),(-1380,-1440,3015)),0,0,186⟩
/-- Rotation entry 1442 in the panel certificates modulo 241. -/
def e241_1442 : Entry := ⟨((1455,3060,1260),(-3060,720,1785),(1260,-1785,2880)),0,0,211⟩
/-- Rotation entry 1443 in the panel certificates modulo 241. -/
def e241_1443 : Entry := ⟨((2245,-1490,2410),(-890,-3290,-1205),(-2690,-155,2410)),1,0,1⟩
/-- Rotation entry 1444 in the panel certificates modulo 241. -/
def e241_1444 : Entry := ⟨((-590,-3410,1045),(-1210,-805,-3310),(3355,-890,-1010)),1,0,20⟩
/-- Rotation entry 1445 in the panel certificates modulo 241. -/
def e241_1445 : Entry := ⟨((-3355,1010,890),(-1210,-3310,-805),(590,-1045,3410)),1,0,23⟩
/-- Rotation entry 1446 in the panel certificates modulo 241. -/
def e241_1446 : Entry := ⟨((-2885,1570,1510),(2170,2290,1765),(190,-2315,2770)),1,0,40⟩
/-- Rotation entry 1447 in the panel certificates modulo 241. -/
def e241_1447 : Entry := ⟨((-230,1435,3310),(3190,1630,-485),(-1685,2890,-1370)),1,0,44⟩
/-- Rotation entry 1448 in the panel certificates modulo 241. -/
def e241_1448 : Entry := ⟨((-890,-1010,3355),(805,3310,1210),(-3410,1045,-590)),1,0,53⟩
/-- Rotation entry 1449 in the panel certificates modulo 241. -/
def e241_1449 : Entry := ⟨((1285,2170,2590),(770,2510,-2485),(-3290,1435,430)),1,0,55⟩
/-- Rotation entry 1450 in the panel certificates modulo 241. -/
def e241_1450 : Entry := ⟨((-2410,-2245,1490),(-1205,-890,-3290),(-2410,2690,155)),1,0,65⟩
/-- Rotation entry 1451 in the panel certificates modulo 241. -/
def e241_1451 : Entry := ⟨((-2770,-715,2210),(-715,-3010,-1870),(2210,-1870,2165)),1,0,86⟩
/-- Rotation entry 1452 in the panel certificates modulo 241. -/
def e241_1452 : Entry := ⟨((-2315,2290,1570),(-2770,-1765,-1510),(-190,-2170,2885)),1,0,109⟩
/-- Rotation entry 1453 in the panel certificates modulo 241. -/
def e241_1453 : Entry := ⟨((-1045,-3310,1010),(3410,-805,890),(-590,1210,3355)),1,0,119⟩
/-- Rotation entry 1454 in the panel certificates modulo 241. -/
def e241_1454 : Entry := ⟨((2030,-790,2885),(85,-3470,-1010),(-2990,-635,1930)),1,0,127⟩
/-- Rotation entry 1455 in the panel certificates modulo 241. -/
def e241_1455 : Entry := ⟨((-2165,-2630,1210),(-2470,890,-2485),(-1510,2315,2330)),1,0,129⟩
/-- Rotation entry 1456 in the panel certificates modulo 241. -/
def e241_1456 : Entry := ⟨((-485,-1370,3310),(-3190,1685,230),(1630,2890,1435)),1,0,134⟩
/-- Rotation entry 1457 in the panel certificates modulo 241. -/
def e241_1457 : Entry := ⟨((2645,-1090,2210),(-910,-3445,-610),(2290,-110,-2795)),1,0,140⟩
/-- Rotation entry 1458 in the panel certificates modulo 241. -/
def e241_1458 : Entry := ⟨((1010,-1930,2885),(-3470,-635,790),(85,-2990,-2030)),1,0,145⟩
/-- Rotation entry 1459 in the panel certificates modulo 241. -/
def e241_1459 : Entry := ⟨((-1210,-3355,590),(3310,-1010,1045),(-805,890,3410)),1,0,151⟩
/-- Rotation entry 1460 in the panel certificates modulo 241. -/
def e241_1460 : Entry := ⟨((-1090,2645,2210),(-3445,-910,-610),(110,-2290,2795)),1,0,165⟩
/-- Rotation entry 1461 in the panel certificates modulo 241. -/
def e241_1461 : Entry := ⟨((-965,-3110,1570),(-2330,-635,-2690),(2590,-1730,-1835)),1,0,168⟩
/-- Rotation entry 1462 in the panel certificates modulo 241. -/
def e241_1462 : Entry := ⟨((350,-2635,2450),(-3490,350,875),(-875,-2450,-2510)),1,0,185⟩
/-- Rotation entry 1463 in the panel certificates modulo 241. -/
def e241_1463 : Entry := ⟨((2290,-2645,910),(110,-1090,-3445),(-2795,-2210,610)),1,0,196⟩
/-- Rotation entry 1464 in the panel certificates modulo 241. -/
def e241_1464 : Entry := ⟨((2395,2590,790),(-2690,2155,1090),(310,-1310,3355)),1,0,197⟩
/-- Rotation entry 1465 in the panel certificates modulo 241. -/
def e241_1465 : Entry := ⟨((1510,-2165,2470),(2330,-1210,-2485),(-2315,-2630,-890)),1,0,239⟩
/-- Rotation entry 1466 in the panel certificates modulo 241. -/
def e241_1466 : Entry := ⟨((-1728,-2745,1596),(-3096,1860,-153),(-705,-1440,-3240)),0,2,19⟩
/-- Rotation entry 1467 in the panel certificates modulo 241. -/
def e241_1467 : Entry := ⟨((2169,0,2892),(2508,-1800,-1881),(1440,3135,-1080)),0,2,22⟩
/-- Rotation entry 1468 in the panel certificates modulo 241. -/
def e241_1468 : Entry := ⟨((2268,-2745,624),(1224,240,-3393),(-2535,-2340,-1080)),0,2,46⟩
/-- Rotation entry 1469 in the panel certificates modulo 241. -/
def e241_1469 : Entry := ⟨((-504,-3135,1728),(-3303,1080,996),(-1380,-1440,-3015)),0,2,68⟩
/-- Rotation entry 1470 in the panel certificates modulo 241. -/
def e241_1470 : Entry := ⟨((-2745,240,2340),(36,3600,-327),(2352,225,2736)),0,2,107⟩
/-- Rotation entry 1471 in the panel certificates modulo 241. -/
def e241_1471 : Entry := ⟨((-1920,-3060,-135),(-2736,1785,-1548),(-1377,720,3264)),0,2,115⟩
/-- Rotation entry 1472 in the panel certificates modulo 241. -/
def e241_1472 : Entry := ⟨((-1692,-2535,1944),(1056,-2520,-2367),(-3015,540,-1920)),0,2,116⟩
/-- Rotation entry 1473 in the panel certificates modulo 241. -/
def e241_1473 : Entry := ⟨((3015,1860,720),(1584,-1440,-2913),(1212,-2745,2016)),0,2,122⟩
/-- Rotation entry 1474 in the panel certificates modulo 241. -/
def e241_1474 : Entry := ⟨((1584,-3015,1212),(2913,720,-2016),(-1440,-1860,-2745)),0,2,149⟩
/-- Rotation entry 1475 in the panel certificates modulo 241. -/
def e241_1475 : Entry := ⟨((-2799,-300,2268),(-1860,2385,-1980),(-1332,-2700,-2001)),0,2,152⟩
/-- Rotation entry 1476 in the panel certificates modulo 241. -/
def e241_1476 : Entry := ⟨((1512,-2400,2241),(-1191,-2700,-2088),(3060,135,-1920)),0,2,169⟩
/-- Rotation entry 1477 in the panel certificates modulo 241. -/
def e241_1477 : Entry := ⟨((324,-3345,1332),(657,-1260,-3324),(3540,540,495)),0,2,175⟩
/-- Rotation entry 1478 in the panel certificates modulo 241. -/
def e241_1478 : Entry := ⟨((2385,-2340,1380),(-2676,-2340,657),(-468,1455,3276)),0,2,180⟩
/-- Rotation entry 1479 in the panel certificates modulo 241. -/
def e241_1479 : Entry := ⟨((-288,-3600,-159),(-3591,300,-288),(-300,-135,3600)),0,2,198⟩
/-- Rotation entry 1480 in the panel certificates modulo 241. -/
def e241_1480 : Entry := ⟨((408,720,3519),(-1881,3060,-408),(-3060,-1785,720)),0,2,213⟩
/-- Rotation entry 1481 in the panel certificates modulo 241. -/
def e241_1481 : Entry := ⟨((720,3060,1785),(3264,135,-1548),(1377,-1920,2736)),0,2,221⟩
/-- Rotation entry 1482 in the panel certificates modulo 241. -/
def e241_1482 : Entry := ⟨((2676,-2385,-468),(2340,2340,1455),(-657,-1380,3276)),0,3,37⟩
/-- Rotation entry 1483 in the panel certificates modulo 241. -/
def e241_1483 : Entry := ⟨((1692,-2535,1944),(-1056,-2520,-2367),(3015,540,-1920)),0,3,121⟩
/-- Rotation entry 1484 in the panel certificates modulo 241. -/
def e241_1484 : Entry := ⟨((1224,2535,2268),(240,2340,-2745),(3393,-1080,-624)),0,3,135⟩
/-- Rotation entry 1485 in the panel certificates modulo 241. -/
def e241_1485 : Entry := ⟨((-1584,-3015,1212),(-2913,720,-2016),(1440,-1860,-2745)),0,3,136⟩
/-- Rotation entry 1486 in the panel certificates modulo 241. -/
def e241_1486 : Entry := ⟨((1380,2340,2385),(657,2340,-2676),(3276,-1455,-468)),0,3,144⟩
/-- Rotation entry 1487 in the panel certificates modulo 241. -/
def e241_1487 : Entry := ⟨((288,-3600,-159),(3591,300,-288),(300,-135,3600)),0,3,195⟩
/-- Rotation entry 1488 in the panel certificates modulo 241. -/
def e241_1488 : Entry := ⟨((-2340,-1080,2535),(-2340,2535,-1080),(-1455,-2340,-2340)),0,0,13⟩
/-- Rotation entry 1489 in the panel certificates modulo 241. -/
def e241_1489 : Entry := ⟨((-540,2520,2535),(-1260,2265,-2520),(3345,1260,-540)),0,0,63⟩
/-- Rotation entry 1490 in the panel certificates modulo 241. -/
def e241_1490 : Entry := ⟨((2340,-2745,240),(1380,1440,3015),(-2385,-1860,1980)),0,0,68⟩
/-- Rotation entry 1491 in the panel certificates modulo 241. -/
def e241_1491 : Entry := ⟨((-1575,-3240,300),(-1260,300,-3375),(-3000,1575,1260)),0,0,102⟩
/-- Rotation entry 1492 in the panel certificates modulo 241. -/
def e241_1492 : Entry := ⟨((-240,-2340,2745),(3015,1380,1440),(1980,-2385,-1860)),0,0,135⟩
/-- Rotation entry 1493 in the panel certificates modulo 241. -/
def e241_1493 : Entry := ⟨((-1455,3060,1260),(3060,720,1785),(-1260,-1785,2880)),0,0,214⟩
/-- Rotation entry 1494 in the panel certificates modulo 241. -/
def e241_1494 : Entry := ⟨((-2245,-1490,2410),(890,-3290,-1205),(2690,-155,2410)),4,0,4⟩
/-- Rotation entry 1495 in the panel certificates modulo 241. -/
def e241_1495 : Entry := ⟨((3355,1010,890),(1210,-3310,-805),(-590,-1045,3410)),4,0,18⟩
/-- Rotation entry 1496 in the panel certificates modulo 241. -/
def e241_1496 : Entry := ⟨((590,-3410,1045),(1210,-805,-3310),(-3355,-890,-1010)),4,0,21⟩
/-- Rotation entry 1497 in the panel certificates modulo 241. -/
def e241_1497 : Entry := ⟨((230,1435,3310),(-3190,1630,-485),(1685,2890,-1370)),4,0,37⟩
/-- Rotation entry 1498 in the panel certificates modulo 241. -/
def e241_1498 : Entry := ⟨((2885,1570,1510),(-2170,2290,1765),(-190,-2315,2770)),4,0,41⟩
/-- Rotation entry 1499 in the panel certificates modulo 241. -/
def e241_1499 : Entry := ⟨((-1285,2170,2590),(-770,2510,-2485),(3290,1435,430)),4,0,50⟩
/-- Rotation entry 1500 in the panel certificates modulo 241. -/
def e241_1500 : Entry := ⟨((890,-1010,3355),(-805,3310,1210),(3410,1045,-590)),4,0,52⟩
/-- Rotation entry 1501 in the panel certificates modulo 241. -/
def e241_1501 : Entry := ⟨((2410,-2245,1490),(1205,-890,-3290),(2410,2690,155)),4,0,65⟩
/-- Rotation entry 1502 in the panel certificates modulo 241. -/
def e241_1502 : Entry := ⟨((2770,-715,2210),(715,-3010,-1870),(-2210,-1870,2165)),4,0,87⟩
/-- Rotation entry 1503 in the panel certificates modulo 241. -/
def e241_1503 : Entry := ⟨((2315,2290,1570),(2770,-1765,-1510),(190,-2170,2885)),4,0,104⟩
/-- Rotation entry 1504 in the panel certificates modulo 241. -/
def e241_1504 : Entry := ⟨((1045,-3310,1010),(-3410,-805,890),(590,1210,3355)),4,0,118⟩
/-- Rotation entry 1505 in the panel certificates modulo 241. -/
def e241_1505 : Entry := ⟨((485,-1370,3310),(3190,1685,230),(-1630,2890,1435)),4,0,127⟩
/-- Rotation entry 1506 in the panel certificates modulo 241. -/
def e241_1506 : Entry := ⟨((2165,-2630,1210),(2470,890,-2485),(1510,2315,2330)),4,0,132⟩
/-- Rotation entry 1507 in the panel certificates modulo 241. -/
def e241_1507 : Entry := ⟨((-2030,-790,2885),(-85,-3470,-1010),(2990,-635,1930)),4,0,134⟩
/-- Rotation entry 1508 in the panel certificates modulo 241. -/
def e241_1508 : Entry := ⟨((-1010,-1930,2885),(3470,-635,790),(-85,-2990,-2030)),4,0,140⟩
/-- Rotation entry 1509 in the panel certificates modulo 241. -/
def e241_1509 : Entry := ⟨((-2645,-1090,2210),(910,-3445,-610),(-2290,-110,-2795)),4,0,145⟩
/-- Rotation entry 1510 in the panel certificates modulo 241. -/
def e241_1510 : Entry := ⟨((1210,-3355,590),(-3310,-1010,1045),(805,890,3410)),4,0,158⟩
/-- Rotation entry 1511 in the panel certificates modulo 241. -/
def e241_1511 : Entry := ⟨((965,-3110,1570),(2330,-635,-2690),(-2590,-1730,-1835)),4,0,165⟩
/-- Rotation entry 1512 in the panel certificates modulo 241. -/
def e241_1512 : Entry := ⟨((1090,2645,2210),(3445,-910,-610),(-110,-2290,2795)),4,0,168⟩
/-- Rotation entry 1513 in the panel certificates modulo 241. -/
def e241_1513 : Entry := ⟨((-350,-2635,2450),(3490,350,875),(875,-2450,-2510)),4,0,180⟩
/-- Rotation entry 1514 in the panel certificates modulo 241. -/
def e241_1514 : Entry := ⟨((-2395,2590,790),(2690,2155,1090),(-310,-1310,3355)),4,0,196⟩
/-- Rotation entry 1515 in the panel certificates modulo 241. -/
def e241_1515 : Entry := ⟨((-2290,-2645,910),(-110,-1090,-3445),(2795,-2210,610)),4,0,197⟩
/-- Rotation entry 1516 in the panel certificates modulo 241. -/
def e241_1516 : Entry := ⟨((-1510,-2165,2470),(-2330,-1210,-2485),(2315,-2630,-890)),4,0,242⟩
/-- Rotation entry 1517 in the panel certificates modulo 241. -/
def e241_1517 : Entry := ⟨((-1881,-1080,2892),(-2508,-1440,-2169),(1800,-3135,0)),0,2,1⟩
/-- Rotation entry 1518 in the panel certificates modulo 241. -/
def e241_1518 : Entry := ⟨((705,-3240,1440),(3456,300,-1017),(-792,-1575,-3156)),0,2,23⟩
/-- Rotation entry 1519 in the panel certificates modulo 241. -/
def e241_1519 : Entry := ⟨((-2676,-2385,-468),(-2340,2340,1455),(657,-1380,3276)),0,2,44⟩
/-- Rotation entry 1520 in the panel certificates modulo 241. -/
def e241_1520 : Entry := ⟨((159,-1440,3312),(3312,1380,441),(1440,-3015,-1380)),0,2,106⟩
/-- Rotation entry 1521 in the panel certificates modulo 241. -/
def e241_1521 : Entry := ⟨((-1584,1440,2913),(-1212,2745,-2016),(-3015,-1860,-720)),0,2,122⟩
/-- Rotation entry 1522 in the panel certificates modulo 241. -/
def e241_1522 : Entry := ⟨((-1380,2340,2385),(-657,2340,-2676),(-3276,-1455,-468)),0,2,141⟩
/-- Rotation entry 1523 in the panel certificates modulo 241. -/
def e241_1523 : Entry := ⟨((-1224,2535,2268),(-240,2340,-2745),(-3393,-1080,-624)),0,2,150⟩
/-- Rotation entry 1524 in the panel certificates modulo 241. -/
def e241_1524 : Entry := ⟨((2745,-2340,-240),(2268,2535,1224),(-624,-1080,3393)),0,2,157⟩
/-- Rotation entry 1525 in the panel certificates modulo 241. -/
def e241_1525 : Entry := ⟨((300,-1260,3375),(-1647,-3060,-996),(3204,-1455,-828)),0,2,162⟩
/-- Rotation entry 1526 in the panel certificates modulo 241. -/
def e241_1526 : Entry := ⟨((-3564,540,273),(495,3540,-540),(348,495,3564)),0,2,164⟩
/-- Rotation entry 1527 in the panel certificates modulo 241. -/
def e241_1527 : Entry := ⟨((1980,-240,3015),(-57,3600,324),(-3024,-225,1968)),0,2,185⟩
/-- Rotation entry 1528 in the panel certificates modulo 241. -/
def e241_1528 : Entry := ⟨((828,-3375,-996),(-3204,-300,-1647),(-1455,-1260,3060)),0,2,212⟩
/-- Rotation entry 1529 in the panel certificates modulo 241. -/
def e241_1529 : Entry := ⟨((1785,-1260,2880),(2412,-1575,-2184),(2016,3000,63)),0,2,216⟩
/-- Rotation entry 1530 in the panel certificates modulo 241. -/
def e241_1530 : Entry := ⟨((504,-3135,1728),(3303,1080,996),(1380,-1440,-3015)),0,3,73⟩
/-- Rotation entry 1531 in the panel certificates modulo 241. -/
def e241_1531 : Entry := ⟨((-324,-3345,1332),(-657,-1260,-3324),(-3540,540,495)),0,3,174⟩
/-- Rotation entry 1532 in the panel certificates modulo 241. -/
def e241_1532 : Entry := ⟨((0,3615,0),(0,0,3615),(3615,0,0)),0,0,0⟩
/-- Rotation entry 1533 in the panel certificates modulo 241. -/
def e241_1533 : Entry := ⟨((0,0,3615),(0,3615,0),(3615,0,0)),0,0,0⟩
/-- Rotation entry 1534 in the panel certificates modulo 241. -/
def e241_1534 : Entry := ⟨((1205,-2410,-2410),(-2410,1205,-2410),(-2410,-2410,1205)),1,0,0⟩
/-- Rotation entry 1535 in the panel certificates modulo 241. -/
def e241_1535 : Entry := ⟨((2410,2410,1205),(-2410,1205,2410),(1205,-2410,2410)),2,0,0⟩
/-- Rotation entry 1536 in the panel certificates modulo 241. -/
def e241_1536 : Entry := ⟨((2410,1205,2410),(-2410,2410,1205),(1205,2410,-2410)),3,0,0⟩
/-- Rotation entry 1537 in the panel certificates modulo 241. -/
def e241_1537 : Entry := ⟨((2410,1205,-2410),(-1205,-2410,-2410),(-2410,2410,-1205)),4,0,0⟩
/-- Rotation entry 1538 in the panel certificates modulo 241. -/
def e241_1538 : Entry := ⟨((-1205,-2410,-2410),(2410,1205,-2410),(2410,-2410,1205)),4,0,0⟩
/-- Rotation entry 1539 in the panel certificates modulo 241. -/
def e241_1539 : Entry := ⟨((0,0,-3615),(2169,2892,0),(2892,-2169,0)),0,1,0⟩
/-- Rotation entry 1540 in the panel certificates modulo 241. -/
def e241_1540 : Entry := ⟨((0,-3615,0),(2169,0,2892),(2892,0,-2169)),0,2,0⟩
/-- Rotation entry 1541 in the panel certificates modulo 241. -/
def e241_1541 : Entry := ⟨((0,-3615,0),(-2169,0,2892),(-2892,0,-2169)),0,3,0⟩
/-- Rotation entry 1542 in the panel certificates modulo 241. -/
def e241_1542 : Entry := ⟨((0,0,-3615),(-2169,2892,0),(-2892,-2169,0)),0,4,0⟩
/-- Rotation entry 1543 in the panel certificates modulo 241. -/
def e241_1543 : Entry := ⟨((3615,0,0),(0,-2892,2169),(0,-2169,-2892)),0,5,0⟩
/-- Rotation entry 1544 in the panel certificates modulo 241. -/
def e241_1544 : Entry := ⟨((3615,0,0),(0,2169,-2892),(0,-2892,-2169)),0,6,0⟩
/-- Rotation entry 1545 in the panel certificates modulo 241. -/
def e241_1545 : Entry := ⟨((-1205,-2410,-2410),(2410,-2410,1205),(2410,1205,-2410)),4,0,0⟩
/-- Rotation entry 1546 in the panel certificates modulo 241. -/
def e241_1546 : Entry := ⟨((2410,-2410,1205),(-1205,-2410,-2410),(-2410,-1205,2410)),4,0,0⟩
/-- Rotation entry 1547 in the panel certificates modulo 241. -/
def e241_1547 : Entry := ⟨((2169,0,-2892),(2892,0,2169),(0,3615,0)),0,3,0⟩
/-- Rotation entry 1548 in the panel certificates modulo 241. -/
def e241_1548 : Entry := ⟨((2169,-2892,0),(2892,2169,0),(0,0,3615)),0,4,0⟩
/-- Rotation entry 1549 in the panel certificates modulo 241. -/
def e241_1549 : Entry := ⟨((2892,2169,0),(2169,-2892,0),(0,0,-3615)),0,4,0⟩
/-- Rotation entry 1550 in the panel certificates modulo 241. -/
def e241_1550 : Entry := ⟨((3135,1800,0),(0,0,3615),(-1800,3135,0)),0,0,1⟩
/-- Rotation entry 1551 in the panel certificates modulo 241. -/
def e241_1551 : Entry := ⟨((3135,0,1800),(0,3615,0),(1800,0,-3135)),0,0,2⟩
/-- Rotation entry 1552 in the panel certificates modulo 241. -/
def e241_1552 : Entry := ⟨((2265,2520,1260),(2520,-2535,540),(1260,540,-3345)),0,0,5⟩
/-- Rotation entry 1553 in the panel certificates modulo 241. -/
def e241_1553 : Entry := ⟨((2520,-2535,-540),(-1260,-540,-3345),(2265,2520,-1260)),0,0,6⟩
/-- Rotation entry 1554 in the panel certificates modulo 241. -/
def e241_1554 : Entry := ⟨((2520,540,-2535),(2265,1260,2520),(-1260,3345,-540)),0,0,7⟩
/-- Rotation entry 1555 in the panel certificates modulo 241. -/
def e241_1555 : Entry := ⟨((1260,-3345,-540),(-2520,-540,-2535),(2265,1260,-2520)),0,0,8⟩
/-- Rotation entry 1556 in the panel certificates modulo 241. -/
def e241_1556 : Entry := ⟨((-1260,-3345,-540),(-2265,1260,-2520),(2520,-540,-2535)),0,0,9⟩
/-- Rotation entry 1557 in the panel certificates modulo 241. -/
def e241_1557 : Entry := ⟨((1260,-540,-3345),(-2520,-2535,-540),(2265,-2520,1260)),0,0,11⟩
/-- Rotation entry 1558 in the panel certificates modulo 241. -/
def e241_1558 : Entry := ⟨((2340,-2535,1080),(-1455,-2340,-2340),(2340,1080,-2535)),0,0,13⟩
/-- Rotation entry 1559 in the panel certificates modulo 241. -/
def e241_1559 : Entry := ⟨((1455,-2340,-2340),(-2340,-2535,1080),(2340,-1080,2535)),0,0,16⟩
/-- Rotation entry 1560 in the panel certificates modulo 241. -/
def e241_1560 : Entry := ⟨((3240,-1185,1080),(-1440,-1080,3135),(-705,-3240,-1440)),0,0,17⟩
/-- Rotation entry 1561 in the panel certificates modulo 241. -/
def e241_1561 : Entry := ⟨((3240,-1185,-1080),(1440,1080,3135),(705,3240,-1440)),0,0,18⟩
/-- Rotation entry 1562 in the panel certificates modulo 241. -/
def e241_1562 : Entry := ⟨((3240,1080,-1185),(-1440,3135,-1080),(-705,-1440,-3240)),0,0,19⟩
/-- Rotation entry 1563 in the panel certificates modulo 241. -/
def e241_1563 : Entry := ⟨((705,1440,-3240),(3240,1080,1185),(1440,-3135,-1080)),0,0,20⟩
/-- Rotation entry 1564 in the panel certificates modulo 241. -/
def e241_1564 : Entry := ⟨((3240,-1080,-1185),(1440,3135,1080),(705,-1440,3240)),0,0,21⟩
/-- Rotation entry 1565 in the panel certificates modulo 241. -/
def e241_1565 : Entry := ⟨((705,-3240,1440),(3240,1185,1080),(1440,-1080,-3135)),0,0,23⟩
/-- Rotation entry 1566 in the panel certificates modulo 241. -/
def e241_1566 : Entry := ⟨((1185,-3240,-1080),(-3240,-705,-1440),(-1080,-1440,3135)),0,0,25⟩
/-- Rotation entry 1567 in the panel certificates modulo 241. -/
def e241_1567 : Entry := ⟨((1185,-1080,-3240),(-3240,-1440,-705),(-1080,3135,-1440)),0,0,27⟩
/-- Rotation entry 1568 in the panel certificates modulo 241. -/
def e241_1568 : Entry := ⟨((1080,-3135,-1440),(-3240,-1440,705),(-1185,1080,-3240)),0,0,28⟩
/-- Rotation entry 1569 in the panel certificates modulo 241. -/
def e241_1569 : Entry := ⟨((-1080,-3135,-1440),(3240,-1440,705),(1185,1080,-3240)),0,0,29⟩
/-- Rotation entry 1570 in the panel certificates modulo 241. -/
def e241_1570 : Entry := ⟨((-1185,-1080,-3240),(-3240,1440,705),(1080,3135,-1440)),0,0,30⟩
/-- Rotation entry 1571 in the panel certificates modulo 241. -/
def e241_1571 : Entry := ⟨((1185,3240,-1080),(-1080,1440,3135),(3240,-705,1440)),0,0,31⟩
/-- Rotation entry 1572 in the panel certificates modulo 241. -/
def e241_1572 : Entry := ⟨((3240,-705,-1440),(-1185,-3240,-1080),(-1080,1440,-3135)),0,0,32⟩
/-- Rotation entry 1573 in the panel certificates modulo 241. -/
def e241_1573 : Entry := ⟨((2535,-2520,-540),(2520,2265,1260),(540,1260,-3345)),0,0,33⟩
/-- Rotation entry 1574 in the panel certificates modulo 241. -/
def e241_1574 : Entry := ⟨((1080,2340,-2535),(-2340,-1455,-2340),(2535,-2340,-1080)),0,0,35⟩
/-- Rotation entry 1575 in the panel certificates modulo 241. -/
def e241_1575 : Entry := ⟨((2535,-2340,1080),(-1080,-2340,-2535),(2340,1455,-2340)),0,0,36⟩
/-- Rotation entry 1576 in the panel certificates modulo 241. -/
def e241_1576 : Entry := ⟨((1080,-2535,2340),(-2340,-2340,-1455),(2535,-1080,-2340)),0,0,37⟩
/-- Rotation entry 1577 in the panel certificates modulo 241. -/
def e241_1577 : Entry := ⟨((1080,-2535,-2340),(-2535,1080,-2340),(2340,2340,-1455)),0,0,38⟩
/-- Rotation entry 1578 in the panel certificates modulo 241. -/
def e241_1578 : Entry := ⟨((2535,-540,-2520),(540,-3345,1260),(2520,1260,2265)),0,0,39⟩
/-- Rotation entry 1579 in the panel certificates modulo 241. -/
def e241_1579 : Entry := ⟨((2520,1260,-2265),(-540,3345,1260),(2535,-540,2520)),0,0,40⟩
/-- Rotation entry 1580 in the panel certificates modulo 241. -/
def e241_1580 : Entry := ⟨((2535,1080,-2340),(-1080,-2535,-2340),(2340,-2340,1455)),0,0,43⟩
/-- Rotation entry 1581 in the panel certificates modulo 241. -/
def e241_1581 : Entry := ⟨((2340,-2340,-1455),(-1080,-2535,2340),(2535,1080,2340)),0,0,44⟩
/-- Rotation entry 1582 in the panel certificates modulo 241. -/
def e241_1582 : Entry := ⟨((2340,-1455,2340),(1080,-2340,-2535),(2535,2340,-1080)),0,0,45⟩
/-- Rotation entry 1583 in the panel certificates modulo 241. -/
def e241_1583 : Entry := ⟨((2520,-2265,1260),(-540,1260,3345),(2535,2520,-540)),0,0,47⟩
/-- Rotation entry 1584 in the panel certificates modulo 241. -/
def e241_1584 : Entry := ⟨((-540,1260,-3345),(-2535,-2520,-540),(2520,-2265,-1260)),0,0,48⟩
/-- Rotation entry 1585 in the panel certificates modulo 241. -/
def e241_1585 : Entry := ⟨((3135,-1440,-1080),(-1440,-705,-3240),(-1080,-3240,1185)),0,0,49⟩
/-- Rotation entry 1586 in the panel certificates modulo 241. -/
def e241_1586 : Entry := ⟨((1440,705,-3240),(-3135,1440,-1080),(1080,3240,1185)),0,0,50⟩
/-- Rotation entry 1587 in the panel certificates modulo 241. -/
def e241_1587 : Entry := ⟨((3135,-1080,-1440),(-1440,-3240,-705),(-1080,1185,-3240)),0,0,51⟩
/-- Rotation entry 1588 in the panel certificates modulo 241. -/
def e241_1588 : Entry := ⟨((3135,-1080,1440),(-1440,-3240,705),(1080,-1185,-3240)),0,0,52⟩
/-- Rotation entry 1589 in the panel certificates modulo 241. -/
def e241_1589 : Entry := ⟨((1440,-3240,705),(-1080,-1185,-3240),(3135,1080,-1440)),0,0,53⟩
/-- Rotation entry 1590 in the panel certificates modulo 241. -/
def e241_1590 : Entry := ⟨((1080,1185,-3240),(3135,1080,1440),(1440,-3240,-705)),0,0,54⟩
/-- Rotation entry 1591 in the panel certificates modulo 241. -/
def e241_1591 : Entry := ⟨((3135,1440,-1080),(-1440,705,-3240),(1080,-3240,-1185)),0,0,55⟩
/-- Rotation entry 1592 in the panel certificates modulo 241. -/
def e241_1592 : Entry := ⟨((1440,-705,-3240),(-3135,-1440,-1080),(-1080,3240,-1185)),0,0,56⟩
/-- Rotation entry 1593 in the panel certificates modulo 241. -/
def e241_1593 : Entry := ⟨((540,2520,-2535),(-3345,1260,540),(-1260,-2265,-2520)),0,0,57⟩
/-- Rotation entry 1594 in the panel certificates modulo 241. -/
def e241_1594 : Entry := ⟨((1260,2265,-2520),(-3345,1260,-540),(-540,-2520,-2535)),0,0,58⟩
/-- Rotation entry 1595 in the panel certificates modulo 241. -/
def e241_1595 : Entry := ⟨((3345,-540,1260),(-1260,-2520,2265),(-540,2535,2520)),0,0,60⟩
/-- Rotation entry 1596 in the panel certificates modulo 241. -/
def e241_1596 : Entry := ⟨((-540,-2535,-2520),(1260,-2520,2265),(3345,540,-1260)),0,0,61⟩
/-- Rotation entry 1597 in the panel certificates modulo 241. -/
def e241_1597 : Entry := ⟨((3345,540,1260),(-540,-2535,2520),(1260,-2520,-2265)),0,0,62⟩
/-- Rotation entry 1598 in the panel certificates modulo 241. -/
def e241_1598 : Entry := ⟨((3345,1260,-540),(-1260,2265,-2520),(-540,2520,2535)),0,0,63⟩
/-- Rotation entry 1599 in the panel certificates modulo 241. -/
def e241_1599 : Entry := ⟨((3345,1260,540),(-540,2520,-2535),(1260,-2265,-2520)),0,0,64⟩
/-- Rotation entry 1600 in the panel certificates modulo 241. -/
def e241_1600 : Entry := ⟨((0,1800,-3135),(0,3135,1800),(3615,0,0)),0,0,65⟩
/-- Rotation entry 1601 in the panel certificates modulo 241. -/
def e241_1601 : Entry := ⟨((1980,-240,-3015),(2385,2340,1380),(-1860,2745,-1440)),0,0,67⟩
/-- Rotation entry 1602 in the panel certificates modulo 241. -/
def e241_1602 : Entry := ⟨((2340,-2745,240),(1380,1440,3015),(2385,1860,-1980)),0,0,68⟩
/-- Rotation entry 1603 in the panel certificates modulo 241. -/
def e241_1603 : Entry := ⟨((2385,1980,1860),(-1380,3015,-1440),(2340,-240,-2745)),0,0,69⟩
/-- Rotation entry 1604 in the panel certificates modulo 241. -/
def e241_1604 : Entry := ⟨((2385,1380,-2340),(-1860,-1440,-2745),(1980,-3015,240)),0,0,70⟩
/-- Rotation entry 1605 in the panel certificates modulo 241. -/
def e241_1605 : Entry := ⟨((1860,-1440,-2745),(-2385,1380,-2340),(1980,3015,-240)),0,0,71⟩
/-- Rotation entry 1606 in the panel certificates modulo 241. -/
def e241_1606 : Entry := ⟨((2385,-1980,-1860),(2340,240,2745),(1380,3015,-1440)),0,0,72⟩
/-- Rotation entry 1607 in the panel certificates modulo 241. -/
def e241_1607 : Entry := ⟨((1380,-1440,-3015),(-2340,-2745,240),(2385,-1860,1980)),0,0,73⟩
/-- Rotation entry 1608 in the panel certificates modulo 241. -/
def e241_1608 : Entry := ⟨((3240,-1575,300),(1575,3000,-1260),(-300,-1260,-3375)),0,0,76⟩
/-- Rotation entry 1609 in the panel certificates modulo 241. -/
def e241_1609 : Entry := ⟨((3240,-300,-1575),(-1575,-1260,-3000),(-300,3375,-1260)),0,0,77⟩
/-- Rotation entry 1610 in the panel certificates modulo 241. -/
def e241_1610 : Entry := ⟨((1575,300,-3240),(-1260,3375,-300),(3000,1260,1575)),0,0,78⟩
/-- Rotation entry 1611 in the panel certificates modulo 241. -/
def e241_1611 : Entry := ⟨((1260,3375,-300),(-1575,300,-3240),(3000,-1260,-1575)),0,0,79⟩
/-- Rotation entry 1612 in the panel certificates modulo 241. -/
def e241_1612 : Entry := ⟨((1575,-1260,-3000),(-3240,-300,-1575),(-300,-3375,1260)),0,0,80⟩
/-- Rotation entry 1613 in the panel certificates modulo 241. -/
def e241_1613 : Entry := ⟨((3240,1575,-300),(-300,1260,3375),(-1575,3000,-1260)),0,0,81⟩
/-- Rotation entry 1614 in the panel certificates modulo 241. -/
def e241_1614 : Entry := ⟨((1575,-3240,-300),(1260,300,3375),(-3000,-1575,1260)),0,0,82⟩
/-- Rotation entry 1615 in the panel certificates modulo 241. -/
def e241_1615 : Entry := ⟨((1920,540,-3015),(135,3540,720),(-3060,495,-1860)),0,0,83⟩
/-- Rotation entry 1616 in the panel certificates modulo 241. -/
def e241_1616 : Entry := ⟨((3540,-495,-540),(-135,-3060,1920),(720,1860,3015)),0,0,84⟩
/-- Rotation entry 1617 in the panel certificates modulo 241. -/
def e241_1617 : Entry := ⟨((-135,-1920,-3060),(-720,3015,-1860),(3540,540,-495)),0,0,85⟩
/-- Rotation entry 1618 in the panel certificates modulo 241. -/
def e241_1618 : Entry := ⟨((3060,1860,495),(-1920,3015,540),(135,720,-3540)),0,0,86⟩
/-- Rotation entry 1619 in the panel certificates modulo 241. -/
def e241_1619 : Entry := ⟨((3060,-1860,-495),(135,-720,3540),(1920,3015,540)),0,0,87⟩
/-- Rotation entry 1620 in the panel certificates modulo 241. -/
def e241_1620 : Entry := ⟨((135,-1920,-3060),(-720,-3015,1860),(-3540,540,-495)),0,0,88⟩
/-- Rotation entry 1621 in the panel certificates modulo 241. -/
def e241_1621 : Entry := ⟨((3540,495,540),(-720,1860,3015),(-135,3060,-1920)),0,0,89⟩
/-- Rotation entry 1622 in the panel certificates modulo 241. -/
def e241_1622 : Entry := ⟨((1920,-540,3015),(-135,3540,720),(3060,495,-1860)),0,0,90⟩
/-- Rotation entry 1623 in the panel certificates modulo 241. -/
def e241_1623 : Entry := ⟨((1860,720,-3015),(-495,3540,540),(3060,135,1920)),0,0,91⟩
/-- Rotation entry 1624 in the panel certificates modulo 241. -/
def e241_1624 : Entry := ⟨((-540,-1920,-3015),(495,-3060,1860),(3540,135,-720)),0,0,92⟩
/-- Rotation entry 1625 in the panel certificates modulo 241. -/
def e241_1625 : Entry := ⟨((495,-1860,-3060),(-540,3015,-1920),(3540,720,135)),0,0,93⟩
/-- Rotation entry 1626 in the panel certificates modulo 241. -/
def e241_1626 : Entry := ⟨((1860,3015,720),(3060,-1920,135),(495,540,-3540)),0,0,95⟩
/-- Rotation entry 1627 in the panel certificates modulo 241. -/
def e241_1627 : Entry := ⟨((540,3015,-1920),(-495,-1860,-3060),(3540,-720,-135)),0,0,96⟩
/-- Rotation entry 1628 in the panel certificates modulo 241. -/
def e241_1628 : Entry := ⟨((3540,-135,720),(495,3060,-1860),(540,-1920,-3015)),0,0,97⟩
/-- Rotation entry 1629 in the panel certificates modulo 241. -/
def e241_1629 : Entry := ⟨((495,3540,540),(-1860,720,-3015),(3060,-135,-1920)),0,0,98⟩
/-- Rotation entry 1630 in the panel certificates modulo 241. -/
def e241_1630 : Entry := ⟨((1575,-3240,300),(-1260,-300,3375),(3000,1575,1260)),0,0,99⟩
/-- Rotation entry 1631 in the panel certificates modulo 241. -/
def e241_1631 : Entry := ⟨((-1575,-300,-3240),(-1260,3375,300),(3000,1260,-1575)),0,0,100⟩
/-- Rotation entry 1632 in the panel certificates modulo 241. -/
def e241_1632 : Entry := ⟨((1575,-300,-3240),(1260,3375,300),(-3000,1260,-1575)),0,0,101⟩
/-- Rotation entry 1633 in the panel certificates modulo 241. -/
def e241_1633 : Entry := ⟨((2745,-2340,240),(-1860,-2385,-1980),(-1440,-1380,3015)),0,0,103⟩
/-- Rotation entry 1634 in the panel certificates modulo 241. -/
def e241_1634 : Entry := ⟨((2745,-1440,-1860),(2340,1380,2385),(-240,-3015,1980)),0,0,105⟩
/-- Rotation entry 1635 in the panel certificates modulo 241. -/
def e241_1635 : Entry := ⟨((1440,-3015,-1380),(-1860,-1980,2385),(2745,240,2340)),0,0,106⟩
/-- Rotation entry 1636 in the panel certificates modulo 241. -/
def e241_1636 : Entry := ⟨((2745,-240,-2340),(1860,-1980,2385),(1440,3015,1380)),0,0,107⟩
/-- Rotation entry 1637 in the panel certificates modulo 241. -/
def e241_1637 : Entry := ⟨((2745,1860,-1440),(240,1980,3015),(-2340,2385,-1380)),0,0,109⟩
/-- Rotation entry 1638 in the panel certificates modulo 241. -/
def e241_1638 : Entry := ⟨((2745,2340,-240),(-1440,1380,-3015),(1860,-2385,-1980)),0,0,110⟩
/-- Rotation entry 1639 in the panel certificates modulo 241. -/
def e241_1639 : Entry := ⟨((3015,-1980,240),(-1380,-2385,-2340),(-1440,-1860,2745)),0,0,111⟩
/-- Rotation entry 1640 in the panel certificates modulo 241. -/
def e241_1640 : Entry := ⟨((1980,2385,-1860),(-3015,1380,-1440),(240,-2340,-2745)),0,0,112⟩
/-- Rotation entry 1641 in the panel certificates modulo 241. -/
def e241_1641 : Entry := ⟨((1860,3060,-495),(720,135,3540),(3015,-1920,-540)),0,0,113⟩
/-- Rotation entry 1642 in the panel certificates modulo 241. -/
def e241_1642 : Entry := ⟨((1920,135,-3060),(-540,-3540,-495),(3015,-720,1860)),0,0,114⟩
/-- Rotation entry 1643 in the panel certificates modulo 241. -/
def e241_1643 : Entry := ⟨((3015,-1860,-720),(540,-495,3540),(-1920,-3060,-135)),0,0,115⟩
/-- Rotation entry 1644 in the panel certificates modulo 241. -/
def e241_1644 : Entry := ⟨((1860,-495,-3060),(-720,-3540,135),(3015,-540,1920)),0,0,116⟩
/-- Rotation entry 1645 in the panel certificates modulo 241. -/
def e241_1645 : Entry := ⟨((-1980,-1860,-2385),(-240,-2745,2340),(3015,-1440,-1380)),0,0,117⟩
/-- Rotation entry 1646 in the panel certificates modulo 241. -/
def e241_1646 : Entry := ⟨((3015,-240,-1980),(1380,-2340,2385),(-1440,-2745,-1860)),0,0,119⟩
/-- Rotation entry 1647 in the panel certificates modulo 241. -/
def e241_1647 : Entry := ⟨((3015,1440,1380),(-1980,1860,2385),(-240,2745,-2340)),0,0,120⟩
/-- Rotation entry 1648 in the panel certificates modulo 241. -/
def e241_1648 : Entry := ⟨((720,-3540,135),(-1860,-495,-3060),(3015,540,-1920)),0,0,121⟩
/-- Rotation entry 1649 in the panel certificates modulo 241. -/
def e241_1649 : Entry := ⟨((3015,720,-1860),(1920,-135,3060),(-540,3540,495)),0,0,123⟩
/-- Rotation entry 1650 in the panel certificates modulo 241. -/
def e241_1650 : Entry := ⟨((720,-135,-3540),(-3015,-1920,-540),(-1860,3060,-495)),0,0,124⟩
/-- Rotation entry 1651 in the panel certificates modulo 241. -/
def e241_1651 : Entry := ⟨((3015,1380,-1440),(-1980,2385,-1860),(240,2340,2745)),0,0,125⟩
/-- Rotation entry 1652 in the panel certificates modulo 241. -/
def e241_1652 : Entry := ⟨((1380,-2385,-2340),(-3015,-1980,240),(-1440,1860,-2745)),0,0,126⟩
/-- Rotation entry 1653 in the panel certificates modulo 241. -/
def e241_1653 : Entry := ⟨((1260,3000,-1575),(300,1575,3240),(-3375,1260,-300)),0,0,127⟩
/-- Rotation entry 1654 in the panel certificates modulo 241. -/
def e241_1654 : Entry := ⟨((3375,-1260,-300),(-1260,-3000,-1575),(-300,-1575,3240)),0,0,129⟩
/-- Rotation entry 1655 in the panel certificates modulo 241. -/
def e241_1655 : Entry := ⟨((1260,-1575,-3000),(-3375,-300,-1260),(-300,-3240,1575)),0,0,130⟩
/-- Rotation entry 1656 in the panel certificates modulo 241. -/
def e241_1656 : Entry := ⟨((1260,-3000,-1575),(-3375,-1260,-300),(-300,1575,-3240)),0,0,132⟩
/-- Rotation entry 1657 in the panel certificates modulo 241. -/
def e241_1657 : Entry := ⟨((3375,300,-1260),(1260,-1575,3000),(300,3240,1575)),0,0,133⟩
/-- Rotation entry 1658 in the panel certificates modulo 241. -/
def e241_1658 : Entry := ⟨((3015,1380,1440),(-1980,2385,1860),(-240,-2340,2745)),0,0,135⟩
/-- Rotation entry 1659 in the panel certificates modulo 241. -/
def e241_1659 : Entry := ⟨((1440,-1860,-2745),(1380,-2385,2340),(3015,1980,240)),0,0,136⟩
/-- Rotation entry 1660 in the panel certificates modulo 241. -/
def e241_1660 : Entry := ⟨((1860,-3060,-495),(-720,135,-3540),(3015,1920,-540)),0,0,138⟩
/-- Rotation entry 1661 in the panel certificates modulo 241. -/
def e241_1661 : Entry := ⟨((1920,-3060,135),(-540,-495,-3540),(3015,1860,-720)),0,0,140⟩
/-- Rotation entry 1662 in the panel certificates modulo 241. -/
def e241_1662 : Entry := ⟨((1440,2745,-1860),(-3015,240,-1980),(-1380,2340,2385)),0,0,141⟩
/-- Rotation entry 1663 in the panel certificates modulo 241. -/
def e241_1663 : Entry := ⟨((240,-2745,-2340),(-3015,-1440,1380),(1980,-1860,2385)),0,0,142⟩
/-- Rotation entry 1664 in the panel certificates modulo 241. -/
def e241_1664 : Entry := ⟨((3015,-1440,1380),(-240,-2745,-2340),(1980,1860,-2385)),0,0,143⟩
/-- Rotation entry 1665 in the panel certificates modulo 241. -/
def e241_1665 : Entry := ⟨((3015,240,-1980),(-1440,2745,-1860),(-1380,-2340,-2385)),0,0,144⟩
/-- Rotation entry 1666 in the panel certificates modulo 241. -/
def e241_1666 : Entry := ⟨((3015,-1860,720),(1920,3060,-135),(-540,495,3540)),0,0,145⟩
/-- Rotation entry 1667 in the panel certificates modulo 241. -/
def e241_1667 : Entry := ⟨((3015,-540,-1920),(-720,-3540,-135),(-1860,495,-3060)),0,0,146⟩
/-- Rotation entry 1668 in the panel certificates modulo 241. -/
def e241_1668 : Entry := ⟨((720,135,-3540),(-1860,-3060,-495),(3015,-1920,540)),0,0,147⟩
/-- Rotation entry 1669 in the panel certificates modulo 241. -/
def e241_1669 : Entry := ⟨((3015,-720,-1860),(540,3540,-495),(-1920,-135,-3060)),0,0,148⟩
/-- Rotation entry 1670 in the panel certificates modulo 241. -/
def e241_1670 : Entry := ⟨((-1980,-2385,-1860),(-240,2340,-2745),(3015,-1380,-1440)),0,0,150⟩
/-- Rotation entry 1671 in the panel certificates modulo 241. -/
def e241_1671 : Entry := ⟨((2745,1860,1440),(-2340,2385,1380),(240,1980,-3015)),0,0,151⟩
/-- Rotation entry 1672 in the panel certificates modulo 241. -/
def e241_1672 : Entry := ⟨((1440,-1380,-3015),(-1860,2385,-1980),(2745,2340,240)),0,0,152⟩
/-- Rotation entry 1673 in the panel certificates modulo 241. -/
def e241_1673 : Entry := ⟨((2745,-240,2340),(-1440,-3015,1380),(1860,-1980,-2385)),0,0,153⟩
/-- Rotation entry 1674 in the panel certificates modulo 241. -/
def e241_1674 : Entry := ⟨((2340,-1380,2385),(240,-3015,-1980),(2745,1440,-1860)),0,0,154⟩
/-- Rotation entry 1675 in the panel certificates modulo 241. -/
def e241_1675 : Entry := ⟨((2745,-1440,1860),(240,3015,1980),(-2340,-1380,2385)),0,0,155⟩
/-- Rotation entry 1676 in the panel certificates modulo 241. -/
def e241_1676 : Entry := ⟨((2745,240,-2340),(-1860,-1980,-2385),(-1440,3015,-1380)),0,0,156⟩
/-- Rotation entry 1677 in the panel certificates modulo 241. -/
def e241_1677 : Entry := ⟨((1860,2385,-1980),(-1440,-1380,-3015),(2745,-2340,-240)),0,0,157⟩
/-- Rotation entry 1678 in the panel certificates modulo 241. -/
def e241_1678 : Entry := ⟨((3240,-1575,-300),(-1575,-3000,-1260),(-300,-1260,3375)),0,0,159⟩
/-- Rotation entry 1679 in the panel certificates modulo 241. -/
def e241_1679 : Entry := ⟨((3240,-300,1575),(-300,3375,1260),(-1575,-1260,3000)),0,0,160⟩
/-- Rotation entry 1680 in the panel certificates modulo 241. -/
def e241_1680 : Entry := ⟨((3240,300,-1575),(1575,-1260,3000),(-300,-3375,-1260)),0,0,161⟩
/-- Rotation entry 1681 in the panel certificates modulo 241. -/
def e241_1681 : Entry := ⟨((1575,-3000,-1260),(-3240,-1575,-300),(-300,1260,-3375)),0,0,162⟩
/-- Rotation entry 1682 in the panel certificates modulo 241. -/
def e241_1682 : Entry := ⟨((-540,-3015,-1920),(495,1860,-3060),(3540,-720,135)),0,0,166⟩
/-- Rotation entry 1683 in the panel certificates modulo 241. -/
def e241_1683 : Entry := ⟨((-495,1860,-3060),(540,-3015,-1920),(3540,720,-135)),0,0,167⟩
/-- Rotation entry 1684 in the panel certificates modulo 241. -/
def e241_1684 : Entry := ⟨((495,-540,-3540),(-3060,-1920,-135),(-1860,3015,-720)),0,0,168⟩
/-- Rotation entry 1685 in the panel certificates modulo 241. -/
def e241_1685 : Entry := ⟨((3060,135,-1920),(1860,720,3015),(-495,3540,-540)),0,0,169⟩
/-- Rotation entry 1686 in the panel certificates modulo 241. -/
def e241_1686 : Entry := ⟨((495,-3060,-1860),(-540,-1920,3015),(3540,135,720)),0,0,170⟩
/-- Rotation entry 1687 in the panel certificates modulo 241. -/
def e241_1687 : Entry := ⟨((135,-3060,-1920),(720,-1860,3015),(-3540,-495,540)),0,0,171⟩
/-- Rotation entry 1688 in the panel certificates modulo 241. -/
def e241_1688 : Entry := ⟨((3060,495,1860),(-1920,540,3015),(135,-3540,720)),0,0,172⟩
/-- Rotation entry 1689 in the panel certificates modulo 241. -/
def e241_1689 : Entry := ⟨((1920,3015,-540),(-135,720,3540),(3060,-1860,495)),0,0,173⟩
/-- Rotation entry 1690 in the panel certificates modulo 241. -/
def e241_1690 : Entry := ⟨((135,1920,-3060),(-3540,-540,-495),(720,-3015,-1860)),0,0,175⟩
/-- Rotation entry 1691 in the panel certificates modulo 241. -/
def e241_1691 : Entry := ⟨((1920,-3015,540),(135,720,3540),(-3060,-1860,495)),0,0,176⟩
/-- Rotation entry 1692 in the panel certificates modulo 241. -/
def e241_1692 : Entry := ⟨((3060,-495,-1860),(135,3540,-720),(1920,540,3015)),0,0,177⟩
/-- Rotation entry 1693 in the panel certificates modulo 241. -/
def e241_1693 : Entry := ⟨((-135,-3060,-1920),(-720,-1860,3015),(3540,-495,540)),0,0,178⟩
/-- Rotation entry 1694 in the panel certificates modulo 241. -/
def e241_1694 : Entry := ⟨((2385,-2340,1380),(-1860,-2745,-1440),(1980,240,-3015)),0,0,180⟩
/-- Rotation entry 1695 in the panel certificates modulo 241. -/
def e241_1695 : Entry := ⟨((-1860,1440,-2745),(1980,3015,240),(2385,-1380,-2340)),0,0,181⟩
/-- Rotation entry 1696 in the panel certificates modulo 241. -/
def e241_1696 : Entry := ⟨((2340,240,-2745),(1380,3015,1440),(2385,-1980,1860)),0,0,182⟩
/-- Rotation entry 1697 in the panel certificates modulo 241. -/
def e241_1697 : Entry := ⟨((1380,-3015,-1440),(-2340,240,-2745),(2385,1980,-1860)),0,0,183⟩
/-- Rotation entry 1698 in the panel certificates modulo 241. -/
def e241_1698 : Entry := ⟨((2385,1380,2340),(1980,-3015,-240),(1860,1440,-2745)),0,0,184⟩
/-- Rotation entry 1699 in the panel certificates modulo 241. -/
def e241_1699 : Entry := ⟨((1860,-2745,-1440),(-2385,-2340,1380),(1980,-240,3015)),0,0,185⟩
/-- Rotation entry 1700 in the panel certificates modulo 241. -/
def e241_1700 : Entry := ⟨((2385,1860,1980),(-1380,-1440,3015),(2340,-2745,-240)),0,0,186⟩
/-- Rotation entry 1701 in the panel certificates modulo 241. -/
def e241_1701 : Entry := ⟨((-2400,135,-2700),(135,-3600,-300),(2700,300,-2385)),0,0,187⟩
/-- Rotation entry 1702 in the panel certificates modulo 241. -/
def e241_1702 : Entry := ⟨((-135,2400,-2700),(-3600,135,300),(-300,-2700,-2385)),0,0,188⟩
/-- Rotation entry 1703 in the panel certificates modulo 241. -/
def e241_1703 : Entry := ⟨((-135,300,-3600),(-2400,-2700,-135),(2700,-2385,-300)),0,0,190⟩
/-- Rotation entry 1704 in the panel certificates modulo 241. -/
def e241_1704 : Entry := ⟨((2400,-2700,-135),(-135,-300,3600),(2700,2385,300)),0,0,191⟩
/-- Rotation entry 1705 in the panel certificates modulo 241. -/
def e241_1705 : Entry := ⟨((135,2400,-2700),(3600,135,300),(300,-2700,-2385)),0,0,193⟩
/-- Rotation entry 1706 in the panel certificates modulo 241. -/
def e241_1706 : Entry := ⟨((2400,135,-2700),(-135,-3600,-300),(-2700,300,-2385)),0,0,194⟩
/-- Rotation entry 1707 in the panel certificates modulo 241. -/
def e241_1707 : Entry := ⟨((2385,-2700,-300),(300,-135,3600),(-2700,-2400,135)),0,0,195⟩
/-- Rotation entry 1708 in the panel certificates modulo 241. -/
def e241_1708 : Entry := ⟨((-300,-3600,-135),(-2385,300,-2700),(2700,-135,-2400)),0,0,196⟩
/-- Rotation entry 1709 in the panel certificates modulo 241. -/
def e241_1709 : Entry := ⟨((300,135,-3600),(-2385,-2700,-300),(-2700,2400,-135)),0,0,198⟩
/-- Rotation entry 1710 in the panel certificates modulo 241. -/
def e241_1710 : Entry := ⟨((-2385,-300,-2700),(300,-3600,135),(2700,135,-2400)),0,0,199⟩
/-- Rotation entry 1711 in the panel certificates modulo 241. -/
def e241_1711 : Entry := ⟨((-300,-135,-3600),(-2385,-2700,300),(2700,-2400,-135)),0,0,200⟩
/-- Rotation entry 1712 in the panel certificates modulo 241. -/
def e241_1712 : Entry := ⟨((2385,-2700,300),(2700,2400,135),(300,-135,-3600)),0,0,201⟩
/-- Rotation entry 1713 in the panel certificates modulo 241. -/
def e241_1713 : Entry := ⟨((2385,-300,-2700),(-300,-3600,135),(-2700,135,-2400)),0,0,202⟩
/-- Rotation entry 1714 in the panel certificates modulo 241. -/
def e241_1714 : Entry := ⟨((-300,2700,-2385),(135,2400,2700),(3600,135,-300)),0,0,203⟩
/-- Rotation entry 1715 in the panel certificates modulo 241. -/
def e241_1715 : Entry := ⟨((135,3600,-300),(-2400,-135,-2700),(2700,-300,-2385)),0,0,204⟩
/-- Rotation entry 1716 in the panel certificates modulo 241. -/
def e241_1716 : Entry := ⟨((-135,-300,-3600),(2400,-2700,135),(2700,2385,-300)),0,0,205⟩
/-- Rotation entry 1717 in the panel certificates modulo 241. -/
def e241_1717 : Entry := ⟨((-300,-2385,-2700),(-3600,300,135),(-135,-2700,2400)),0,0,206⟩
/-- Rotation entry 1718 in the panel certificates modulo 241. -/
def e241_1718 : Entry := ⟨((3600,300,135),(135,-2700,2400),(-300,2385,2700)),0,0,207⟩
/-- Rotation entry 1719 in the panel certificates modulo 241. -/
def e241_1719 : Entry := ⟨((135,-300,-3600),(-2400,-2700,135),(-2700,2385,-300)),0,0,208⟩
/-- Rotation entry 1720 in the panel certificates modulo 241. -/
def e241_1720 : Entry := ⟨((2400,-135,-2700),(-135,3600,-300),(2700,300,2385)),0,0,209⟩
/-- Rotation entry 1721 in the panel certificates modulo 241. -/
def e241_1721 : Entry := ⟨((300,2700,-2385),(-135,2400,2700),(3600,-135,300)),0,0,210⟩
/-- Rotation entry 1722 in the panel certificates modulo 241. -/
def e241_1722 : Entry := ⟨((1260,-1785,2880),(1455,3060,1260),(3060,-720,-1785)),0,0,211⟩
/-- Rotation entry 1723 in the panel certificates modulo 241. -/
def e241_1723 : Entry := ⟨((1455,1260,-3060),(-1260,-2880,-1785),(-3060,1785,-720)),0,0,212⟩
/-- Rotation entry 1724 in the panel certificates modulo 241. -/
def e241_1724 : Entry := ⟨((1260,-2880,-1785),(-1455,1260,-3060),(-3060,-1785,720)),0,0,213⟩
/-- Rotation entry 1725 in the panel certificates modulo 241. -/
def e241_1725 : Entry := ⟨((3060,720,1785),(-1260,-1785,2880),(-1455,3060,1260)),0,0,214⟩
/-- Rotation entry 1726 in the panel certificates modulo 241. -/
def e241_1726 : Entry := ⟨((-1260,-1455,-3060),(-1785,3060,-720),(2880,1260,-1785)),0,0,215⟩
/-- Rotation entry 1727 in the panel certificates modulo 241. -/
def e241_1727 : Entry := ⟨((720,-3060,-1785),(-1785,1260,-2880),(-3060,-1455,1260)),0,0,216⟩
/-- Rotation entry 1728 in the panel certificates modulo 241. -/
def e241_1728 : Entry := ⟨((720,1785,-3060),(-3060,-1260,-1455),(1785,-2880,-1260)),0,0,217⟩
/-- Rotation entry 1729 in the panel certificates modulo 241. -/
def e241_1729 : Entry := ⟨((2880,-1785,-1260),(-1260,-3060,1455),(-1785,-720,-3060)),0,0,218⟩
/-- Rotation entry 1730 in the panel certificates modulo 241. -/
def e241_1730 : Entry := ⟨((1785,-720,-3060),(-1260,3060,-1455),(2880,1785,1260)),0,0,219⟩
/-- Rotation entry 1731 in the panel certificates modulo 241. -/
def e241_1731 : Entry := ⟨((1785,1260,-2880),(-720,-3060,-1785),(-3060,1455,-1260)),0,0,221⟩
/-- Rotation entry 1732 in the panel certificates modulo 241. -/
def e241_1732 : Entry := ⟨((3060,-1455,-1260),(-720,-3060,1785),(1785,1260,2880)),0,0,223⟩
/-- Rotation entry 1733 in the panel certificates modulo 241. -/
def e241_1733 : Entry := ⟨((1260,-1455,3060),(-1785,-3060,-720),(2880,-1260,-1785)),0,0,224⟩
/-- Rotation entry 1734 in the panel certificates modulo 241. -/
def e241_1734 : Entry := ⟨((1260,-3060,-1455),(1785,-720,3060),(-2880,-1785,1260)),0,0,225⟩
/-- Rotation entry 1735 in the panel certificates modulo 241. -/
def e241_1735 : Entry := ⟨((720,-1785,-3060),(-1785,-2880,1260),(-3060,1260,-1455)),0,0,226⟩
/-- Rotation entry 1736 in the panel certificates modulo 241. -/
def e241_1736 : Entry := ⟨((-720,-1785,-3060),(1785,-2880,1260),(3060,1260,-1455)),0,0,227⟩
/-- Rotation entry 1737 in the panel certificates modulo 241. -/
def e241_1737 : Entry := ⟨((-1260,-3060,-1455),(-2880,1785,-1260),(1785,720,-3060)),0,0,228⟩
/-- Rotation entry 1738 in the panel certificates modulo 241. -/
def e241_1738 : Entry := ⟨((1785,-3060,-720),(-1260,-1455,3060),(2880,1260,1785)),0,0,229⟩
/-- Rotation entry 1739 in the panel certificates modulo 241. -/
def e241_1739 : Entry := ⟨((720,-3060,1785),(-3060,-1455,-1260),(1785,-1260,-2880)),0,0,230⟩
/-- Rotation entry 1740 in the panel certificates modulo 241. -/
def e241_1740 : Entry := ⟨((3060,1785,720),(-1260,2880,-1785),(-1455,1260,3060)),0,0,231⟩
/-- Rotation entry 1741 in the panel certificates modulo 241. -/
def e241_1741 : Entry := ⟨((-1260,-1785,-2880),(1455,-3060,1260),(3060,720,-1785)),0,0,232⟩
/-- Rotation entry 1742 in the panel certificates modulo 241. -/
def e241_1742 : Entry := ⟨((1260,-1785,-2880),(-1455,-3060,1260),(-3060,720,-1785)),0,0,233⟩
/-- Rotation entry 1743 in the panel certificates modulo 241. -/
def e241_1743 : Entry := ⟨((1260,2880,-1785),(1455,1260,3060),(3060,-1785,-720)),0,0,234⟩
/-- Rotation entry 1744 in the panel certificates modulo 241. -/
def e241_1744 : Entry := ⟨((-240,225,-3600),(-225,3600,240),(3600,240,-225)),0,0,235⟩
/-- Rotation entry 1745 in the panel certificates modulo 241. -/
def e241_1745 : Entry := ⟨((-225,240,-3600),(240,3600,225),(-3600,225,240)),0,0,236⟩
/-- Rotation entry 1746 in the panel certificates modulo 241. -/
def e241_1746 : Entry := ⟨((225,240,-3600),(-3600,-225,-240),(240,-3600,-225)),0,0,237⟩
/-- Rotation entry 1747 in the panel certificates modulo 241. -/
def e241_1747 : Entry := ⟨((-225,-3600,-240),(-3600,240,-225),(240,225,-3600)),0,0,238⟩
/-- Rotation entry 1748 in the panel certificates modulo 241. -/
def e241_1748 : Entry := ⟨((-225,-240,-3600),(-3600,-225,240),(240,-3600,225)),0,0,239⟩
/-- Rotation entry 1749 in the panel certificates modulo 241. -/
def e241_1749 : Entry := ⟨((3600,-240,-225),(-225,-3600,240),(240,225,3600)),0,0,240⟩
/-- Rotation entry 1750 in the panel certificates modulo 241. -/
def e241_1750 : Entry := ⟨((225,-3600,240),(-240,225,3600),(3600,240,225)),0,0,241⟩
/-- Rotation entry 1751 in the panel certificates modulo 241. -/
def e241_1751 : Entry := ⟨((-240,-3600,225),(-225,240,3600),(3600,-225,240)),0,0,242⟩
/-- Rotation entry 1752 in the panel certificates modulo 241. -/
def e241_1752 : Entry := ⟨((2690,-2410,-155),(-2245,-2410,-1490),(890,1205,-3290)),2,0,3⟩
/-- Rotation entry 1753 in the panel certificates modulo 241. -/
def e241_1753 : Entry := ⟨((3610,-170,-85),(85,2890,-2170),(-170,-2165,-2890)),2,0,12⟩
/-- Rotation entry 1754 in the panel certificates modulo 241. -/
def e241_1754 : Entry := ⟨((2885,1850,1150),(-2150,2725,1010),(350,1490,-3275)),2,0,22⟩
/-- Rotation entry 1755 in the panel certificates modulo 241. -/
def e241_1755 : Entry := ⟨((590,-1045,-3410),(-1210,-3310,805),(-3355,1010,-890)),2,0,24⟩
/-- Rotation entry 1756 in the panel certificates modulo 241. -/
def e241_1756 : Entry := ⟨((1730,3110,-635),(-1835,1570,2690),(-2590,965,-2330)),2,0,26⟩
/-- Rotation entry 1757 in the panel certificates modulo 241. -/
def e241_1757 : Entry := ⟨((475,1510,-3250),(490,-3275,-1450),(3550,250,635)),2,0,34⟩
/-- Rotation entry 1758 in the panel certificates modulo 241. -/
def e241_1758 : Entry := ⟨((2165,-2890,-170),(170,-85,3610),(-2890,-2170,85)),2,0,41⟩
/-- Rotation entry 1759 in the panel certificates modulo 241. -/
def e241_1759 : Entry := ⟨((3190,-1595,590),(1210,3010,1595),(1195,1210,-3190)),2,0,42⟩
/-- Rotation entry 1760 in the panel certificates modulo 241. -/
def e241_1760 : Entry := ⟨((-490,-1750,-3125),(3125,-1750,490),(1750,2635,-1750)),2,0,46⟩
/-- Rotation entry 1761 in the panel certificates modulo 241. -/
def e241_1761 : Entry := ⟨((2290,2170,-1765),(-2315,190,-2770),(1570,-2885,-1510)),2,0,59⟩
/-- Rotation entry 1762 in the panel certificates modulo 241. -/
def e241_1762 : Entry := ⟨((1205,890,-3290),(-2410,-2245,-1490),(-2410,2690,-155)),2,0,66⟩
/-- Rotation entry 1763 in the panel certificates modulo 241. -/
def e241_1763 : Entry := ⟨((1010,-3310,1045),(-890,805,3410),(3355,1210,590)),2,0,74⟩
/-- Rotation entry 1764 in the panel certificates modulo 241. -/
def e241_1764 : Entry := ⟨((2890,1435,-1630),(-1370,3310,485),(-1685,-230,-3190)),2,0,75⟩
/-- Rotation entry 1765 in the panel certificates modulo 241. -/
def e241_1765 : Entry := ⟨((3470,1010,85),(-790,2885,-2030),(-635,1930,2990)),2,0,102⟩
/-- Rotation entry 1766 in the panel certificates modulo 241. -/
def e241_1766 : Entry := ⟨((2635,-2450,350),(-350,-875,-3490),(2450,2510,-875)),2,0,108⟩
/-- Rotation entry 1767 in the panel certificates modulo 241. -/
def e241_1767 : Entry := ⟨((2645,-1090,-2210),(-910,-3445,610),(-2290,110,-2795)),2,0,122⟩
/-- Rotation entry 1768 in the panel certificates modulo 241. -/
def e241_1768 : Entry := ⟨((2165,-1210,-2630),(-1510,2330,-2315),(-2470,-2485,-890)),2,0,128⟩
/-- Rotation entry 1769 in the panel certificates modulo 241. -/
def e241_1769 : Entry := ⟨((485,-3310,-1370),(-3190,230,-1685),(-1630,-1435,2890)),2,0,131⟩
/-- Rotation entry 1770 in the panel certificates modulo 241. -/
def e241_1770 : Entry := ⟨((-85,2030,-2990),(-3470,790,635),(1010,2885,1930)),2,0,137⟩
/-- Rotation entry 1771 in the panel certificates modulo 241. -/
def e241_1771 : Entry := ⟨((715,-2210,-2770),(-3010,-1870,715),(1870,-2165,2210)),2,0,139⟩
/-- Rotation entry 1772 in the panel certificates modulo 241. -/
def e241_1772 : Entry := ⟨((610,-3530,485),(-3430,-715,-890),(965,-310,-3470)),2,0,149⟩
/-- Rotation entry 1773 in the panel certificates modulo 241. -/
def e241_1773 : Entry := ⟨((2450,875,-2510),(2635,-350,2450),(-350,3490,875)),2,0,158⟩
/-- Rotation entry 1774 in the panel certificates modulo 241. -/
def e241_1774 : Entry := ⟨((3445,610,-910),(1090,-2210,2645),(-110,-2795,-2290)),2,0,164⟩
/-- Rotation entry 1775 in the panel certificates modulo 241. -/
def e241_1775 : Entry := ⟨((1090,-110,-3445),(-2645,2290,-910),(-2210,-2795,-610)),2,0,189⟩
/-- Rotation entry 1776 in the panel certificates modulo 241. -/
def e241_1776 : Entry := ⟨((3115,-1070,1490),(-610,2165,2830),(1730,2690,-1685)),2,0,220⟩
/-- Rotation entry 1777 in the panel certificates modulo 241. -/
def e241_1777 : Entry := ⟨((2690,-155,-2410),(-2245,-1490,-2410),(890,-3290,1205)),3,0,4⟩
/-- Rotation entry 1778 in the panel certificates modulo 241. -/
def e241_1778 : Entry := ⟨((3610,-85,-170),(85,-2170,2890),(-170,-2890,-2165)),3,0,10⟩
/-- Rotation entry 1779 in the panel certificates modulo 241. -/
def e241_1779 : Entry := ⟨((-1210,805,-3310),(590,-3410,-1045),(3355,890,-1010)),3,0,22⟩
/-- Rotation entry 1780 in the panel certificates modulo 241. -/
def e241_1780 : Entry := ⟨((2885,1150,1850),(-2150,1010,2725),(350,-3275,1490)),3,0,24⟩
/-- Rotation entry 1781 in the panel certificates modulo 241. -/
def e241_1781 : Entry := ⟨((3310,-1210,805),(-1010,-3355,-890),(-1045,-590,3410)),3,0,26⟩
/-- Rotation entry 1782 in the panel certificates modulo 241. -/
def e241_1782 : Entry := ⟨((2165,-170,-2890),(-2890,85,-2170),(170,3610,-85)),3,0,34⟩
/-- Rotation entry 1783 in the panel certificates modulo 241. -/
def e241_1783 : Entry := ⟨((3550,635,250),(475,-3250,1510),(-490,1450,3275)),3,0,41⟩
/-- Rotation entry 1784 in the panel certificates modulo 241. -/
def e241_1784 : Entry := ⟨((-190,-2315,-2770),(-2885,-1570,1510),(-2170,2290,-1765)),3,0,42⟩
/-- Rotation entry 1785 in the panel certificates modulo 241. -/
def e241_1785 : Entry := ⟨((1435,-3310,-230),(1630,485,3190),(2890,1370,-1685)),3,0,46⟩
/-- Rotation entry 1786 in the panel certificates modulo 241. -/
def e241_1786 : Entry := ⟨((-1205,890,-3290),(2410,2690,-155),(2410,-2245,-1490)),3,0,66⟩
/-- Rotation entry 1787 in the panel certificates modulo 241. -/
def e241_1787 : Entry := ⟨((-875,2450,-2510),(-350,-2635,-2450),(3490,350,-875)),3,0,74⟩
/-- Rotation entry 1788 in the panel certificates modulo 241. -/
def e241_1788 : Entry := ⟨((3445,-910,610),(1090,2645,-2210),(-110,-2290,-2795)),3,0,94⟩
/-- Rotation entry 1789 in the panel certificates modulo 241. -/
def e241_1789 : Entry := ⟨((1210,1835,-2870),(-3365,170,-1310),(-530,3110,1765)),3,0,102⟩
/-- Rotation entry 1790 in the panel certificates modulo 241. -/
def e241_1790 : Entry := ⟨((1210,-3355,-590),(805,890,-3410),(3310,1010,1045)),3,0,104⟩
/-- Rotation entry 1791 in the panel certificates modulo 241. -/
def e241_1791 : Entry := ⟨((-190,-2885,-2170),(-2770,1510,-1765),(2315,1570,-2290)),3,0,108⟩
/-- Rotation entry 1792 in the panel certificates modulo 241. -/
def e241_1792 : Entry := ⟨((875,-350,-3490),(2450,2635,350),(-2510,2450,-875)),3,0,118⟩
/-- Rotation entry 1793 in the panel certificates modulo 241. -/
def e241_1793 : Entry := ⟨((2990,1930,635),(-2030,2885,790),(85,1010,-3470)),3,0,131⟩
/-- Rotation entry 1794 in the panel certificates modulo 241. -/
def e241_1794 : Entry := ⟨((2165,-2630,-1210),(-1510,-2315,2330),(-2470,-890,-2485)),3,0,134⟩
/-- Rotation entry 1795 in the panel certificates modulo 241. -/
def e241_1795 : Entry := ⟨((2645,-2210,-1090),(-910,610,-3445),(-2290,-2795,110)),3,0,137⟩
/-- Rotation entry 1796 in the panel certificates modulo 241. -/
def e241_1796 : Entry := ⟨((-530,-1210,-3365),(-1765,-2870,1310),(3110,-1835,170)),3,0,139⟩
/-- Rotation entry 1797 in the panel certificates modulo 241. -/
def e241_1797 : Entry := ⟨((875,3490,350),(2510,-875,2450),(2450,-350,-2635)),3,0,149⟩
/-- Rotation entry 1798 in the panel certificates modulo 241. -/
def e241_1798 : Entry := ⟨((2770,-1765,1510),(2315,2290,-1570),(190,-2170,-2885)),3,0,158⟩
/-- Rotation entry 1799 in the panel certificates modulo 241. -/
def e241_1799 : Entry := ⟨((1930,1010,-2885),(-2990,-85,-2030),(-635,3470,790)),3,0,165⟩
/-- Rotation entry 1800 in the panel certificates modulo 241. -/
def e241_1800 : Entry := ⟨((1835,-1730,-2590),(-1570,-3110,965),(2690,-635,2330)),3,0,174⟩
/-- Rotation entry 1801 in the panel certificates modulo 241. -/
def e241_1801 : Entry := ⟨((2645,2290,-910),(-1090,-110,-3445),(-2210,2795,610)),3,0,192⟩
/-- Rotation entry 1802 in the panel certificates modulo 241. -/
def e241_1802 : Entry := ⟨((-805,-2390,-2590),(-3490,910,245),(490,2555,-2510)),3,0,197⟩
/-- Rotation entry 1803 in the panel certificates modulo 241. -/
def e241_1803 : Entry := ⟨((-650,-1150,-3365),(-1925,2990,-650),(-2990,-1675,1150)),3,0,220⟩
/-- Rotation entry 1804 in the panel certificates modulo 241. -/
def e241_1804 : Entry := ⟨((0,-3615,0),(-3588,0,-441),(441,0,-3588)),0,3,3⟩
/-- Rotation entry 1805 in the panel certificates modulo 241. -/
def e241_1805 : Entry := ⟨((1800,3135,0),(-1881,1080,-2892),(2508,-1440,-2169)),0,3,4⟩
/-- Rotation entry 1806 in the panel certificates modulo 241. -/
def e241_1806 : Entry := ⟨((2265,-1260,-2520),(-2772,-1575,-1704),(504,-3000,1953)),0,3,10⟩
/-- Rotation entry 1807 in the panel certificates modulo 241. -/
def e241_1807 : Entry := ⟨((-1260,540,-3345),(657,3540,324),(3324,-495,-1332)),0,3,12⟩
/-- Rotation entry 1808 in the panel certificates modulo 241. -/
def e241_1808 : Entry := ⟨((3276,-1380,657),(-1455,-2340,2340),(468,2385,2676)),0,3,14⟩
/-- Rotation entry 1809 in the panel certificates modulo 241. -/
def e241_1809 : Entry := ⟨((999,540,-3432),(-2568,2520,-351),(2340,2535,1080)),0,3,15⟩
/-- Rotation entry 1810 in the panel certificates modulo 241. -/
def e241_1810 : Entry := ⟨((3345,-540,-1260),(-324,-3540,657),(-1332,-495,-3324)),0,3,59⟩
/-- Rotation entry 1811 in the panel certificates modulo 241. -/
def e241_1811 : Entry := ⟨((-1644,1080,-3033),(1575,3240,300),(2808,-1185,-1944)),0,3,75⟩
/-- Rotation entry 1812 in the panel certificates modulo 241. -/
def e241_1812 : Entry := ⟨((3324,-1260,-657),(1332,3345,324),(495,-540,3540)),0,3,94⟩
/-- Rotation entry 1813 in the panel certificates modulo 241. -/
def e241_1813 : Entry := ⟨((3015,240,1980),(-1968,-225,3024),(-324,3600,57)),0,3,118⟩
/-- Rotation entry 1814 in the panel certificates modulo 241. -/
def e241_1814 : Entry := ⟨((3033,1080,-1644),(1944,-1185,2808),(-300,3240,1575)),0,3,128⟩
/-- Rotation entry 1815 in the panel certificates modulo 241. -/
def e241_1815 : Entry := ⟨((-516,540,-3537),(-3375,-1260,300),(-1188,3345,684)),0,3,134⟩
/-- Rotation entry 1816 in the panel certificates modulo 241. -/
def e241_1816 : Entry := ⟨((3540,-135,-720),(729,300,3528),(72,3600,-321)),0,3,163⟩
/-- Rotation entry 1817 in the panel certificates modulo 241. -/
def e241_1817 : Entry := ⟨((1191,-2700,-2088),(-1512,-2400,2241),(-3060,135,-1920)),0,3,164⟩
/-- Rotation entry 1818 in the panel certificates modulo 241. -/
def e241_1818 : Entry := ⟨((-495,-540,-3540),(-3324,-1260,657),(-1332,3345,-324)),0,3,165⟩
/-- Rotation entry 1819 in the panel certificates modulo 241. -/
def e241_1819 : Entry := ⟨((324,3345,-1332),(-657,-1260,-3324),(3540,-540,-495)),0,3,174⟩
/-- Rotation entry 1820 in the panel certificates modulo 241. -/
def e241_1820 : Entry := ⟨((1044,3060,-1617),(-2385,1860,1980),(2508,495,2556)),0,3,179⟩
/-- Rotation entry 1821 in the panel certificates modulo 241. -/
def e241_1821 : Entry := ⟨((-300,2385,-2700),(2052,2340,1839),(2961,-1380,-1548)),0,3,189⟩
/-- Rotation entry 1822 in the panel certificates modulo 241. -/
def e241_1822 : Entry := ⟨((300,2385,-2700),(2268,1980,2001),(2799,-1860,-1332)),0,3,192⟩
/-- Rotation entry 1823 in the panel certificates modulo 241. -/
def e241_1823 : Entry := ⟨((1671,-2700,-1728),(-1728,-2400,2079),(-2700,-135,-2400)),0,3,197⟩
/-- Rotation entry 1824 in the panel certificates modulo 241. -/
def e241_1824 : Entry := ⟨((-63,-3000,-2016),(-2880,1260,-1785),(2184,1575,-2412)),0,3,222⟩
/-- Rotation entry 1825 in the panel certificates modulo 241. -/
def e241_1825 : Entry := ⟨((2410,2410,1205),(-2410,1205,2410),(-1205,2410,-2410)),2,0,0⟩
/-- Rotation entry 1826 in the panel certificates modulo 241. -/
def e241_1826 : Entry := ⟨((0,2169,-2892),(-3615,0,0),(0,2892,2169)),0,6,0⟩
/-- Rotation entry 1827 in the panel certificates modulo 241. -/
def e241_1827 : Entry := ⟨((2410,-2410,-1205),(2651,2410,482),(-482,1205,-3374)),3,3,0⟩
/-- Rotation entry 1828 in the panel certificates modulo 241. -/
def e241_1828 : Entry := ⟨((1205,-2410,2410),(-3374,-1205,482),(482,-2410,-2651)),2,3,0⟩
/-- Rotation entry 1829 in the panel certificates modulo 241. -/
def e241_1829 : Entry := ⟨((3135,0,1800),(0,3615,0),(-1800,0,3135)),0,0,2⟩
/-- Rotation entry 1830 in the panel certificates modulo 241. -/
def e241_1830 : Entry := ⟨((3240,705,-1440),(-1080,-1440,-3135),(-1185,3240,-1080)),0,0,26⟩
/-- Rotation entry 1831 in the panel certificates modulo 241. -/
def e241_1831 : Entry := ⟨((3240,-1440,705),(-1080,-3135,-1440),(-1185,-1080,3240)),0,0,29⟩
/-- Rotation entry 1832 in the panel certificates modulo 241. -/
def e241_1832 : Entry := ⟨((3240,-1440,-705),(-1185,-1080,-3240),(-1080,-3135,1440)),0,0,30⟩
/-- Rotation entry 1833 in the panel certificates modulo 241. -/
def e241_1833 : Entry := ⟨((-540,-3345,1260),(-2535,-540,-2520),(2520,-1260,-2265)),0,0,42⟩
/-- Rotation entry 1834 in the panel certificates modulo 241. -/
def e241_1834 : Entry := ⟨((2340,-1455,-2340),(-1080,2340,-2535),(2535,2340,1080)),0,0,46⟩
/-- Rotation entry 1835 in the panel certificates modulo 241. -/
def e241_1835 : Entry := ⟨((1440,-3240,705),(-3135,-1080,1440),(1080,1185,3240)),0,0,53⟩
/-- Rotation entry 1836 in the panel certificates modulo 241. -/
def e241_1836 : Entry := ⟨((1860,-2745,1440),(-1980,240,3015),(-2385,-2340,-1380)),0,0,67⟩
/-- Rotation entry 1837 in the panel certificates modulo 241. -/
def e241_1837 : Entry := ⟨((1380,3015,-1440),(-2385,1980,1860),(2340,240,2745)),0,0,72⟩
/-- Rotation entry 1838 in the panel certificates modulo 241. -/
def e241_1838 : Entry := ⟨((495,-3540,-540),(-3060,-135,-1920),(-1860,-720,3015)),0,0,91⟩
/-- Rotation entry 1839 in the panel certificates modulo 241. -/
def e241_1839 : Entry := ⟨((3060,-1920,135),(1860,3015,720),(-495,-540,3540)),0,0,95⟩
/-- Rotation entry 1840 in the panel certificates modulo 241. -/
def e241_1840 : Entry := ⟨((3060,-135,-1920),(-495,-3540,-540),(-1860,720,-3015)),0,0,98⟩
/-- Rotation entry 1841 in the panel certificates modulo 241. -/
def e241_1841 : Entry := ⟨((1260,-300,3375),(-1575,-3240,300),(3000,-1575,-1260)),0,0,102⟩
/-- Rotation entry 1842 in the panel certificates modulo 241. -/
def e241_1842 : Entry := ⟨((2340,2385,-1380),(240,-1980,-3015),(2745,-1860,1440)),0,0,104⟩
/-- Rotation entry 1843 in the panel certificates modulo 241. -/
def e241_1843 : Entry := ⟨((1860,-1980,2385),(-1440,-3015,-1380),(2745,-240,-2340)),0,0,107⟩
/-- Rotation entry 1844 in the panel certificates modulo 241. -/
def e241_1844 : Entry := ⟨((-1380,2340,-2385),(-1440,-2745,-1860),(3015,-240,-1980)),0,0,119⟩
/-- Rotation entry 1845 in the panel certificates modulo 241. -/
def e241_1845 : Entry := ⟨((3375,-1260,300),(1260,3000,-1575),(300,1575,3240)),0,0,127⟩
/-- Rotation entry 1846 in the panel certificates modulo 241. -/
def e241_1846 : Entry := ⟨((3375,-300,-1260),(-1260,-1575,-3000),(-300,3240,-1575)),0,0,131⟩
/-- Rotation entry 1847 in the panel certificates modulo 241. -/
def e241_1847 : Entry := ⟨((720,-3540,-135),(-3015,-540,-1920),(-1860,-495,3060)),0,0,139⟩
/-- Rotation entry 1848 in the panel certificates modulo 241. -/
def e241_1848 : Entry := ⟨((1380,-2340,-2385),(-3015,240,-1980),(-1440,-2745,1860)),0,0,141⟩
/-- Rotation entry 1849 in the panel certificates modulo 241. -/
def e241_1849 : Entry := ⟨((540,-1920,3015),(-495,-3060,-1860),(3540,-135,-720)),0,0,163⟩
/-- Rotation entry 1850 in the panel certificates modulo 241. -/
def e241_1850 : Entry := ⟨((-720,1860,-3015),(135,-3060,-1920),(3540,495,-540)),0,0,171⟩
/-- Rotation entry 1851 in the panel certificates modulo 241. -/
def e241_1851 : Entry := ⟨((3540,-540,-495),(-135,1920,-3060),(720,3015,1860)),0,0,174⟩
/-- Rotation entry 1852 in the panel certificates modulo 241. -/
def e241_1852 : Entry := ⟨((2700,300,-2385),(-2400,135,-2700),(-135,3600,300)),0,0,187⟩
/-- Rotation entry 1853 in the panel certificates modulo 241. -/
def e241_1853 : Entry := ⟨((-300,-2700,-2385),(-3600,135,300),(-135,2400,-2700)),0,0,188⟩
/-- Rotation entry 1854 in the panel certificates modulo 241. -/
def e241_1854 : Entry := ⟨((3600,135,300),(135,2400,-2700),(-300,2700,2385)),0,0,193⟩
/-- Rotation entry 1855 in the panel certificates modulo 241. -/
def e241_1855 : Entry := ⟨((-135,-3600,300),(-2400,-135,-2700),(2700,-300,-2385)),0,0,204⟩
/-- Rotation entry 1856 in the panel certificates modulo 241. -/
def e241_1856 : Entry := ⟨((2400,-2700,135),(-2700,-2385,300),(-135,-300,-3600)),0,0,205⟩
/-- Rotation entry 1857 in the panel certificates modulo 241. -/
def e241_1857 : Entry := ⟨((720,-1785,3060),(1785,2880,1260),(3060,-1260,-1455)),0,0,220⟩
/-- Rotation entry 1858 in the panel certificates modulo 241. -/
def e241_1858 : Entry := ⟨((1260,-1455,-3060),(1785,3060,-720),(-2880,1260,-1785)),0,0,222⟩
/-- Rotation entry 1859 in the panel certificates modulo 241. -/
def e241_1859 : Entry := ⟨((-1260,-3060,-1455),(-1785,-720,3060),(2880,-1785,1260)),0,0,228⟩
/-- Rotation entry 1860 in the panel certificates modulo 241. -/
def e241_1860 : Entry := ⟨((475,-3250,1510),(490,-1450,-3275),(3550,635,250)),3,0,41⟩
/-- Rotation entry 1861 in the panel certificates modulo 241. -/
def e241_1861 : Entry := ⟨((2485,-2470,-890),(2330,1510,2315),(-1210,-2165,2630)),3,0,161⟩
/-- Rotation entry 1862 in the panel certificates modulo 241. -/
def e241_1862 : Entry := ⟨((2410,1205,2410),(-2245,-890,2690),(1490,-3290,155)),3,0,189⟩
/-- Rotation entry 1863 in the panel certificates modulo 241. -/
def e241_1863 : Entry := ⟨((2210,-2795,-610),(-1090,-110,-3445),(-2645,-2290,910)),3,0,192⟩
/-- Rotation entry 1864 in the panel certificates modulo 241. -/
def e241_1864 : Entry := ⟨((2330,1210,-2485),(-2315,2630,-890),(-1510,-2165,-2470)),3,0,236⟩
/-- Rotation entry 1865 in the panel certificates modulo 241. -/
def e241_1865 : Entry := ⟨((1953,-3000,-504),(-1704,-1575,2772),(-2520,-1260,-2265)),0,3,39⟩
/-- Rotation entry 1866 in the panel certificates modulo 241. -/
def e241_1866 : Entry := ⟨((85,2990,-2030),(3382,650,1099),(1274,-1925,-2782)),3,3,122⟩
/-- Rotation entry 1867 in the panel certificates modulo 241. -/
def e241_1867 : Entry := ⟨((135,-1920,-3060),(720,3015,-1860),(-3540,540,-495)),0,0,88⟩
/-- Rotation entry 1868 in the panel certificates modulo 241. -/
def e241_1868 : Entry := ⟨((1980,-2385,-1860),(240,2340,-2745),(-3015,-1380,-1440)),0,0,135⟩
/-- Rotation entry 1869 in the panel certificates modulo 241. -/
def e241_1869 : Entry := ⟨((1980,-3015,-240),(2385,1380,2340),(-1860,-1440,2745)),0,0,184⟩
/-- Rotation entry 1870 in the panel certificates modulo 241. -/
def e241_1870 : Entry := ⟨((2485,-2510,770),(-430,-1435,-3290),(2590,2170,-1285)),2,0,32⟩
/-- Rotation entry 1871 in the panel certificates modulo 241. -/
def e241_1871 : Entry := ⟨((190,-2315,-2770),(2885,-1570,1510),(2170,2290,-1765)),2,0,39⟩
/-- Rotation entry 1872 in the panel certificates modulo 241. -/
def e241_1872 : Entry := ⟨((1930,-2885,1010),(-2990,-2030,-85),(-635,790,3470)),2,0,98⟩
/-- Rotation entry 1873 in the panel certificates modulo 241. -/
def e241_1873 : Entry := ⟨((1835,170,-3110),(2870,1310,1765),(-1210,3365,-530)),2,0,163⟩
/-- Rotation entry 1874 in the panel certificates modulo 241. -/
def e241_1874 : Entry := ⟨((890,3470,-485),(-715,-310,-3530),(3430,-965,-610)),2,0,214⟩
/-- Rotation entry 1875 in the panel certificates modulo 241. -/
def e241_1875 : Entry := ⟨((-1010,-3355,-890),(3310,-1210,805),(1045,590,-3410)),3,0,26⟩
/-- Rotation entry 1876 in the panel certificates modulo 241. -/
def e241_1876 : Entry := ⟨((1150,2885,-1850),(-1010,2150,2725),(3275,-350,1490)),3,0,32⟩
/-- Rotation entry 1877 in the panel certificates modulo 241. -/
def e241_1877 : Entry := ⟨((3115,-1750,550),(-550,-1925,-3010),(1750,2510,-1925)),3,0,98⟩
/-- Rotation entry 1878 in the panel certificates modulo 241. -/
def e241_1878 : Entry := ⟨((-1685,1730,-2690),(-1490,-3115,-1070),(2830,-610,-2165)),3,0,214⟩
/-- Rotation entry 1879 in the panel certificates modulo 241. -/
def e241_1879 : Entry := ⟨((1920,-135,-3060),(-2241,2400,-1512),(-2088,-2700,-1191)),0,3,137⟩
/-- Rotation entry 1880 in the panel certificates modulo 241. -/
def e241_1880 : Entry := ⟨((2506,610,-2533),(2590,-965,2330),(283,3430,1106)),2,3,26⟩
/-- Rotation entry 1881 in the panel certificates modulo 241. -/
def e241_1881 : Entry := ⟨((-890,715,-3430),(3067,1870,-406),(1694,-3010,-1067)),2,3,104⟩
/-- Rotation entry 1882 in the panel certificates modulo 241. -/
def e241_1882 : Entry := ⟨((2890,2165,-170),(-1234,1870,2837),(-1787,2210,-2234)),3,3,59⟩
/-- Rotation entry 1883 in the panel certificates modulo 241. -/
def e241_1883 : Entry := ⟨((2520,-2535,540),(2265,2520,1260),(-1260,-540,3345)),0,0,5⟩
/-- Rotation entry 1884 in the panel certificates modulo 241. -/
def e241_1884 : Entry := ⟨((1080,-1440,-3135),(-3240,705,-1440),(-1185,-3240,1080)),0,0,31⟩
/-- Rotation entry 1885 in the panel certificates modulo 241. -/
def e241_1885 : Entry := ⟨((1080,-2340,-2535),(-2535,-2340,1080),(2340,-1455,2340)),0,0,45⟩
/-- Rotation entry 1886 in the panel certificates modulo 241. -/
def e241_1886 : Entry := ⟨((0,-3135,1800),(0,1800,3135),(3615,0,0)),0,0,66⟩
/-- Rotation entry 1887 in the panel certificates modulo 241. -/
def e241_1887 : Entry := ⟨((135,-3060,1920),(-3540,-495,-540),(720,-1860,-3015)),0,0,89⟩
/-- Rotation entry 1888 in the panel certificates modulo 241. -/
def e241_1888 : Entry := ⟨((2745,-1860,-1440),(2340,2385,1380),(-240,1980,-3015)),0,0,158⟩
/-- Rotation entry 1889 in the panel certificates modulo 241. -/
def e241_1889 : Entry := ⟨((2400,135,-2700),(-2700,300,-2385),(-135,-3600,-300)),0,0,194⟩
/-- Rotation entry 1890 in the panel certificates modulo 241. -/
def e241_1890 : Entry := ⟨((2385,300,-2700),(2700,135,2400),(300,-3600,-135)),0,0,197⟩
/-- Rotation entry 1891 in the panel certificates modulo 241. -/
def e241_1891 : Entry := ⟨((3060,-1785,720),(1260,2880,1785),(1455,1260,-3060)),0,0,212⟩
/-- Rotation entry 1892 in the panel certificates modulo 241. -/
def e241_1892 : Entry := ⟨((-720,-3060,-1785),(1785,1260,-2880),(3060,-1455,1260)),0,0,221⟩
/-- Rotation entry 1893 in the panel certificates modulo 241. -/
def e241_1893 : Entry := ⟨((475,-3250,1510),(3550,635,250),(490,-1450,-3275)),3,0,41⟩
/-- Rotation entry 1894 in the panel certificates modulo 241. -/
def e241_1894 : Entry := ⟨((2290,-1765,2170),(-2315,-2770,190),(1570,-1510,-2885)),3,0,57⟩
/-- Rotation entry 1895 in the panel certificates modulo 241. -/
def e241_1895 : Entry := ⟨((-350,-2635,-2450),(-875,2450,-2510),(-3490,-350,875)),3,0,74⟩
/-- Rotation entry 1896 in the panel certificates modulo 241. -/
def e241_1896 : Entry := ⟨((1750,2510,-1925),(-3115,1750,-550),(-550,-1925,-3010)),3,0,98⟩
/-- Rotation entry 1897 in the panel certificates modulo 241. -/
def e241_1897 : Entry := ⟨((610,485,-3530),(-3430,-890,-715),(965,-3470,-310)),3,0,119⟩
/-- Rotation entry 1898 in the panel certificates modulo 241. -/
def e241_1898 : Entry := ⟨((155,-3410,1190),(-3610,-110,155),(-110,-1195,-3410)),3,0,179⟩
/-- Rotation entry 1899 in the panel certificates modulo 241. -/
def e241_1899 : Entry := ⟨((1010,1045,-3310),(-890,3410,805),(3355,590,1210)),3,0,181⟩
/-- Rotation entry 1900 in the panel certificates modulo 241. -/
def e241_1900 : Entry := ⟨((110,1090,-3445),(-2795,2210,610),(2290,2645,910)),3,0,199⟩
/-- Rotation entry 1901 in the panel certificates modulo 241. -/
def e241_1901 : Entry := ⟨((2245,2690,-890),(-2410,2410,1205),(-1490,155,-3290)),3,0,203⟩
/-- Rotation entry 1902 in the panel certificates modulo 241. -/
def e241_1902 : Entry := ⟨((1881,-1800,-2508),(-1080,-3135,1440),(-2892,0,-2169)),0,3,30⟩
/-- Rotation entry 1903 in the panel certificates modulo 241. -/
def e241_1903 : Entry := ⟨((-441,-1380,-3312),(-1380,-3015,1440),(3312,-1440,159)),0,3,72⟩
/-- Rotation entry 1904 in the panel certificates modulo 241. -/
def e241_1904 : Entry := ⟨((1548,-2700,-1839),(-1380,-2385,2340),(2961,300,2052)),0,3,149⟩
/-- Rotation entry 1905 in the panel certificates modulo 241. -/
def e241_1905 : Entry := ⟨((3135,1800,0),(0,0,3615),(1800,-3135,0)),0,0,1⟩
/-- Rotation entry 1906 in the panel certificates modulo 241. -/
def e241_1906 : Entry := ⟨((2265,1260,2520),(2520,540,-2535),(1260,-3345,540)),0,0,7⟩
/-- Rotation entry 1907 in the panel certificates modulo 241. -/
def e241_1907 : Entry := ⟨((1185,-1080,3240),(-1080,3135,1440),(3240,1440,-705)),0,0,28⟩
/-- Rotation entry 1908 in the panel certificates modulo 241. -/
def e241_1908 : Entry := ⟨((-1185,-3240,-1080),(-3240,705,1440),(1080,-1440,3135)),0,0,32⟩
/-- Rotation entry 1909 in the panel certificates modulo 241. -/
def e241_1909 : Entry := ⟨((2535,-2520,-540),(540,1260,-3345),(2520,2265,1260)),0,0,33⟩
/-- Rotation entry 1910 in the panel certificates modulo 241. -/
def e241_1910 : Entry := ⟨((2535,-540,-2520),(2520,1260,2265),(540,-3345,1260)),0,0,39⟩
/-- Rotation entry 1911 in the panel certificates modulo 241. -/
def e241_1911 : Entry := ⟨((1440,705,-3240),(-1080,-3240,-1185),(3135,-1440,1080)),0,0,50⟩
/-- Rotation entry 1912 in the panel certificates modulo 241. -/
def e241_1912 : Entry := ⟨((-540,-2520,-2535),(1260,2265,-2520),(3345,-1260,540)),0,0,58⟩
/-- Rotation entry 1913 in the panel certificates modulo 241. -/
def e241_1913 : Entry := ⟨((540,-2535,2520),(-3345,540,1260),(-1260,-2520,-2265)),0,0,59⟩
/-- Rotation entry 1914 in the panel certificates modulo 241. -/
def e241_1914 : Entry := ⟨((2385,2340,1380),(1980,-240,-3015),(1860,-2745,1440)),0,0,67⟩
/-- Rotation entry 1915 in the panel certificates modulo 241. -/
def e241_1915 : Entry := ⟨((-1860,-2745,1440),(1980,240,3015),(2385,-2340,-1380)),0,0,74⟩
/-- Rotation entry 1916 in the panel certificates modulo 241. -/
def e241_1916 : Entry := ⟨((-1575,-3240,-300),(-1260,300,3375),(3000,-1575,1260)),0,0,75⟩
/-- Rotation entry 1917 in the panel certificates modulo 241. -/
def e241_1917 : Entry := ⟨((-495,-3060,1860),(540,-1920,-3015),(3540,-135,720)),0,0,97⟩
/-- Rotation entry 1918 in the panel certificates modulo 241. -/
def e241_1918 : Entry := ⟨((2745,1440,1860),(-2340,1380,2385),(240,-3015,1980)),0,0,108⟩
/-- Rotation entry 1919 in the panel certificates modulo 241. -/
def e241_1919 : Entry := ⟨((3015,-1920,-540),(-720,-135,-3540),(-1860,-3060,495)),0,0,113⟩
/-- Rotation entry 1920 in the panel certificates modulo 241. -/
def e241_1920 : Entry := ⟨((1440,-2745,-1860),(1380,2340,-2385),(3015,240,1980)),0,0,118⟩
/-- Rotation entry 1921 in the panel certificates modulo 241. -/
def e241_1921 : Entry := ⟨((300,-1575,3240),(-1260,3000,1575),(3375,1260,300)),0,0,132⟩
/-- Rotation entry 1922 in the panel certificates modulo 241. -/
def e241_1922 : Entry := ⟨((1260,-1575,3000),(300,3240,1575),(-3375,-300,1260)),0,0,133⟩
/-- Rotation entry 1923 in the panel certificates modulo 241. -/
def e241_1923 : Entry := ⟨((3015,-1440,1380),(-1980,-1860,2385),(240,2745,2340)),0,0,143⟩
/-- Rotation entry 1924 in the panel certificates modulo 241. -/
def e241_1924 : Entry := ⟨((1860,-495,3060),(720,3540,135),(3015,-540,-1920)),0,0,146⟩
/-- Rotation entry 1925 in the panel certificates modulo 241. -/
def e241_1925 : Entry := ⟨((3015,-1980,-240),(1380,2385,-2340),(-1440,-1860,-2745)),0,0,149⟩
/-- Rotation entry 1926 in the panel certificates modulo 241. -/
def e241_1926 : Entry := ⟨((2745,-2340,-240),(1860,2385,-1980),(1440,1380,3015)),0,0,157⟩
/-- Rotation entry 1927 in the panel certificates modulo 241. -/
def e241_1927 : Entry := ⟨((495,540,3540),(-1860,-3015,720),(3060,-1920,-135)),0,0,165⟩
/-- Rotation entry 1928 in the panel certificates modulo 241. -/
def e241_1928 : Entry := ⟨((540,-3015,-1920),(-495,1860,-3060),(-3540,-720,135)),0,0,167⟩
/-- Rotation entry 1929 in the panel certificates modulo 241. -/
def e241_1929 : Entry := ⟨((1860,-3015,720),(-495,540,3540),(3060,1920,135)),0,0,168⟩
/-- Rotation entry 1930 in the panel certificates modulo 241. -/
def e241_1930 : Entry := ⟨((135,-3060,-1920),(-720,1860,-3015),(-3540,-495,540)),0,0,171⟩
/-- Rotation entry 1931 in the panel certificates modulo 241. -/
def e241_1931 : Entry := ⟨((3540,540,495),(-720,3015,1860),(-135,-1920,3060)),0,0,175⟩
/-- Rotation entry 1932 in the panel certificates modulo 241. -/
def e241_1932 : Entry := ⟨((2385,-1860,-1980),(2340,2745,240),(1380,-1440,3015)),0,0,179⟩
/-- Rotation entry 1933 in the panel certificates modulo 241. -/
def e241_1933 : Entry := ⟨((135,-3600,-300),(-2400,135,-2700),(-2700,-300,2385)),0,0,187⟩
/-- Rotation entry 1934 in the panel certificates modulo 241. -/
def e241_1934 : Entry := ⟨((300,-2385,2700),(-135,2700,2400),(3600,300,-135)),0,0,189⟩
/-- Rotation entry 1935 in the panel certificates modulo 241. -/
def e241_1935 : Entry := ⟨((135,-300,3600),(-2400,-2700,-135),(2700,-2385,-300)),0,0,190⟩
/-- Rotation entry 1936 in the panel certificates modulo 241. -/
def e241_1936 : Entry := ⟨((-300,-2385,2700),(135,2700,2400),(3600,-300,135)),0,0,192⟩
/-- Rotation entry 1937 in the panel certificates modulo 241. -/
def e241_1937 : Entry := ⟨((-135,-3600,-300),(2400,135,-2700),(2700,-300,2385)),0,0,194⟩
/-- Rotation entry 1938 in the panel certificates modulo 241. -/
def e241_1938 : Entry := ⟨((2385,-2700,-300),(-300,135,-3600),(-2700,-2400,135)),0,0,195⟩
/-- Rotation entry 1939 in the panel certificates modulo 241. -/
def e241_1939 : Entry := ⟨((-2385,-2700,-300),(300,135,-3600),(2700,-2400,135)),0,0,198⟩
/-- Rotation entry 1940 in the panel certificates modulo 241. -/
def e241_1940 : Entry := ⟨((300,-3600,135),(-2385,-300,-2700),(-2700,-135,2400)),0,0,199⟩
/-- Rotation entry 1941 in the panel certificates modulo 241. -/
def e241_1941 : Entry := ⟨((2385,-300,-2700),(300,3600,-135),(-2700,135,-2400)),0,0,202⟩
/-- Rotation entry 1942 in the panel certificates modulo 241. -/
def e241_1942 : Entry := ⟨((2400,-2700,135),(-135,-300,-3600),(-2700,-2385,300)),0,0,205⟩
/-- Rotation entry 1943 in the panel certificates modulo 241. -/
def e241_1943 : Entry := ⟨((-135,-2700,2400),(-3600,300,135),(-300,-2385,-2700)),0,0,206⟩
/-- Rotation entry 1944 in the panel certificates modulo 241. -/
def e241_1944 : Entry := ⟨((135,-2700,2400),(3600,300,135),(300,-2385,-2700)),0,0,207⟩
/-- Rotation entry 1945 in the panel certificates modulo 241. -/
def e241_1945 : Entry := ⟨((2700,-2385,300),(-2400,-2700,135),(-135,300,3600)),0,0,208⟩
/-- Rotation entry 1946 in the panel certificates modulo 241. -/
def e241_1946 : Entry := ⟨((-1260,-1455,-3060),(-2880,-1260,1785),(1785,-3060,720)),0,0,215⟩
/-- Rotation entry 1947 in the panel certificates modulo 241. -/
def e241_1947 : Entry := ⟨((1785,-2880,1260),(-720,-1785,-3060),(-3060,-1260,1455)),0,0,227⟩
/-- Rotation entry 1948 in the panel certificates modulo 241. -/
def e241_1948 : Entry := ⟨((1455,-3060,1260),(-1260,-1785,-2880),(-3060,-720,1785)),0,0,232⟩
/-- Rotation entry 1949 in the panel certificates modulo 241. -/
def e241_1949 : Entry := ⟨((3600,-225,-240),(-225,240,-3600),(240,3600,225)),0,0,236⟩
/-- Rotation entry 1950 in the panel certificates modulo 241. -/
def e241_1950 : Entry := ⟨((-225,-3600,240),(240,225,3600),(-3600,240,225)),0,0,240⟩
/-- Rotation entry 1951 in the panel certificates modulo 241. -/
def e241_1951 : Entry := ⟨((3600,-225,240),(225,-240,-3600),(240,3600,-225)),0,0,242⟩
/-- Rotation entry 1952 in the panel certificates modulo 241. -/
def e241_1952 : Entry := ⟨((-1210,-3310,805),(590,-1045,-3410),(3355,-1010,890)),2,0,24⟩
/-- Rotation entry 1953 in the panel certificates modulo 241. -/
def e241_1953 : Entry := ⟨((3310,805,-1210),(-1010,-890,-3355),(-1045,3410,-590)),2,0,29⟩
/-- Rotation entry 1954 in the panel certificates modulo 241. -/
def e241_1954 : Entry := ⟨((490,-3275,-1450),(475,1510,-3250),(-3550,-250,-635)),2,0,34⟩
/-- Rotation entry 1955 in the panel certificates modulo 241. -/
def e241_1955 : Entry := ⟨((1435,-230,-3310),(1630,3190,485),(2890,-1685,1370)),2,0,44⟩
/-- Rotation entry 1956 in the panel certificates modulo 241. -/
def e241_1956 : Entry := ⟨((-190,-2770,-2315),(-2885,1510,-1570),(-2170,-1765,2290)),2,0,48⟩
/-- Rotation entry 1957 in the panel certificates modulo 241. -/
def e241_1957 : Entry := ⟨((-1205,-3290,890),(2410,-155,2690),(2410,-1490,-2245)),2,0,65⟩
/-- Rotation entry 1958 in the panel certificates modulo 241. -/
def e241_1958 : Entry := ⟨((1210,-2870,1835),(-3365,-1310,170),(-530,1765,3110)),2,0,79⟩
/-- Rotation entry 1959 in the panel certificates modulo 241. -/
def e241_1959 : Entry := ⟨((1835,-2590,-1730),(-1570,965,-3110),(2690,2330,-635)),2,0,84⟩
/-- Rotation entry 1960 in the panel certificates modulo 241. -/
def e241_1960 : Entry := ⟨((2770,1510,-1765),(2315,-1570,2290),(190,-2885,-2170)),2,0,105⟩
/-- Rotation entry 1961 in the panel certificates modulo 241. -/
def e241_1961 : Entry := ⟨((875,350,3490),(2510,2450,-875),(2450,-2635,-350)),2,0,119⟩
/-- Rotation entry 1962 in the panel certificates modulo 241. -/
def e241_1962 : Entry := ⟨((-530,-3365,-1210),(-1765,1310,-2870),(3110,170,-1835)),2,0,124⟩
/-- Rotation entry 1963 in the panel certificates modulo 241. -/
def e241_1963 : Entry := ⟨((2990,635,1930),(-2030,790,2885),(85,-3470,1010)),2,0,129⟩
/-- Rotation entry 1964 in the panel certificates modulo 241. -/
def e241_1964 : Entry := ⟨((875,-3490,-350),(2450,350,2635),(-2510,-875,2450)),2,0,136⟩
/-- Rotation entry 1965 in the panel certificates modulo 241. -/
def e241_1965 : Entry := ⟨((-190,-2170,-2885),(-2770,-1765,1510),(2315,-2290,1570)),2,0,151⟩
/-- Rotation entry 1966 in the panel certificates modulo 241. -/
def e241_1966 : Entry := ⟨((1210,-590,-3355),(805,-3410,890),(3310,1045,1010)),2,0,154⟩
/-- Rotation entry 1967 in the panel certificates modulo 241. -/
def e241_1967 : Entry := ⟨((-875,-2510,2450),(-350,-2450,-2635),(3490,-875,350)),2,0,181⟩
/-- Rotation entry 1968 in the panel certificates modulo 241. -/
def e241_1968 : Entry := ⟨((-805,-2590,-2390),(-3490,245,910),(490,-2510,2555)),2,0,201⟩
/-- Rotation entry 1969 in the panel certificates modulo 241. -/
def e241_1969 : Entry := ⟨((2645,-910,2290),(-1090,-3445,-110),(-2210,610,2795)),2,0,203⟩
/-- Rotation entry 1970 in the panel certificates modulo 241. -/
def e241_1970 : Entry := ⟨((-650,-3365,-1150),(-1925,-650,2990),(-2990,1150,-1675)),2,0,223⟩
/-- Rotation entry 1971 in the panel certificates modulo 241. -/
def e241_1971 : Entry := ⟨((590,-3410,-1045),(-1210,805,-3310),(-3355,-890,1010)),3,0,22⟩
/-- Rotation entry 1972 in the panel certificates modulo 241. -/
def e241_1972 : Entry := ⟨((1730,-635,3110),(-1835,2690,1570),(-2590,-2330,965)),3,0,29⟩
/-- Rotation entry 1973 in the panel certificates modulo 241. -/
def e241_1973 : Entry := ⟨((-490,-3125,-1750),(3125,490,-1750),(1750,-1750,2635)),3,0,44⟩
/-- Rotation entry 1974 in the panel certificates modulo 241. -/
def e241_1974 : Entry := ⟨((3190,590,-1595),(1210,1595,3010),(1195,-3190,1210)),3,0,48⟩
/-- Rotation entry 1975 in the panel certificates modulo 241. -/
def e241_1975 : Entry := ⟨((1205,-3290,890),(-2410,-155,2690),(-2410,-1490,-2245)),3,0,65⟩
/-- Rotation entry 1976 in the panel certificates modulo 241. -/
def e241_1976 : Entry := ⟨((3470,85,1010),(-790,-2030,2885),(-635,2990,1930)),3,0,79⟩
/-- Rotation entry 1977 in the panel certificates modulo 241. -/
def e241_1977 : Entry := ⟨((2890,-1630,1435),(-1370,485,3310),(-1685,-3190,-230)),3,0,100⟩
/-- Rotation entry 1978 in the panel certificates modulo 241. -/
def e241_1978 : Entry := ⟨((350,-875,-3490),(-2635,-2450,350),(2450,-2510,875)),3,0,105⟩
/-- Rotation entry 1979 in the panel certificates modulo 241. -/
def e241_1979 : Entry := ⟨((-85,-2990,2030),(-3470,635,790),(1010,1930,2885)),3,0,122⟩
/-- Rotation entry 1980 in the panel certificates modulo 241. -/
def e241_1980 : Entry := ⟨((715,-2770,-2210),(-3010,715,-1870),(1870,2210,-2165)),3,0,124⟩
/-- Rotation entry 1981 in the panel certificates modulo 241. -/
def e241_1981 : Entry := ⟨((485,-1370,-3310),(-3190,-1685,230),(-1630,2890,-1435)),3,0,129⟩
/-- Rotation entry 1982 in the panel certificates modulo 241. -/
def e241_1982 : Entry := ⟨((2635,350,-2450),(-350,-3490,-875),(2450,-875,2510)),3,0,151⟩
/-- Rotation entry 1983 in the panel certificates modulo 241. -/
def e241_1983 : Entry := ⟨((1090,-3445,-110),(-2645,-910,2290),(-2210,-610,-2795)),3,0,210⟩
/-- Rotation entry 1984 in the panel certificates modulo 241. -/
def e241_1984 : Entry := ⟨((3115,1490,-1070),(-610,2830,2165),(1730,-1685,2690)),3,0,223⟩
/-- Rotation entry 1985 in the panel certificates modulo 241. -/
def e241_1985 : Entry := ⟨((1800,0,3135),(-1881,-2892,1080),(2508,-2169,-1440)),0,4,3⟩
/-- Rotation entry 1986 in the panel certificates modulo 241. -/
def e241_1986 : Entry := ⟨((3588,441,0),(-441,3588,0),(0,0,3615)),0,4,4⟩
/-- Rotation entry 1987 in the panel certificates modulo 241. -/
def e241_1987 : Entry := ⟨((-1260,-3345,540),(657,324,3540),(3324,-1332,-495)),0,4,10⟩
/-- Rotation entry 1988 in the panel certificates modulo 241. -/
def e241_1988 : Entry := ⟨((2265,-2520,-1260),(-2772,-1704,-1575),(504,1953,-3000)),0,4,12⟩
/-- Rotation entry 1989 in the panel certificates modulo 241. -/
def e241_1989 : Entry := ⟨((999,-3432,540),(-2568,-351,2520),(2340,1080,2535)),0,4,14⟩
/-- Rotation entry 1990 in the panel certificates modulo 241. -/
def e241_1990 : Entry := ⟨((3276,657,-1380),(-1455,2340,-2340),(468,2676,2385)),0,4,15⟩
/-- Rotation entry 1991 in the panel certificates modulo 241. -/
def e241_1991 : Entry := ⟨((3345,-1260,-540),(-324,657,-3540),(-1332,-3324,-495)),0,4,57⟩
/-- Rotation entry 1992 in the panel certificates modulo 241. -/
def e241_1992 : Entry := ⟨((1044,-1617,3060),(-2385,1980,1860),(2508,2556,495)),0,4,72⟩
/-- Rotation entry 1993 in the panel certificates modulo 241. -/
def e241_1993 : Entry := ⟨((324,-1332,3345),(-657,-3324,-1260),(3540,-495,-540)),0,4,84⟩
/-- Rotation entry 1994 in the panel certificates modulo 241. -/
def e241_1994 : Entry := ⟨((1191,-2088,-2700),(-1512,2241,-2400),(-3060,-1920,135)),0,4,94⟩
/-- Rotation entry 1995 in the panel certificates modulo 241. -/
def e241_1995 : Entry := ⟨((3540,-720,-135),(729,3528,300),(72,-321,3600)),0,4,96⟩
/-- Rotation entry 1996 in the panel certificates modulo 241. -/
def e241_1996 : Entry := ⟨((-495,-3540,-540),(-3324,657,-1260),(-1332,-324,3345)),0,4,98⟩
/-- Rotation entry 1997 in the panel certificates modulo 241. -/
def e241_1997 : Entry := ⟨((-1644,-3033,1080),(1575,300,3240),(2808,-1944,-1185)),0,4,100⟩
/-- Rotation entry 1998 in the panel certificates modulo 241. -/
def e241_1998 : Entry := ⟨((-516,-3537,540),(-3375,300,-1260),(-1188,684,3345)),0,4,128⟩
/-- Rotation entry 1999 in the panel certificates modulo 241. -/
def e241_1999 : Entry := ⟨((3033,-1644,1080),(1944,2808,-1185),(-300,1575,3240)),0,4,134⟩
/-- Rotation entry 2000 in the panel certificates modulo 241. -/
def e241_2000 : Entry := ⟨((3015,1980,240),(-1968,3024,-225),(-324,57,3600)),0,4,136⟩
/-- Rotation entry 2001 in the panel certificates modulo 241. -/
def e241_2001 : Entry := ⟨((3324,-657,-1260),(1332,324,3345),(495,3540,-540)),0,4,164⟩
/-- Rotation entry 2002 in the panel certificates modulo 241. -/
def e241_2002 : Entry := ⟨((1671,-1728,-2700),(-1728,2079,-2400),(-2700,-2400,-135)),0,4,201⟩
/-- Rotation entry 2003 in the panel certificates modulo 241. -/
def e241_2003 : Entry := ⟨((300,-2700,2385),(2268,2001,1980),(2799,-1332,-1860)),0,4,203⟩
/-- Rotation entry 2004 in the panel certificates modulo 241. -/
def e241_2004 : Entry := ⟨((-300,-2700,2385),(2052,1839,2340),(2961,-1548,-1380)),0,4,210⟩
/-- Rotation entry 2005 in the panel certificates modulo 241. -/
def e241_2005 : Entry := ⟨((-63,-2016,-3000),(-2880,-1785,1260),(2184,-2412,1575)),0,4,225⟩
/-- Rotation entry 2006 in the panel certificates modulo 241. -/
def e241_2006 : Entry := ⟨((1205,2410,-2410),(-3374,482,-1205),(482,-2651,-2410)),3,4,0⟩
/-- Rotation entry 2007 in the panel certificates modulo 241. -/
def e241_2007 : Entry := ⟨((-1260,-540,-3345),(-2265,-2520,1260),(2520,-2535,-540)),0,0,6⟩
/-- Rotation entry 2008 in the panel certificates modulo 241. -/
def e241_2008 : Entry := ⟨((-720,-3015,1860),(135,-1920,-3060),(3540,-540,495)),0,0,88⟩
/-- Rotation entry 2009 in the panel certificates modulo 241. -/
def e241_2009 : Entry := ⟨((-1380,-2385,2340),(-1440,-1860,-2745),(3015,-1980,-240)),0,0,149⟩
/-- Rotation entry 2010 in the panel certificates modulo 241. -/
def e241_2010 : Entry := ⟨((3060,-1920,-135),(-495,-540,-3540),(-1860,-3015,720)),0,0,165⟩
/-- Rotation entry 2011 in the panel certificates modulo 241. -/
def e241_2011 : Entry := ⟨((1380,-1440,3015),(-2385,1860,1980),(2340,2745,240)),0,0,179⟩
/-- Rotation entry 2012 in the panel certificates modulo 241. -/
def e241_2012 : Entry := ⟨((2485,-890,-2470),(2330,2315,1510),(-1210,2630,-2165)),2,0,76⟩
/-- Rotation entry 2013 in the panel certificates modulo 241. -/
def e241_2013 : Entry := ⟨((-1090,-3445,-110),(2645,-910,2290),(2210,-610,-2795)),2,0,203⟩
/-- Rotation entry 2014 in the panel certificates modulo 241. -/
def e241_2014 : Entry := ⟨((2410,2410,1205),(-2245,2690,-890),(1490,155,-3290)),2,0,210⟩
/-- Rotation entry 2015 in the panel certificates modulo 241. -/
def e241_2015 : Entry := ⟨((2330,-2485,1210),(-2315,-890,2630),(-1510,-2470,-2165)),2,0,240⟩
/-- Rotation entry 2016 in the panel certificates modulo 241. -/
def e241_2016 : Entry := ⟨((1953,-504,-3000),(-1704,2772,-1575),(-2520,-2265,-1260)),0,4,33⟩
/-- Rotation entry 2017 in the panel certificates modulo 241. -/
def e241_2017 : Entry := ⟨((-181,-3442,1090),(-3610,155,-110),(58,-1094,-3445)),2,4,72⟩
/-- Rotation entry 2018 in the panel certificates modulo 241. -/
def e241_2018 : Entry := ⟨((1150,-1850,2885),(-1010,2725,2150),(3275,1490,-350)),2,0,30⟩
/-- Rotation entry 2019 in the panel certificates modulo 241. -/
def e241_2019 : Entry := ⟨((155,1190,-3410),(-3610,155,-110),(-110,-3410,-1195)),2,0,72⟩
/-- Rotation entry 2020 in the panel certificates modulo 241. -/
def e241_2020 : Entry := ⟨((3430,715,890),(965,-310,-3470),(610,-3530,485)),2,0,149⟩
/-- Rotation entry 2021 in the panel certificates modulo 241. -/
def e241_2021 : Entry := ⟨((1750,-1925,2510),(-3115,-550,1750),(-550,-3010,-1925)),2,0,165⟩
/-- Rotation entry 2022 in the panel certificates modulo 241. -/
def e241_2022 : Entry := ⟨((-350,-2450,-2635),(-875,-2510,2450),(-3490,875,-350)),2,0,181⟩
/-- Rotation entry 2023 in the panel certificates modulo 241. -/
def e241_2023 : Entry := ⟨((2245,-890,2690),(-2410,1205,2410),(-1490,-3290,155)),2,0,192⟩
/-- Rotation entry 2024 in the panel certificates modulo 241. -/
def e241_2024 : Entry := ⟨((110,-3445,1090),(-2795,610,2210),(2290,910,2645)),2,0,198⟩
/-- Rotation entry 2025 in the panel certificates modulo 241. -/
def e241_2025 : Entry := ⟨((1881,-2508,-1800),(-1080,1440,-3135),(-2892,-2169,0)),0,4,32⟩
/-- Rotation entry 2026 in the panel certificates modulo 241. -/
def e241_2026 : Entry := ⟨((1548,-1839,-2700),(-1380,2340,-2385),(2961,2052,300)),0,4,119⟩
/-- Rotation entry 2027 in the panel certificates modulo 241. -/
def e241_2027 : Entry := ⟨((-441,-3312,-1380),(-1380,1440,-3015),(3312,159,-1440)),0,4,179⟩
/-- Rotation entry 2028 in the panel certificates modulo 241. -/
def e241_2028 : Entry := ⟨((1234,-2837,-1870),(1787,2234,-2210),(-2890,170,-2165)),2,4,57⟩
/-- Rotation entry 2029 in the panel certificates modulo 241. -/
def e241_2029 : Entry := ⟨((1980,-1860,-2385),(240,-2745,2340),(-3015,-1440,-1380)),0,0,120⟩
/-- Rotation entry 2030 in the panel certificates modulo 241. -/
def e241_2030 : Entry := ⟨((720,3060,-1785),(1785,1260,2880),(3060,-1455,-1260)),0,0,223⟩
/-- Rotation entry 2031 in the panel certificates modulo 241. -/
def e241_2031 : Entry := ⟨((3115,550,-1750),(-550,-3010,-1925),(1750,-1925,2510)),2,0,165⟩
/-- Rotation entry 2032 in the panel certificates modulo 241. -/
def e241_2032 : Entry := ⟨((-1685,-2690,1730),(-1490,-1070,-3115),(2830,-2165,-610)),2,0,231⟩
/-- Rotation entry 2033 in the panel certificates modulo 241. -/
def e241_2033 : Entry := ⟨((2485,770,-2510),(-430,-3290,-1435),(2590,-1285,2170)),3,0,30⟩
/-- Rotation entry 2034 in the panel certificates modulo 241. -/
def e241_2034 : Entry := ⟨((2170,-1765,2290),(2885,1510,-1570),(190,-2770,-2315)),3,0,33⟩
/-- Rotation entry 2035 in the panel certificates modulo 241. -/
def e241_2035 : Entry := ⟨((1835,-3110,170),(2870,1765,1310),(-1210,-530,3365)),3,0,96⟩
/-- Rotation entry 2036 in the panel certificates modulo 241. -/
def e241_2036 : Entry := ⟨((890,-485,3470),(-715,-3530,-310),(3430,-610,-965)),3,0,231⟩
/-- Rotation entry 2037 in the panel certificates modulo 241. -/
def e241_2037 : Entry := ⟨((1920,-3060,-135),(-2241,-1512,2400),(-2088,-1191,-2700)),0,4,122⟩
/-- Rotation entry 2038 in the panel certificates modulo 241. -/
def e241_2038 : Entry := ⟨((85,-2030,2990),(3382,1099,650),(1274,-2782,-1925)),2,4,137⟩
/-- Rotation entry 2039 in the panel certificates modulo 241. -/
def e241_2039 : Entry := ⟨((2506,-2533,610),(2590,2330,-965),(283,1106,3430)),3,4,29⟩
/-- Rotation entry 2040 in the panel certificates modulo 241. -/
def e241_2040 : Entry := ⟨((1694,-1067,-3010),(-3067,406,-1870),(890,3430,-715)),3,4,154⟩
/-- Rotation entry 2041 in the panel certificates modulo 241. -/
def e241_2041 : Entry := ⟨((2410,1205,2410),(-2410,2410,1205),(-1205,-2410,2410)),3,0,0⟩
/-- Rotation entry 2042 in the panel certificates modulo 241. -/
def e241_2042 : Entry := ⟨((0,-2892,2169),(-3615,0,0),(0,2169,2892)),0,5,0⟩
/-- Rotation entry 2043 in the panel certificates modulo 241. -/
def e241_2043 : Entry := ⟨((2410,-1205,-2410),(2651,482,2410),(-482,-3374,1205)),2,4,0⟩
/-- Rotation entry 2044 in the panel certificates modulo 241. -/
def e241_2044 : Entry := ⟨((0,3615,0),(0,0,3615),(-3615,0,0)),0,0,0⟩
/-- Rotation entry 2045 in the panel certificates modulo 241. -/
def e241_2045 : Entry := ⟨((0,0,3615),(0,3615,0),(-3615,0,0)),0,0,0⟩
/-- Rotation entry 2046 in the panel certificates modulo 241. -/
def e241_2046 : Entry := ⟨((-2410,1205,-2410),(1205,-2410,-2410),(2410,2410,-1205)),1,0,0⟩
/-- Rotation entry 2047 in the panel certificates modulo 241. -/
def e241_2047 : Entry := ⟨((-2410,1205,2410),(2410,2410,1205),(1205,-2410,2410)),2,0,0⟩
/-- Rotation entry 2048 in the panel certificates modulo 241. -/
def e241_2048 : Entry := ⟨((-2410,2410,1205),(2410,1205,2410),(1205,2410,-2410)),3,0,0⟩
/-- Rotation entry 2049 in the panel certificates modulo 241. -/
def e241_2049 : Entry := ⟨((-2410,1205,2410),(2410,2410,1205),(-1205,2410,-2410)),2,0,0⟩
/-- Rotation entry 2050 in the panel certificates modulo 241. -/
def e241_2050 : Entry := ⟨((-2410,2410,1205),(2410,1205,2410),(-1205,-2410,2410)),3,0,0⟩
/-- Rotation entry 2051 in the panel certificates modulo 241. -/
def e241_2051 : Entry := ⟨((-3615,0,0),(0,-2892,2169),(0,-2169,-2892)),0,5,0⟩
/-- Rotation entry 2052 in the panel certificates modulo 241. -/
def e241_2052 : Entry := ⟨((-3615,0,0),(0,2169,-2892),(0,-2892,-2169)),0,6,0⟩
/-- Rotation entry 2053 in the panel certificates modulo 241. -/
def e241_2053 : Entry := ⟨((1205,-2410,-2410),(-2410,-2410,1205),(-2410,1205,-2410)),1,0,0⟩
/-- Rotation entry 2054 in the panel certificates modulo 241. -/
def e241_2054 : Entry := ⟨((-2410,-2410,1205),(1205,-2410,-2410),(2410,-1205,2410)),1,0,0⟩
/-- Rotation entry 2055 in the panel certificates modulo 241. -/
def e241_2055 : Entry := ⟨((-2169,-2892,0),(-2892,2169,0),(0,0,3615)),0,1,0⟩
/-- Rotation entry 2056 in the panel certificates modulo 241. -/
def e241_2056 : Entry := ⟨((-2169,0,-2892),(-2892,0,2169),(0,3615,0)),0,2,0⟩
/-- Rotation entry 2057 in the panel certificates modulo 241. -/
def e241_2057 : Entry := ⟨((-2892,2169,0),(-2169,-2892,0),(0,0,-3615)),0,1,0⟩
/-- Rotation entry 2058 in the panel certificates modulo 241. -/
def e241_2058 : Entry := ⟨((-3135,0,1800),(0,3615,0),(-1800,0,-3135)),0,0,3⟩
/-- Rotation entry 2059 in the panel certificates modulo 241. -/
def e241_2059 : Entry := ⟨((-3135,1800,0),(0,0,3615),(1800,3135,0)),0,0,4⟩
/-- Rotation entry 2060 in the panel certificates modulo 241. -/
def e241_2060 : Entry := ⟨((-1260,-540,-3345),(2520,-2535,-540),(-2265,-2520,1260)),0,0,6⟩
/-- Rotation entry 2061 in the panel certificates modulo 241. -/
def e241_2061 : Entry := ⟨((1260,-3345,-540),(2265,1260,-2520),(-2520,-540,-2535)),0,0,8⟩
/-- Rotation entry 2062 in the panel certificates modulo 241. -/
def e241_2062 : Entry := ⟨((-1260,-3345,-540),(2520,-540,-2535),(-2265,1260,-2520)),0,0,9⟩
/-- Rotation entry 2063 in the panel certificates modulo 241. -/
def e241_2063 : Entry := ⟨((-2520,540,-2535),(-2265,1260,2520),(1260,3345,-540)),0,0,10⟩
/-- Rotation entry 2064 in the panel certificates modulo 241. -/
def e241_2064 : Entry := ⟨((-2520,-2535,-540),(1260,-540,-3345),(-2265,2520,-1260)),0,0,11⟩
/-- Rotation entry 2065 in the panel certificates modulo 241. -/
def e241_2065 : Entry := ⟨((-2265,2520,1260),(-2520,-2535,540),(-1260,540,-3345)),0,0,12⟩
/-- Rotation entry 2066 in the panel certificates modulo 241. -/
def e241_2066 : Entry := ⟨((-1455,-2340,-2340),(2340,-2535,1080),(-2340,-1080,2535)),0,0,13⟩
/-- Rotation entry 2067 in the panel certificates modulo 241. -/
def e241_2067 : Entry := ⟨((-2340,-2535,1080),(1455,-2340,-2340),(-2340,1080,-2535)),0,0,16⟩
/-- Rotation entry 2068 in the panel certificates modulo 241. -/
def e241_2068 : Entry := ⟨((-705,-3240,1440),(-3240,1185,1080),(-1440,-1080,-3135)),0,0,18⟩
/-- Rotation entry 2069 in the panel certificates modulo 241. -/
def e241_2069 : Entry := ⟨((-3240,-1080,-1185),(-1440,3135,1080),(-705,-1440,3240)),0,0,20⟩
/-- Rotation entry 2070 in the panel certificates modulo 241. -/
def e241_2070 : Entry := ⟨((-705,1440,-3240),(-3240,1080,1185),(-1440,-3135,-1080)),0,0,21⟩
/-- Rotation entry 2071 in the panel certificates modulo 241. -/
def e241_2071 : Entry := ⟨((-3240,1080,-1185),(1440,3135,-1080),(705,-1440,-3240)),0,0,22⟩
/-- Rotation entry 2072 in the panel certificates modulo 241. -/
def e241_2072 : Entry := ⟨((-3240,-1185,-1080),(-1440,1080,3135),(-705,3240,-1440)),0,0,23⟩
/-- Rotation entry 2073 in the panel certificates modulo 241. -/
def e241_2073 : Entry := ⟨((-3240,-1185,1080),(1440,-1080,3135),(705,-3240,-1440)),0,0,24⟩
/-- Rotation entry 2074 in the panel certificates modulo 241. -/
def e241_2074 : Entry := ⟨((-3240,-705,-1440),(1185,-3240,-1080),(1080,1440,-3135)),0,0,25⟩
/-- Rotation entry 2075 in the panel certificates modulo 241. -/
def e241_2075 : Entry := ⟨((-1185,3240,-1080),(1080,1440,3135),(-3240,-705,1440)),0,0,26⟩
/-- Rotation entry 2076 in the panel certificates modulo 241. -/
def e241_2076 : Entry := ⟨((1185,-1080,-3240),(3240,1440,705),(-1080,3135,-1440)),0,0,27⟩
/-- Rotation entry 2077 in the panel certificates modulo 241. -/
def e241_2077 : Entry := ⟨((-1185,-1080,-3240),(3240,-1440,-705),(1080,3135,-1440)),0,0,30⟩
/-- Rotation entry 2078 in the panel certificates modulo 241. -/
def e241_2078 : Entry := ⟨((-1185,-3240,-1080),(3240,-705,-1440),(1080,-1440,3135)),0,0,32⟩
/-- Rotation entry 2079 in the panel certificates modulo 241. -/
def e241_2079 : Entry := ⟨((540,1260,-3345),(2535,-2520,-540),(-2520,-2265,-1260)),0,0,33⟩
/-- Rotation entry 2080 in the panel certificates modulo 241. -/
def e241_2080 : Entry := ⟨((-2520,-2265,1260),(540,1260,3345),(2535,-2520,540)),0,0,34⟩
/-- Rotation entry 2081 in the panel certificates modulo 241. -/
def e241_2081 : Entry := ⟨((-2340,-1455,2340),(-1080,-2340,-2535),(-2535,2340,-1080)),0,0,36⟩
/-- Rotation entry 2082 in the panel certificates modulo 241. -/
def e241_2082 : Entry := ⟨((-2340,-2340,-1455),(1080,-2535,2340),(-2535,1080,2340)),0,0,37⟩
/-- Rotation entry 2083 in the panel certificates modulo 241. -/
def e241_2083 : Entry := ⟨((-2535,1080,-2340),(1080,-2535,-2340),(-2340,-2340,1455)),0,0,38⟩
/-- Rotation entry 2084 in the panel certificates modulo 241. -/
def e241_2084 : Entry := ⟨((-2520,1260,-2265),(540,3345,1260),(2535,540,-2520)),0,0,41⟩
/-- Rotation entry 2085 in the panel certificates modulo 241. -/
def e241_2085 : Entry := ⟨((-2535,-540,-2520),(-540,-3345,1260),(-2520,1260,2265)),0,0,42⟩
/-- Rotation entry 2086 in the panel certificates modulo 241. -/
def e241_2086 : Entry := ⟨((-1080,-2535,-2340),(2535,1080,-2340),(-2340,2340,-1455)),0,0,43⟩
/-- Rotation entry 2087 in the panel certificates modulo 241. -/
def e241_2087 : Entry := ⟨((-1080,-2535,2340),(2340,-2340,-1455),(-2535,-1080,-2340)),0,0,44⟩
/-- Rotation entry 2088 in the panel certificates modulo 241. -/
def e241_2088 : Entry := ⟨((-2535,-2340,1080),(1080,-2340,-2535),(-2340,1455,-2340)),0,0,45⟩
/-- Rotation entry 2089 in the panel certificates modulo 241. -/
def e241_2089 : Entry := ⟨((-1080,2340,-2535),(2340,-1455,-2340),(-2535,-2340,-1080)),0,0,46⟩
/-- Rotation entry 2090 in the panel certificates modulo 241. -/
def e241_2090 : Entry := ⟨((-2535,-2520,-540),(-2520,2265,1260),(-540,1260,-3345)),0,0,48⟩
/-- Rotation entry 2091 in the panel certificates modulo 241. -/
def e241_2091 : Entry := ⟨((-1440,-705,-3240),(3135,-1440,-1080),(1080,3240,-1185)),0,0,49⟩
/-- Rotation entry 2092 in the panel certificates modulo 241. -/
def e241_2092 : Entry := ⟨((-3135,1440,-1080),(1440,705,-3240),(-1080,-3240,-1185)),0,0,50⟩
/-- Rotation entry 2093 in the panel certificates modulo 241. -/
def e241_2093 : Entry := ⟨((-1080,1185,-3240),(-3135,1080,1440),(-1440,-3240,-705)),0,0,51⟩
/-- Rotation entry 2094 in the panel certificates modulo 241. -/
def e241_2094 : Entry := ⟨((-1440,-3240,705),(1080,-1185,-3240),(-3135,1080,-1440)),0,0,52⟩
/-- Rotation entry 2095 in the panel certificates modulo 241. -/
def e241_2095 : Entry := ⟨((-3135,-1080,1440),(1440,-3240,705),(-1080,-1185,-3240)),0,0,53⟩
/-- Rotation entry 2096 in the panel certificates modulo 241. -/
def e241_2096 : Entry := ⟨((-3135,-1080,-1440),(1440,-3240,-705),(1080,1185,-3240)),0,0,54⟩
/-- Rotation entry 2097 in the panel certificates modulo 241. -/
def e241_2097 : Entry := ⟨((-1440,705,-3240),(3135,1440,-1080),(-1080,3240,1185)),0,0,55⟩
/-- Rotation entry 2098 in the panel certificates modulo 241. -/
def e241_2098 : Entry := ⟨((-3135,-1440,-1080),(1440,-705,-3240),(1080,-3240,1185)),0,0,56⟩
/-- Rotation entry 2099 in the panel certificates modulo 241. -/
def e241_2099 : Entry := ⟨((-3345,1260,540),(540,2520,-2535),(-1260,-2265,-2520)),0,0,57⟩
/-- Rotation entry 2100 in the panel certificates modulo 241. -/
def e241_2100 : Entry := ⟨((-3345,1260,-540),(1260,2265,-2520),(540,2520,2535)),0,0,58⟩
/-- Rotation entry 2101 in the panel certificates modulo 241. -/
def e241_2101 : Entry := ⟨((-3345,540,1260),(540,-2535,2520),(-1260,-2520,-2265)),0,0,59⟩
/-- Rotation entry 2102 in the panel certificates modulo 241. -/
def e241_2102 : Entry := ⟨((540,-2535,-2520),(-1260,-2520,2265),(-3345,540,-1260)),0,0,60⟩
/-- Rotation entry 2103 in the panel certificates modulo 241. -/
def e241_2103 : Entry := ⟨((-3345,-540,1260),(1260,-2520,2265),(540,2535,2520)),0,0,61⟩
/-- Rotation entry 2104 in the panel certificates modulo 241. -/
def e241_2104 : Entry := ⟨((-1260,2265,-2520),(3345,1260,-540),(540,-2520,-2535)),0,0,63⟩
/-- Rotation entry 2105 in the panel certificates modulo 241. -/
def e241_2105 : Entry := ⟨((-540,2520,-2535),(3345,1260,540),(1260,-2265,-2520)),0,0,64⟩
/-- Rotation entry 2106 in the panel certificates modulo 241. -/
def e241_2106 : Entry := ⟨((-1380,-1440,-3015),(2340,-2745,240),(-2385,-1860,1980)),0,0,68⟩
/-- Rotation entry 2107 in the panel certificates modulo 241. -/
def e241_2107 : Entry := ⟨((-2385,-1980,-1860),(-2340,240,2745),(-1380,3015,-1440)),0,0,69⟩
/-- Rotation entry 2108 in the panel certificates modulo 241. -/
def e241_2108 : Entry := ⟨((-1860,-1440,-2745),(2385,1380,-2340),(-1980,3015,-240)),0,0,70⟩
/-- Rotation entry 2109 in the panel certificates modulo 241. -/
def e241_2109 : Entry := ⟨((-2385,1380,-2340),(1860,-1440,-2745),(-1980,-3015,240)),0,0,71⟩
/-- Rotation entry 2110 in the panel certificates modulo 241. -/
def e241_2110 : Entry := ⟨((-2385,1980,1860),(1380,3015,-1440),(-2340,-240,-2745)),0,0,72⟩
/-- Rotation entry 2111 in the panel certificates modulo 241. -/
def e241_2111 : Entry := ⟨((-2340,-2745,240),(-1380,1440,3015),(-2385,1860,-1980)),0,0,73⟩
/-- Rotation entry 2112 in the panel certificates modulo 241. -/
def e241_2112 : Entry := ⟨((-1980,-240,-3015),(-2385,2340,1380),(1860,2745,-1440)),0,0,74⟩
/-- Rotation entry 2113 in the panel certificates modulo 241. -/
def e241_2113 : Entry := ⟨((-3240,1575,-300),(300,1260,3375),(1575,3000,-1260)),0,0,76⟩
/-- Rotation entry 2114 in the panel certificates modulo 241. -/
def e241_2114 : Entry := ⟨((-1575,-1260,-3000),(3240,-300,-1575),(300,-3375,1260)),0,0,77⟩
/-- Rotation entry 2115 in the panel certificates modulo 241. -/
def e241_2115 : Entry := ⟨((-1260,3375,-300),(1575,300,-3240),(-3000,-1260,-1575)),0,0,78⟩
/-- Rotation entry 2116 in the panel certificates modulo 241. -/
def e241_2116 : Entry := ⟨((-1575,300,-3240),(1260,3375,-300),(-3000,1260,1575)),0,0,79⟩
/-- Rotation entry 2117 in the panel certificates modulo 241. -/
def e241_2117 : Entry := ⟨((-3240,-300,-1575),(1575,-1260,-3000),(300,3375,-1260)),0,0,80⟩
/-- Rotation entry 2118 in the panel certificates modulo 241. -/
def e241_2118 : Entry := ⟨((-3240,-1575,300),(-1575,3000,-1260),(300,-1260,-3375)),0,0,81⟩
/-- Rotation entry 2119 in the panel certificates modulo 241. -/
def e241_2119 : Entry := ⟨((-1920,-540,3015),(135,3540,720),(-3060,495,-1860)),0,0,83⟩
/-- Rotation entry 2120 in the panel certificates modulo 241. -/
def e241_2120 : Entry := ⟨((-3540,495,540),(720,1860,3015),(135,3060,-1920)),0,0,84⟩
/-- Rotation entry 2121 in the panel certificates modulo 241. -/
def e241_2121 : Entry := ⟨((-135,-1920,-3060),(720,-3015,1860),(3540,540,-495)),0,0,85⟩
/-- Rotation entry 2122 in the panel certificates modulo 241. -/
def e241_2122 : Entry := ⟨((-3060,-1860,-495),(-135,-720,3540),(-1920,3015,540)),0,0,86⟩
/-- Rotation entry 2123 in the panel certificates modulo 241. -/
def e241_2123 : Entry := ⟨((-3060,1860,495),(1920,3015,540),(-135,720,-3540)),0,0,87⟩
/-- Rotation entry 2124 in the panel certificates modulo 241. -/
def e241_2124 : Entry := ⟨((-3540,-495,-540),(135,-3060,1920),(-720,1860,3015)),0,0,89⟩
/-- Rotation entry 2125 in the panel certificates modulo 241. -/
def e241_2125 : Entry := ⟨((-1920,540,-3015),(-135,3540,720),(3060,495,-1860)),0,0,90⟩
/-- Rotation entry 2126 in the panel certificates modulo 241. -/
def e241_2126 : Entry := ⟨((-495,3540,540),(1860,720,-3015),(-3060,-135,-1920)),0,0,91⟩
/-- Rotation entry 2127 in the panel certificates modulo 241. -/
def e241_2127 : Entry := ⟨((-3540,-135,720),(-495,3060,-1860),(-540,-1920,-3015)),0,0,92⟩
/-- Rotation entry 2128 in the panel certificates modulo 241. -/
def e241_2128 : Entry := ⟨((-540,3015,-1920),(495,-1860,-3060),(-3540,-720,-135)),0,0,93⟩
/-- Rotation entry 2129 in the panel certificates modulo 241. -/
def e241_2129 : Entry := ⟨((-1860,3015,720),(-3060,-1920,135),(-495,540,-3540)),0,0,94⟩
/-- Rotation entry 2130 in the panel certificates modulo 241. -/
def e241_2130 : Entry := ⟨((-495,-1860,-3060),(540,3015,-1920),(-3540,720,135)),0,0,96⟩
/-- Rotation entry 2131 in the panel certificates modulo 241. -/
def e241_2131 : Entry := ⟨((540,-1920,-3015),(-495,-3060,1860),(-3540,135,-720)),0,0,97⟩
/-- Rotation entry 2132 in the panel certificates modulo 241. -/
def e241_2132 : Entry := ⟨((-1860,720,-3015),(495,3540,540),(-3060,135,1920)),0,0,98⟩
/-- Rotation entry 2133 in the panel certificates modulo 241. -/
def e241_2133 : Entry := ⟨((-1575,-3240,300),(1260,-300,3375),(-3000,1575,1260)),0,0,102⟩
/-- Rotation entry 2134 in the panel certificates modulo 241. -/
def e241_2134 : Entry := ⟨((-2745,2340,-240),(1440,1380,-3015),(-1860,-2385,-1980)),0,0,103⟩
/-- Rotation entry 2135 in the panel certificates modulo 241. -/
def e241_2135 : Entry := ⟨((-2745,1860,-1440),(-240,1980,3015),(2340,2385,-1380)),0,0,104⟩
/-- Rotation entry 2136 in the panel certificates modulo 241. -/
def e241_2136 : Entry := ⟨((-2745,-240,-2340),(-1860,-1980,2385),(-1440,3015,1380)),0,0,106⟩
/-- Rotation entry 2137 in the panel certificates modulo 241. -/
def e241_2137 : Entry := ⟨((-1440,-3015,-1380),(1860,-1980,2385),(-2745,240,2340)),0,0,107⟩
/-- Rotation entry 2138 in the panel certificates modulo 241. -/
def e241_2138 : Entry := ⟨((-2745,-1440,-1860),(-2340,1380,2385),(240,-3015,1980)),0,0,108⟩
/-- Rotation entry 2139 in the panel certificates modulo 241. -/
def e241_2139 : Entry := ⟨((-2745,-2340,240),(1860,-2385,-1980),(1440,-1380,3015)),0,0,110⟩
/-- Rotation entry 2140 in the panel certificates modulo 241. -/
def e241_2140 : Entry := ⟨((-1380,-2385,-2340),(3015,-1980,240),(1440,1860,-2745)),0,0,111⟩
/-- Rotation entry 2141 in the panel certificates modulo 241. -/
def e241_2141 : Entry := ⟨((-3015,1380,-1440),(1980,2385,-1860),(-240,2340,2745)),0,0,112⟩
/-- Rotation entry 2142 in the panel certificates modulo 241. -/
def e241_2142 : Entry := ⟨((-720,-135,-3540),(3015,-1920,-540),(1860,3060,-495)),0,0,113⟩
/-- Rotation entry 2143 in the panel certificates modulo 241. -/
def e241_2143 : Entry := ⟨((-3015,720,-1860),(-1920,-135,3060),(540,3540,495)),0,0,114⟩
/-- Rotation entry 2144 in the panel certificates modulo 241. -/
def e241_2144 : Entry := ⟨((-720,-3540,135),(1860,-495,-3060),(-3015,540,-1920)),0,0,116⟩
/-- Rotation entry 2145 in the panel certificates modulo 241. -/
def e241_2145 : Entry := ⟨((-3015,1440,1380),(1980,1860,2385),(240,2745,-2340)),0,0,117⟩
/-- Rotation entry 2146 in the panel certificates modulo 241. -/
def e241_2146 : Entry := ⟨((-3015,-240,-1980),(-1380,-2340,2385),(1440,-2745,-1860)),0,0,118⟩
/-- Rotation entry 2147 in the panel certificates modulo 241. -/
def e241_2147 : Entry := ⟨((-1860,-495,-3060),(720,-3540,135),(-3015,-540,1920)),0,0,121⟩
/-- Rotation entry 2148 in the panel certificates modulo 241. -/
def e241_2148 : Entry := ⟨((-3015,-1860,-720),(-540,-495,3540),(1920,-3060,-135)),0,0,122⟩
/-- Rotation entry 2149 in the panel certificates modulo 241. -/
def e241_2149 : Entry := ⟨((-1920,135,-3060),(540,-3540,-495),(-3015,-720,1860)),0,0,123⟩
/-- Rotation entry 2150 in the panel certificates modulo 241. -/
def e241_2150 : Entry := ⟨((-1860,3060,-495),(-720,135,3540),(-3015,-1920,-540)),0,0,124⟩
/-- Rotation entry 2151 in the panel certificates modulo 241. -/
def e241_2151 : Entry := ⟨((-1980,2385,-1860),(3015,1380,-1440),(-240,-2340,-2745)),0,0,125⟩
/-- Rotation entry 2152 in the panel certificates modulo 241. -/
def e241_2152 : Entry := ⟨((-3015,-1980,240),(1380,-2385,-2340),(1440,-1860,2745)),0,0,126⟩
/-- Rotation entry 2153 in the panel certificates modulo 241. -/
def e241_2153 : Entry := ⟨((-3375,300,-1260),(-1260,-1575,3000),(-300,3240,1575)),0,0,128⟩
/-- Rotation entry 2154 in the panel certificates modulo 241. -/
def e241_2154 : Entry := ⟨((-1260,-3000,-1575),(3375,-1260,-300),(300,1575,-3240)),0,0,129⟩
/-- Rotation entry 2155 in the panel certificates modulo 241. -/
def e241_2155 : Entry := ⟨((-1260,-1575,-3000),(3375,-300,-1260),(300,-3240,1575)),0,0,131⟩
/-- Rotation entry 2156 in the panel certificates modulo 241. -/
def e241_2156 : Entry := ⟨((-3375,-1260,-300),(1260,-3000,-1575),(300,-1575,3240)),0,0,132⟩
/-- Rotation entry 2157 in the panel certificates modulo 241. -/
def e241_2157 : Entry := ⟨((-1260,3000,-1575),(-300,1575,3240),(3375,1260,-300)),0,0,134⟩
/-- Rotation entry 2158 in the panel certificates modulo 241. -/
def e241_2158 : Entry := ⟨((-3015,-720,-1860),(-540,3540,-495),(1920,-135,-3060)),0,0,137⟩
/-- Rotation entry 2159 in the panel certificates modulo 241. -/
def e241_2159 : Entry := ⟨((-720,135,-3540),(1860,-3060,-495),(-3015,-1920,540)),0,0,138⟩
/-- Rotation entry 2160 in the panel certificates modulo 241. -/
def e241_2160 : Entry := ⟨((-3015,-540,-1920),(720,-3540,-135),(1860,495,-3060)),0,0,139⟩
/-- Rotation entry 2161 in the panel certificates modulo 241. -/
def e241_2161 : Entry := ⟨((-3015,-1860,720),(-1920,3060,-135),(540,495,3540)),0,0,140⟩
/-- Rotation entry 2162 in the panel certificates modulo 241. -/
def e241_2162 : Entry := ⟨((-3015,240,-1980),(1440,2745,-1860),(1380,-2340,-2385)),0,0,141⟩
/-- Rotation entry 2163 in the panel certificates modulo 241. -/
def e241_2163 : Entry := ⟨((-3015,-1440,1380),(240,-2745,-2340),(-1980,1860,-2385)),0,0,142⟩
/-- Rotation entry 2164 in the panel certificates modulo 241. -/
def e241_2164 : Entry := ⟨((-240,-2745,-2340),(3015,-1440,1380),(-1980,-1860,2385)),0,0,143⟩
/-- Rotation entry 2165 in the panel certificates modulo 241. -/
def e241_2165 : Entry := ⟨((-1440,2745,-1860),(3015,240,-1980),(1380,2340,2385)),0,0,144⟩
/-- Rotation entry 2166 in the panel certificates modulo 241. -/
def e241_2166 : Entry := ⟨((-1920,-3060,135),(540,-495,-3540),(-3015,1860,-720)),0,0,145⟩
/-- Rotation entry 2167 in the panel certificates modulo 241. -/
def e241_2167 : Entry := ⟨((-1860,-3060,-495),(720,135,-3540),(-3015,1920,-540)),0,0,147⟩
/-- Rotation entry 2168 in the panel certificates modulo 241. -/
def e241_2168 : Entry := ⟨((-1440,-1860,-2745),(-1380,-2385,2340),(-3015,1980,240)),0,0,149⟩
/-- Rotation entry 2169 in the panel certificates modulo 241. -/
def e241_2169 : Entry := ⟨((-3015,1380,1440),(1980,2385,1860),(240,-2340,2745)),0,0,150⟩
/-- Rotation entry 2170 in the panel certificates modulo 241. -/
def e241_2170 : Entry := ⟨((-1860,2385,-1980),(1440,-1380,-3015),(-2745,-2340,-240)),0,0,152⟩
/-- Rotation entry 2171 in the panel certificates modulo 241. -/
def e241_2171 : Entry := ⟨((-2745,240,-2340),(1860,-1980,-2385),(1440,3015,-1380)),0,0,153⟩
/-- Rotation entry 2172 in the panel certificates modulo 241. -/
def e241_2172 : Entry := ⟨((-2745,-1440,1860),(-240,3015,1980),(2340,-1380,2385)),0,0,154⟩
/-- Rotation entry 2173 in the panel certificates modulo 241. -/
def e241_2173 : Entry := ⟨((-2340,-1380,2385),(-240,-3015,-1980),(-2745,1440,-1860)),0,0,155⟩
/-- Rotation entry 2174 in the panel certificates modulo 241. -/
def e241_2174 : Entry := ⟨((-2745,-240,2340),(1440,-3015,1380),(-1860,-1980,-2385)),0,0,156⟩
/-- Rotation entry 2175 in the panel certificates modulo 241. -/
def e241_2175 : Entry := ⟨((-1440,-1380,-3015),(1860,2385,-1980),(-2745,2340,240)),0,0,157⟩
/-- Rotation entry 2176 in the panel certificates modulo 241. -/
def e241_2176 : Entry := ⟨((-2745,1860,1440),(2340,2385,1380),(-240,1980,-3015)),0,0,158⟩
/-- Rotation entry 2177 in the panel certificates modulo 241. -/
def e241_2177 : Entry := ⟨((-1575,-3000,-1260),(3240,-1575,-300),(300,1260,-3375)),0,0,159⟩
/-- Rotation entry 2178 in the panel certificates modulo 241. -/
def e241_2178 : Entry := ⟨((-3240,300,-1575),(-1575,-1260,3000),(300,-3375,-1260)),0,0,160⟩
/-- Rotation entry 2179 in the panel certificates modulo 241. -/
def e241_2179 : Entry := ⟨((-3240,-300,1575),(300,3375,1260),(1575,-1260,3000)),0,0,161⟩
/-- Rotation entry 2180 in the panel certificates modulo 241. -/
def e241_2180 : Entry := ⟨((-3240,-1575,-300),(1575,-3000,-1260),(300,-1260,3375)),0,0,162⟩
/-- Rotation entry 2181 in the panel certificates modulo 241. -/
def e241_2181 : Entry := ⟨((-495,-3060,-1860),(540,-1920,3015),(-3540,135,720)),0,0,163⟩
/-- Rotation entry 2182 in the panel certificates modulo 241. -/
def e241_2182 : Entry := ⟨((-3060,135,-1920),(-1860,720,3015),(495,3540,-540)),0,0,164⟩
/-- Rotation entry 2183 in the panel certificates modulo 241. -/
def e241_2183 : Entry := ⟨((-495,-540,-3540),(3060,-1920,-135),(1860,3015,-720)),0,0,165⟩
/-- Rotation entry 2184 in the panel certificates modulo 241. -/
def e241_2184 : Entry := ⟨((495,1860,-3060),(-540,-3015,-1920),(-3540,720,-135)),0,0,166⟩
/-- Rotation entry 2185 in the panel certificates modulo 241. -/
def e241_2185 : Entry := ⟨((-3060,-495,-1860),(-135,3540,-720),(-1920,540,3015)),0,0,172⟩
/-- Rotation entry 2186 in the panel certificates modulo 241. -/
def e241_2186 : Entry := ⟨((-1920,-3015,540),(-135,720,3540),(3060,-1860,495)),0,0,173⟩
/-- Rotation entry 2187 in the panel certificates modulo 241. -/
def e241_2187 : Entry := ⟨((-135,1920,-3060),(3540,-540,-495),(-720,-3015,-1860)),0,0,174⟩
/-- Rotation entry 2188 in the panel certificates modulo 241. -/
def e241_2188 : Entry := ⟨((-1920,3015,-540),(135,720,3540),(-3060,-1860,495)),0,0,176⟩
/-- Rotation entry 2189 in the panel certificates modulo 241. -/
def e241_2189 : Entry := ⟨((-3060,495,1860),(1920,540,3015),(-135,-3540,720)),0,0,177⟩
/-- Rotation entry 2190 in the panel certificates modulo 241. -/
def e241_2190 : Entry := ⟨((-2385,1860,1980),(1380,-1440,3015),(-2340,-2745,-240)),0,0,179⟩
/-- Rotation entry 2191 in the panel certificates modulo 241. -/
def e241_2191 : Entry := ⟨((-1860,-2745,-1440),(2385,-2340,1380),(-1980,-240,3015)),0,0,180⟩
/-- Rotation entry 2192 in the panel certificates modulo 241. -/
def e241_2192 : Entry := ⟨((-2385,1380,2340),(-1980,-3015,-240),(-1860,1440,-2745)),0,0,181⟩
/-- Rotation entry 2193 in the panel certificates modulo 241. -/
def e241_2193 : Entry := ⟨((-1380,-3015,-1440),(2340,240,-2745),(-2385,1980,-1860)),0,0,182⟩
/-- Rotation entry 2194 in the panel certificates modulo 241. -/
def e241_2194 : Entry := ⟨((-2340,240,-2745),(-1380,3015,1440),(-2385,-1980,1860)),0,0,183⟩
/-- Rotation entry 2195 in the panel certificates modulo 241. -/
def e241_2195 : Entry := ⟨((1860,1440,-2745),(-1980,3015,240),(-2385,-1380,-2340)),0,0,184⟩
/-- Rotation entry 2196 in the panel certificates modulo 241. -/
def e241_2196 : Entry := ⟨((-2385,-2340,1380),(1860,-2745,-1440),(-1980,240,-3015)),0,0,185⟩
/-- Rotation entry 2197 in the panel certificates modulo 241. -/
def e241_2197 : Entry := ⟨((-2400,-2700,-135),(135,-300,3600),(-2700,2385,300)),0,0,190⟩
/-- Rotation entry 2198 in the panel certificates modulo 241. -/
def e241_2198 : Entry := ⟨((135,300,-3600),(2400,-2700,-135),(-2700,-2385,-300)),0,0,191⟩
/-- Rotation entry 2199 in the panel certificates modulo 241. -/
def e241_2199 : Entry := ⟨((-300,135,-3600),(2385,-2700,-300),(2700,2400,-135)),0,0,195⟩
/-- Rotation entry 2200 in the panel certificates modulo 241. -/
def e241_2200 : Entry := ⟨((300,-3600,-135),(2385,300,-2700),(-2700,-135,-2400)),0,0,197⟩
/-- Rotation entry 2201 in the panel certificates modulo 241. -/
def e241_2201 : Entry := ⟨((-2385,-2700,-300),(-300,-135,3600),(2700,-2400,135)),0,0,198⟩
/-- Rotation entry 2202 in the panel certificates modulo 241. -/
def e241_2202 : Entry := ⟨((-2385,-2700,300),(-2700,2400,135),(-300,-135,-3600)),0,0,200⟩
/-- Rotation entry 2203 in the panel certificates modulo 241. -/
def e241_2203 : Entry := ⟨((300,-135,-3600),(2385,-2700,300),(-2700,-2400,-135)),0,0,201⟩
/-- Rotation entry 2204 in the panel certificates modulo 241. -/
def e241_2204 : Entry := ⟨((-300,2700,-2385),(135,2400,2700),(-3600,-135,300)),0,0,203⟩
/-- Rotation entry 2205 in the panel certificates modulo 241. -/
def e241_2205 : Entry := ⟨((-2400,-135,-2700),(135,3600,-300),(-2700,300,2385)),0,0,204⟩
/-- Rotation entry 2206 in the panel certificates modulo 241. -/
def e241_2206 : Entry := ⟨((-3600,300,135),(-135,-2700,2400),(300,2385,2700)),0,0,206⟩
/-- Rotation entry 2207 in the panel certificates modulo 241. -/
def e241_2207 : Entry := ⟨((300,-2385,-2700),(3600,300,135),(135,-2700,2400)),0,0,207⟩
/-- Rotation entry 2208 in the panel certificates modulo 241. -/
def e241_2208 : Entry := ⟨((135,-3600,300),(2400,-135,-2700),(-2700,-300,-2385)),0,0,209⟩
/-- Rotation entry 2209 in the panel certificates modulo 241. -/
def e241_2209 : Entry := ⟨((300,2700,-2385),(-135,2400,2700),(-3600,135,-300)),0,0,210⟩
/-- Rotation entry 2210 in the panel certificates modulo 241. -/
def e241_2210 : Entry := ⟨((-3060,720,1785),(1260,-1785,2880),(1455,3060,1260)),0,0,211⟩
/-- Rotation entry 2211 in the panel certificates modulo 241. -/
def e241_2211 : Entry := ⟨((-1260,-2880,-1785),(1455,1260,-3060),(3060,-1785,720)),0,0,212⟩
/-- Rotation entry 2212 in the panel certificates modulo 241. -/
def e241_2212 : Entry := ⟨((-1455,1260,-3060),(1260,-2880,-1785),(3060,1785,-720)),0,0,213⟩
/-- Rotation entry 2213 in the panel certificates modulo 241. -/
def e241_2213 : Entry := ⟨((-1260,-1785,2880),(-1455,3060,1260),(-3060,-720,-1785)),0,0,214⟩
/-- Rotation entry 2214 in the panel certificates modulo 241. -/
def e241_2214 : Entry := ⟨((-1785,1260,-2880),(720,-3060,-1785),(3060,1455,-1260)),0,0,216⟩
/-- Rotation entry 2215 in the panel certificates modulo 241. -/
def e241_2215 : Entry := ⟨((-1785,-720,-3060),(1260,3060,-1455),(-2880,1785,1260)),0,0,218⟩
/-- Rotation entry 2216 in the panel certificates modulo 241. -/
def e241_2216 : Entry := ⟨((-2880,-1785,-1260),(1260,-3060,1455),(1785,-720,-3060)),0,0,219⟩
/-- Rotation entry 2217 in the panel certificates modulo 241. -/
def e241_2217 : Entry := ⟨((-720,1785,-3060),(3060,-1260,-1455),(-1785,-2880,-1260)),0,0,220⟩
/-- Rotation entry 2218 in the panel certificates modulo 241. -/
def e241_2218 : Entry := ⟨((-720,-3060,1785),(3060,-1455,-1260),(-1785,-1260,-2880)),0,0,223⟩
/-- Rotation entry 2219 in the panel certificates modulo 241. -/
def e241_2219 : Entry := ⟨((-1785,-3060,-720),(1260,-1455,3060),(-2880,1260,1785)),0,0,224⟩
/-- Rotation entry 2220 in the panel certificates modulo 241. -/
def e241_2220 : Entry := ⟨((1260,-3060,-1455),(2880,1785,-1260),(-1785,720,-3060)),0,0,225⟩
/-- Rotation entry 2221 in the panel certificates modulo 241. -/
def e241_2221 : Entry := ⟨((-1260,-1455,3060),(1785,-3060,-720),(-2880,-1260,-1785)),0,0,229⟩
/-- Rotation entry 2222 in the panel certificates modulo 241. -/
def e241_2222 : Entry := ⟨((-3060,-1455,-1260),(720,-3060,1785),(-1785,1260,2880)),0,0,230⟩
/-- Rotation entry 2223 in the panel certificates modulo 241. -/
def e241_2223 : Entry := ⟨((-1260,2880,-1785),(-1455,1260,3060),(-3060,-1785,-720)),0,0,231⟩
/-- Rotation entry 2224 in the panel certificates modulo 241. -/
def e241_2224 : Entry := ⟨((-3060,1785,720),(1260,2880,-1785),(1455,1260,3060)),0,0,234⟩
/-- Rotation entry 2225 in the panel certificates modulo 241. -/
def e241_2225 : Entry := ⟨((225,-3600,-240),(3600,240,-225),(-240,225,-3600)),0,0,235⟩
/-- Rotation entry 2226 in the panel certificates modulo 241. -/
def e241_2226 : Entry := ⟨((-225,240,-3600),(3600,-225,-240),(-240,-3600,-225)),0,0,236⟩
/-- Rotation entry 2227 in the panel certificates modulo 241. -/
def e241_2227 : Entry := ⟨((225,240,-3600),(-240,3600,225),(3600,225,240)),0,0,237⟩
/-- Rotation entry 2228 in the panel certificates modulo 241. -/
def e241_2228 : Entry := ⟨((240,225,-3600),(225,3600,240),(-3600,240,-225)),0,0,238⟩
/-- Rotation entry 2229 in the panel certificates modulo 241. -/
def e241_2229 : Entry := ⟨((240,-3600,225),(225,240,3600),(-3600,-225,240)),0,0,239⟩
/-- Rotation entry 2230 in the panel certificates modulo 241. -/
def e241_2230 : Entry := ⟨((-3600,-240,-225),(225,-3600,240),(-240,225,3600)),0,0,241⟩
/-- Rotation entry 2231 in the panel certificates modulo 241. -/
def e241_2231 : Entry := ⟨((225,-240,-3600),(3600,-225,240),(-240,-3600,225)),0,0,242⟩
/-- Rotation entry 2232 in the panel certificates modulo 241. -/
def e241_2232 : Entry := ⟨((-2690,-155,-2410),(2245,-1490,-2410),(-890,-3290,1205)),2,0,1⟩
/-- Rotation entry 2233 in the panel certificates modulo 241. -/
def e241_2233 : Entry := ⟨((-3610,-85,-170),(-85,-2170,2890),(170,-2890,-2165)),2,0,7⟩
/-- Rotation entry 2234 in the panel certificates modulo 241. -/
def e241_2234 : Entry := ⟨((-2885,1150,1850),(2150,1010,2725),(-350,-3275,1490)),2,0,17⟩
/-- Rotation entry 2235 in the panel certificates modulo 241. -/
def e241_2235 : Entry := ⟨((1210,805,-3310),(-590,-3410,-1045),(-3355,890,-1010)),2,0,19⟩
/-- Rotation entry 2236 in the panel certificates modulo 241. -/
def e241_2236 : Entry := ⟨((-3310,-1210,805),(1010,-3355,-890),(1045,-590,3410)),2,0,31⟩
/-- Rotation entry 2237 in the panel certificates modulo 241. -/
def e241_2237 : Entry := ⟨((-1435,-3310,-230),(-1630,485,3190),(-2890,1370,-1685)),2,0,35⟩
/-- Rotation entry 2238 in the panel certificates modulo 241. -/
def e241_2238 : Entry := ⟨((-3550,635,250),(-475,-3250,1510),(490,1450,3275)),2,0,40⟩
/-- Rotation entry 2239 in the panel certificates modulo 241. -/
def e241_2239 : Entry := ⟨((-2165,-170,-2890),(2890,85,-2170),(-170,3610,-85)),2,0,47⟩
/-- Rotation entry 2240 in the panel certificates modulo 241. -/
def e241_2240 : Entry := ⟨((1205,890,-3290),(-2410,2690,-155),(-2410,-2245,-1490)),2,0,66⟩
/-- Rotation entry 2241 in the panel certificates modulo 241. -/
def e241_2241 : Entry := ⟨((875,2450,-2510),(350,-2635,-2450),(-3490,350,-875)),2,0,67⟩
/-- Rotation entry 2242 in the panel certificates modulo 241. -/
def e241_2242 : Entry := ⟨((-3445,-910,610),(-1090,2645,-2210),(110,-2290,-2795)),2,0,95⟩
/-- Rotation entry 2243 in the panel certificates modulo 241. -/
def e241_2243 : Entry := ⟨((-1210,1835,-2870),(3365,170,-1310),(530,3110,1765)),2,0,99⟩
/-- Rotation entry 2244 in the panel certificates modulo 241. -/
def e241_2244 : Entry := ⟨((190,-2885,-2170),(2770,1510,-1765),(-2315,1570,-2290)),2,0,105⟩
/-- Rotation entry 2245 in the panel certificates modulo 241. -/
def e241_2245 : Entry := ⟨((-1210,-3355,-590),(-805,890,-3410),(-3310,1010,1045)),2,0,109⟩
/-- Rotation entry 2246 in the panel certificates modulo 241. -/
def e241_2246 : Entry := ⟨((-875,-350,-3490),(-2450,2635,350),(2510,2450,-875)),2,0,119⟩
/-- Rotation entry 2247 in the panel certificates modulo 241. -/
def e241_2247 : Entry := ⟨((-2165,-2630,-1210),(1510,-2315,2330),(2470,-890,-2485)),2,0,127⟩
/-- Rotation entry 2248 in the panel certificates modulo 241. -/
def e241_2248 : Entry := ⟨((-2990,1930,635),(2030,2885,790),(-85,1010,-3470)),2,0,130⟩
/-- Rotation entry 2249 in the panel certificates modulo 241. -/
def e241_2249 : Entry := ⟨((-875,3490,350),(-2510,-875,2450),(-2450,-350,-2635)),2,0,136⟩
/-- Rotation entry 2250 in the panel certificates modulo 241. -/
def e241_2250 : Entry := ⟨((530,-1210,-3365),(1765,-2870,1310),(-3110,-1835,170)),2,0,146⟩
/-- Rotation entry 2251 in the panel certificates modulo 241. -/
def e241_2251 : Entry := ⟨((-2645,-2210,-1090),(910,610,-3445),(2290,-2795,110)),2,0,148⟩
/-- Rotation entry 2252 in the panel certificates modulo 241. -/
def e241_2252 : Entry := ⟨((-2770,-1765,1510),(-2315,2290,-1570),(-190,-2170,-2885)),2,0,151⟩
/-- Rotation entry 2253 in the panel certificates modulo 241. -/
def e241_2253 : Entry := ⟨((-1930,1010,-2885),(2990,-85,-2030),(635,3470,790)),2,0,168⟩
/-- Rotation entry 2254 in the panel certificates modulo 241. -/
def e241_2254 : Entry := ⟨((-1835,-1730,-2590),(1570,-3110,965),(-2690,-635,2330)),2,0,175⟩
/-- Rotation entry 2255 in the panel certificates modulo 241. -/
def e241_2255 : Entry := ⟨((-2645,2290,-910),(1090,-110,-3445),(2210,2795,610)),2,0,189⟩
/-- Rotation entry 2256 in the panel certificates modulo 241. -/
def e241_2256 : Entry := ⟨((805,-2390,-2590),(3490,910,245),(-490,2555,-2510)),2,0,196⟩
/-- Rotation entry 2257 in the panel certificates modulo 241. -/
def e241_2257 : Entry := ⟨((650,-1150,-3365),(1925,2990,-650),(2990,-1675,1150)),2,0,217⟩
/-- Rotation entry 2258 in the panel certificates modulo 241. -/
def e241_2258 : Entry := ⟨((-2690,-2410,-155),(2245,-2410,-1490),(-890,1205,-3290)),3,0,2⟩
/-- Rotation entry 2259 in the panel certificates modulo 241. -/
def e241_2259 : Entry := ⟨((-3610,-170,-85),(-85,2890,-2170),(170,-2165,-2890)),3,0,5⟩
/-- Rotation entry 2260 in the panel certificates modulo 241. -/
def e241_2260 : Entry := ⟨((-590,-1045,-3410),(1210,-3310,805),(3355,1010,-890)),3,0,17⟩
/-- Rotation entry 2261 in the panel certificates modulo 241. -/
def e241_2261 : Entry := ⟨((-2885,1850,1150),(2150,2725,1010),(-350,1490,-3275)),3,0,19⟩
/-- Rotation entry 2262 in the panel certificates modulo 241. -/
def e241_2262 : Entry := ⟨((-1730,3110,-635),(1835,1570,2690),(2590,965,-2330)),3,0,31⟩
/-- Rotation entry 2263 in the panel certificates modulo 241. -/
def e241_2263 : Entry := ⟨((490,-1750,-3125),(-3125,-1750,490),(-1750,2635,-1750)),3,0,35⟩
/-- Rotation entry 2264 in the panel certificates modulo 241. -/
def e241_2264 : Entry := ⟨((-3190,-1595,590),(-1210,3010,1595),(1195,-1210,3190)),3,0,39⟩
/-- Rotation entry 2265 in the panel certificates modulo 241. -/
def e241_2265 : Entry := ⟨((-2165,-2890,-170),(-170,-85,3610),(2890,-2170,85)),3,0,40⟩
/-- Rotation entry 2266 in the panel certificates modulo 241. -/
def e241_2266 : Entry := ⟨((-475,1510,-3250),(-490,-3275,-1450),(-3550,250,635)),3,0,47⟩
/-- Rotation entry 2267 in the panel certificates modulo 241. -/
def e241_2267 : Entry := ⟨((-2290,2170,-1765),(2315,190,-2770),(-1570,-2885,-1510)),3,0,62⟩
/-- Rotation entry 2268 in the panel certificates modulo 241. -/
def e241_2268 : Entry := ⟨((-1205,890,-3290),(2410,-2245,-1490),(2410,2690,-155)),3,0,66⟩
/-- Rotation entry 2269 in the panel certificates modulo 241. -/
def e241_2269 : Entry := ⟨((-1010,-3310,1045),(890,805,3410),(-3355,1210,590)),3,0,67⟩
/-- Rotation entry 2270 in the panel certificates modulo 241. -/
def e241_2270 : Entry := ⟨((-2890,1435,-1630),(1370,3310,485),(1685,-230,-3190)),3,0,82⟩
/-- Rotation entry 2271 in the panel certificates modulo 241. -/
def e241_2271 : Entry := ⟨((-3470,1010,85),(790,2885,-2030),(635,1930,2990)),3,0,99⟩
/-- Rotation entry 2272 in the panel certificates modulo 241. -/
def e241_2272 : Entry := ⟨((-2635,-2450,350),(350,-875,-3490),(-2450,2510,-875)),3,0,105⟩
/-- Rotation entry 2273 in the panel certificates modulo 241. -/
def e241_2273 : Entry := ⟨((-2645,-1090,-2210),(910,-3445,610),(2290,110,-2795)),3,0,115⟩
/-- Rotation entry 2274 in the panel certificates modulo 241. -/
def e241_2274 : Entry := ⟨((-485,-3310,-1370),(3190,230,-1685),(1630,-1435,2890)),3,0,130⟩
/-- Rotation entry 2275 in the panel certificates modulo 241. -/
def e241_2275 : Entry := ⟨((-2165,-1210,-2630),(1510,2330,-2315),(2470,-2485,-890)),3,0,133⟩
/-- Rotation entry 2276 in the panel certificates modulo 241. -/
def e241_2276 : Entry := ⟨((-610,-3530,485),(3430,-715,-890),(-965,-310,-3470)),3,0,136⟩
/-- Rotation entry 2277 in the panel certificates modulo 241. -/
def e241_2277 : Entry := ⟨((-715,-2210,-2770),(3010,-1870,715),(-1870,-2165,2210)),3,0,146⟩
/-- Rotation entry 2278 in the panel certificates modulo 241. -/
def e241_2278 : Entry := ⟨((85,2030,-2990),(3470,790,635),(-1010,2885,1930)),3,0,148⟩
/-- Rotation entry 2279 in the panel certificates modulo 241. -/
def e241_2279 : Entry := ⟨((-2450,875,-2510),(-2635,-350,2450),(350,3490,875)),3,0,151⟩
/-- Rotation entry 2280 in the panel certificates modulo 241. -/
def e241_2280 : Entry := ⟨((-3445,610,-910),(-1090,-2210,2645),(110,-2795,-2290)),3,0,169⟩
/-- Rotation entry 2281 in the panel certificates modulo 241. -/
def e241_2281 : Entry := ⟨((-1090,-110,-3445),(2645,2290,-910),(2210,-2795,-610)),3,0,192⟩
/-- Rotation entry 2282 in the panel certificates modulo 241. -/
def e241_2282 : Entry := ⟨((-3115,-1070,1490),(610,2165,2830),(-1730,2690,-1685)),3,0,217⟩
/-- Rotation entry 2283 in the panel certificates modulo 241. -/
def e241_2283 : Entry := ⟨((-1800,3135,0),(1881,1080,-2892),(-2508,-1440,-2169)),0,2,1⟩
/-- Rotation entry 2284 in the panel certificates modulo 241. -/
def e241_2284 : Entry := ⟨((0,-3615,0),(3588,0,-441),(-441,0,-3588)),0,2,2⟩
/-- Rotation entry 2285 in the panel certificates modulo 241. -/
def e241_2285 : Entry := ⟨((1260,540,-3345),(-657,3540,324),(-3324,-495,-1332)),0,2,5⟩
/-- Rotation entry 2286 in the panel certificates modulo 241. -/
def e241_2286 : Entry := ⟨((-2265,-1260,-2520),(2772,-1575,-1704),(-504,-3000,1953)),0,2,7⟩
/-- Rotation entry 2287 in the panel certificates modulo 241. -/
def e241_2287 : Entry := ⟨((-999,540,-3432),(2568,2520,-351),(-2340,2535,1080)),0,2,14⟩
/-- Rotation entry 2288 in the panel certificates modulo 241. -/
def e241_2288 : Entry := ⟨((-3276,-1380,657),(1455,-2340,2340),(-468,2385,2676)),0,2,15⟩
/-- Rotation entry 2289 in the panel certificates modulo 241. -/
def e241_2289 : Entry := ⟨((-3345,-540,-1260),(324,-3540,657),(1332,-495,-3324)),0,2,62⟩
/-- Rotation entry 2290 in the panel certificates modulo 241. -/
def e241_2290 : Entry := ⟨((1644,1080,-3033),(-1575,3240,300),(-2808,-1185,-1944)),0,2,82⟩
/-- Rotation entry 2291 in the panel certificates modulo 241. -/
def e241_2291 : Entry := ⟨((-3324,-1260,-657),(-1332,3345,324),(-495,-540,3540)),0,2,95⟩
/-- Rotation entry 2292 in the panel certificates modulo 241. -/
def e241_2292 : Entry := ⟨((-3015,240,1980),(1968,-225,3024),(324,3600,57)),0,2,119⟩
/-- Rotation entry 2293 in the panel certificates modulo 241. -/
def e241_2293 : Entry := ⟨((516,540,-3537),(3375,-1260,300),(1188,3345,684)),0,2,127⟩
/-- Rotation entry 2294 in the panel certificates modulo 241. -/
def e241_2294 : Entry := ⟨((-3033,1080,-1644),(-1944,-1185,2808),(300,3240,1575)),0,2,133⟩
/-- Rotation entry 2295 in the panel certificates modulo 241. -/
def e241_2295 : Entry := ⟨((495,-540,-3540),(3324,-1260,657),(1332,3345,-324)),0,2,168⟩
/-- Rotation entry 2296 in the panel certificates modulo 241. -/
def e241_2296 : Entry := ⟨((-1191,-2700,-2088),(1512,-2400,2241),(3060,135,-1920)),0,2,169⟩
/-- Rotation entry 2297 in the panel certificates modulo 241. -/
def e241_2297 : Entry := ⟨((-3540,-135,-720),(-729,300,3528),(-72,3600,-321)),0,2,170⟩
/-- Rotation entry 2298 in the panel certificates modulo 241. -/
def e241_2298 : Entry := ⟨((-324,3345,-1332),(657,-1260,-3324),(-3540,-540,-495)),0,2,175⟩
/-- Rotation entry 2299 in the panel certificates modulo 241. -/
def e241_2299 : Entry := ⟨((-1044,3060,-1617),(2385,1860,1980),(-2508,495,2556)),0,2,186⟩
/-- Rotation entry 2300 in the panel certificates modulo 241. -/
def e241_2300 : Entry := ⟨((-300,2385,-2700),(-2268,1980,2001),(-2799,-1860,-1332)),0,2,189⟩
/-- Rotation entry 2301 in the panel certificates modulo 241. -/
def e241_2301 : Entry := ⟨((300,2385,-2700),(-2052,2340,1839),(-2961,-1380,-1548)),0,2,192⟩
/-- Rotation entry 2302 in the panel certificates modulo 241. -/
def e241_2302 : Entry := ⟨((-1671,-2700,-1728),(1728,-2400,2079),(2700,-135,-2400)),0,2,196⟩
/-- Rotation entry 2303 in the panel certificates modulo 241. -/
def e241_2303 : Entry := ⟨((63,-3000,-2016),(2880,1260,-1785),(-2184,1575,-2412)),0,2,215⟩
/-- Rotation entry 2304 in the panel certificates modulo 241. -/
def e241_2304 : Entry := ⟨((0,2169,-2892),(3615,0,0),(0,2892,2169)),0,6,0⟩
/-- Rotation entry 2305 in the panel certificates modulo 241. -/
def e241_2305 : Entry := ⟨((-2410,-2410,-1205),(-2651,2410,482),(482,1205,-3374)),2,2,0⟩
/-- Rotation entry 2306 in the panel certificates modulo 241. -/
def e241_2306 : Entry := ⟨((-1205,-2410,2410),(3374,-1205,482),(-482,-2410,-2651)),3,2,0⟩
/-- Rotation entry 2307 in the panel certificates modulo 241. -/
def e241_2307 : Entry := ⟨((-3135,0,1800),(0,3615,0),(1800,0,3135)),0,0,3⟩
/-- Rotation entry 2308 in the panel certificates modulo 241. -/
def e241_2308 : Entry := ⟨((-3240,-1440,-705),(1185,-1080,-3240),(1080,-3135,1440)),0,0,27⟩
/-- Rotation entry 2309 in the panel certificates modulo 241. -/
def e241_2309 : Entry := ⟨((-3240,-1440,705),(1080,-3135,-1440),(1185,-1080,3240)),0,0,28⟩
/-- Rotation entry 2310 in the panel certificates modulo 241. -/
def e241_2310 : Entry := ⟨((-3240,705,-1440),(1080,-1440,-3135),(1185,3240,-1080)),0,0,31⟩
/-- Rotation entry 2311 in the panel certificates modulo 241. -/
def e241_2311 : Entry := ⟨((-2340,-1455,-2340),(1080,2340,-2535),(-2535,2340,1080)),0,0,35⟩
/-- Rotation entry 2312 in the panel certificates modulo 241. -/
def e241_2312 : Entry := ⟨((540,-3345,1260),(2535,-540,-2520),(-2520,-1260,-2265)),0,0,39⟩
/-- Rotation entry 2313 in the panel certificates modulo 241. -/
def e241_2313 : Entry := ⟨((-1440,-3240,705),(3135,-1080,1440),(-1080,1185,3240)),0,0,52⟩
/-- Rotation entry 2314 in the panel certificates modulo 241. -/
def e241_2314 : Entry := ⟨((0,1800,-3135),(0,3135,1800),(-3615,0,0)),0,0,65⟩
/-- Rotation entry 2315 in the panel certificates modulo 241. -/
def e241_2315 : Entry := ⟨((-1380,3015,-1440),(2385,1980,1860),(-2340,240,2745)),0,0,69⟩
/-- Rotation entry 2316 in the panel certificates modulo 241. -/
def e241_2316 : Entry := ⟨((-3060,-135,-1920),(495,-3540,-540),(1860,720,-3015)),0,0,91⟩
/-- Rotation entry 2317 in the panel certificates modulo 241. -/
def e241_2317 : Entry := ⟨((-3060,-1920,135),(-1860,3015,720),(495,-540,3540)),0,0,94⟩
/-- Rotation entry 2318 in the panel certificates modulo 241. -/
def e241_2318 : Entry := ⟨((-495,-3540,-540),(3060,-135,-1920),(1860,-720,3015)),0,0,98⟩
/-- Rotation entry 2319 in the panel certificates modulo 241. -/
def e241_2319 : Entry := ⟨((-1260,-300,3375),(1575,-3240,300),(-3000,-1575,-1260)),0,0,99⟩
/-- Rotation entry 2320 in the panel certificates modulo 241. -/
def e241_2320 : Entry := ⟨((-1860,-1980,2385),(1440,-3015,-1380),(-2745,-240,-2340)),0,0,106⟩
/-- Rotation entry 2321 in the panel certificates modulo 241. -/
def e241_2321 : Entry := ⟨((-2340,2385,-1380),(-240,-1980,-3015),(-2745,-1860,1440)),0,0,109⟩
/-- Rotation entry 2322 in the panel certificates modulo 241. -/
def e241_2322 : Entry := ⟨((1380,2340,-2385),(1440,-2745,-1860),(-3015,-240,-1980)),0,0,118⟩
/-- Rotation entry 2323 in the panel certificates modulo 241. -/
def e241_2323 : Entry := ⟨((-3375,-300,-1260),(1260,-1575,-3000),(300,3240,-1575)),0,0,130⟩
/-- Rotation entry 2324 in the panel certificates modulo 241. -/
def e241_2324 : Entry := ⟨((-3375,-1260,300),(-1260,3000,-1575),(-300,1575,3240)),0,0,134⟩
/-- Rotation entry 2325 in the panel certificates modulo 241. -/
def e241_2325 : Entry := ⟨((-1380,-2340,-2385),(3015,240,-1980),(1440,-2745,1860)),0,0,144⟩
/-- Rotation entry 2326 in the panel certificates modulo 241. -/
def e241_2326 : Entry := ⟨((-720,-3540,-135),(3015,-540,-1920),(1860,-495,3060)),0,0,146⟩
/-- Rotation entry 2327 in the panel certificates modulo 241. -/
def e241_2327 : Entry := ⟨((-540,-1920,3015),(495,-3060,-1860),(-3540,-135,-720)),0,0,170⟩
/-- Rotation entry 2328 in the panel certificates modulo 241. -/
def e241_2328 : Entry := ⟨((-3540,-540,-495),(135,1920,-3060),(-720,3015,1860)),0,0,175⟩
/-- Rotation entry 2329 in the panel certificates modulo 241. -/
def e241_2329 : Entry := ⟨((720,1860,-3015),(-135,-3060,-1920),(-3540,495,-540)),0,0,178⟩
/-- Rotation entry 2330 in the panel certificates modulo 241. -/
def e241_2330 : Entry := ⟨((-3600,135,300),(-135,2400,-2700),(300,2700,2385)),0,0,188⟩
/-- Rotation entry 2331 in the panel certificates modulo 241. -/
def e241_2331 : Entry := ⟨((300,-2700,-2385),(3600,135,300),(135,2400,-2700)),0,0,193⟩
/-- Rotation entry 2332 in the panel certificates modulo 241. -/
def e241_2332 : Entry := ⟨((-2700,300,-2385),(2400,135,-2700),(135,3600,300)),0,0,194⟩
/-- Rotation entry 2333 in the panel certificates modulo 241. -/
def e241_2333 : Entry := ⟨((-2400,-2700,135),(2700,-2385,300),(135,-300,-3600)),0,0,208⟩
/-- Rotation entry 2334 in the panel certificates modulo 241. -/
def e241_2334 : Entry := ⟨((-720,-1785,3060),(-1785,2880,1260),(-3060,-1260,-1455)),0,0,217⟩
/-- Rotation entry 2335 in the panel certificates modulo 241. -/
def e241_2335 : Entry := ⟨((-475,-3250,1510),(-490,-1450,-3275),(-3550,635,250)),2,0,40⟩
/-- Rotation entry 2336 in the panel certificates modulo 241. -/
def e241_2336 : Entry := ⟨((-2485,-2470,-890),(-2330,1510,2315),(1210,-2165,2630)),2,0,160⟩
/-- Rotation entry 2337 in the panel certificates modulo 241. -/
def e241_2337 : Entry := ⟨((-2210,-2795,-610),(1090,-110,-3445),(2645,-2290,910)),2,0,189⟩
/-- Rotation entry 2338 in the panel certificates modulo 241. -/
def e241_2338 : Entry := ⟨((-2410,1205,2410),(2245,-890,2690),(-1490,-3290,155)),2,0,192⟩
/-- Rotation entry 2339 in the panel certificates modulo 241. -/
def e241_2339 : Entry := ⟨((-2330,1210,-2485),(2315,2630,-890),(1510,-2165,-2470)),2,0,237⟩
/-- Rotation entry 2340 in the panel certificates modulo 241. -/
def e241_2340 : Entry := ⟨((-1953,-3000,-504),(1704,-1575,2772),(2520,-1260,-2265)),0,2,42⟩
/-- Rotation entry 2341 in the panel certificates modulo 241. -/
def e241_2341 : Entry := ⟨((-85,2990,-2030),(-3382,650,1099),(-1274,-1925,-2782)),2,2,115⟩
/-- Rotation entry 2342 in the panel certificates modulo 241. -/
def e241_2342 : Entry := ⟨((-1980,-3015,-240),(-2385,1380,2340),(1860,-1440,2745)),0,0,181⟩
/-- Rotation entry 2343 in the panel certificates modulo 241. -/
def e241_2343 : Entry := ⟨((-1150,2885,-1850),(1010,2150,2725),(-3275,-350,1490)),2,0,25⟩
/-- Rotation entry 2344 in the panel certificates modulo 241. -/
def e241_2344 : Entry := ⟨((1010,-3355,-890),(-3310,-1210,805),(-1045,590,-3410)),2,0,31⟩
/-- Rotation entry 2345 in the panel certificates modulo 241. -/
def e241_2345 : Entry := ⟨((-3115,-1750,550),(550,-1925,-3010),(-1750,2510,-1925)),2,0,91⟩
/-- Rotation entry 2346 in the panel certificates modulo 241. -/
def e241_2346 : Entry := ⟨((1685,1730,-2690),(1490,-3115,-1070),(-2830,-610,-2165)),2,0,211⟩
/-- Rotation entry 2347 in the panel certificates modulo 241. -/
def e241_2347 : Entry := ⟨((-2485,-2510,770),(430,-1435,-3290),(-2590,2170,-1285)),3,0,25⟩
/-- Rotation entry 2348 in the panel certificates modulo 241. -/
def e241_2348 : Entry := ⟨((-1930,-2885,1010),(2990,-2030,-85),(635,790,3470)),3,0,91⟩
/-- Rotation entry 2349 in the panel certificates modulo 241. -/
def e241_2349 : Entry := ⟨((-1835,170,-3110),(-2870,1310,1765),(1210,3365,-530)),3,0,170⟩
/-- Rotation entry 2350 in the panel certificates modulo 241. -/
def e241_2350 : Entry := ⟨((-890,3470,-485),(715,-310,-3530),(-3430,-965,-610)),3,0,211⟩
/-- Rotation entry 2351 in the panel certificates modulo 241. -/
def e241_2351 : Entry := ⟨((-1920,-135,-3060),(2241,2400,-1512),(2088,-2700,-1191)),0,2,148⟩
/-- Rotation entry 2352 in the panel certificates modulo 241. -/
def e241_2352 : Entry := ⟨((-2890,2165,-170),(1234,1870,2837),(1787,2210,-2234)),2,2,62⟩
/-- Rotation entry 2353 in the panel certificates modulo 241. -/
def e241_2353 : Entry := ⟨((-2506,610,-2533),(-2590,-965,2330),(-283,3430,1106)),3,2,31⟩
/-- Rotation entry 2354 in the panel certificates modulo 241. -/
def e241_2354 : Entry := ⟨((890,715,-3430),(-3067,1870,-406),(-1694,-3010,-1067)),3,2,109⟩
/-- Rotation entry 2355 in the panel certificates modulo 241. -/
def e241_2355 : Entry := ⟨((-2520,-2535,540),(-2265,2520,1260),(1260,-540,3345)),0,0,12⟩
/-- Rotation entry 2356 in the panel certificates modulo 241. -/
def e241_2356 : Entry := ⟨((-1080,-1440,-3135),(3240,705,-1440),(1185,-3240,1080)),0,0,26⟩
/-- Rotation entry 2357 in the panel certificates modulo 241. -/
def e241_2357 : Entry := ⟨((-1080,-2340,-2535),(2535,-2340,1080),(-2340,-1455,2340)),0,0,36⟩
/-- Rotation entry 2358 in the panel certificates modulo 241. -/
def e241_2358 : Entry := ⟨((0,-3135,1800),(0,1800,3135),(-3615,0,0)),0,0,66⟩
/-- Rotation entry 2359 in the panel certificates modulo 241. -/
def e241_2359 : Entry := ⟨((-135,-3060,1920),(3540,-495,-540),(-720,-1860,-3015)),0,0,84⟩
/-- Rotation entry 2360 in the panel certificates modulo 241. -/
def e241_2360 : Entry := ⟨((-2745,-1860,-1440),(-2340,2385,1380),(240,1980,-3015)),0,0,151⟩
/-- Rotation entry 2361 in the panel certificates modulo 241. -/
def e241_2361 : Entry := ⟨((-2400,135,-2700),(2700,300,-2385),(135,-3600,-300)),0,0,187⟩
/-- Rotation entry 2362 in the panel certificates modulo 241. -/
def e241_2362 : Entry := ⟨((-2385,300,-2700),(-2700,135,2400),(-300,-3600,-135)),0,0,196⟩
/-- Rotation entry 2363 in the panel certificates modulo 241. -/
def e241_2363 : Entry := ⟨((-3060,-1785,720),(-1260,2880,1785),(-1455,1260,-3060)),0,0,213⟩
/-- Rotation entry 2364 in the panel certificates modulo 241. -/
def e241_2364 : Entry := ⟨((-475,-3250,1510),(-3550,635,250),(-490,-1450,-3275)),2,0,40⟩
/-- Rotation entry 2365 in the panel certificates modulo 241. -/
def e241_2365 : Entry := ⟨((-2290,-1765,2170),(2315,-2770,190),(-1570,-1510,-2885)),2,0,64⟩
/-- Rotation entry 2366 in the panel certificates modulo 241. -/
def e241_2366 : Entry := ⟨((350,-2635,-2450),(875,2450,-2510),(3490,-350,875)),2,0,67⟩
/-- Rotation entry 2367 in the panel certificates modulo 241. -/
def e241_2367 : Entry := ⟨((-1750,2510,-1925),(3115,1750,-550),(550,-1925,-3010)),2,0,91⟩
/-- Rotation entry 2368 in the panel certificates modulo 241. -/
def e241_2368 : Entry := ⟨((-610,485,-3530),(3430,-890,-715),(-965,-3470,-310)),2,0,118⟩
/-- Rotation entry 2369 in the panel certificates modulo 241. -/
def e241_2369 : Entry := ⟨((-1010,1045,-3310),(890,3410,805),(-3355,590,1210)),2,0,184⟩
/-- Rotation entry 2370 in the panel certificates modulo 241. -/
def e241_2370 : Entry := ⟨((-155,-3410,1190),(3610,-110,155),(110,-1195,-3410)),2,0,186⟩
/-- Rotation entry 2371 in the panel certificates modulo 241. -/
def e241_2371 : Entry := ⟨((-110,1090,-3445),(2795,2210,610),(-2290,2645,910)),2,0,202⟩
/-- Rotation entry 2372 in the panel certificates modulo 241. -/
def e241_2372 : Entry := ⟨((-2245,2690,-890),(2410,2410,1205),(1490,155,-3290)),2,0,210⟩
/-- Rotation entry 2373 in the panel certificates modulo 241. -/
def e241_2373 : Entry := ⟨((-1881,-1800,-2508),(1080,-3135,1440),(2892,0,-2169)),0,2,27⟩
/-- Rotation entry 2374 in the panel certificates modulo 241. -/
def e241_2374 : Entry := ⟨((441,-1380,-3312),(1380,-3015,1440),(-3312,-1440,159)),0,2,69⟩
/-- Rotation entry 2375 in the panel certificates modulo 241. -/
def e241_2375 : Entry := ⟨((-1548,-2700,-1839),(1380,-2385,2340),(-2961,300,2052)),0,2,136⟩
/-- Rotation entry 2376 in the panel certificates modulo 241. -/
def e241_2376 : Entry := ⟨((-3135,1800,0),(0,0,3615),(-1800,-3135,0)),0,0,4⟩
/-- Rotation entry 2377 in the panel certificates modulo 241. -/
def e241_2377 : Entry := ⟨((-2265,1260,2520),(-2520,540,-2535),(-1260,-3345,540)),0,0,10⟩
/-- Rotation entry 2378 in the panel certificates modulo 241. -/
def e241_2378 : Entry := ⟨((1185,-3240,-1080),(3240,705,1440),(-1080,-1440,3135)),0,0,25⟩
/-- Rotation entry 2379 in the panel certificates modulo 241. -/
def e241_2379 : Entry := ⟨((-1185,-1080,3240),(1080,3135,1440),(-3240,1440,-705)),0,0,29⟩
/-- Rotation entry 2380 in the panel certificates modulo 241. -/
def e241_2380 : Entry := ⟨((-2535,-540,-2520),(-2520,1260,2265),(-540,-3345,1260)),0,0,42⟩
/-- Rotation entry 2381 in the panel certificates modulo 241. -/
def e241_2381 : Entry := ⟨((-2535,-2520,-540),(-540,1260,-3345),(-2520,2265,1260)),0,0,48⟩
/-- Rotation entry 2382 in the panel certificates modulo 241. -/
def e241_2382 : Entry := ⟨((-1440,705,-3240),(1080,-3240,-1185),(-3135,-1440,1080)),0,0,55⟩
/-- Rotation entry 2383 in the panel certificates modulo 241. -/
def e241_2383 : Entry := ⟨((-540,-2535,2520),(3345,540,1260),(1260,-2520,-2265)),0,0,62⟩
/-- Rotation entry 2384 in the panel certificates modulo 241. -/
def e241_2384 : Entry := ⟨((540,-2520,-2535),(-1260,2265,-2520),(-3345,-1260,540)),0,0,63⟩
/-- Rotation entry 2385 in the panel certificates modulo 241. -/
def e241_2385 : Entry := ⟨((-2385,2340,1380),(-1980,-240,-3015),(-1860,-2745,1440)),0,0,74⟩
/-- Rotation entry 2386 in the panel certificates modulo 241. -/
def e241_2386 : Entry := ⟨((495,-3060,1860),(-540,-1920,-3015),(-3540,-135,720)),0,0,92⟩
/-- Rotation entry 2387 in the panel certificates modulo 241. -/
def e241_2387 : Entry := ⟨((-2745,1440,1860),(2340,1380,2385),(-240,-3015,1980)),0,0,105⟩
/-- Rotation entry 2388 in the panel certificates modulo 241. -/
def e241_2388 : Entry := ⟨((-1440,-2745,-1860),(-1380,2340,-2385),(-3015,240,1980)),0,0,119⟩
/-- Rotation entry 2389 in the panel certificates modulo 241. -/
def e241_2389 : Entry := ⟨((-3015,-1920,-540),(720,-135,-3540),(1860,-3060,495)),0,0,124⟩
/-- Rotation entry 2390 in the panel certificates modulo 241. -/
def e241_2390 : Entry := ⟨((-1260,-1575,3000),(-300,3240,1575),(3375,-300,1260)),0,0,128⟩
/-- Rotation entry 2391 in the panel certificates modulo 241. -/
def e241_2391 : Entry := ⟨((-300,-1575,3240),(1260,3000,1575),(-3375,1260,300)),0,0,129⟩
/-- Rotation entry 2392 in the panel certificates modulo 241. -/
def e241_2392 : Entry := ⟨((-3015,-1980,-240),(-1380,2385,-2340),(1440,-1860,-2745)),0,0,136⟩
/-- Rotation entry 2393 in the panel certificates modulo 241. -/
def e241_2393 : Entry := ⟨((-1860,-495,3060),(-720,3540,135),(-3015,-540,-1920)),0,0,139⟩
/-- Rotation entry 2394 in the panel certificates modulo 241. -/
def e241_2394 : Entry := ⟨((-3015,-1440,1380),(1980,-1860,2385),(-240,2745,2340)),0,0,142⟩
/-- Rotation entry 2395 in the panel certificates modulo 241. -/
def e241_2395 : Entry := ⟨((-2745,-2340,-240),(-1860,2385,-1980),(-1440,1380,3015)),0,0,152⟩
/-- Rotation entry 2396 in the panel certificates modulo 241. -/
def e241_2396 : Entry := ⟨((-1860,-3015,720),(495,540,3540),(-3060,1920,135)),0,0,165⟩
/-- Rotation entry 2397 in the panel certificates modulo 241. -/
def e241_2397 : Entry := ⟨((-495,540,3540),(1860,-3015,720),(-3060,-1920,-135)),0,0,168⟩
/-- Rotation entry 2398 in the panel certificates modulo 241. -/
def e241_2398 : Entry := ⟨((-3540,540,495),(720,3015,1860),(135,-1920,3060)),0,0,174⟩
/-- Rotation entry 2399 in the panel certificates modulo 241. -/
def e241_2399 : Entry := ⟨((-135,-3060,-1920),(720,1860,-3015),(3540,-495,540)),0,0,178⟩
/-- Rotation entry 2400 in the panel certificates modulo 241. -/
def e241_2400 : Entry := ⟨((-2385,-1860,-1980),(-2340,2745,240),(-1380,-1440,3015)),0,0,186⟩
/-- Rotation entry 2401 in the panel certificates modulo 241. -/
def e241_2401 : Entry := ⟨((300,-2385,2700),(-135,2700,2400),(-3600,-300,135)),0,0,189⟩
/-- Rotation entry 2402 in the panel certificates modulo 241. -/
def e241_2402 : Entry := ⟨((-300,-2385,2700),(135,2700,2400),(-3600,300,-135)),0,0,192⟩
/-- Rotation entry 2403 in the panel certificates modulo 241. -/
def e241_2403 : Entry := ⟨((-2385,-300,-2700),(-300,3600,-135),(2700,135,-2400)),0,0,199⟩
/-- Rotation entry 2404 in the panel certificates modulo 241. -/
def e241_2404 : Entry := ⟨((-300,-3600,135),(2385,-300,-2700),(2700,-135,2400)),0,0,202⟩
/-- Rotation entry 2405 in the panel certificates modulo 241. -/
def e241_2405 : Entry := ⟨((-2700,-2385,300),(2400,-2700,135),(135,300,3600)),0,0,205⟩
/-- Rotation entry 2406 in the panel certificates modulo 241. -/
def e241_2406 : Entry := ⟨((-2400,-2700,135),(135,-300,-3600),(2700,-2385,300)),0,0,208⟩
/-- Rotation entry 2407 in the panel certificates modulo 241. -/
def e241_2407 : Entry := ⟨((1260,-1455,-3060),(2880,-1260,1785),(-1785,-3060,720)),0,0,222⟩
/-- Rotation entry 2408 in the panel certificates modulo 241. -/
def e241_2408 : Entry := ⟨((-1785,-2880,1260),(720,-1785,-3060),(3060,-1260,1455)),0,0,226⟩
/-- Rotation entry 2409 in the panel certificates modulo 241. -/
def e241_2409 : Entry := ⟨((-1455,-3060,1260),(1260,-1785,-2880),(3060,-720,1785)),0,0,233⟩
/-- Rotation entry 2410 in the panel certificates modulo 241. -/
def e241_2410 : Entry := ⟨((-3600,-225,-240),(225,240,-3600),(-240,3600,225)),0,0,237⟩
/-- Rotation entry 2411 in the panel certificates modulo 241. -/
def e241_2411 : Entry := ⟨((-3600,-225,240),(-225,-240,-3600),(-240,3600,-225)),0,0,239⟩
/-- Rotation entry 2412 in the panel certificates modulo 241. -/
def e241_2412 : Entry := ⟨((-590,-3410,-1045),(1210,805,-3310),(3355,-890,1010)),2,0,19⟩
/-- Rotation entry 2413 in the panel certificates modulo 241. -/
def e241_2413 : Entry := ⟨((-1730,-635,3110),(1835,2690,1570),(2590,-2330,965)),2,0,28⟩
/-- Rotation entry 2414 in the panel certificates modulo 241. -/
def e241_2414 : Entry := ⟨((-3190,590,-1595),(-1210,1595,3010),(1195,3190,-1210)),2,0,33⟩
/-- Rotation entry 2415 in the panel certificates modulo 241. -/
def e241_2415 : Entry := ⟨((490,-3125,-1750),(-3125,490,-1750),(-1750,-1750,2635)),2,0,37⟩
/-- Rotation entry 2416 in the panel certificates modulo 241. -/
def e241_2416 : Entry := ⟨((-3470,85,1010),(790,-2030,2885),(635,2990,1930)),2,0,78⟩
/-- Rotation entry 2417 in the panel certificates modulo 241. -/
def e241_2417 : Entry := ⟨((-2890,-1630,1435),(1370,485,3310),(1685,-3190,-230)),2,0,101⟩
/-- Rotation entry 2418 in the panel certificates modulo 241. -/
def e241_2418 : Entry := ⟨((-350,-875,-3490),(2635,-2450,350),(-2450,-2510,875)),2,0,108⟩
/-- Rotation entry 2419 in the panel certificates modulo 241. -/
def e241_2419 : Entry := ⟨((-715,-2770,-2210),(3010,715,-1870),(-1870,2210,-2165)),2,0,113⟩
/-- Rotation entry 2420 in the panel certificates modulo 241. -/
def e241_2420 : Entry := ⟨((85,-2990,2030),(3470,635,790),(-1010,1930,2885)),2,0,115⟩
/-- Rotation entry 2421 in the panel certificates modulo 241. -/
def e241_2421 : Entry := ⟨((-485,-1370,-3310),(3190,-1685,230),(1630,2890,-1435)),2,0,132⟩
/-- Rotation entry 2422 in the panel certificates modulo 241. -/
def e241_2422 : Entry := ⟨((-2635,350,-2450),(350,-3490,-875),(-2450,-875,2510)),2,0,158⟩
/-- Rotation entry 2423 in the panel certificates modulo 241. -/
def e241_2423 : Entry := ⟨((-3115,1490,-1070),(610,2830,2165),(-1730,-1685,2690)),2,0,230⟩
/-- Rotation entry 2424 in the panel certificates modulo 241. -/
def e241_2424 : Entry := ⟨((1210,-3310,805),(-590,-1045,-3410),(-3355,-1010,890)),3,0,17⟩
/-- Rotation entry 2425 in the panel certificates modulo 241. -/
def e241_2425 : Entry := ⟨((-3310,805,-1210),(1010,-890,-3355),(1045,3410,-590)),3,0,28⟩
/-- Rotation entry 2426 in the panel certificates modulo 241. -/
def e241_2426 : Entry := ⟨((190,-2770,-2315),(2885,1510,-1570),(2170,-1765,2290)),3,0,33⟩
/-- Rotation entry 2427 in the panel certificates modulo 241. -/
def e241_2427 : Entry := ⟨((-1435,-230,-3310),(-1630,3190,485),(-2890,-1685,1370)),3,0,37⟩
/-- Rotation entry 2428 in the panel certificates modulo 241. -/
def e241_2428 : Entry := ⟨((-490,-3275,-1450),(-475,1510,-3250),(3550,-250,-635)),3,0,47⟩
/-- Rotation entry 2429 in the panel certificates modulo 241. -/
def e241_2429 : Entry := ⟨((-1210,-2870,1835),(3365,-1310,170),(530,1765,3110)),3,0,78⟩
/-- Rotation entry 2430 in the panel certificates modulo 241. -/
def e241_2430 : Entry := ⟨((-1835,-2590,-1730),(1570,965,-3110),(-2690,2330,-635)),3,0,89⟩
/-- Rotation entry 2431 in the panel certificates modulo 241. -/
def e241_2431 : Entry := ⟨((-2770,1510,-1765),(-2315,-1570,2290),(-190,-2885,-2170)),3,0,108⟩
/-- Rotation entry 2432 in the panel certificates modulo 241. -/
def e241_2432 : Entry := ⟨((530,-3365,-1210),(1765,1310,-2870),(-3110,170,-1835)),3,0,113⟩
/-- Rotation entry 2433 in the panel certificates modulo 241. -/
def e241_2433 : Entry := ⟨((-875,350,3490),(-2510,2450,-875),(-2450,-2635,-350)),3,0,118⟩
/-- Rotation entry 2434 in the panel certificates modulo 241. -/
def e241_2434 : Entry := ⟨((-2990,635,1930),(2030,790,2885),(-85,-3470,1010)),3,0,132⟩
/-- Rotation entry 2435 in the panel certificates modulo 241. -/
def e241_2435 : Entry := ⟨((-875,-3490,-350),(-2450,350,2635),(2510,-875,2450)),3,0,149⟩
/-- Rotation entry 2436 in the panel certificates modulo 241. -/
def e241_2436 : Entry := ⟨((-1210,-590,-3355),(-805,-3410,890),(-3310,1045,1010)),3,0,155⟩
/-- Rotation entry 2437 in the panel certificates modulo 241. -/
def e241_2437 : Entry := ⟨((190,-2170,-2885),(2770,-1765,1510),(-2315,-2290,1570)),3,0,158⟩
/-- Rotation entry 2438 in the panel certificates modulo 241. -/
def e241_2438 : Entry := ⟨((875,-2510,2450),(350,-2450,-2635),(-3490,-875,350)),3,0,184⟩
/-- Rotation entry 2439 in the panel certificates modulo 241. -/
def e241_2439 : Entry := ⟨((805,-2590,-2390),(3490,245,910),(-490,-2510,2555)),3,0,200⟩
/-- Rotation entry 2440 in the panel certificates modulo 241. -/
def e241_2440 : Entry := ⟨((-2645,-910,2290),(1090,-3445,-110),(2210,610,2795)),3,0,210⟩
/-- Rotation entry 2441 in the panel certificates modulo 241. -/
def e241_2441 : Entry := ⟨((650,-3365,-1150),(1925,-650,2990),(2990,1150,-1675)),3,0,230⟩
/-- Rotation entry 2442 in the panel certificates modulo 241. -/
def e241_2442 : Entry := ⟨((-3588,441,0),(441,3588,0),(0,0,3615)),0,1,1⟩
/-- Rotation entry 2443 in the panel certificates modulo 241. -/
def e241_2443 : Entry := ⟨((-1800,0,3135),(1881,-2892,1080),(-2508,-2169,-1440)),0,1,2⟩
/-- Rotation entry 2444 in the panel certificates modulo 241. -/
def e241_2444 : Entry := ⟨((-2265,-2520,-1260),(2772,-1704,-1575),(-504,1953,-3000)),0,1,5⟩
/-- Rotation entry 2445 in the panel certificates modulo 241. -/
def e241_2445 : Entry := ⟨((1260,-3345,540),(-657,324,3540),(-3324,-1332,-495)),0,1,7⟩
/-- Rotation entry 2446 in the panel certificates modulo 241. -/
def e241_2446 : Entry := ⟨((-3276,657,-1380),(1455,2340,-2340),(-468,2676,2385)),0,1,14⟩
/-- Rotation entry 2447 in the panel certificates modulo 241. -/
def e241_2447 : Entry := ⟨((-999,-3432,540),(2568,-351,2520),(-2340,1080,2535)),0,1,15⟩
/-- Rotation entry 2448 in the panel certificates modulo 241. -/
def e241_2448 : Entry := ⟨((-3345,-1260,-540),(324,657,-3540),(1332,-3324,-495)),0,1,64⟩
/-- Rotation entry 2449 in the panel certificates modulo 241. -/
def e241_2449 : Entry := ⟨((-1044,-1617,3060),(2385,1980,1860),(-2508,2556,495)),0,1,69⟩
/-- Rotation entry 2450 in the panel certificates modulo 241. -/
def e241_2450 : Entry := ⟨((-324,-1332,3345),(657,-3324,-1260),(-3540,-495,-540)),0,1,89⟩
/-- Rotation entry 2451 in the panel certificates modulo 241. -/
def e241_2451 : Entry := ⟨((495,-3540,-540),(3324,657,-1260),(1332,-324,3345)),0,1,91⟩
/-- Rotation entry 2452 in the panel certificates modulo 241. -/
def e241_2452 : Entry := ⟨((-3540,-720,-135),(-729,3528,300),(-72,-321,3600)),0,1,93⟩
/-- Rotation entry 2453 in the panel certificates modulo 241. -/
def e241_2453 : Entry := ⟨((-1191,-2088,-2700),(1512,2241,-2400),(3060,-1920,135)),0,1,95⟩
/-- Rotation entry 2454 in the panel certificates modulo 241. -/
def e241_2454 : Entry := ⟨((1644,-3033,1080),(-1575,300,3240),(-2808,-1944,-1185)),0,1,101⟩
/-- Rotation entry 2455 in the panel certificates modulo 241. -/
def e241_2455 : Entry := ⟨((-3033,-1644,1080),(-1944,2808,-1185),(300,1575,3240)),0,1,127⟩
/-- Rotation entry 2456 in the panel certificates modulo 241. -/
def e241_2456 : Entry := ⟨((516,-3537,540),(3375,300,-1260),(1188,684,3345)),0,1,133⟩
/-- Rotation entry 2457 in the panel certificates modulo 241. -/
def e241_2457 : Entry := ⟨((-3015,1980,240),(1968,3024,-225),(324,57,3600)),0,1,149⟩
/-- Rotation entry 2458 in the panel certificates modulo 241. -/
def e241_2458 : Entry := ⟨((-3324,-657,-1260),(-1332,324,3345),(-495,3540,-540)),0,1,169⟩
/-- Rotation entry 2459 in the panel certificates modulo 241. -/
def e241_2459 : Entry := ⟨((-1671,-1728,-2700),(1728,2079,-2400),(2700,-2400,-135)),0,1,200⟩
/-- Rotation entry 2460 in the panel certificates modulo 241. -/
def e241_2460 : Entry := ⟨((300,-2700,2385),(-2052,1839,2340),(-2961,-1548,-1380)),0,1,203⟩
/-- Rotation entry 2461 in the panel certificates modulo 241. -/
def e241_2461 : Entry := ⟨((-300,-2700,2385),(-2268,2001,1980),(-2799,-1332,-1860)),0,1,210⟩
/-- Rotation entry 2462 in the panel certificates modulo 241. -/
def e241_2462 : Entry := ⟨((63,-2016,-3000),(2880,-1785,1260),(-2184,-2412,1575)),0,1,228⟩
/-- Rotation entry 2463 in the panel certificates modulo 241. -/
def e241_2463 : Entry := ⟨((-1205,2410,-2410),(3374,482,-1205),(-482,-2651,-2410)),2,1,0⟩
/-- Rotation entry 2464 in the panel certificates modulo 241. -/
def e241_2464 : Entry := ⟨((1260,-540,-3345),(2265,-2520,1260),(-2520,-2535,-540)),0,0,11⟩
/-- Rotation entry 2465 in the panel certificates modulo 241. -/
def e241_2465 : Entry := ⟨((720,-3015,1860),(-135,-1920,-3060),(-3540,-540,495)),0,0,85⟩
/-- Rotation entry 2466 in the panel certificates modulo 241. -/
def e241_2466 : Entry := ⟨((1380,-2385,2340),(1440,-1860,-2745),(-3015,-1980,-240)),0,0,136⟩
/-- Rotation entry 2467 in the panel certificates modulo 241. -/
def e241_2467 : Entry := ⟨((-3060,-1920,-135),(495,-540,-3540),(1860,-3015,720)),0,0,168⟩
/-- Rotation entry 2468 in the panel certificates modulo 241. -/
def e241_2468 : Entry := ⟨((-1380,-1440,3015),(2385,1860,1980),(-2340,2745,240)),0,0,186⟩
/-- Rotation entry 2469 in the panel certificates modulo 241. -/
def e241_2469 : Entry := ⟨((-2485,-890,-2470),(-2330,2315,1510),(1210,2630,-2165)),3,0,81⟩
/-- Rotation entry 2470 in the panel certificates modulo 241. -/
def e241_2470 : Entry := ⟨((-2410,2410,1205),(2245,2690,-890),(-1490,155,-3290)),3,0,203⟩
/-- Rotation entry 2471 in the panel certificates modulo 241. -/
def e241_2471 : Entry := ⟨((-2330,-2485,1210),(2315,-890,2630),(1510,-2470,-2165)),3,0,241⟩
/-- Rotation entry 2472 in the panel certificates modulo 241. -/
def e241_2472 : Entry := ⟨((-1953,-504,-3000),(1704,2772,-1575),(2520,-2265,-1260)),0,1,48⟩
/-- Rotation entry 2473 in the panel certificates modulo 241. -/
def e241_2473 : Entry := ⟨((181,-3442,1090),(3610,155,-110),(-58,-1094,-3445)),3,1,69⟩
/-- Rotation entry 2474 in the panel certificates modulo 241. -/
def e241_2474 : Entry := ⟨((-1150,-1850,2885),(1010,2725,2150),(-3275,1490,-350)),3,0,27⟩
/-- Rotation entry 2475 in the panel certificates modulo 241. -/
def e241_2475 : Entry := ⟨((-155,1190,-3410),(3610,155,-110),(110,-3410,-1195)),3,0,69⟩
/-- Rotation entry 2476 in the panel certificates modulo 241. -/
def e241_2476 : Entry := ⟨((-3430,715,890),(-965,-310,-3470),(-610,-3530,485)),3,0,136⟩
/-- Rotation entry 2477 in the panel certificates modulo 241. -/
def e241_2477 : Entry := ⟨((-1750,-1925,2510),(3115,-550,1750),(550,-3010,-1925)),3,0,168⟩
/-- Rotation entry 2478 in the panel certificates modulo 241. -/
def e241_2478 : Entry := ⟨((350,-2450,-2635),(875,-2510,2450),(3490,875,-350)),3,0,184⟩
/-- Rotation entry 2479 in the panel certificates modulo 241. -/
def e241_2479 : Entry := ⟨((-2245,-890,2690),(2410,1205,2410),(1490,-3290,155)),3,0,189⟩
/-- Rotation entry 2480 in the panel certificates modulo 241. -/
def e241_2480 : Entry := ⟨((-110,-3445,1090),(2795,610,2210),(-2290,910,2645)),3,0,195⟩
/-- Rotation entry 2481 in the panel certificates modulo 241. -/
def e241_2481 : Entry := ⟨((-1881,-2508,-1800),(1080,1440,-3135),(2892,-2169,0)),0,1,25⟩
/-- Rotation entry 2482 in the panel certificates modulo 241. -/
def e241_2482 : Entry := ⟨((-1548,-1839,-2700),(1380,2340,-2385),(-2961,2052,300)),0,1,118⟩
/-- Rotation entry 2483 in the panel certificates modulo 241. -/
def e241_2483 : Entry := ⟨((441,-3312,-1380),(1380,1440,-3015),(-3312,159,-1440)),0,1,186⟩
/-- Rotation entry 2484 in the panel certificates modulo 241. -/
def e241_2484 : Entry := ⟨((-1234,-2837,-1870),(-1787,2234,-2210),(2890,170,-2165)),3,1,64⟩
/-- Rotation entry 2485 in the panel certificates modulo 241. -/
def e241_2485 : Entry := ⟨((-720,3060,-1785),(-1785,1260,2880),(-3060,-1455,-1260)),0,0,230⟩
/-- Rotation entry 2486 in the panel certificates modulo 241. -/
def e241_2486 : Entry := ⟨((-2485,770,-2510),(430,-3290,-1435),(-2590,-1285,2170)),2,0,27⟩
/-- Rotation entry 2487 in the panel certificates modulo 241. -/
def e241_2487 : Entry := ⟨((-2170,-1765,2290),(-2885,1510,-1570),(-190,-2770,-2315)),2,0,48⟩
/-- Rotation entry 2488 in the panel certificates modulo 241. -/
def e241_2488 : Entry := ⟨((-1835,-3110,170),(-2870,1765,1310),(1210,-530,3365)),2,0,93⟩
/-- Rotation entry 2489 in the panel certificates modulo 241. -/
def e241_2489 : Entry := ⟨((-890,-485,3470),(715,-3530,-310),(-3430,-610,-965)),2,0,234⟩
/-- Rotation entry 2490 in the panel certificates modulo 241. -/
def e241_2490 : Entry := ⟨((-3115,550,-1750),(550,-3010,-1925),(-1750,-1925,2510)),3,0,168⟩
/-- Rotation entry 2491 in the panel certificates modulo 241. -/
def e241_2491 : Entry := ⟨((1685,-2690,1730),(1490,-1070,-3115),(-2830,-2165,-610)),3,0,234⟩
/-- Rotation entry 2492 in the panel certificates modulo 241. -/
def e241_2492 : Entry := ⟨((-1920,-3060,-135),(2241,-1512,2400),(2088,-1191,-2700)),0,1,115⟩
/-- Rotation entry 2493 in the panel certificates modulo 241. -/
def e241_2493 : Entry := ⟨((-2506,-2533,610),(-2590,2330,-965),(-283,1106,3430)),2,1,28⟩
/-- Rotation entry 2494 in the panel certificates modulo 241. -/
def e241_2494 : Entry := ⟨((-1694,-1067,-3010),(3067,406,-1870),(-890,3430,-715)),2,1,155⟩
/-- Rotation entry 2495 in the panel certificates modulo 241. -/
def e241_2495 : Entry := ⟨((-85,-2030,2990),(-3382,1099,650),(-1274,-2782,-1925)),3,1,148⟩
/-- Rotation entry 2496 in the panel certificates modulo 241. -/
def e241_2496 : Entry := ⟨((0,-2892,2169),(3615,0,0),(0,2169,2892)),0,5,0⟩
/-- Rotation entry 2497 in the panel certificates modulo 241. -/
def e241_2497 : Entry := ⟨((-2410,-1205,-2410),(-2651,482,2410),(482,-3374,1205)),3,1,0⟩
/-- Rotation entry 2498 in the panel certificates modulo 241. -/
def e241_2498 : Entry := ⟨((2169,2892,0),(0,0,-3615),(-2892,2169,0)),0,1,0⟩
/-- Rotation entry 2499 in the panel certificates modulo 241. -/
def e241_2499 : Entry := ⟨((2169,0,2892),(0,-3615,0),(-2892,0,2169)),0,2,0⟩
/-- Rotation entry 2500 in the panel certificates modulo 241. -/
def e241_2500 : Entry := ⟨((2892,0,2169),(2169,0,-2892),(0,-3615,0)),0,3,0⟩
/-- Rotation entry 2501 in the panel certificates modulo 241. -/
def e241_2501 : Entry := ⟨((-2169,2892,0),(0,0,-3615),(2892,2169,0)),0,4,0⟩
/-- Rotation entry 2502 in the panel certificates modulo 241. -/
def e241_2502 : Entry := ⟨((-2169,0,2892),(0,-3615,0),(2892,0,2169)),0,3,0⟩
/-- Rotation entry 2503 in the panel certificates modulo 241. -/
def e241_2503 : Entry := ⟨((-1205,-482,3374),(-2410,-2410,-1205),(-2410,2651,-482)),2,5,0⟩
/-- Rotation entry 2504 in the panel certificates modulo 241. -/
def e241_2504 : Entry := ⟨((1205,-482,3374),(2410,-2410,-1205),(2410,2651,-482)),3,5,0⟩
/-- Rotation entry 2505 in the panel certificates modulo 241. -/
def e241_2505 : Entry := ⟨((2410,482,2651),(1205,-3374,-482),(2410,1205,-2410)),4,5,0⟩
/-- Rotation entry 2506 in the panel certificates modulo 241. -/
def e241_2506 : Entry := ⟨((0,3615,0),(-3135,0,1800),(1800,0,3135)),0,0,3⟩
/-- Rotation entry 2507 in the panel certificates modulo 241. -/
def e241_2507 : Entry := ⟨((0,0,3615),(-3135,1800,0),(1800,3135,0)),0,0,4⟩
/-- Rotation entry 2508 in the panel certificates modulo 241. -/
def e241_2508 : Entry := ⟨((2265,2520,1260),(2520,-2535,540),(-1260,-540,3345)),0,0,5⟩
/-- Rotation entry 2509 in the panel certificates modulo 241. -/
def e241_2509 : Entry := ⟨((2265,1260,2520),(2520,540,-2535),(-1260,3345,-540)),0,0,7⟩
/-- Rotation entry 2510 in the panel certificates modulo 241. -/
def e241_2510 : Entry := ⟨((2265,1260,-2520),(1260,-3345,-540),(2520,540,2535)),0,0,8⟩
/-- Rotation entry 2511 in the panel certificates modulo 241. -/
def e241_2511 : Entry := ⟨((-2265,1260,2520),(-2520,540,-2535),(1260,3345,-540)),0,0,10⟩
/-- Rotation entry 2512 in the panel certificates modulo 241. -/
def e241_2512 : Entry := ⟨((2265,-2520,1260),(1260,-540,-3345),(2520,2535,540)),0,0,11⟩
/-- Rotation entry 2513 in the panel certificates modulo 241. -/
def e241_2513 : Entry := ⟨((-2265,2520,1260),(-2520,-2535,540),(1260,-540,3345)),0,0,12⟩
/-- Rotation entry 2514 in the panel certificates modulo 241. -/
def e241_2514 : Entry := ⟨((705,3240,1440),(-1440,-1080,3135),(-3240,1185,-1080)),0,0,17⟩
/-- Rotation entry 2515 in the panel certificates modulo 241. -/
def e241_2515 : Entry := ⟨((-3240,1185,1080),(-705,-3240,1440),(1440,1080,3135)),0,0,18⟩
/-- Rotation entry 2516 in the panel certificates modulo 241. -/
def e241_2516 : Entry := ⟨((705,1440,3240),(-1440,3135,-1080),(-3240,-1080,1185)),0,0,19⟩
/-- Rotation entry 2517 in the panel certificates modulo 241. -/
def e241_2517 : Entry := ⟨((-1440,3135,1080),(-3240,-1080,-1185),(705,1440,-3240)),0,0,20⟩
/-- Rotation entry 2518 in the panel certificates modulo 241. -/
def e241_2518 : Entry := ⟨((1440,3135,1080),(3240,-1080,-1185),(-705,1440,-3240)),0,0,21⟩
/-- Rotation entry 2519 in the panel certificates modulo 241. -/
def e241_2519 : Entry := ⟨((1440,3135,-1080),(-3240,1080,-1185),(-705,1440,3240)),0,0,22⟩
/-- Rotation entry 2520 in the panel certificates modulo 241. -/
def e241_2520 : Entry := ⟨((3240,1185,1080),(705,-3240,1440),(-1440,1080,3135)),0,0,23⟩
/-- Rotation entry 2521 in the panel certificates modulo 241. -/
def e241_2521 : Entry := ⟨((1440,-1080,3135),(-3240,-1185,1080),(-705,3240,1440)),0,0,24⟩
/-- Rotation entry 2522 in the panel certificates modulo 241. -/
def e241_2522 : Entry := ⟨((3240,705,1440),(1185,-3240,-1080),(1080,1440,-3135)),0,0,25⟩
/-- Rotation entry 2523 in the panel certificates modulo 241. -/
def e241_2523 : Entry := ⟨((3240,1440,705),(1185,-1080,-3240),(1080,-3135,1440)),0,0,27⟩
/-- Rotation entry 2524 in the panel certificates modulo 241. -/
def e241_2524 : Entry := ⟨((2520,2265,1260),(2535,-2520,-540),(-540,-1260,3345)),0,0,33⟩
/-- Rotation entry 2525 in the panel certificates modulo 241. -/
def e241_2525 : Entry := ⟨((540,1260,3345),(-2520,-2265,1260),(2535,-2520,540)),0,0,34⟩
/-- Rotation entry 2526 in the panel certificates modulo 241. -/
def e241_2526 : Entry := ⟨((2340,2340,-1455),(1080,-2535,-2340),(2535,-1080,2340)),0,0,38⟩
/-- Rotation entry 2527 in the panel certificates modulo 241. -/
def e241_2527 : Entry := ⟨((2520,1260,2265),(2535,-540,-2520),(-540,3345,-1260)),0,0,39⟩
/-- Rotation entry 2528 in the panel certificates modulo 241. -/
def e241_2528 : Entry := ⟨((-540,3345,1260),(2520,1260,-2265),(2535,-540,2520)),0,0,40⟩
/-- Rotation entry 2529 in the panel certificates modulo 241. -/
def e241_2529 : Entry := ⟨((540,3345,1260),(-2520,1260,-2265),(2535,540,-2520)),0,0,41⟩
/-- Rotation entry 2530 in the panel certificates modulo 241. -/
def e241_2530 : Entry := ⟨((-2520,1260,2265),(-2535,-540,-2520),(540,3345,-1260)),0,0,42⟩
/-- Rotation entry 2531 in the panel certificates modulo 241. -/
def e241_2531 : Entry := ⟨((-2340,2340,1455),(-1080,-2535,2340),(2535,1080,2340)),0,0,44⟩
/-- Rotation entry 2532 in the panel certificates modulo 241. -/
def e241_2532 : Entry := ⟨((-2340,1455,2340),(-1080,2340,-2535),(2535,2340,1080)),0,0,46⟩
/-- Rotation entry 2533 in the panel certificates modulo 241. -/
def e241_2533 : Entry := ⟨((-540,1260,3345),(2520,-2265,1260),(2535,2520,-540)),0,0,47⟩
/-- Rotation entry 2534 in the panel certificates modulo 241. -/
def e241_2534 : Entry := ⟨((-2520,2265,1260),(-2535,-2520,-540),(540,-1260,3345)),0,0,48⟩
/-- Rotation entry 2535 in the panel certificates modulo 241. -/
def e241_2535 : Entry := ⟨((-3135,1440,1080),(-1080,-3240,1185),(1440,705,3240)),0,0,49⟩
/-- Rotation entry 2536 in the panel certificates modulo 241. -/
def e241_2536 : Entry := ⟨((-3135,1080,1440),(-1080,1185,-3240),(1440,3240,705)),0,0,51⟩
/-- Rotation entry 2537 in the panel certificates modulo 241. -/
def e241_2537 : Entry := ⟨((3135,1080,1440),(1080,1185,-3240),(-1440,3240,705)),0,0,54⟩
/-- Rotation entry 2538 in the panel certificates modulo 241. -/
def e241_2538 : Entry := ⟨((3135,1440,1080),(1080,-3240,1185),(-1440,705,3240)),0,0,56⟩
/-- Rotation entry 2539 in the panel certificates modulo 241. -/
def e241_2539 : Entry := ⟨((-3345,1260,540),(540,2520,-2535),(1260,2265,2520)),0,0,57⟩
/-- Rotation entry 2540 in the panel certificates modulo 241. -/
def e241_2540 : Entry := ⟨((-3345,540,1260),(540,-2535,2520),(1260,2520,2265)),0,0,59⟩
/-- Rotation entry 2541 in the panel certificates modulo 241. -/
def e241_2541 : Entry := ⟨((0,3135,1800),(0,1800,-3135),(3615,0,0)),0,0,65⟩
/-- Rotation entry 2542 in the panel certificates modulo 241. -/
def e241_2542 : Entry := ⟨((0,1800,3135),(0,-3135,1800),(3615,0,0)),0,0,66⟩
/-- Rotation entry 2543 in the panel certificates modulo 241. -/
def e241_2543 : Entry := ⟨((1380,1440,3015),(2340,-2745,240),(-2385,-1860,1980)),0,0,68⟩
/-- Rotation entry 2544 in the panel certificates modulo 241. -/
def e241_2544 : Entry := ⟨((-1380,1440,3015),(-2340,-2745,240),(2385,-1860,1980)),0,0,73⟩
/-- Rotation entry 2545 in the panel certificates modulo 241. -/
def e241_2545 : Entry := ⟨((1980,240,3015),(-1860,-2745,1440),(-2385,2340,1380)),0,0,74⟩
/-- Rotation entry 2546 in the panel certificates modulo 241. -/
def e241_2546 : Entry := ⟨((3000,-1575,1260),(1260,-300,-3375),(1575,3240,300)),0,0,75⟩
/-- Rotation entry 2547 in the panel certificates modulo 241. -/
def e241_2547 : Entry := ⟨((1575,3000,-1260),(3240,-1575,300),(300,1260,3375)),0,0,76⟩
/-- Rotation entry 2548 in the panel certificates modulo 241. -/
def e241_2548 : Entry := ⟨((3240,-300,-1575),(300,-3375,1260),(1575,1260,3000)),0,0,77⟩
/-- Rotation entry 2549 in the panel certificates modulo 241. -/
def e241_2549 : Entry := ⟨((-1575,3000,-1260),(-3240,-1575,300),(-300,1260,3375)),0,0,81⟩
/-- Rotation entry 2550 in the panel certificates modulo 241. -/
def e241_2550 : Entry := ⟨((1260,300,3375),(1575,-3240,-300),(3000,1575,-1260)),0,0,82⟩
/-- Rotation entry 2551 in the panel certificates modulo 241. -/
def e241_2551 : Entry := ⟨((135,3540,720),(-1920,-540,3015),(3060,-495,1860)),0,0,83⟩
/-- Rotation entry 2552 in the panel certificates modulo 241. -/
def e241_2552 : Entry := ⟨((-135,-720,3540),(-3060,-1860,-495),(1920,-3015,-540)),0,0,86⟩
/-- Rotation entry 2553 in the panel certificates modulo 241. -/
def e241_2553 : Entry := ⟨((1920,3015,540),(-3060,1860,495),(135,-720,3540)),0,0,87⟩
/-- Rotation entry 2554 in the panel certificates modulo 241. -/
def e241_2554 : Entry := ⟨((720,3015,-1860),(135,-1920,-3060),(3540,-540,495)),0,0,88⟩
/-- Rotation entry 2555 in the panel certificates modulo 241. -/
def e241_2555 : Entry := ⟨((-135,3540,720),(-1920,540,-3015),(-3060,-495,1860)),0,0,90⟩
/-- Rotation entry 2556 in the panel certificates modulo 241. -/
def e241_2556 : Entry := ⟨((-495,3060,-1860),(-3540,-135,720),(540,1920,3015)),0,0,92⟩
/-- Rotation entry 2557 in the panel certificates modulo 241. -/
def e241_2557 : Entry := ⟨((-540,3015,-1920),(3540,720,135),(-495,1860,3060)),0,0,93⟩
/-- Rotation entry 2558 in the panel certificates modulo 241. -/
def e241_2558 : Entry := ⟨((-1860,3015,720),(495,-540,3540),(3060,1920,-135)),0,0,94⟩
/-- Rotation entry 2559 in the panel certificates modulo 241. -/
def e241_2559 : Entry := ⟨((495,3060,-1860),(3540,-135,720),(-540,1920,3015)),0,0,97⟩
/-- Rotation entry 2560 in the panel certificates modulo 241. -/
def e241_2560 : Entry := ⟨((-1260,3375,300),(-1575,-300,-3240),(-3000,-1260,1575)),0,0,100⟩
/-- Rotation entry 2561 in the panel certificates modulo 241. -/
def e241_2561 : Entry := ⟨((1260,3375,300),(1575,-300,-3240),(3000,-1260,1575)),0,0,101⟩
/-- Rotation entry 2562 in the panel certificates modulo 241. -/
def e241_2562 : Entry := ⟨((1440,1380,-3015),(-2745,2340,-240),(1860,2385,1980)),0,0,103⟩
/-- Rotation entry 2563 in the panel certificates modulo 241. -/
def e241_2563 : Entry := ⟨((2340,1380,2385),(2745,-1440,-1860),(240,3015,-1980)),0,0,105⟩
/-- Rotation entry 2564 in the panel certificates modulo 241. -/
def e241_2564 : Entry := ⟨((-2340,1380,2385),(-2745,-1440,-1860),(-240,3015,-1980)),0,0,108⟩
/-- Rotation entry 2565 in the panel certificates modulo 241. -/
def e241_2565 : Entry := ⟨((-1440,-1860,2745),(3015,-1980,240),(1380,2385,2340)),0,0,111⟩
/-- Rotation entry 2566 in the panel certificates modulo 241. -/
def e241_2566 : Entry := ⟨((540,-495,3540),(3015,-1860,-720),(1920,3060,135)),0,0,115⟩
/-- Rotation entry 2567 in the panel certificates modulo 241. -/
def e241_2567 : Entry := ⟨((3015,-540,1920),(1860,-495,-3060),(720,3540,-135)),0,0,116⟩
/-- Rotation entry 2568 in the panel certificates modulo 241. -/
def e241_2568 : Entry := ⟨((1980,1860,2385),(-3015,1440,1380),(-240,-2745,2340)),0,0,117⟩
/-- Rotation entry 2569 in the panel certificates modulo 241. -/
def e241_2569 : Entry := ⟨((1380,-2340,2385),(3015,-240,-1980),(1440,2745,1860)),0,0,119⟩
/-- Rotation entry 2570 in the panel certificates modulo 241. -/
def e241_2570 : Entry := ⟨((-540,-495,3540),(-3015,-1860,-720),(-1920,3060,135)),0,0,122⟩
/-- Rotation entry 2571 in the panel certificates modulo 241. -/
def e241_2571 : Entry := ⟨((-720,135,3540),(-1860,3060,-495),(3015,1920,540)),0,0,124⟩
/-- Rotation entry 2572 in the panel certificates modulo 241. -/
def e241_2572 : Entry := ⟨((1440,-1860,2745),(-3015,-1980,240),(-1380,2385,2340)),0,0,126⟩
/-- Rotation entry 2573 in the panel certificates modulo 241. -/
def e241_2573 : Entry := ⟨((-300,3240,1575),(-1260,-1575,3000),(-3375,300,-1260)),0,0,128⟩
/-- Rotation entry 2574 in the panel certificates modulo 241. -/
def e241_2574 : Entry := ⟨((-1260,1575,3000),(300,3240,-1575),(-3375,-300,-1260)),0,0,130⟩
/-- Rotation entry 2575 in the panel certificates modulo 241. -/
def e241_2575 : Entry := ⟨((-300,1575,3240),(-1260,3000,-1575),(-3375,-1260,300)),0,0,134⟩
/-- Rotation entry 2576 in the panel certificates modulo 241. -/
def e241_2576 : Entry := ⟨((240,2340,-2745),(1980,-2385,-1860),(3015,1380,1440)),0,0,135⟩
/-- Rotation entry 2577 in the panel certificates modulo 241. -/
def e241_2577 : Entry := ⟨((-1920,135,3060),(-540,3540,-495),(3015,720,1860)),0,0,137⟩
/-- Rotation entry 2578 in the panel certificates modulo 241. -/
def e241_2578 : Entry := ⟨((3015,1920,-540),(1860,-3060,-495),(720,-135,3540)),0,0,138⟩
/-- Rotation entry 2579 in the panel certificates modulo 241. -/
def e241_2579 : Entry := ⟨((-720,3540,135),(-1860,-495,3060),(3015,540,1920)),0,0,139⟩
/-- Rotation entry 2580 in the panel certificates modulo 241. -/
def e241_2580 : Entry := ⟨((1920,3060,-135),(3015,-1860,720),(540,-495,-3540)),0,0,145⟩
/-- Rotation entry 2581 in the panel certificates modulo 241. -/
def e241_2581 : Entry := ⟨((540,3540,-495),(3015,-720,-1860),(1920,135,3060)),0,0,148⟩
/-- Rotation entry 2582 in the panel certificates modulo 241. -/
def e241_2582 : Entry := ⟨((1380,2385,-2340),(3015,-1980,-240),(1440,1860,2745)),0,0,149⟩
/-- Rotation entry 2583 in the panel certificates modulo 241. -/
def e241_2583 : Entry := ⟨((1980,2385,1860),(-3015,1380,1440),(-240,2340,-2745)),0,0,150⟩
/-- Rotation entry 2584 in the panel certificates modulo 241. -/
def e241_2584 : Entry := ⟨((-2340,2385,1380),(-2745,-1860,-1440),(-240,-1980,3015)),0,0,151⟩
/-- Rotation entry 2585 in the panel certificates modulo 241. -/
def e241_2585 : Entry := ⟨((-240,3015,1980),(-2745,-1440,1860),(-2340,1380,-2385)),0,0,154⟩
/-- Rotation entry 2586 in the panel certificates modulo 241. -/
def e241_2586 : Entry := ⟨((1440,-3015,1380),(-2745,-240,2340),(1860,1980,2385)),0,0,156⟩
/-- Rotation entry 2587 in the panel certificates modulo 241. -/
def e241_2587 : Entry := ⟨((2340,2385,1380),(2745,-1860,-1440),(240,-1980,3015)),0,0,158⟩
/-- Rotation entry 2588 in the panel certificates modulo 241. -/
def e241_2588 : Entry := ⟨((3240,-1575,-300),(300,1260,-3375),(1575,3000,1260)),0,0,159⟩
/-- Rotation entry 2589 in the panel certificates modulo 241. -/
def e241_2589 : Entry := ⟨((-1575,-1260,3000),(-3240,300,-1575),(-300,3375,1260)),0,0,160⟩
/-- Rotation entry 2590 in the panel certificates modulo 241. -/
def e241_2590 : Entry := ⟨((1575,-1260,3000),(3240,300,-1575),(300,3375,1260)),0,0,161⟩
/-- Rotation entry 2591 in the panel certificates modulo 241. -/
def e241_2591 : Entry := ⟨((-1860,720,3015),(495,3540,-540),(3060,-135,1920)),0,0,164⟩
/-- Rotation entry 2592 in the panel certificates modulo 241. -/
def e241_2592 : Entry := ⟨((-495,-1860,3060),(-3540,720,-135),(540,3015,1920)),0,0,166⟩
/-- Rotation entry 2593 in the panel certificates modulo 241. -/
def e241_2593 : Entry := ⟨((495,-1860,3060),(3540,720,-135),(-540,3015,1920)),0,0,167⟩
/-- Rotation entry 2594 in the panel certificates modulo 241. -/
def e241_2594 : Entry := ⟨((1860,720,3015),(3060,135,-1920),(495,-3540,540)),0,0,169⟩
/-- Rotation entry 2595 in the panel certificates modulo 241. -/
def e241_2595 : Entry := ⟨((3540,135,720),(-540,-1920,3015),(495,-3060,-1860)),0,0,170⟩
/-- Rotation entry 2596 in the panel certificates modulo 241. -/
def e241_2596 : Entry := ⟨((720,-1860,3015),(135,-3060,-1920),(3540,495,-540)),0,0,171⟩
/-- Rotation entry 2597 in the panel certificates modulo 241. -/
def e241_2597 : Entry := ⟨((-135,3540,-720),(-3060,-495,-1860),(1920,-540,-3015)),0,0,172⟩
/-- Rotation entry 2598 in the panel certificates modulo 241. -/
def e241_2598 : Entry := ⟨((-135,720,3540),(-1920,-3015,540),(-3060,1860,-495)),0,0,173⟩
/-- Rotation entry 2599 in the panel certificates modulo 241. -/
def e241_2599 : Entry := ⟨((720,3015,1860),(-3540,540,495),(-135,1920,-3060)),0,0,174⟩

end Sun273568.Panels
