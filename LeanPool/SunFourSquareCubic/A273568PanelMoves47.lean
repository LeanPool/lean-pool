/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Panels

/-! # Panel Moves47 -/

@[expose] public section

namespace Sun273568.Panels


/-- The ds47 data for the panel moves47 construction. -/
def ds47 : List Vec :=
  [(1, 31, 42), (1, 3, 15), (1, 32, 3), (1, 42, 16), (1, 5, 31), (1, 15, 44), (1, 44, 32), (1,
    16, 5), (1, 16, 42), (1, 42, 31), (1, 5, 16), (1, 31, 5), (1, 28, 22), (1, 25, 19), (1, 28,
    25), (1, 22, 19), (1, 25, 28), (1, 19, 22), (1, 22, 28), (1, 19, 25), (1, 3, 32), (1, 32,
    44), (1, 15, 3), (1, 44, 15), (1, 38, 23), (1, 23, 9), (1, 24, 38), (1, 9, 24), (1, 45, 18),
    (1, 26, 13), (1, 34, 26), (1, 18, 2), (1, 29, 45), (1, 13, 21), (1, 21, 34), (1, 2, 29), (1,
    21, 13), (1, 2, 18), (1, 29, 2), (1, 13, 26), (1, 34, 21), (1, 18, 45), (1, 45, 29), (1, 26,
    34), (1, 24, 9), (1, 9, 23), (1, 38, 24), (1, 23, 38)]
/-- Rotation entry 0 in the panel certificates modulo 47. -/
def e47_0 : Entry := ⟨((705,0,0),(0,0,-705),(0,705,0)),0,0,0⟩
/-- Rotation entry 1 in the panel certificates modulo 47. -/
def e47_1 : Entry := ⟨((0,0,-705),(-705,0,0),(0,-705,0)),0,0,0⟩
/-- Rotation entry 2 in the panel certificates modulo 47. -/
def e47_2 : Entry := ⟨((470,-235,470),(-235,470,470),(470,470,-235)),1,0,0⟩
/-- Rotation entry 3 in the panel certificates modulo 47. -/
def e47_3 : Entry := ⟨((470,-470,-235),(235,470,-470),(470,235,470)),3,0,0⟩
/-- Rotation entry 4 in the panel certificates modulo 47. -/
def e47_4 : Entry := ⟨((235,470,470),(-470,-235,470),(470,-470,235)),4,0,0⟩
/-- Rotation entry 5 in the panel certificates modulo 47. -/
def e47_5 : Entry := ⟨((423,564,0),(-564,423,0),(0,0,705)),0,1,0⟩
/-- Rotation entry 6 in the panel certificates modulo 47. -/
def e47_6 : Entry := ⟨((423,0,564),(0,-705,0),(564,0,-423)),0,2,0⟩
/-- Rotation entry 7 in the panel certificates modulo 47. -/
def e47_7 : Entry := ⟨((564,423,0),(-423,564,0),(0,0,-705)),0,4,0⟩
/-- Rotation entry 8 in the panel certificates modulo 47. -/
def e47_8 : Entry := ⟨((705,0,0),(0,-423,-564),(0,-564,423)),0,5,0⟩
/-- Rotation entry 9 in the panel certificates modulo 47. -/
def e47_9 : Entry := ⟨((235,-470,470),(94,-470,-517),(658,235,-94)),2,3,0⟩
/-- Rotation entry 10 in the panel certificates modulo 47. -/
def e47_10 : Entry := ⟨((235,658,-94),(-470,235,470),(-470,94,-517)),2,6,0⟩
/-- Rotation entry 11 in the panel certificates modulo 47. -/
def e47_11 : Entry := ⟨((470,-470,-235),(470,235,470),(235,470,-470)),3,0,0⟩
/-- Rotation entry 12 in the panel certificates modulo 47. -/
def e47_12 : Entry := ⟨((0,-564,-423),(0,-423,564),(705,0,0)),0,6,0⟩
/-- Rotation entry 13 in the panel certificates modulo 47. -/
def e47_13 : Entry := ⟨((94,470,-517),(-658,235,94),(235,470,470)),4,3,0⟩
/-- Rotation entry 14 in the panel certificates modulo 47. -/
def e47_14 : Entry := ⟨((-235,470,-470),(-470,-470,-235),(470,-235,-470)),2,0,0⟩
/-- Rotation entry 15 in the panel certificates modulo 47. -/
def e47_15 : Entry := ⟨((470,-470,235),(-470,-517,-94),(235,-94,-658)),4,6,0⟩
/-- Rotation entry 16 in the panel certificates modulo 47. -/
def e47_16 : Entry := ⟨((-705,0,0),(0,0,-705),(0,705,0)),0,0,0⟩
/-- Rotation entry 17 in the panel certificates modulo 47. -/
def e47_17 : Entry := ⟨((0,0,-705),(705,0,0),(0,-705,0)),0,0,0⟩
/-- Rotation entry 18 in the panel certificates modulo 47. -/
def e47_18 : Entry := ⟨((-235,470,470),(470,-235,470),(-470,-470,235)),1,0,0⟩
/-- Rotation entry 19 in the panel certificates modulo 47. -/
def e47_19 : Entry := ⟨((-470,-470,-235),(-235,470,-470),(-470,235,470)),2,0,0⟩
/-- Rotation entry 20 in the panel certificates modulo 47. -/
def e47_20 : Entry := ⟨((-470,-235,470),(235,470,470),(-470,470,-235)),4,0,0⟩
/-- Rotation entry 21 in the panel certificates modulo 47. -/
def e47_21 : Entry := ⟨((-564,423,0),(423,564,0),(0,0,-705)),0,1,0⟩
/-- Rotation entry 22 in the panel certificates modulo 47. -/
def e47_22 : Entry := ⟨((-423,0,564),(0,-705,0),(-564,0,-423)),0,3,0⟩
/-- Rotation entry 23 in the panel certificates modulo 47. -/
def e47_23 : Entry := ⟨((-423,564,0),(564,423,0),(0,0,705)),0,4,0⟩
/-- Rotation entry 24 in the panel certificates modulo 47. -/
def e47_24 : Entry := ⟨((-705,0,0),(0,-423,-564),(0,-564,423)),0,5,0⟩
/-- Rotation entry 25 in the panel certificates modulo 47. -/
def e47_25 : Entry := ⟨((-235,-470,470),(-94,-470,-517),(-658,235,-94)),3,2,0⟩
/-- Rotation entry 26 in the panel certificates modulo 47. -/
def e47_26 : Entry := ⟨((-235,658,-94),(470,235,470),(470,94,-517)),3,6,0⟩
/-- Rotation entry 27 in the panel certificates modulo 47. -/
def e47_27 : Entry := ⟨((-470,-470,-235),(-470,235,470),(-235,470,-470)),2,0,0⟩
/-- Rotation entry 28 in the panel certificates modulo 47. -/
def e47_28 : Entry := ⟨((0,-564,-423),(0,-423,564),(-705,0,0)),0,6,0⟩
/-- Rotation entry 29 in the panel certificates modulo 47. -/
def e47_29 : Entry := ⟨((-94,470,-517),(658,235,94),(-235,470,470)),1,2,0⟩
/-- Rotation entry 30 in the panel certificates modulo 47. -/
def e47_30 : Entry := ⟨((235,470,-470),(470,-470,-235),(-470,-235,-470)),3,0,0⟩
/-- Rotation entry 31 in the panel certificates modulo 47. -/
def e47_31 : Entry := ⟨((-470,-470,235),(470,-517,-94),(-235,-94,-658)),1,6,0⟩
/-- Rotation entry 32 in the panel certificates modulo 47. -/
def e47_32 : Entry := ⟨((470,470,-235),(235,-470,-470),(-470,235,-470)),1,0,0⟩
/-- Rotation entry 33 in the panel certificates modulo 47. -/
def e47_33 : Entry := ⟨((-470,470,-235),(-235,-470,-470),(470,235,-470)),4,0,0⟩
/-- Rotation entry 34 in the panel certificates modulo 47. -/
def e47_34 : Entry := ⟨((235,-470,-470),(470,470,-235),(470,-235,470)),1,0,0⟩
/-- Rotation entry 35 in the panel certificates modulo 47. -/
def e47_35 : Entry := ⟨((0,-705,0),(-423,0,564),(564,0,423)),0,3,0⟩
/-- Rotation entry 36 in the panel certificates modulo 47. -/
def e47_36 : Entry := ⟨((564,423,0),(0,0,705),(423,-564,0)),0,4,0⟩
/-- Rotation entry 37 in the panel certificates modulo 47. -/
def e47_37 : Entry := ⟨((-517,-470,94),(-94,235,658),(470,-470,235)),4,2,0⟩
/-- Rotation entry 38 in the panel certificates modulo 47. -/
def e47_38 : Entry := ⟨((570,-90,-405),(-405,-270,-510),(90,-645,270)),0,0,3⟩
/-- Rotation entry 39 in the panel certificates modulo 47. -/
def e47_39 : Entry := ⟨((405,90,-570),(510,270,405),(270,-645,90)),0,0,4⟩
/-- Rotation entry 40 in the panel certificates modulo 47. -/
def e47_40 : Entry := ⟨((510,-270,-405),(-405,90,-570),(270,645,-90)),0,0,5⟩
/-- Rotation entry 41 in the panel certificates modulo 47. -/
def e47_41 : Entry := ⟨((405,-270,-510),(-570,-90,-405),(90,645,-270)),0,0,6⟩
/-- Rotation entry 42 in the panel certificates modulo 47. -/
def e47_42 : Entry := ⟨((405,-510,270),(-90,270,645),(570,405,-90)),0,0,7⟩
/-- Rotation entry 43 in the panel certificates modulo 47. -/
def e47_43 : Entry := ⟨((-510,-405,270),(-270,-90,-645),(405,-570,-90)),0,0,8⟩
/-- Rotation entry 44 in the panel certificates modulo 47. -/
def e47_44 : Entry := ⟨((510,405,270),(270,90,-645),(405,-570,90)),0,0,9⟩
/-- Rotation entry 45 in the panel certificates modulo 47. -/
def e47_45 : Entry := ⟨((645,-90,270),(-270,-405,510),(90,-570,-405)),0,0,14⟩
/-- Rotation entry 46 in the panel certificates modulo 47. -/
def e47_46 : Entry := ⟨((645,-270,-90),(270,510,405),(90,405,-570)),0,0,15⟩
/-- Rotation entry 47 in the panel certificates modulo 47. -/
def e47_47 : Entry := ⟨((645,90,270),(-270,405,510),(-90,-570,405)),0,0,16⟩
/-- Rotation entry 48 in the panel certificates modulo 47. -/
def e47_48 : Entry := ⟨((90,-570,405),(-270,-405,-510),(645,-90,-270)),0,0,17⟩
/-- Rotation entry 49 in the panel certificates modulo 47. -/
def e47_49 : Entry := ⟨((90,-405,570),(645,270,90),(270,-510,-405)),0,0,18⟩
/-- Rotation entry 50 in the panel certificates modulo 47. -/
def e47_50 : Entry := ⟨((270,-405,510),(-645,-90,270),(90,570,405)),0,0,19⟩
/-- Rotation entry 51 in the panel certificates modulo 47. -/
def e47_51 : Entry := ⟨((645,270,-90),(90,-405,-570),(270,-510,405)),0,0,20⟩
/-- Rotation entry 52 in the panel certificates modulo 47. -/
def e47_52 : Entry := ⟨((-90,-270,645),(-570,405,90),(-405,-510,-270)),0,0,21⟩
/-- Rotation entry 53 in the panel certificates modulo 47. -/
def e47_53 : Entry := ⟨((90,-270,645),(570,405,90),(405,-510,-270)),0,0,24⟩
/-- Rotation entry 54 in the panel certificates modulo 47. -/
def e47_54 : Entry := ⟨((-165,-630,-270),(-630,30,315),(270,-315,570)),0,0,25⟩
/-- Rotation entry 55 in the panel certificates modulo 47. -/
def e47_55 : Entry := ⟨((-165,-270,630),(-630,315,-30),(-270,-570,-315)),0,0,26⟩
/-- Rotation entry 56 in the panel certificates modulo 47. -/
def e47_56 : Entry := ⟨((165,-270,630),(630,315,-30),(270,-570,-315)),0,0,27⟩
/-- Rotation entry 57 in the panel certificates modulo 47. -/
def e47_57 : Entry := ⟨((-270,-315,570),(-165,630,270),(630,30,315)),0,0,28⟩
/-- Rotation entry 58 in the panel certificates modulo 47. -/
def e47_58 : Entry := ⟨((315,-630,30),(270,165,630),(-570,-270,315)),0,0,29⟩
/-- Rotation entry 59 in the panel certificates modulo 47. -/
def e47_59 : Entry := ⟨((-30,-315,630),(630,270,165),(315,-570,-270)),0,0,31⟩
/-- Rotation entry 60 in the panel certificates modulo 47. -/
def e47_60 : Entry := ⟨((315,-30,-630),(570,315,270),(270,-630,165)),0,0,33⟩
/-- Rotation entry 61 in the panel certificates modulo 47. -/
def e47_61 : Entry := ⟨((-315,-570,-270),(30,-315,630),(630,-270,-165)),0,0,34⟩
/-- Rotation entry 62 in the panel certificates modulo 47. -/
def e47_62 : Entry := ⟨((630,-165,270),(315,270,-570),(30,630,315)),0,0,35⟩
/-- Rotation entry 63 in the panel certificates modulo 47. -/
def e47_63 : Entry := ⟨((-315,-630,30),(-270,165,630),(570,-270,315)),0,0,36⟩
/-- Rotation entry 64 in the panel certificates modulo 47. -/
def e47_64 : Entry := ⟨((630,-165,-270),(30,630,-315),(315,270,570)),0,0,37⟩
/-- Rotation entry 65 in the panel certificates modulo 47. -/
def e47_65 : Entry := ⟨((-315,-630,-30),(-270,165,-630),(-570,270,315)),0,0,38⟩
/-- Rotation entry 66 in the panel certificates modulo 47. -/
def e47_66 : Entry := ⟨((270,-630,-165),(570,315,-270),(-315,30,-630)),0,0,39⟩
/-- Rotation entry 67 in the panel certificates modulo 47. -/
def e47_67 : Entry := ⟨((30,-315,-630),(315,570,-270),(630,-270,165)),0,0,40⟩
/-- Rotation entry 68 in the panel certificates modulo 47. -/
def e47_68 : Entry := ⟨((-270,-630,-165),(-570,315,-270),(315,30,-630)),0,0,42⟩
/-- Rotation entry 69 in the panel certificates modulo 47. -/
def e47_69 : Entry := ⟨((315,-630,-30),(270,165,-630),(570,270,315)),0,0,43⟩
/-- Rotation entry 70 in the panel certificates modulo 47. -/
def e47_70 : Entry := ⟨((-270,-315,-570),(630,30,-315),(165,-630,270)),0,0,46⟩
/-- Rotation entry 71 in the panel certificates modulo 47. -/
def e47_71 : Entry := ⟨((270,-315,-570),(-630,30,-315),(-165,-630,270)),0,0,47⟩
/-- Rotation entry 72 in the panel certificates modulo 47. -/
def e47_72 : Entry := ⟨((-20,-620,335),(-655,140,220),(-260,-305,-580)),2,0,1⟩
/-- Rotation entry 73 in the panel certificates modulo 47. -/
def e47_73 : Entry := ⟨((700,25,80),(25,580,-400),(80,-400,-575)),2,0,10⟩
/-- Rotation entry 74 in the panel certificates modulo 47. -/
def e47_74 : Entry := ⟨((160,-680,95),(295,-20,-640),(-620,-185,-280)),2,0,12⟩
/-- Rotation entry 75 in the panel certificates modulo 47. -/
def e47_75 : Entry := ⟨((580,25,-400),(400,-80,575),(-25,-700,-80)),2,0,13⟩
/-- Rotation entry 76 in the panel certificates modulo 47. -/
def e47_76 : Entry := ⟨((575,-400,-80),(400,580,-25),(80,-25,700)),2,0,22⟩
/-- Rotation entry 77 in the panel certificates modulo 47. -/
def e47_77 : Entry := ⟨((680,95,160),(185,-280,-620),(20,-640,295)),2,0,23⟩
/-- Rotation entry 78 in the panel certificates modulo 47. -/
def e47_78 : Entry := ⟨((500,-400,295),(200,545,400),(455,200,-500)),2,0,32⟩
/-- Rotation entry 79 in the panel certificates modulo 47. -/
def e47_79 : Entry := ⟨((-200,-455,500),(-545,-200,-400),(400,-500,-295)),2,0,41⟩
/-- Rotation entry 80 in the panel certificates modulo 47. -/
def e47_80 : Entry := ⟨((335,-220,580),(620,140,-305),(20,-655,-260)),2,0,44⟩
/-- Rotation entry 81 in the panel certificates modulo 47. -/
def e47_81 : Entry := ⟨((-280,-455,460),(-385,520,280),(520,140,455)),4,0,1⟩
/-- Rotation entry 82 in the panel certificates modulo 47. -/
def e47_82 : Entry := ⟨((305,-260,580),(-620,20,335),(-140,-655,-220)),4,0,2⟩
/-- Rotation entry 83 in the panel certificates modulo 47. -/
def e47_83 : Entry := ⟨((280,-460,455),(-520,-455,-140),(-385,280,520)),4,0,10⟩
/-- Rotation entry 84 in the panel certificates modulo 47. -/
def e47_84 : Entry := ⟨((220,-655,140),(335,-20,-620),(-580,-260,-305)),4,0,13⟩
/-- Rotation entry 85 in the panel certificates modulo 47. -/
def e47_85 : Entry := ⟨((520,-280,-385),(455,460,280),(140,-455,520)),4,0,22⟩
/-- Rotation entry 86 in the panel certificates modulo 47. -/
def e47_86 : Entry := ⟨((620,-335,-20),(140,220,655),(305,580,-260)),4,0,23⟩
/-- Rotation entry 87 in the panel certificates modulo 47. -/
def e47_87 : Entry := ⟨((640,-280,95),(-20,185,680),(295,620,-160)),4,0,30⟩
/-- Rotation entry 88 in the panel certificates modulo 47. -/
def e47_88 : Entry := ⟨((220,-505,440),(-80,440,545),(-665,-220,80)),4,0,32⟩
/-- Rotation entry 89 in the panel certificates modulo 47. -/
def e47_89 : Entry := ⟨((20,-260,655),(335,580,220),(620,-305,-140)),4,0,41⟩
/-- Rotation entry 90 in the panel certificates modulo 47. -/
def e47_90 : Entry := ⟨((185,-680,-20),(-620,-160,-295),(-280,-95,640)),4,0,48⟩
/-- Rotation entry 91 in the panel certificates modulo 47. -/
def e47_91 : Entry := ⟨((-90,-270,-645),(-699,18,90),(18,-651,270)),0,1,2⟩
/-- Rotation entry 92 in the panel certificates modulo 47. -/
def e47_92 : Entry := ⟨((-459,-462,270),(-510,270,-405),(162,-459,-510)),0,1,11⟩
/-- Rotation entry 93 in the panel certificates modulo 47. -/
def e47_93 : Entry := ⟨((270,-90,645),(651,18,-270),(-18,-699,-90)),0,1,12⟩
/-- Rotation entry 94 in the panel certificates modulo 47. -/
def e47_94 : Entry := ⟨((630,165,-270),(-234,-162,-645),(213,-666,90)),0,1,30⟩
/-- Rotation entry 95 in the panel certificates modulo 47. -/
def e47_95 : Entry := ⟨((213,-666,-90),(234,162,-645),(-630,-165,-270)),0,1,44⟩
/-- Rotation entry 96 in the panel certificates modulo 47. -/
def e47_96 : Entry := ⟨((117,-294,630),(-294,558,315),(630,315,30)),0,1,45⟩
/-- Rotation entry 97 in the panel certificates modulo 47. -/
def e47_97 : Entry := ⟨((213,-630,234),(-666,-165,162),(90,270,645)),0,2,2⟩
/-- Rotation entry 98 in the panel certificates modulo 47. -/
def e47_98 : Entry := ⟨((165,-270,-630),(-666,90,-213),(-162,-645,234)),0,2,45⟩
/-- Rotation entry 99 in the panel certificates modulo 47. -/
def e47_99 : Entry := ⟨((246,-405,-522),(270,570,-315),(-603,90,-354)),0,2,48⟩
/-- Rotation entry 100 in the panel certificates modulo 47. -/
def e47_100 : Entry := ⟨((570,-405,90),(315,522,354),(270,246,-603)),0,6,2⟩
/-- Rotation entry 101 in the panel certificates modulo 47. -/
def e47_101 : Entry := ⟨((-270,-645,-90),(165,-162,666),(630,-234,-213)),0,6,11⟩
/-- Rotation entry 102 in the panel certificates modulo 47. -/
def e47_102 : Entry := ⟨((165,-666,-162),(-630,-213,234),(-270,90,-645)),0,6,12⟩
/-- Rotation entry 103 in the panel certificates modulo 47. -/
def e47_103 : Entry := ⟨((30,-630,315),(-315,-294,-558),(630,-117,-294)),0,6,44⟩
/-- Rotation entry 104 in the panel certificates modulo 47. -/
def e47_104 : Entry := ⟨((30,-126,693),(-630,-315,-30),(315,-618,-126)),0,6,45⟩
/-- Rotation entry 105 in the panel certificates modulo 47. -/
def e47_105 : Entry := ⟨((630,-315,-30),(315,618,126),(-30,-126,693)),0,6,48⟩
/-- Rotation entry 106 in the panel certificates modulo 47. -/
def e47_106 : Entry := ⟨((172,-80,-679),(655,220,140),(196,-665,128)),2,2,11⟩
/-- Rotation entry 107 in the panel certificates modulo 47. -/
def e47_107 : Entry := ⟨((405,-270,-510),(-570,-90,-405),(-90,-645,270)),0,0,6⟩
/-- Rotation entry 108 in the panel certificates modulo 47. -/
def e47_108 : Entry := ⟨((270,-645,-90),(-510,-270,405),(405,90,570)),0,0,10⟩
/-- Rotation entry 109 in the panel certificates modulo 47. -/
def e47_109 : Entry := ⟨((645,-270,90),(-90,-405,-570),(-270,-510,405)),0,0,13⟩
/-- Rotation entry 110 in the panel certificates modulo 47. -/
def e47_110 : Entry := ⟨((-90,-270,645),(-570,405,90),(405,510,270)),0,0,21⟩
/-- Rotation entry 111 in the panel certificates modulo 47. -/
def e47_111 : Entry := ⟨((570,-90,405),(405,270,-510),(-90,645,270)),0,0,22⟩
/-- Rotation entry 112 in the panel certificates modulo 47. -/
def e47_112 : Entry := ⟨((-260,-655,20),(-305,140,620),(580,-220,335)),4,0,29⟩
/-- Rotation entry 113 in the panel certificates modulo 47. -/
def e47_113 : Entry := ⟨((400,200,545),(-500,455,200),(-295,-500,400)),4,0,45⟩
/-- Rotation entry 114 in the panel certificates modulo 47. -/
def e47_114 : Entry := ⟨((140,-620,-305),(-655,-20,-260),(-220,-335,580)),4,0,46⟩
/-- Rotation entry 115 in the panel certificates modulo 47. -/
def e47_115 : Entry := ⟨((315,-630,30),(294,117,-630),(-558,-294,-315)),0,1,29⟩
/-- Rotation entry 116 in the panel certificates modulo 47. -/
def e47_116 : Entry := ⟨((666,213,90),(162,-234,-645),(165,-630,270)),0,1,46⟩
/-- Rotation entry 117 in the panel certificates modulo 47. -/
def e47_117 : Entry := ⟨((165,270,630),(-594,-267,270),(342,-594,165)),0,1,48⟩
/-- Rotation entry 118 in the panel certificates modulo 47. -/
def e47_118 : Entry := ⟨((-27,-510,-486),(570,270,-315),(414,-405,402)),0,2,29⟩
/-- Rotation entry 119 in the panel certificates modulo 47. -/
def e47_119 : Entry := ⟨((-270,-570,315),(-603,90,-354),(246,-405,-522)),0,2,48⟩
/-- Rotation entry 120 in the panel certificates modulo 47. -/
def e47_120 : Entry := ⟨((414,-27,570),(405,510,-270),(-402,486,315)),0,4,2⟩
/-- Rotation entry 121 in the panel certificates modulo 47. -/
def e47_121 : Entry := ⟨((246,-603,270),(-522,-354,-315),(-405,90,570)),0,4,11⟩
/-- Rotation entry 122 in the panel certificates modulo 47. -/
def e47_122 : Entry := ⟨((510,-405,-270),(27,414,-570),(486,402,315)),0,4,12⟩
/-- Rotation entry 123 in the panel certificates modulo 47. -/
def e47_123 : Entry := ⟨((-267,-594,270),(-594,342,165),(-270,-165,-630)),0,4,29⟩
/-- Rotation entry 124 in the panel certificates modulo 47. -/
def e47_124 : Entry := ⟨((315,-270,570),(-522,246,405),(354,603,90)),0,4,30⟩
/-- Rotation entry 125 in the panel certificates modulo 47. -/
def e47_125 : Entry := ⟨((594,-267,270),(-165,270,630),(-342,-594,165)),0,4,45⟩
/-- Rotation entry 126 in the panel certificates modulo 47. -/
def e47_126 : Entry := ⟨((-246,-522,405),(-603,354,90),(270,315,570)),0,4,46⟩
/-- Rotation entry 127 in the panel certificates modulo 47. -/
def e47_127 : Entry := ⟨((570,-405,90),(-315,-522,-354),(270,246,-603)),0,6,2⟩
/-- Rotation entry 128 in the panel certificates modulo 47. -/
def e47_128 : Entry := ⟨((-90,-666,213),(-270,-165,-630),(645,-162,-234)),0,6,29⟩
/-- Rotation entry 129 in the panel certificates modulo 47. -/
def e47_129 : Entry := ⟨((165,342,594),(-630,-165,270),(270,-594,267)),0,6,30⟩
/-- Rotation entry 130 in the panel certificates modulo 47. -/
def e47_130 : Entry := ⟨((630,30,-315),(-315,126,-618),(-30,-693,-126)),0,6,46⟩
/-- Rotation entry 131 in the panel certificates modulo 47. -/
def e47_131 : Entry := ⟨((487,160,-484),(400,295,500),(316,-620,113)),2,2,30⟩
/-- Rotation entry 132 in the panel certificates modulo 47. -/
def e47_132 : Entry := ⟨((-113,-500,-484),(-620,295,-160),(-316,-400,487)),2,2,46⟩
/-- Rotation entry 133 in the panel certificates modulo 47. -/
def e47_133 : Entry := ⟨((0,0,705),(-564,423,0),(423,564,0)),0,1,0⟩
/-- Rotation entry 134 in the panel certificates modulo 47. -/
def e47_134 : Entry := ⟨((-94,-658,235),(470,-235,-470),(-517,-94,-470)),2,4,0⟩
/-- Rotation entry 135 in the panel certificates modulo 47. -/
def e47_135 : Entry := ⟨((510,-405,270),(270,-90,-645),(-405,-570,-90)),0,0,1⟩
/-- Rotation entry 136 in the panel certificates modulo 47. -/
def e47_136 : Entry := ⟨((-405,-270,-510),(570,-90,-405),(90,-645,270)),0,0,3⟩
/-- Rotation entry 137 in the panel certificates modulo 47. -/
def e47_137 : Entry := ⟨((165,-630,-270),(630,30,315),(-270,-315,570)),0,0,28⟩
/-- Rotation entry 138 in the panel certificates modulo 47. -/
def e47_138 : Entry := ⟨((270,-570,315),(165,-270,-630),(630,315,30)),0,0,45⟩
/-- Rotation entry 139 in the panel certificates modulo 47. -/
def e47_139 : Entry := ⟨((-270,-570,315),(-165,-270,-630),(-630,315,30)),0,0,48⟩
/-- Rotation entry 140 in the panel certificates modulo 47. -/
def e47_140 : Entry := ⟨((160,-95,680),(-620,280,185),(295,640,20)),2,0,4⟩
/-- Rotation entry 141 in the panel certificates modulo 47. -/
def e47_141 : Entry := ⟨((520,-455,140),(280,460,455),(385,280,-520)),2,0,5⟩
/-- Rotation entry 142 in the panel certificates modulo 47. -/
def e47_142 : Entry := ⟨((655,-220,140),(-20,335,620),(260,580,-305)),4,0,4⟩
/-- Rotation entry 143 in the panel certificates modulo 47. -/
def e47_143 : Entry := ⟨((25,-580,-400),(80,400,-575),(700,-25,80)),4,0,5⟩
/-- Rotation entry 144 in the panel certificates modulo 47. -/
def e47_144 : Entry := ⟨((-460,-455,280),(280,-520,-385),(455,-140,520)),4,0,17⟩
/-- Rotation entry 145 in the panel certificates modulo 47. -/
def e47_145 : Entry := ⟨((459,-510,162),(270,405,510),(-462,-270,459)),0,2,17⟩
/-- Rotation entry 146 in the panel certificates modulo 47. -/
def e47_146 : Entry := ⟨((630,-234,-213),(-165,162,-666),(270,645,90)),0,6,11⟩
/-- Rotation entry 147 in the panel certificates modulo 47. -/
def e47_147 : Entry := ⟨((570,-414,27),(315,402,-486),(270,405,510)),0,6,17⟩
/-- Rotation entry 148 in the panel certificates modulo 47. -/
def e47_148 : Entry := ⟨((-235,-470,-470),(-470,470,-235),(-470,-235,470)),4,0,0⟩
/-- Rotation entry 149 in the panel certificates modulo 47. -/
def e47_149 : Entry := ⟨((405,-570,-90),(270,90,645),(510,405,-270)),0,0,8⟩
/-- Rotation entry 150 in the panel certificates modulo 47. -/
def e47_150 : Entry := ⟨((-80,-545,440),(665,80,220),(-220,440,505)),2,0,29⟩
/-- Rotation entry 151 in the panel certificates modulo 47. -/
def e47_151 : Entry := ⟨((-486,-510,27),(-402,405,414),(-315,270,-570)),0,2,30⟩
/-- Rotation entry 152 in the panel certificates modulo 47. -/
def e47_152 : Entry := ⟨((-405,-510,270),(90,270,645),(-570,405,-90)),0,0,2⟩
/-- Rotation entry 153 in the panel certificates modulo 47. -/
def e47_153 : Entry := ⟨((-645,-270,90),(90,-405,-570),(270,-510,405)),0,0,20⟩
/-- Rotation entry 154 in the panel certificates modulo 47. -/
def e47_154 : Entry := ⟨((30,-315,630),(-630,270,165),(-315,-570,-270)),0,0,34⟩
/-- Rotation entry 155 in the panel certificates modulo 47. -/
def e47_155 : Entry := ⟨((-385,-520,280),(-520,140,-455),(-280,455,460)),2,0,9⟩
/-- Rotation entry 156 in the panel certificates modulo 47. -/
def e47_156 : Entry := ⟨((-335,-620,20),(220,-140,-655),(-580,305,-260)),2,0,17⟩
/-- Rotation entry 157 in the panel certificates modulo 47. -/
def e47_157 : Entry := ⟨((645,-90,270),(-90,570,405),(270,405,-510)),0,0,14⟩
/-- Rotation entry 158 in the panel certificates modulo 47. -/
def e47_158 : Entry := ⟨((580,-335,-220),(305,620,-140),(260,20,655)),2,0,33⟩
/-- Rotation entry 159 in the panel certificates modulo 47. -/
def e47_159 : Entry := ⟨((220,-665,80),(-440,-80,545),(-505,-220,-440)),2,0,40⟩
/-- Rotation entry 160 in the panel certificates modulo 47. -/
def e47_160 : Entry := ⟨((-486,-315,402),(-27,570,414),(-510,270,-405)),0,2,11⟩
/-- Rotation entry 161 in the panel certificates modulo 47. -/
def e47_161 : Entry := ⟨((-30,-630,-315),(-315,-270,570),(630,-165,270)),0,0,35⟩
/-- Rotation entry 162 in the panel certificates modulo 47. -/
def e47_162 : Entry := ⟨((455,-520,-140),(280,385,-520),(-460,-280,-455)),2,0,20⟩
/-- Rotation entry 163 in the panel certificates modulo 47. -/
def e47_163 : Entry := ⟨((-594,-267,270),(165,270,630),(342,-594,165)),0,1,48⟩
/-- Rotation entry 164 in the panel certificates modulo 47. -/
def e47_164 : Entry := ⟨((90,-570,405),(678,171,90),(171,-378,-570)),0,4,17⟩
/-- Rotation entry 165 in the panel certificates modulo 47. -/
def e47_165 : Entry := ⟨((440,-220,505),(-263,484,440),(-484,-463,220)),2,4,48⟩
/-- Rotation entry 166 in the panel certificates modulo 47. -/
def e47_166 : Entry := ⟨((-470,235,470),(-470,-470,-235),(235,-470,470)),2,0,0⟩
/-- Rotation entry 167 in the panel certificates modulo 47. -/
def e47_167 : Entry := ⟨((470,235,470),(470,-470,-235),(-235,-470,470)),3,0,0⟩
/-- Rotation entry 168 in the panel certificates modulo 47. -/
def e47_168 : Entry := ⟨((0,0,705),(564,423,0),(-423,564,0)),0,4,0⟩
/-- Rotation entry 169 in the panel certificates modulo 47. -/
def e47_169 : Entry := ⟨((0,-423,564),(0,-564,-423),(-705,0,0)),0,6,0⟩
/-- Rotation entry 170 in the panel certificates modulo 47. -/
def e47_170 : Entry := ⟨((90,270,645),(-405,-510,270),(570,-405,90)),0,0,2⟩
/-- Rotation entry 171 in the panel certificates modulo 47. -/
def e47_171 : Entry := ⟨((405,90,570),(510,270,-405),(-270,645,90)),0,0,10⟩
/-- Rotation entry 172 in the panel certificates modulo 47. -/
def e47_172 : Entry := ⟨((-90,-405,570),(-645,270,90),(-270,-510,-405)),0,0,15⟩
/-- Rotation entry 173 in the panel certificates modulo 47. -/
def e47_173 : Entry := ⟨((30,-315,630),(-315,-570,-270),(-630,270,165)),0,0,34⟩
/-- Rotation entry 174 in the panel certificates modulo 47. -/
def e47_174 : Entry := ⟨((-570,-315,270),(270,-630,-165),(315,-30,630)),0,0,39⟩
/-- Rotation entry 175 in the panel certificates modulo 47. -/
def e47_175 : Entry := ⟨((140,220,655),(620,-335,-20),(-305,-580,260)),4,0,23⟩
/-- Rotation entry 176 in the panel certificates modulo 47. -/
def e47_176 : Entry := ⟨((-20,185,680),(640,-280,95),(-295,-620,160)),4,0,30⟩
/-- Rotation entry 177 in the panel certificates modulo 47. -/
def e47_177 : Entry := ⟨((-30,315,630),(693,126,-30),(126,-618,315)),0,4,40⟩
/-- Rotation entry 178 in the panel certificates modulo 47. -/
def e47_178 : Entry := ⟨((440,-545,-80),(-479,-328,-400),(-272,-304,575)),4,4,44⟩
/-- Rotation entry 179 in the panel certificates modulo 47. -/
def e47_179 : Entry := ⟨((-80,-545,440),(220,-440,-505),(-665,-80,-220)),2,0,29⟩
/-- Rotation entry 180 in the panel certificates modulo 47. -/
def e47_180 : Entry := ⟨((30,-315,-630),(-630,-294,117),(315,-558,294)),0,6,40⟩
/-- Rotation entry 181 in the panel certificates modulo 47. -/
def e47_181 : Entry := ⟨((-620,-280,185),(-295,640,-20),(160,95,680)),4,0,11⟩
/-- Rotation entry 182 in the panel certificates modulo 47. -/
def e47_182 : Entry := ⟨((-95,-640,-280),(-680,20,185),(-160,295,-620)),4,0,33⟩
/-- Rotation entry 183 in the panel certificates modulo 47. -/
def e47_183 : Entry := ⟨((-400,-25,580),(-80,700,-25),(575,80,400)),2,0,2⟩
/-- Rotation entry 184 in the panel certificates modulo 47. -/
def e47_184 : Entry := ⟨((655,-220,140),(260,580,-305),(-20,335,620)),4,0,4⟩
/-- Rotation entry 185 in the panel certificates modulo 47. -/
def e47_185 : Entry := ⟨((260,-305,580),(-655,-140,220),(-20,620,335)),4,0,9⟩
/-- Rotation entry 186 in the panel certificates modulo 47. -/
def e47_186 : Entry := ⟨((-545,-400,200),(-200,500,455),(400,-295,500)),4,0,37⟩
/-- Rotation entry 187 in the panel certificates modulo 47. -/
def e47_187 : Entry := ⟨((315,270,570),(-486,510,27),(-402,-405,414)),0,2,37⟩
/-- Rotation entry 188 in the panel certificates modulo 47. -/
def e47_188 : Entry := ⟨((-234,-645,-162),(213,90,-666),(-630,270,-165)),0,2,40⟩
/-- Rotation entry 189 in the panel certificates modulo 47. -/
def e47_189 : Entry := ⟨((-570,-315,-270),(-414,402,405),(27,-486,510)),0,4,33⟩
/-- Rotation entry 190 in the panel certificates modulo 47. -/
def e47_190 : Entry := ⟨((270,-630,165),(-90,-213,-666),(-645,-234,162)),0,6,33⟩
/-- Rotation entry 191 in the panel certificates modulo 47. -/
def e47_191 : Entry := ⟨((630,117,294),(-315,294,558),(-30,-630,315)),0,6,37⟩
/-- Rotation entry 192 in the panel certificates modulo 47. -/
def e47_192 : Entry := ⟨((-645,90,270),(270,405,510),(90,-570,405)),0,0,17⟩
/-- Rotation entry 193 in the panel certificates modulo 47. -/
def e47_193 : Entry := ⟨((-630,-213,234),(165,-666,-162),(270,-90,645)),0,6,12⟩
/-- Rotation entry 194 in the panel certificates modulo 47. -/
def e47_194 : Entry := ⟨((-270,18,651),(-645,90,-270),(-90,-699,-18)),0,6,14⟩
/-- Rotation entry 195 in the panel certificates modulo 47. -/
def e47_195 : Entry := ⟨((-630,117,294),(315,294,558),(30,-630,315)),0,6,44⟩
/-- Rotation entry 196 in the panel certificates modulo 47. -/
def e47_196 : Entry := ⟨((570,-315,270),(-270,-630,-165),(-315,-30,630)),0,0,42⟩
/-- Rotation entry 197 in the panel certificates modulo 47. -/
def e47_197 : Entry := ⟨((-20,-640,-295),(185,280,-620),(-680,95,-160)),4,0,3⟩
/-- Rotation entry 198 in the panel certificates modulo 47. -/
def e47_198 : Entry := ⟨((700,-25,80),(25,-580,-400),(-80,-400,575)),4,0,5⟩
/-- Rotation entry 199 in the panel certificates modulo 47. -/
def e47_199 : Entry := ⟨((80,25,700),(575,400,-80),(-400,580,25)),4,0,6⟩
/-- Rotation entry 200 in the panel certificates modulo 47. -/
def e47_200 : Entry := ⟨((-220,-140,655),(-335,620,20),(-580,-305,-260)),4,0,19⟩
/-- Rotation entry 201 in the panel certificates modulo 47. -/
def e47_201 : Entry := ⟨((-405,-570,90),(-246,270,603),(522,-315,354)),0,3,12⟩
/-- Rotation entry 202 in the panel certificates modulo 47. -/
def e47_202 : Entry := ⟨((315,30,630),(-294,630,117),(558,315,-294)),0,3,32⟩
/-- Rotation entry 203 in the panel certificates modulo 47. -/
def e47_203 : Entry := ⟨((-315,-570,270),(-522,405,246),(354,90,603)),0,3,40⟩
/-- Rotation entry 204 in the panel certificates modulo 47. -/
def e47_204 : Entry := ⟨((-315,270,570),(486,510,27),(402,-405,414)),0,3,44⟩
/-- Rotation entry 205 in the panel certificates modulo 47. -/
def e47_205 : Entry := ⟨((-165,-630,270),(-594,270,267),(342,165,594)),0,3,47⟩
/-- Rotation entry 206 in the panel certificates modulo 47. -/
def e47_206 : Entry := ⟨((-270,-630,165),(90,-213,-666),(645,-234,162)),0,6,32⟩
/-- Rotation entry 207 in the panel certificates modulo 47. -/
def e47_207 : Entry := ⟨((160,-295,620),(487,-400,-316),(484,500,113)),4,3,33⟩
/-- Rotation entry 208 in the panel certificates modulo 47. -/
def e47_208 : Entry := ⟨((20,-680,-185),(-620,71,-328),(-335,-172,596)),4,6,40⟩
/-- Rotation entry 209 in the panel certificates modulo 47. -/
def e47_209 : Entry := ⟨((517,-470,94),(94,235,658),(-470,-470,235)),1,3,0⟩
/-- Rotation entry 210 in the panel certificates modulo 47. -/
def e47_210 : Entry := ⟨((-405,90,570),(-510,270,-405),(270,645,90)),0,0,11⟩
/-- Rotation entry 211 in the panel certificates modulo 47. -/
def e47_211 : Entry := ⟨((-570,-90,405),(-405,270,-510),(90,645,270)),0,0,23⟩
/-- Rotation entry 212 in the panel certificates modulo 47. -/
def e47_212 : Entry := ⟨((-630,-165,270),(-315,270,-570),(-30,630,315)),0,0,30⟩
/-- Rotation entry 213 in the panel certificates modulo 47. -/
def e47_213 : Entry := ⟨((-80,25,700),(-575,400,-80),(400,580,25)),1,0,3⟩
/-- Rotation entry 214 in the panel certificates modulo 47. -/
def e47_214 : Entry := ⟨((-700,-25,80),(-25,-580,-400),(80,-400,575)),1,0,4⟩
/-- Rotation entry 215 in the panel certificates modulo 47. -/
def e47_215 : Entry := ⟨((-655,-220,140),(-260,580,-305),(20,335,620)),1,0,5⟩
/-- Rotation entry 216 in the panel certificates modulo 47. -/
def e47_216 : Entry := ⟨((20,-640,-295),(-185,280,-620),(680,95,-160)),1,0,6⟩
/-- Rotation entry 217 in the panel certificates modulo 47. -/
def e47_217 : Entry := ⟨((620,-280,185),(295,640,-20),(-160,95,680)),1,0,10⟩
/-- Rotation entry 218 in the panel certificates modulo 47. -/
def e47_218 : Entry := ⟨((-260,-305,580),(655,-140,220),(20,620,335)),1,0,12⟩
/-- Rotation entry 219 in the panel certificates modulo 47. -/
def e47_219 : Entry := ⟨((220,-140,655),(335,620,20),(580,-305,-260)),1,0,14⟩
/-- Rotation entry 220 in the panel certificates modulo 47. -/
def e47_220 : Entry := ⟨((-140,220,655),(-620,-335,-20),(305,-580,260)),1,0,22⟩
/-- Rotation entry 221 in the panel certificates modulo 47. -/
def e47_221 : Entry := ⟨((20,185,680),(-640,-280,95),(295,-620,160)),1,0,35⟩
/-- Rotation entry 222 in the panel certificates modulo 47. -/
def e47_222 : Entry := ⟨((260,-655,20),(305,140,620),(-580,-220,335)),1,0,36⟩
/-- Rotation entry 223 in the panel certificates modulo 47. -/
def e47_223 : Entry := ⟨((-20,-260,655),(-335,580,220),(-620,-305,-140)),1,0,40⟩
/-- Rotation entry 224 in the panel certificates modulo 47. -/
def e47_224 : Entry := ⟨((545,-400,200),(200,500,455),(-400,-295,500)),1,0,44⟩
/-- Rotation entry 225 in the panel certificates modulo 47. -/
def e47_225 : Entry := ⟨((-140,-620,-305),(655,-20,-260),(220,-335,580)),1,0,47⟩
/-- Rotation entry 226 in the panel certificates modulo 47. -/
def e47_226 : Entry := ⟨((405,-570,90),(246,270,603),(-522,-315,354)),0,2,9⟩
/-- Rotation entry 227 in the panel certificates modulo 47. -/
def e47_227 : Entry := ⟨((-315,30,630),(294,630,117),(-558,315,-294)),0,2,33⟩
/-- Rotation entry 228 in the panel certificates modulo 47. -/
def e47_228 : Entry := ⟨((315,-570,270),(522,405,246),(-354,90,603)),0,2,41⟩
/-- Rotation entry 229 in the panel certificates modulo 47. -/
def e47_229 : Entry := ⟨((165,-630,270),(594,270,267),(-342,165,594)),0,2,46⟩
/-- Rotation entry 230 in the panel certificates modulo 47. -/
def e47_230 : Entry := ⟨((630,-213,234),(-165,-666,-162),(-270,-90,645)),0,6,9⟩
/-- Rotation entry 231 in the panel certificates modulo 47. -/
def e47_231 : Entry := ⟨((270,18,651),(645,90,-270),(90,-699,-18)),0,6,19⟩
/-- Rotation entry 232 in the panel certificates modulo 47. -/
def e47_232 : Entry := ⟨((-160,-295,620),(-487,-400,-316),(-484,500,113)),1,2,32⟩
/-- Rotation entry 233 in the panel certificates modulo 47. -/
def e47_233 : Entry := ⟨((-20,-680,-185),(620,71,-328),(335,-172,596)),1,6,41⟩
/-- Rotation entry 234 in the panel certificates modulo 47. -/
def e47_234 : Entry := ⟨((0,-705,0),(423,0,564),(-564,0,423)),0,2,0⟩
/-- Rotation entry 235 in the panel certificates modulo 47. -/
def e47_235 : Entry := ⟨((-570,-90,-405),(405,-270,-510),(-90,-645,270)),0,0,6⟩
/-- Rotation entry 236 in the panel certificates modulo 47. -/
def e47_236 : Entry := ⟨((-270,-405,510),(645,-90,270),(-90,570,405)),0,0,14⟩
/-- Rotation entry 237 in the panel certificates modulo 47. -/
def e47_237 : Entry := ⟨((-25,-580,-400),(-80,400,-575),(-700,-25,80)),1,0,4⟩
/-- Rotation entry 238 in the panel certificates modulo 47. -/
def e47_238 : Entry := ⟨((-220,-505,440),(80,440,545),(665,-220,80)),1,0,33⟩
/-- Rotation entry 239 in the panel certificates modulo 47. -/
def e47_239 : Entry := ⟨((-90,270,645),(405,-510,270),(-570,-405,90)),0,0,7⟩
/-- Rotation entry 240 in the panel certificates modulo 47. -/
def e47_240 : Entry := ⟨((-645,-90,270),(90,570,405),(-270,405,-510)),0,0,19⟩
/-- Rotation entry 241 in the panel certificates modulo 47. -/
def e47_241 : Entry := ⟨((-30,-315,630),(315,-570,-270),(630,270,165)),0,0,31⟩
/-- Rotation entry 242 in the panel certificates modulo 47. -/
def e47_242 : Entry := ⟨((-165,-666,-162),(630,-213,234),(270,90,-645)),0,6,9⟩
/-- Rotation entry 243 in the panel certificates modulo 47. -/
def e47_243 : Entry := ⟨((94,-658,235),(-470,-235,-470),(517,-94,-470)),3,1,0⟩
/-- Rotation entry 244 in the panel certificates modulo 47. -/
def e47_244 : Entry := ⟨((-90,-570,405),(270,-405,-510),(-645,-90,-270)),0,0,16⟩
/-- Rotation entry 245 in the panel certificates modulo 47. -/
def e47_245 : Entry := ⟨((-305,-260,580),(620,20,335),(140,-655,-220)),1,0,7⟩
/-- Rotation entry 246 in the panel certificates modulo 47. -/
def e47_246 : Entry := ⟨((-520,-455,140),(-280,460,455),(-385,280,-520)),3,0,4⟩
/-- Rotation entry 247 in the panel certificates modulo 47. -/
def e47_247 : Entry := ⟨((-160,-95,680),(620,280,185),(-295,640,20)),3,0,5⟩
/-- Rotation entry 248 in the panel certificates modulo 47. -/
def e47_248 : Entry := ⟨((400,-25,580),(80,700,-25),(-575,80,400)),3,0,7⟩
/-- Rotation entry 249 in the panel certificates modulo 47. -/
def e47_249 : Entry := ⟨((-160,-680,95),(-295,-20,-640),(620,-185,-280)),3,0,9⟩
/-- Rotation entry 250 in the panel certificates modulo 47. -/
def e47_250 : Entry := ⟨((385,-520,280),(520,140,-455),(280,455,460)),3,0,12⟩
/-- Rotation entry 251 in the panel certificates modulo 47. -/
def e47_251 : Entry := ⟨((-680,95,160),(-185,-280,-620),(-20,-640,295)),3,0,22⟩
/-- Rotation entry 252 in the panel certificates modulo 47. -/
def e47_252 : Entry := ⟨((-580,-335,-220),(-305,620,-140),(-260,20,655)),3,0,32⟩
/-- Rotation entry 253 in the panel certificates modulo 47. -/
def e47_253 : Entry := ⟨((-500,-400,295),(-200,545,400),(-455,200,-500)),3,0,33⟩
/-- Rotation entry 254 in the panel certificates modulo 47. -/
def e47_254 : Entry := ⟨((80,-545,440),(-220,-440,-505),(665,-80,-220)),3,0,36⟩
/-- Rotation entry 255 in the panel certificates modulo 47. -/
def e47_255 : Entry := ⟨((-335,-220,580),(-620,140,-305),(-20,-655,-260)),3,0,37⟩
/-- Rotation entry 256 in the panel certificates modulo 47. -/
def e47_256 : Entry := ⟨((200,-455,500),(545,-200,-400),(-400,-500,-295)),3,0,40⟩
/-- Rotation entry 257 in the panel certificates modulo 47. -/
def e47_257 : Entry := ⟨((-510,-405,-270),(-27,414,-570),(-486,402,315)),0,1,9⟩
/-- Rotation entry 258 in the panel certificates modulo 47. -/
def e47_258 : Entry := ⟨((570,-315,-270),(414,402,405),(-27,-486,510)),0,1,32⟩
/-- Rotation entry 259 in the panel certificates modulo 47. -/
def e47_259 : Entry := ⟨((354,-603,90),(-315,-270,-570),(522,246,-405)),0,1,37⟩
/-- Rotation entry 260 in the panel certificates modulo 47. -/
def e47_260 : Entry := ⟨((486,-315,402),(27,570,414),(510,270,-405)),0,3,10⟩
/-- Rotation entry 261 in the panel certificates modulo 47. -/
def e47_261 : Entry := ⟨((234,-645,-162),(-213,90,-666),(630,270,-165)),0,3,41⟩
/-- Rotation entry 262 in the panel certificates modulo 47. -/
def e47_262 : Entry := ⟨((-165,342,594),(630,-165,270),(-270,-594,267)),0,6,35⟩
/-- Rotation entry 263 in the panel certificates modulo 47. -/
def e47_263 : Entry := ⟨((-30,-315,-630),(630,-294,117),(-315,-558,294)),0,6,41⟩
/-- Rotation entry 264 in the panel certificates modulo 47. -/
def e47_264 : Entry := ⟨((-510,405,270),(-270,90,-645),(-405,-570,90)),0,0,12⟩
/-- Rotation entry 265 in the panel certificates modulo 47. -/
def e47_265 : Entry := ⟨((-645,-270,-90),(-270,510,405),(-90,405,-570)),0,0,18⟩
/-- Rotation entry 266 in the panel certificates modulo 47. -/
def e47_266 : Entry := ⟨((-630,-165,-270),(-30,630,-315),(-315,270,570)),0,0,44⟩
/-- Rotation entry 267 in the panel certificates modulo 47. -/
def e47_267 : Entry := ⟨((-655,-220,140),(20,335,620),(-260,580,-305)),1,0,5⟩
/-- Rotation entry 268 in the panel certificates modulo 47. -/
def e47_268 : Entry := ⟨((95,-640,-280),(680,20,185),(160,295,-620)),1,0,32⟩
/-- Rotation entry 269 in the panel certificates modulo 47. -/
def e47_269 : Entry := ⟨((354,-603,90),(315,270,570),(522,246,-405)),0,1,37⟩
/-- Rotation entry 270 in the panel certificates modulo 47. -/
def e47_270 : Entry := ⟨((-315,-30,-630),(-570,315,270),(-270,-630,165)),0,0,32⟩
/-- Rotation entry 271 in the panel certificates modulo 47. -/
def e47_271 : Entry := ⟨((-630,-165,-270),(-30,630,-315),(315,-270,-570)),0,0,44⟩
/-- Rotation entry 272 in the panel certificates modulo 47. -/
def e47_272 : Entry := ⟨((-620,-335,-20),(-140,220,655),(-305,580,-260)),1,0,22⟩
/-- Rotation entry 273 in the panel certificates modulo 47. -/
def e47_273 : Entry := ⟨((-640,-280,95),(20,185,680),(-295,620,-160)),1,0,35⟩
/-- Rotation entry 274 in the panel certificates modulo 47. -/
def e47_274 : Entry := ⟨((-220,-665,80),(440,-80,545),(505,-220,-440)),3,0,41⟩
/-- Rotation entry 275 in the panel certificates modulo 47. -/
def e47_275 : Entry := ⟨((-246,-603,270),(522,-354,-315),(405,90,570)),0,1,10⟩
/-- Rotation entry 276 in the panel certificates modulo 47. -/
def e47_276 : Entry := ⟨((-315,-270,-570),(354,-603,90),(-522,-246,405)),0,1,37⟩
/-- Rotation entry 277 in the panel certificates modulo 47. -/
def e47_277 : Entry := ⟨((-630,-234,-213),(165,162,-666),(-270,645,90)),0,6,10⟩
/-- Rotation entry 278 in the panel certificates modulo 47. -/
def e47_278 : Entry := ⟨((-30,-630,315),(315,-294,-558),(-630,-117,-294)),0,6,37⟩
/-- Rotation entry 279 in the panel certificates modulo 47. -/
def e47_279 : Entry := ⟨((0,-423,564),(0,-564,-423),(705,0,0)),0,6,0⟩
/-- Rotation entry 280 in the panel certificates modulo 47. -/
def e47_280 : Entry := ⟨((30,315,630),(-693,126,-30),(-126,-618,315)),0,1,41⟩
/-- Rotation entry 281 in the panel certificates modulo 47. -/
def e47_281 : Entry := ⟨((-440,-545,-80),(479,-328,-400),(272,-304,575)),1,1,37⟩
/-- Rotation entry 282 in the panel certificates modulo 47. -/
def e47_282 : Entry := ⟨((-405,-570,-90),(-270,90,645),(-510,405,-270)),0,0,1⟩
/-- Rotation entry 283 in the panel certificates modulo 47. -/
def e47_283 : Entry := ⟨((-510,-270,-405),(405,90,-570),(-270,645,-90)),0,0,4⟩
/-- Rotation entry 284 in the panel certificates modulo 47. -/
def e47_284 : Entry := ⟨((-405,90,-570),(-510,270,405),(-270,-645,90)),0,0,5⟩
/-- Rotation entry 285 in the panel certificates modulo 47. -/
def e47_285 : Entry := ⟨((-645,-90,270),(270,-405,510),(-90,-570,-405)),0,0,19⟩
/-- Rotation entry 286 in the panel certificates modulo 47. -/
def e47_286 : Entry := ⟨((270,-315,570),(165,630,270),(-630,30,315)),0,0,25⟩
/-- Rotation entry 287 in the panel certificates modulo 47. -/
def e47_287 : Entry := ⟨((30,-630,-315),(315,-270,570),(-630,-165,270)),0,0,30⟩
/-- Rotation entry 288 in the panel certificates modulo 47. -/
def e47_288 : Entry := ⟨((315,-570,-270),(-30,-315,630),(-630,-270,-165)),0,0,31⟩
/-- Rotation entry 289 in the panel certificates modulo 47. -/
def e47_289 : Entry := ⟨((-30,-315,-630),(-315,570,-270),(-630,-270,165)),0,0,41⟩
/-- Rotation entry 290 in the panel certificates modulo 47. -/
def e47_290 : Entry := ⟨((-700,25,80),(-25,580,-400),(-80,-400,-575)),3,0,11⟩
/-- Rotation entry 291 in the panel certificates modulo 47. -/
def e47_291 : Entry := ⟨((-455,-520,-140),(-280,385,-520),(460,-280,-455)),3,0,13⟩
/-- Rotation entry 292 in the panel certificates modulo 47. -/
def e47_292 : Entry := ⟨((-575,-400,-80),(-400,580,-25),(-80,-25,700)),3,0,23⟩
/-- Rotation entry 293 in the panel certificates modulo 47. -/
def e47_293 : Entry := ⟨((-90,-570,405),(-678,171,90),(-171,-378,-570)),0,1,16⟩
/-- Rotation entry 294 in the panel certificates modulo 47. -/
def e47_294 : Entry := ⟨((-315,-270,570),(522,246,405),(-354,603,90)),0,1,35⟩
/-- Rotation entry 295 in the panel certificates modulo 47. -/
def e47_295 : Entry := ⟨((-213,-630,234),(666,-165,162),(-90,270,645)),0,3,7⟩
/-- Rotation entry 296 in the panel certificates modulo 47. -/
def e47_296 : Entry := ⟨((-459,-510,162),(-270,405,510),(462,-270,459)),0,3,16⟩
/-- Rotation entry 297 in the panel certificates modulo 47. -/
def e47_297 : Entry := ⟨((486,-510,27),(402,405,414),(315,270,-570)),0,3,35⟩
/-- Rotation entry 298 in the panel certificates modulo 47. -/
def e47_298 : Entry := ⟨((-246,-405,-522),(-270,570,-315),(603,90,-354)),0,3,45⟩
/-- Rotation entry 299 in the panel certificates modulo 47. -/
def e47_299 : Entry := ⟨((-165,-270,-630),(666,90,-213),(162,-645,234)),0,3,48⟩
/-- Rotation entry 300 in the panel certificates modulo 47. -/
def e47_300 : Entry := ⟨((90,-270,-645),(699,18,90),(-18,-651,270)),0,4,7⟩
/-- Rotation entry 301 in the panel certificates modulo 47. -/
def e47_301 : Entry := ⟨((459,-462,270),(510,270,-405),(-162,-459,-510)),0,4,10⟩
/-- Rotation entry 302 in the panel certificates modulo 47. -/
def e47_302 : Entry := ⟨((-630,165,-270),(234,-162,-645),(-213,-666,90)),0,4,35⟩
/-- Rotation entry 303 in the panel certificates modulo 47. -/
def e47_303 : Entry := ⟨((-117,-294,630),(294,558,315),(-630,315,30)),0,4,48⟩
/-- Rotation entry 304 in the panel certificates modulo 47. -/
def e47_304 : Entry := ⟨((-570,-405,90),(-315,522,354),(-270,246,-603)),0,6,7⟩
/-- Rotation entry 305 in the panel certificates modulo 47. -/
def e47_305 : Entry := ⟨((270,-645,-90),(-165,-162,666),(-630,-234,-213)),0,6,10⟩
/-- Rotation entry 306 in the panel certificates modulo 47. -/
def e47_306 : Entry := ⟨((-570,-414,27),(-315,402,-486),(-270,405,510)),0,6,16⟩
/-- Rotation entry 307 in the panel certificates modulo 47. -/
def e47_307 : Entry := ⟨((-630,-315,-30),(-315,618,126),(30,-126,693)),0,6,45⟩
/-- Rotation entry 308 in the panel certificates modulo 47. -/
def e47_308 : Entry := ⟨((-30,-126,693),(630,-315,-30),(-315,-618,-126)),0,6,48⟩
/-- Rotation entry 309 in the panel certificates modulo 47. -/
def e47_309 : Entry := ⟨((-440,-220,505),(263,484,440),(484,-463,220)),3,1,45⟩
/-- Rotation entry 310 in the panel certificates modulo 47. -/
def e47_310 : Entry := ⟨((335,-620,20),(-220,-140,-655),(580,305,-260)),3,0,16⟩
/-- Rotation entry 311 in the panel certificates modulo 47. -/
def e47_311 : Entry := ⟨((80,-545,440),(-665,80,220),(220,440,505)),3,0,36⟩
/-- Rotation entry 312 in the panel certificates modulo 47. -/
def e47_312 : Entry := ⟨((-414,-27,570),(-405,510,-270),(402,486,315)),0,1,7⟩
/-- Rotation entry 313 in the panel certificates modulo 47. -/
def e47_313 : Entry := ⟨((-280,-460,455),(520,-455,-140),(385,280,520)),1,0,11⟩
/-- Rotation entry 314 in the panel certificates modulo 47. -/
def e47_314 : Entry := ⟨((460,-455,280),(-280,-520,-385),(-455,-140,520)),1,0,16⟩
/-- Rotation entry 315 in the panel certificates modulo 47. -/
def e47_315 : Entry := ⟨((27,-510,-486),(-570,270,-315),(-414,-405,402)),0,3,36⟩
/-- Rotation entry 316 in the panel certificates modulo 47. -/
def e47_316 : Entry := ⟨((-172,-80,-679),(-655,220,140),(-196,-665,128)),3,3,10⟩
/-- Rotation entry 317 in the panel certificates modulo 47. -/
def e47_317 : Entry := ⟨((-270,-645,-90),(510,-270,405),(-405,90,570)),0,0,11⟩
/-- Rotation entry 318 in the panel certificates modulo 47. -/
def e47_318 : Entry := ⟨((-645,270,-90),(-90,-405,-570),(-270,-510,405)),0,0,13⟩
/-- Rotation entry 319 in the panel certificates modulo 47. -/
def e47_319 : Entry := ⟨((280,-455,460),(385,520,280),(-520,140,455)),1,0,8⟩
/-- Rotation entry 320 in the panel certificates modulo 47. -/
def e47_320 : Entry := ⟨((-185,-680,-20),(620,-160,-295),(280,-95,640)),1,0,45⟩
/-- Rotation entry 321 in the panel certificates modulo 47. -/
def e47_321 : Entry := ⟨((-400,200,545),(500,455,200),(295,-500,400)),1,0,48⟩
/-- Rotation entry 322 in the panel certificates modulo 47. -/
def e47_322 : Entry := ⟨((20,-620,335),(655,140,220),(260,-305,-580)),3,0,8⟩
/-- Rotation entry 323 in the panel certificates modulo 47. -/
def e47_323 : Entry := ⟨((267,-594,270),(594,342,165),(270,-165,-630)),0,1,36⟩
/-- Rotation entry 324 in the panel certificates modulo 47. -/
def e47_324 : Entry := ⟨((246,-522,405),(603,354,90),(-270,315,570)),0,1,47⟩
/-- Rotation entry 325 in the panel certificates modulo 47. -/
def e47_325 : Entry := ⟨((270,-570,315),(603,90,-354),(-246,-405,-522)),0,3,45⟩
/-- Rotation entry 326 in the panel certificates modulo 47. -/
def e47_326 : Entry := ⟨((-270,-90,645),(651,-18,270),(18,-699,-90)),0,4,9⟩
/-- Rotation entry 327 in the panel certificates modulo 47. -/
def e47_327 : Entry := ⟨((-315,-630,30),(-294,117,-630),(558,-294,-315)),0,4,36⟩
/-- Rotation entry 328 in the panel certificates modulo 47. -/
def e47_328 : Entry := ⟨((-165,270,630),(594,-267,270),(-342,-594,165)),0,4,45⟩
/-- Rotation entry 329 in the panel certificates modulo 47. -/
def e47_329 : Entry := ⟨((-666,213,90),(-162,-234,-645),(-165,-630,270)),0,4,47⟩
/-- Rotation entry 330 in the panel certificates modulo 47. -/
def e47_330 : Entry := ⟨((90,-666,213),(270,-165,-630),(-645,-162,-234)),0,6,36⟩
/-- Rotation entry 331 in the panel certificates modulo 47. -/
def e47_331 : Entry := ⟨((-630,30,-315),(315,126,-618),(30,-693,-126)),0,6,47⟩
/-- Rotation entry 332 in the panel certificates modulo 47. -/
def e47_332 : Entry := ⟨((-487,160,-484),(-400,295,500),(-316,-620,113)),3,3,35⟩
/-- Rotation entry 333 in the panel certificates modulo 47. -/
def e47_333 : Entry := ⟨((113,-500,-484),(620,295,-160),(316,-400,487)),3,3,47⟩
/-- Rotation entry 334 in the panel certificates modulo 47. -/
def e47_334 : Entry := ⟨((-564,423,0),(0,0,705),(-423,-564,0)),0,1,0⟩
/-- Rotation entry 335 in the panel certificates modulo 47. -/
def e47_335 : Entry := ⟨((-405,-270,-510),(570,-90,-405),(-90,645,-270)),0,0,3⟩
/-- Rotation entry 336 in the panel certificates modulo 47. -/
def e47_336 : Entry := ⟨((-220,-655,140),(-335,-20,-620),(580,-260,-305)),1,0,20⟩
/-- Rotation entry 337 in the panel certificates modulo 47. -/
def e47_337 : Entry := ⟨((-520,-280,-385),(-455,460,280),(-140,-455,520)),1,0,23⟩
/-- Rotation entry 338 in the panel certificates modulo 47. -/
def e47_338 : Entry := ⟨((-580,25,-400),(-400,-80,575),(25,-700,-80)),3,0,20⟩
/-- Rotation entry 339 in the panel certificates modulo 47. -/
def e47_339 : Entry := ⟨((-213,-666,-90),(-234,162,-645),(630,-165,-270)),0,4,37⟩
/-- Rotation entry 340 in the panel certificates modulo 47. -/
def e47_340 : Entry := ⟨((-470,94,517),(-470,235,-470),(235,658,94)),1,5,0⟩
/-- Rotation entry 341 in the panel certificates modulo 47. -/
def e47_341 : Entry := ⟨((470,94,517),(470,235,-470),(-235,658,94)),4,5,0⟩
/-- Rotation entry 342 in the panel certificates modulo 47. -/
def e47_342 : Entry := ⟨((-270,90,645),(-405,-570,-90),(510,-405,270)),0,0,1⟩
/-- Rotation entry 343 in the panel certificates modulo 47. -/
def e47_343 : Entry := ⟨((510,270,405),(405,90,-570),(-270,645,-90)),0,0,4⟩
/-- Rotation entry 344 in the panel certificates modulo 47. -/
def e47_344 : Entry := ⟨((-510,270,405),(-405,90,-570),(270,645,-90)),0,0,5⟩
/-- Rotation entry 345 in the panel certificates modulo 47. -/
def e47_345 : Entry := ⟨((270,90,645),(405,-570,-90),(-510,-405,270)),0,0,8⟩
/-- Rotation entry 346 in the panel certificates modulo 47. -/
def e47_346 : Entry := ⟨((510,405,270),(-405,570,-90),(-270,-90,645)),0,0,9⟩
/-- Rotation entry 347 in the panel certificates modulo 47. -/
def e47_347 : Entry := ⟨((-510,405,270),(405,570,-90),(270,-90,645)),0,0,12⟩
/-- Rotation entry 348 in the panel certificates modulo 47. -/
def e47_348 : Entry := ⟨((-645,270,90),(-90,-405,570),(270,510,405)),0,0,15⟩
/-- Rotation entry 349 in the panel certificates modulo 47. -/
def e47_349 : Entry := ⟨((645,270,90),(90,-405,570),(-270,510,405)),0,0,18⟩
/-- Rotation entry 350 in the panel certificates modulo 47. -/
def e47_350 : Entry := ⟨((-570,405,90),(-90,-270,645),(405,510,270)),0,0,21⟩
/-- Rotation entry 351 in the panel certificates modulo 47. -/
def e47_351 : Entry := ⟨((-90,645,270),(405,270,-510),(570,-90,405)),0,0,22⟩
/-- Rotation entry 352 in the panel certificates modulo 47. -/
def e47_352 : Entry := ⟨((90,645,270),(-405,270,-510),(-570,-90,405)),0,0,23⟩
/-- Rotation entry 353 in the panel certificates modulo 47. -/
def e47_353 : Entry := ⟨((570,405,90),(90,-270,645),(-405,510,270)),0,0,24⟩
/-- Rotation entry 354 in the panel certificates modulo 47. -/
def e47_354 : Entry := ⟨((-630,315,-30),(-165,-270,630),(270,570,315)),0,0,26⟩
/-- Rotation entry 355 in the panel certificates modulo 47. -/
def e47_355 : Entry := ⟨((630,315,-30),(165,-270,630),(-270,570,315)),0,0,27⟩
/-- Rotation entry 356 in the panel certificates modulo 47. -/
def e47_356 : Entry := ⟨((-165,630,270),(-270,-315,570),(-630,-30,-315)),0,0,28⟩
/-- Rotation entry 357 in the panel certificates modulo 47. -/
def e47_357 : Entry := ⟨((-315,630,-30),(570,270,-315),(270,165,630)),0,0,29⟩
/-- Rotation entry 358 in the panel certificates modulo 47. -/
def e47_358 : Entry := ⟨((315,-270,570),(30,-630,-315),(630,165,-270)),0,0,30⟩
/-- Rotation entry 359 in the panel certificates modulo 47. -/
def e47_359 : Entry := ⟨((-570,315,270),(-315,-30,-630),(270,630,-165)),0,0,32⟩
/-- Rotation entry 360 in the panel certificates modulo 47. -/
def e47_360 : Entry := ⟨((570,315,270),(315,-30,-630),(-270,630,-165)),0,0,33⟩
/-- Rotation entry 361 in the panel certificates modulo 47. -/
def e47_361 : Entry := ⟨((315,630,-30),(-570,270,-315),(-270,165,630)),0,0,36⟩
/-- Rotation entry 362 in the panel certificates modulo 47. -/
def e47_362 : Entry := ⟨((30,630,-315),(630,-165,-270),(315,270,570)),0,0,37⟩
/-- Rotation entry 363 in the panel certificates modulo 47. -/
def e47_363 : Entry := ⟨((-630,270,-165),(315,570,-270),(-30,315,630)),0,0,40⟩
/-- Rotation entry 364 in the panel certificates modulo 47. -/
def e47_364 : Entry := ⟨((630,270,-165),(-315,570,-270),(30,315,630)),0,0,41⟩
/-- Rotation entry 365 in the panel certificates modulo 47. -/
def e47_365 : Entry := ⟨((-30,630,-315),(-630,-165,-270),(-315,270,570)),0,0,44⟩
/-- Rotation entry 366 in the panel certificates modulo 47. -/
def e47_366 : Entry := ⟨((-270,570,-315),(630,315,30),(-165,270,630)),0,0,45⟩
/-- Rotation entry 367 in the panel certificates modulo 47. -/
def e47_367 : Entry := ⟨((-270,315,570),(165,630,-270),(-630,30,-315)),0,0,47⟩
/-- Rotation entry 368 in the panel certificates modulo 47. -/
def e47_368 : Entry := ⟨((270,570,-315),(-630,315,30),(165,270,630)),0,0,48⟩
/-- Rotation entry 369 in the panel certificates modulo 47. -/
def e47_369 : Entry := ⟨((-95,280,640),(-680,-185,-20),(160,-620,295)),1,0,38⟩
/-- Rotation entry 370 in the panel certificates modulo 47. -/
def e47_370 : Entry := ⟨((305,620,140),(260,20,-655),(-580,335,-220)),1,0,39⟩
/-- Rotation entry 371 in the panel certificates modulo 47. -/
def e47_371 : Entry := ⟨((455,200,500),(500,-400,-295),(200,545,-400)),1,0,42⟩
/-- Rotation entry 372 in the panel certificates modulo 47. -/
def e47_372 : Entry := ⟨((-280,640,-95),(620,295,160),(-185,20,680)),4,0,25⟩
/-- Rotation entry 373 in the panel certificates modulo 47. -/
def e47_373 : Entry := ⟨((-455,200,500),(-500,-400,-295),(-200,545,-400)),4,0,39⟩
/-- Rotation entry 374 in the panel certificates modulo 47. -/
def e47_374 : Entry := ⟨((-305,620,140),(-260,20,-655),(580,335,-220)),4,0,42⟩
/-- Rotation entry 375 in the panel certificates modulo 47. -/
def e47_375 : Entry := ⟨((95,280,640),(680,-185,-20),(-160,-620,295)),4,0,43⟩
/-- Rotation entry 376 in the panel certificates modulo 47. -/
def e47_376 : Entry := ⟨((270,603,246),(-315,354,-522),(570,-90,-405)),0,6,3⟩
/-- Rotation entry 377 in the panel certificates modulo 47. -/
def e47_377 : Entry := ⟨((-270,603,246),(315,354,-522),(-570,-90,-405)),0,6,6⟩
/-- Rotation entry 378 in the panel certificates modulo 47. -/
def e47_378 : Entry := ⟨((-315,486,402),(270,510,-405),(-570,-27,-414)),0,6,13⟩
/-- Rotation entry 379 in the panel certificates modulo 47. -/
def e47_379 : Entry := ⟨((315,486,402),(-270,510,-405),(570,-27,-414)),0,6,20⟩
/-- Rotation entry 380 in the panel certificates modulo 47. -/
def e47_380 : Entry := ⟨((510,486,27),(-270,315,-570),(-405,402,414)),0,6,25⟩
/-- Rotation entry 381 in the panel certificates modulo 47. -/
def e47_381 : Entry := ⟨((-570,270,315),(-405,-246,-522),(-90,-603,354)),0,6,38⟩
/-- Rotation entry 382 in the panel certificates modulo 47. -/
def e47_382 : Entry := ⟨((570,270,315),(405,-246,-522),(90,-603,354)),0,6,43⟩
/-- Rotation entry 383 in the panel certificates modulo 47. -/
def e47_383 : Entry := ⟨((315,-126,618),(-30,-693,-126),(630,30,-315)),0,6,46⟩
/-- Rotation entry 384 in the panel certificates modulo 47. -/
def e47_384 : Entry := ⟨((-455,-140,520),(200,-676,-7),(500,143,476)),1,6,16⟩
/-- Rotation entry 385 in the panel certificates modulo 47. -/
def e47_385 : Entry := ⟨((455,-140,520),(-200,-676,-7),(-500,143,476)),4,6,17⟩
/-- Rotation entry 386 in the panel certificates modulo 47. -/
def e47_386 : Entry := ⟨((90,270,645),(-570,405,-90),(405,510,-270)),0,0,2⟩
/-- Rotation entry 387 in the panel certificates modulo 47. -/
def e47_387 : Entry := ⟨((-90,270,645),(570,405,-90),(-405,510,-270)),0,0,7⟩
/-- Rotation entry 388 in the panel certificates modulo 47. -/
def e47_388 : Entry := ⟨((-90,570,405),(645,-90,270),(-270,-405,510)),0,0,14⟩
/-- Rotation entry 389 in the panel certificates modulo 47. -/
def e47_389 : Entry := ⟨((270,405,510),(-645,90,270),(-90,570,-405)),0,0,17⟩
/-- Rotation entry 390 in the panel certificates modulo 47. -/
def e47_390 : Entry := ⟨((-270,510,405),(-645,-270,-90),(90,-405,570)),0,0,18⟩
/-- Rotation entry 391 in the panel certificates modulo 47. -/
def e47_391 : Entry := ⟨((270,165,630),(315,-630,30),(570,270,-315)),0,0,29⟩
/-- Rotation entry 392 in the panel certificates modulo 47. -/
def e47_392 : Entry := ⟨((-315,-270,570),(-30,-630,-315),(-630,165,-270)),0,0,35⟩
/-- Rotation entry 393 in the panel certificates modulo 47. -/
def e47_393 : Entry := ⟨((-270,165,630),(-315,-630,30),(-570,270,-315)),0,0,36⟩
/-- Rotation entry 394 in the panel certificates modulo 47. -/
def e47_394 : Entry := ⟨((570,315,-270),(270,-630,-165),(315,-30,630)),0,0,39⟩
/-- Rotation entry 395 in the panel certificates modulo 47. -/
def e47_395 : Entry := ⟨((270,315,570),(-165,630,-270),(630,30,-315)),0,0,46⟩
/-- Rotation entry 396 in the panel certificates modulo 47. -/
def e47_396 : Entry := ⟨((20,335,620),(-655,-220,140),(260,-580,305)),1,0,5⟩
/-- Rotation entry 397 in the panel certificates modulo 47. -/
def e47_397 : Entry := ⟨((-520,140,455),(-280,455,-460),(385,520,280)),1,0,8⟩
/-- Rotation entry 398 in the panel certificates modulo 47. -/
def e47_398 : Entry := ⟨((-295,-400,500),(-500,-200,-455),(-400,545,200)),1,0,25⟩
/-- Rotation entry 399 in the panel certificates modulo 47. -/
def e47_399 : Entry := ⟨((-160,-295,620),(95,-640,-280),(680,20,185)),1,0,32⟩
/-- Rotation entry 400 in the panel certificates modulo 47. -/
def e47_400 : Entry := ⟨((440,545,80),(220,-80,-665),(505,-440,220)),1,0,37⟩
/-- Rotation entry 401 in the panel certificates modulo 47. -/
def e47_401 : Entry := ⟨((545,-400,200),(-400,-295,500),(200,500,455)),1,0,44⟩
/-- Rotation entry 402 in the panel certificates modulo 47. -/
def e47_402 : Entry := ⟨((295,-500,400),(-500,-455,-200),(400,-200,-545)),1,0,48⟩
/-- Rotation entry 403 in the panel certificates modulo 47. -/
def e47_403 : Entry := ⟨((-90,-645,270),(699,-90,18),(18,270,651)),0,3,6⟩
/-- Rotation entry 404 in the panel certificates modulo 47. -/
def e47_404 : Entry := ⟨((90,570,405),(-645,-90,270),(270,-405,510)),0,0,19⟩
/-- Rotation entry 405 in the panel certificates modulo 47. -/
def e47_405 : Entry := ⟨((665,-220,80),(220,505,-440),(80,440,545)),1,0,33⟩
/-- Rotation entry 406 in the panel certificates modulo 47. -/
def e47_406 : Entry := ⟨((160,-295,620),(-95,-640,-280),(-680,20,185)),4,0,33⟩
/-- Rotation entry 407 in the panel certificates modulo 47. -/
def e47_407 : Entry := ⟨((405,270,510),(402,315,-486),(-414,570,27)),0,3,3⟩
/-- Rotation entry 408 in the panel certificates modulo 47. -/
def e47_408 : Entry := ⟨((-246,-270,603),(-522,-315,-354),(-405,570,90)),0,3,8⟩
/-- Rotation entry 409 in the panel certificates modulo 47. -/
def e47_409 : Entry := ⟨((-171,-570,378),(678,-90,171),(-90,405,570)),0,3,20⟩
/-- Rotation entry 410 in the panel certificates modulo 47. -/
def e47_410 : Entry := ⟨((-30,-630,315),(693,30,126),(-126,315,618)),0,3,37⟩
/-- Rotation entry 411 in the panel certificates modulo 47. -/
def e47_411 : Entry := ⟨((-27,-510,486),(414,-405,-402),(-570,-270,-315)),0,3,43⟩
/-- Rotation entry 412 in the panel certificates modulo 47. -/
def e47_412 : Entry := ⟨((-80,545,440),(-223,400,-536),(-664,-200,127)),4,3,38⟩
/-- Rotation entry 413 in the panel certificates modulo 47. -/
def e47_413 : Entry := ⟨((508,-400,281),(356,25,-608),(-335,-580,-220)),4,3,41⟩
/-- Rotation entry 414 in the panel certificates modulo 47. -/
def e47_414 : Entry := ⟨((-20,-640,-295),(185,280,-620),(680,-95,160)),4,0,3⟩
/-- Rotation entry 415 in the panel certificates modulo 47. -/
def e47_415 : Entry := ⟨((260,-305,580),(20,-620,-335),(655,140,-220)),4,0,9⟩
/-- Rotation entry 416 in the panel certificates modulo 47. -/
def e47_416 : Entry := ⟨((-220,-665,-80),(-505,220,-440),(-440,80,545)),4,0,31⟩
/-- Rotation entry 417 in the panel certificates modulo 47. -/
def e47_417 : Entry := ⟨((-680,20,185),(-95,-640,-280),(160,-295,620)),4,0,33⟩
/-- Rotation entry 418 in the panel certificates modulo 47. -/
def e47_418 : Entry := ⟨((666,-165,162),(90,-270,-645),(-213,-630,234)),0,3,7⟩
/-- Rotation entry 419 in the panel certificates modulo 47. -/
def e47_419 : Entry := ⟨((165,630,270),(270,-315,570),(630,-30,-315)),0,0,25⟩
/-- Rotation entry 420 in the panel certificates modulo 47. -/
def e47_420 : Entry := ⟨((280,640,-95),(-620,295,160),(185,20,680)),1,0,28⟩
/-- Rotation entry 421 in the panel certificates modulo 47. -/
def e47_421 : Entry := ⟨((-510,486,27),(270,315,-570),(405,402,414)),0,6,28⟩
/-- Rotation entry 422 in the panel certificates modulo 47. -/
def e47_422 : Entry := ⟨((-315,-126,618),(30,-693,-126),(-630,30,-315)),0,6,47⟩
/-- Rotation entry 423 in the panel certificates modulo 47. -/
def e47_423 : Entry := ⟨((-580,400,25),(-305,-412,-484),(260,409,-512)),4,6,16⟩
/-- Rotation entry 424 in the panel certificates modulo 47. -/
def e47_424 : Entry := ⟨((295,-400,500),(500,-200,-455),(400,545,200)),4,0,28⟩
/-- Rotation entry 425 in the panel certificates modulo 47. -/
def e47_425 : Entry := ⟨((-665,-220,80),(-220,505,-440),(-80,440,545)),4,0,32⟩
/-- Rotation entry 426 in the panel certificates modulo 47. -/
def e47_426 : Entry := ⟨((246,-270,603),(522,-315,-354),(405,570,90)),0,2,1⟩
/-- Rotation entry 427 in the panel certificates modulo 47. -/
def e47_427 : Entry := ⟨((90,-645,270),(-699,-90,18),(-18,270,651)),0,2,3⟩
/-- Rotation entry 428 in the panel certificates modulo 47. -/
def e47_428 : Entry := ⟨((-405,270,510),(-402,315,-486),(414,570,27)),0,2,6⟩
/-- Rotation entry 429 in the panel certificates modulo 47. -/
def e47_429 : Entry := ⟨((171,-570,378),(-678,-90,171),(90,405,570)),0,2,13⟩
/-- Rotation entry 430 in the panel certificates modulo 47. -/
def e47_430 : Entry := ⟨((27,-510,486),(-414,-405,-402),(570,-270,-315)),0,2,38⟩
/-- Rotation entry 431 in the panel certificates modulo 47. -/
def e47_431 : Entry := ⟨((30,-630,315),(-693,30,126),(126,315,618)),0,2,44⟩
/-- Rotation entry 432 in the panel certificates modulo 47. -/
def e47_432 : Entry := ⟨((-508,-400,281),(-356,25,-608),(335,-580,-220)),1,2,40⟩
/-- Rotation entry 433 in the panel certificates modulo 47. -/
def e47_433 : Entry := ⟨((80,545,440),(223,400,-536),(664,-200,127)),1,2,43⟩
/-- Rotation entry 434 in the panel certificates modulo 47. -/
def e47_434 : Entry := ⟨((270,510,405),(645,-270,-90),(-90,-405,570)),0,0,15⟩
/-- Rotation entry 435 in the panel certificates modulo 47. -/
def e47_435 : Entry := ⟨((-270,405,510),(645,90,270),(90,570,-405)),0,0,16⟩
/-- Rotation entry 436 in the panel certificates modulo 47. -/
def e47_436 : Entry := ⟨((-570,315,-270),(-270,-630,-165),(-315,-30,630)),0,0,42⟩
/-- Rotation entry 437 in the panel certificates modulo 47. -/
def e47_437 : Entry := ⟨((520,140,455),(280,455,-460),(-385,520,280)),4,0,1⟩
/-- Rotation entry 438 in the panel certificates modulo 47. -/
def e47_438 : Entry := ⟨((-20,335,620),(655,-220,140),(-260,-580,305)),4,0,4⟩
/-- Rotation entry 439 in the panel certificates modulo 47. -/
def e47_439 : Entry := ⟨((-545,-400,200),(400,-295,500),(-200,500,455)),4,0,37⟩
/-- Rotation entry 440 in the panel certificates modulo 47. -/
def e47_440 : Entry := ⟨((-440,545,80),(-220,-80,-665),(-505,-440,220)),4,0,44⟩
/-- Rotation entry 441 in the panel certificates modulo 47. -/
def e47_441 : Entry := ⟨((-295,-500,400),(500,-455,-200),(-400,-200,-545)),4,0,45⟩
/-- Rotation entry 442 in the panel certificates modulo 47. -/
def e47_442 : Entry := ⟨((20,-640,-295),(-185,280,-620),(-680,-95,160)),1,0,6⟩
/-- Rotation entry 443 in the panel certificates modulo 47. -/
def e47_443 : Entry := ⟨((-260,-305,580),(-20,-620,-335),(-655,140,-220)),1,0,12⟩
/-- Rotation entry 444 in the panel certificates modulo 47. -/
def e47_444 : Entry := ⟨((680,20,185),(95,-640,-280),(-160,-295,620)),1,0,32⟩
/-- Rotation entry 445 in the panel certificates modulo 47. -/
def e47_445 : Entry := ⟨((220,-665,-80),(505,220,-440),(440,80,545)),1,0,34⟩
/-- Rotation entry 446 in the panel certificates modulo 47. -/
def e47_446 : Entry := ⟨((-666,-165,162),(-90,-270,-645),(213,-630,234)),0,2,2⟩
/-- Rotation entry 447 in the panel certificates modulo 47. -/
def e47_447 : Entry := ⟨((564,0,-423),(0,705,0),(-423,0,-564)),0,2,0⟩
/-- Rotation entry 448 in the panel certificates modulo 47. -/
def e47_448 : Entry := ⟨((470,470,235),(-235,-94,658),(470,-517,94)),2,5,0⟩
/-- Rotation entry 449 in the panel certificates modulo 47. -/
def e47_449 : Entry := ⟨((517,-94,-470),(-470,-235,-470),(94,-658,235)),3,1,0⟩
/-- Rotation entry 450 in the panel certificates modulo 47. -/
def e47_450 : Entry := ⟨((470,235,-470),(470,94,517),(235,-658,-94)),4,5,0⟩
/-- Rotation entry 451 in the panel certificates modulo 47. -/
def e47_451 : Entry := ⟨((270,-90,-645),(510,-405,270),(405,570,90)),0,0,1⟩
/-- Rotation entry 452 in the panel certificates modulo 47. -/
def e47_452 : Entry := ⟨((570,-90,-405),(-405,-270,-510),(-90,645,-270)),0,0,3⟩
/-- Rotation entry 453 in the panel certificates modulo 47. -/
def e47_453 : Entry := ⟨((405,90,-570),(-510,-270,-405),(270,-645,90)),0,0,4⟩
/-- Rotation entry 454 in the panel certificates modulo 47. -/
def e47_454 : Entry := ⟨((510,-270,405),(-270,-645,-90),(405,-90,-570)),0,0,11⟩
/-- Rotation entry 455 in the panel certificates modulo 47. -/
def e47_455 : Entry := ⟨((405,570,-90),(-510,405,270),(-270,90,-645)),0,0,12⟩
/-- Rotation entry 456 in the panel certificates modulo 47. -/
def e47_456 : Entry := ⟨((630,30,315),(165,-630,-270),(270,315,-570)),0,0,28⟩
/-- Rotation entry 457 in the panel certificates modulo 47. -/
def e47_457 : Entry := ⟨((570,270,-315),(-315,630,-30),(-270,-165,-630)),0,0,29⟩
/-- Rotation entry 458 in the panel certificates modulo 47. -/
def e47_458 : Entry := ⟨((630,270,165),(-30,-315,630),(-315,570,270)),0,0,31⟩
/-- Rotation entry 459 in the panel certificates modulo 47. -/
def e47_459 : Entry := ⟨((570,-270,-315),(-270,165,-630),(315,630,30)),0,0,38⟩
/-- Rotation entry 460 in the panel certificates modulo 47. -/
def e47_460 : Entry := ⟨((315,570,-270),(-630,270,-165),(30,-315,-630)),0,0,40⟩
/-- Rotation entry 461 in the panel certificates modulo 47. -/
def e47_461 : Entry := ⟨((270,165,-630),(-570,-270,-315),(315,-630,-30)),0,0,43⟩
/-- Rotation entry 462 in the panel certificates modulo 47. -/
def e47_462 : Entry := ⟨((165,630,-270),(-270,315,570),(630,-30,315)),0,0,47⟩
/-- Rotation entry 463 in the panel certificates modulo 47. -/
def e47_463 : Entry := ⟨((305,-260,-580),(140,655,-220),(620,-20,335)),3,0,21⟩
/-- Rotation entry 464 in the panel certificates modulo 47. -/
def e47_464 : Entry := ⟨((260,-20,-655),(-305,620,-140),(580,335,220)),3,0,32⟩
/-- Rotation entry 465 in the panel certificates modulo 47. -/
def e47_465 : Entry := ⟨((500,400,-295),(-455,200,-500),(200,-545,-400)),3,0,33⟩
/-- Rotation entry 466 in the panel certificates modulo 47. -/
def e47_466 : Entry := ⟨((295,-160,-620),(-20,680,-185),(640,95,280)),3,0,34⟩
/-- Rotation entry 467 in the panel certificates modulo 47. -/
def e47_467 : Entry := ⟨((95,640,-280),(-160,295,620),(680,-20,185)),3,0,39⟩
/-- Rotation entry 468 in the panel certificates modulo 47. -/
def e47_468 : Entry := ⟨((665,220,80),(-220,505,440),(80,-440,545)),3,0,42⟩
/-- Rotation entry 469 in the panel certificates modulo 47. -/
def e47_469 : Entry := ⟨((378,570,171),(-570,405,-90),(-171,-90,678)),0,3,2⟩
/-- Rotation entry 470 in the panel certificates modulo 47. -/
def e47_470 : Entry := ⟨((162,165,-666),(234,630,213),(645,-270,90)),0,3,13⟩
/-- Rotation entry 471 in the panel certificates modulo 47. -/
def e47_471 : Entry := ⟨((678,90,171),(-171,570,378),(-90,-405,570)),0,3,15⟩
/-- Rotation entry 472 in the panel certificates modulo 47. -/
def e47_472 : Entry := ⟨((354,315,-522),(-603,270,-246),(90,570,405)),0,3,19⟩
/-- Rotation entry 473 in the panel certificates modulo 47. -/
def e47_473 : Entry := ⟨((678,-90,171),(-171,-570,378),(90,-405,-570)),0,3,20⟩
/-- Rotation entry 474 in the panel certificates modulo 47. -/
def e47_474 : Entry := ⟨((-18,270,-651),(90,-645,-270),(699,90,18)),0,3,22⟩
/-- Rotation entry 475 in the panel certificates modulo 47. -/
def e47_475 : Entry := ⟨((405,-270,510),(-402,315,486),(414,570,-27)),0,3,23⟩
/-- Rotation entry 476 in the panel certificates modulo 47. -/
def e47_476 : Entry := ⟨((603,-90,-354),(-246,405,-522),(-270,-570,-315)),0,3,26⟩
/-- Rotation entry 477 in the panel certificates modulo 47. -/
def e47_477 : Entry := ⟨((693,30,126),(-30,-630,315),(126,-315,-618)),0,3,37⟩
/-- Rotation entry 478 in the panel certificates modulo 47. -/
def e47_478 : Entry := ⟨((486,510,27),(-315,270,570),(-402,405,-414)),0,3,44⟩
/-- Rotation entry 479 in the panel certificates modulo 47. -/
def e47_479 : Entry := ⟨((570,-414,27),(-315,-402,486),(270,405,510)),0,6,17⟩
/-- Rotation entry 480 in the panel certificates modulo 47. -/
def e47_480 : Entry := ⟨((630,-165,270),(-165,342,594),(270,594,-267)),0,6,35⟩
/-- Rotation entry 481 in the panel certificates modulo 47. -/
def e47_481 : Entry := ⟨((-564,0,-423),(0,705,0),(423,0,-564)),0,3,0⟩
/-- Rotation entry 482 in the panel certificates modulo 47. -/
def e47_482 : Entry := ⟨((-470,235,-470),(-470,94,517),(-235,-658,-94)),1,5,0⟩
/-- Rotation entry 483 in the panel certificates modulo 47. -/
def e47_483 : Entry := ⟨((-517,-94,-470),(470,-235,-470),(-94,-658,235)),2,4,0⟩
/-- Rotation entry 484 in the panel certificates modulo 47. -/
def e47_484 : Entry := ⟨((-470,470,235),(235,-94,658),(-470,-517,94)),3,5,0⟩
/-- Rotation entry 485 in the panel certificates modulo 47. -/
def e47_485 : Entry := ⟨((-405,90,-570),(510,-270,-405),(-270,-645,90)),0,0,5⟩
/-- Rotation entry 486 in the panel certificates modulo 47. -/
def e47_486 : Entry := ⟨((-570,-90,-405),(405,-270,-510),(90,645,-270)),0,0,6⟩
/-- Rotation entry 487 in the panel certificates modulo 47. -/
def e47_487 : Entry := ⟨((-270,-90,-645),(-510,-405,270),(-405,570,90)),0,0,8⟩
/-- Rotation entry 488 in the panel certificates modulo 47. -/
def e47_488 : Entry := ⟨((-405,570,-90),(510,405,270),(270,90,-645)),0,0,9⟩
/-- Rotation entry 489 in the panel certificates modulo 47. -/
def e47_489 : Entry := ⟨((-510,-270,405),(270,-645,-90),(-405,-90,-570)),0,0,10⟩
/-- Rotation entry 490 in the panel certificates modulo 47. -/
def e47_490 : Entry := ⟨((-630,30,315),(-165,-630,-270),(-270,315,-570)),0,0,25⟩
/-- Rotation entry 491 in the panel certificates modulo 47. -/
def e47_491 : Entry := ⟨((-630,270,165),(30,-315,630),(315,570,270)),0,0,34⟩
/-- Rotation entry 492 in the panel certificates modulo 47. -/
def e47_492 : Entry := ⟨((-570,270,-315),(315,630,-30),(270,-165,-630)),0,0,36⟩
/-- Rotation entry 493 in the panel certificates modulo 47. -/
def e47_493 : Entry := ⟨((-270,165,-630),(570,-270,-315),(-315,-630,-30)),0,0,38⟩
/-- Rotation entry 494 in the panel certificates modulo 47. -/
def e47_494 : Entry := ⟨((-315,570,-270),(630,270,-165),(-30,-315,-630)),0,0,41⟩
/-- Rotation entry 495 in the panel certificates modulo 47. -/
def e47_495 : Entry := ⟨((-570,-270,-315),(270,165,-630),(-315,630,30)),0,0,43⟩
/-- Rotation entry 496 in the panel certificates modulo 47. -/
def e47_496 : Entry := ⟨((-165,630,-270),(270,315,570),(-630,-30,315)),0,0,46⟩
/-- Rotation entry 497 in the panel certificates modulo 47. -/
def e47_497 : Entry := ⟨((-305,-260,-580),(-140,655,-220),(-620,-20,335)),2,0,24⟩
/-- Rotation entry 498 in the panel certificates modulo 47. -/
def e47_498 : Entry := ⟨((-295,-160,-620),(20,680,-185),(-640,95,280)),2,0,31⟩
/-- Rotation entry 499 in the panel certificates modulo 47. -/
def e47_499 : Entry := ⟨((-500,400,-295),(455,200,-500),(-200,-545,-400)),2,0,32⟩
/-- Rotation entry 500 in the panel certificates modulo 47. -/
def e47_500 : Entry := ⟨((-260,-20,-655),(305,620,-140),(-580,335,220)),2,0,33⟩
/-- Rotation entry 501 in the panel certificates modulo 47. -/
def e47_501 : Entry := ⟨((-665,220,80),(220,505,440),(-80,-440,545)),2,0,39⟩
/-- Rotation entry 502 in the panel certificates modulo 47. -/
def e47_502 : Entry := ⟨((-95,640,-280),(160,295,620),(-680,-20,185)),2,0,42⟩
/-- Rotation entry 503 in the panel certificates modulo 47. -/
def e47_503 : Entry := ⟨((-378,570,171),(570,405,-90),(171,-90,678)),0,2,7⟩
/-- Rotation entry 504 in the panel certificates modulo 47. -/
def e47_504 : Entry := ⟨((-678,-90,171),(171,-570,378),(-90,-405,-570)),0,2,13⟩
/-- Rotation entry 505 in the panel certificates modulo 47. -/
def e47_505 : Entry := ⟨((-354,315,-522),(603,270,-246),(-90,570,405)),0,2,14⟩
/-- Rotation entry 506 in the panel certificates modulo 47. -/
def e47_506 : Entry := ⟨((-678,90,171),(171,570,378),(90,-405,570)),0,2,18⟩
/-- Rotation entry 507 in the panel certificates modulo 47. -/
def e47_507 : Entry := ⟨((-162,165,-666),(-234,630,213),(-645,-270,90)),0,2,20⟩
/-- Rotation entry 508 in the panel certificates modulo 47. -/
def e47_508 : Entry := ⟨((-405,-270,510),(402,315,486),(-414,570,-27)),0,2,22⟩
/-- Rotation entry 509 in the panel certificates modulo 47. -/
def e47_509 : Entry := ⟨((18,270,-651),(-90,-645,-270),(-699,90,18)),0,2,23⟩
/-- Rotation entry 510 in the panel certificates modulo 47. -/
def e47_510 : Entry := ⟨((-603,-90,-354),(246,405,-522),(270,-570,-315)),0,2,27⟩
/-- Rotation entry 511 in the panel certificates modulo 47. -/
def e47_511 : Entry := ⟨((-486,510,27),(315,270,570),(402,405,-414)),0,2,37⟩
/-- Rotation entry 512 in the panel certificates modulo 47. -/
def e47_512 : Entry := ⟨((-693,30,126),(30,-630,315),(-126,-315,-618)),0,2,44⟩
/-- Rotation entry 513 in the panel certificates modulo 47. -/
def e47_513 : Entry := ⟨((-570,-414,27),(315,-402,486),(-270,405,510)),0,6,16⟩
/-- Rotation entry 514 in the panel certificates modulo 47. -/
def e47_514 : Entry := ⟨((-630,-165,270),(165,342,594),(-270,594,-267)),0,6,30⟩
/-- Rotation entry 515 in the panel certificates modulo 47. -/
def e47_515 : Entry := ⟨((-220,-655,-140),(-580,260,-305),(-335,-20,620)),2,0,18⟩
/-- Rotation entry 516 in the panel certificates modulo 47. -/
def e47_516 : Entry := ⟨((-305,-140,620),(580,220,335),(260,-655,-20)),2,0,38⟩
/-- Rotation entry 517 in the panel certificates modulo 47. -/
def e47_517 : Entry := ⟨((-80,-440,545),(-220,-505,-440),(665,-220,-80)),2,0,39⟩
/-- Rotation entry 518 in the panel certificates modulo 47. -/
def e47_518 : Entry := ⟨((558,315,294),(315,30,-630),(294,-630,117)),0,2,42⟩
/-- Rotation entry 519 in the panel certificates modulo 47. -/
def e47_519 : Entry := ⟨((666,-90,213),(162,645,-234),(-165,270,630)),0,2,45⟩
/-- Rotation entry 520 in the panel certificates modulo 47. -/
def e47_520 : Entry := ⟨((699,18,90),(18,651,-270),(90,-270,-645)),0,4,7⟩
/-- Rotation entry 521 in the panel certificates modulo 47. -/
def e47_521 : Entry := ⟨((640,-295,20),(95,160,-680),(-280,-620,-185)),4,0,20⟩
/-- Rotation entry 522 in the panel certificates modulo 47. -/
def e47_522 : Entry := ⟨((486,-402,-315),(-27,414,-570),(510,405,270)),0,1,9⟩
/-- Rotation entry 523 in the panel certificates modulo 47. -/
def e47_523 : Entry := ⟨((315,-270,-570),(-354,-603,90),(522,-246,405)),0,4,44⟩
/-- Rotation entry 524 in the panel certificates modulo 47. -/
def e47_524 : Entry := ⟨((-470,-235,470),(-94,658,235),(517,-94,470)),4,1,0⟩
/-- Rotation entry 525 in the panel certificates modulo 47. -/
def e47_525 : Entry := ⟨((405,-270,510),(-270,462,459),(-510,-459,162)),0,6,23⟩
/-- Rotation entry 526 in the panel certificates modulo 47. -/
def e47_526 : Entry := ⟨((305,-580,-260),(-140,220,-655),(620,335,-20)),2,0,3⟩
/-- Rotation entry 527 in the panel certificates modulo 47. -/
def e47_527 : Entry := ⟨((620,-280,-185),(295,640,20),(160,-95,680)),2,0,4⟩
/-- Rotation entry 528 in the panel certificates modulo 47. -/
def e47_528 : Entry := ⟨((455,-460,280),(140,455,520),(520,280,-385)),2,0,6⟩
/-- Rotation entry 529 in the panel certificates modulo 47. -/
def e47_529 : Entry := ⟨((-25,80,700),(580,400,-25),(400,-575,80)),2,0,14⟩
/-- Rotation entry 530 in the panel certificates modulo 47. -/
def e47_530 : Entry := ⟨((-335,-20,620),(-580,260,-305),(-220,-655,-140)),2,0,18⟩
/-- Rotation entry 531 in the panel certificates modulo 47. -/
def e47_531 : Entry := ⟨((400,-545,200),(295,400,500),(500,200,-455)),2,0,47⟩
/-- Rotation entry 532 in the panel certificates modulo 47. -/
def e47_532 : Entry := ⟨((80,25,700),(-400,580,25),(575,400,-80)),4,0,6⟩
/-- Rotation entry 533 in the panel certificates modulo 47. -/
def e47_533 : Entry := ⟨((-580,-335,220),(-260,20,-655),(305,-620,-140)),4,0,42⟩
/-- Rotation entry 534 in the panel certificates modulo 47. -/
def e47_534 : Entry := ⟨((165,-630,270),(594,270,267),(342,-165,-594)),0,2,46⟩
/-- Rotation entry 535 in the panel certificates modulo 47. -/
def e47_535 : Entry := ⟨((510,-270,-405),(-486,-315,-402),(27,-570,414)),0,3,5⟩
/-- Rotation entry 536 in the panel certificates modulo 47. -/
def e47_536 : Entry := ⟨((651,-270,-18),(270,645,90),(-18,-90,699)),0,3,11⟩
/-- Rotation entry 537 in the panel certificates modulo 47. -/
def e47_537 : Entry := ⟨((267,-270,594),(-594,165,342),(-270,-630,-165)),0,3,42⟩
/-- Rotation entry 538 in the panel certificates modulo 47. -/
def e47_538 : Entry := ⟨((405,-90,570),(-246,603,270),(522,354,-315)),0,4,5⟩
/-- Rotation entry 539 in the panel certificates modulo 47. -/
def e47_539 : Entry := ⟨((-462,-459,270),(-270,510,405),(459,-162,510)),0,4,18⟩
/-- Rotation entry 540 in the panel certificates modulo 47. -/
def e47_540 : Entry := ⟨((315,30,630),(-126,693,30),(-618,-126,315)),0,4,32⟩
/-- Rotation entry 541 in the panel certificates modulo 47. -/
def e47_541 : Entry := ⟨((270,-651,18),(90,18,-699),(-645,-270,-90)),0,6,18⟩
/-- Rotation entry 542 in the panel certificates modulo 47. -/
def e47_542 : Entry := ⟨((172,-335,596),(-680,-20,185),(71,620,328)),2,2,42⟩
/-- Rotation entry 543 in the panel certificates modulo 47. -/
def e47_543 : Entry := ⟨((460,-455,-280),(-497,-500,-4),(196,-200,647)),2,3,19⟩
/-- Rotation entry 544 in the panel certificates modulo 47. -/
def e47_544 : Entry := ⟨((-556,20,433),(-400,-295,-500),(167,-640,244)),2,3,30⟩
/-- Rotation entry 545 in the panel certificates modulo 47. -/
def e47_545 : Entry := ⟨((-455,-536,-52),(-140,52,689),(520,-455,140)),2,6,5⟩
/-- Rotation entry 546 in the panel certificates modulo 47. -/
def e47_546 : Entry := ⟨((-220,263,616),(-655,-220,-140),(140,-616,313)),2,6,11⟩
/-- Rotation entry 547 in the panel certificates modulo 47. -/
def e47_547 : Entry := ⟨((545,-400,-200),(-440,-536,-127),(80,-223,664)),2,6,30⟩
/-- Rotation entry 548 in the panel certificates modulo 47. -/
def e47_548 : Entry := ⟨((601,-160,332),(-20,620,335),(-368,-295,524)),4,3,9⟩
/-- Rotation entry 549 in the panel certificates modulo 47. -/
def e47_549 : Entry := ⟨((49,-700,68),(-668,-25,224),(-220,-80,-665)),4,3,44⟩
/-- Rotation entry 550 in the panel certificates modulo 47. -/
def e47_550 : Entry := ⟨((160,95,680),(319,608,-160),(608,-344,-95)),4,4,11⟩
/-- Rotation entry 551 in the panel certificates modulo 47. -/
def e47_551 : Entry := ⟨((-308,-556,305),(-280,-185,-620),(569,-392,-140)),4,4,14⟩
/-- Rotation entry 552 in the panel certificates modulo 47. -/
def e47_552 : Entry := ⟨((80,-575,400),(-545,-304,-328),(440,-272,-479)),4,6,12⟩
/-- Rotation entry 553 in the panel certificates modulo 47. -/
def e47_553 : Entry := ⟨((-80,25,700),(400,580,25),(-575,400,-80)),1,0,3⟩
/-- Rotation entry 554 in the panel certificates modulo 47. -/
def e47_554 : Entry := ⟨((580,-335,220),(260,20,-655),(-305,-620,-140)),1,0,39⟩
/-- Rotation entry 555 in the panel certificates modulo 47. -/
def e47_555 : Entry := ⟨((-455,-460,280),(-140,455,520),(-520,280,-385)),3,0,3⟩
/-- Rotation entry 556 in the panel certificates modulo 47. -/
def e47_556 : Entry := ⟨((-620,-280,-185),(-295,640,20),(-160,-95,680)),3,0,5⟩
/-- Rotation entry 557 in the panel certificates modulo 47. -/
def e47_557 : Entry := ⟨((-305,-580,-260),(140,220,-655),(-620,335,-20)),3,0,6⟩
/-- Rotation entry 558 in the panel certificates modulo 47. -/
def e47_558 : Entry := ⟨((335,-20,620),(580,260,-305),(220,-655,-140)),3,0,15⟩
/-- Rotation entry 559 in the panel certificates modulo 47. -/
def e47_559 : Entry := ⟨((25,80,700),(-580,400,-25),(-400,-575,80)),3,0,19⟩
/-- Rotation entry 560 in the panel certificates modulo 47. -/
def e47_560 : Entry := ⟨((-400,-545,200),(-295,400,500),(-500,200,-455)),3,0,46⟩
/-- Rotation entry 561 in the panel certificates modulo 47. -/
def e47_561 : Entry := ⟨((-405,-90,570),(246,603,270),(-522,354,-315)),0,1,4⟩
/-- Rotation entry 562 in the panel certificates modulo 47. -/
def e47_562 : Entry := ⟨((462,-459,270),(270,510,405),(-459,-162,510)),0,1,15⟩
/-- Rotation entry 563 in the panel certificates modulo 47. -/
def e47_563 : Entry := ⟨((-315,30,630),(126,693,30),(618,-126,315)),0,1,33⟩
/-- Rotation entry 564 in the panel certificates modulo 47. -/
def e47_564 : Entry := ⟨((-510,-270,-405),(486,-315,-402),(-27,-570,414)),0,2,4⟩
/-- Rotation entry 565 in the panel certificates modulo 47. -/
def e47_565 : Entry := ⟨((-651,-270,-18),(-270,645,90),(18,-90,699)),0,2,10⟩
/-- Rotation entry 566 in the panel certificates modulo 47. -/
def e47_566 : Entry := ⟨((-267,-270,594),(594,165,342),(270,-630,-165)),0,2,39⟩
/-- Rotation entry 567 in the panel certificates modulo 47. -/
def e47_567 : Entry := ⟨((-165,-630,270),(-594,270,267),(-342,-165,-594)),0,3,47⟩
/-- Rotation entry 568 in the panel certificates modulo 47. -/
def e47_568 : Entry := ⟨((-270,-651,18),(-90,18,-699),(645,-270,-90)),0,6,15⟩
/-- Rotation entry 569 in the panel certificates modulo 47. -/
def e47_569 : Entry := ⟨((-405,-270,510),(270,462,459),(510,-459,162)),0,6,22⟩
/-- Rotation entry 570 in the panel certificates modulo 47. -/
def e47_570 : Entry := ⟨((-160,95,680),(-319,608,-160),(-608,-344,-95)),1,1,10⟩
/-- Rotation entry 571 in the panel certificates modulo 47. -/
def e47_571 : Entry := ⟨((308,-556,305),(280,-185,-620),(-569,-392,-140)),1,1,19⟩
/-- Rotation entry 572 in the panel certificates modulo 47. -/
def e47_572 : Entry := ⟨((-601,-160,332),(20,620,335),(368,-295,524)),1,2,12⟩
/-- Rotation entry 573 in the panel certificates modulo 47. -/
def e47_573 : Entry := ⟨((-80,-575,400),(545,-304,-328),(-440,-272,-479)),1,6,9⟩
/-- Rotation entry 574 in the panel certificates modulo 47. -/
def e47_574 : Entry := ⟨((-460,-455,-280),(497,-500,-4),(-196,-200,647)),3,2,14⟩
/-- Rotation entry 575 in the panel certificates modulo 47. -/
def e47_575 : Entry := ⟨((556,20,433),(400,-295,-500),(-167,-640,244)),3,2,35⟩
/-- Rotation entry 576 in the panel certificates modulo 47. -/
def e47_576 : Entry := ⟨((-172,-335,596),(680,-20,185),(-71,620,328)),3,3,39⟩
/-- Rotation entry 577 in the panel certificates modulo 47. -/
def e47_577 : Entry := ⟨((455,-536,-52),(140,52,689),(-520,-455,140)),3,6,4⟩
/-- Rotation entry 578 in the panel certificates modulo 47. -/
def e47_578 : Entry := ⟨((220,263,616),(655,-220,-140),(-140,-616,313)),3,6,10⟩
/-- Rotation entry 579 in the panel certificates modulo 47. -/
def e47_579 : Entry := ⟨((-545,-400,-200),(440,-536,-127),(-80,-223,664)),3,6,35⟩
/-- Rotation entry 580 in the panel certificates modulo 47. -/
def e47_580 : Entry := ⟨((470,-235,470),(94,658,235),(-517,-94,470)),1,4,0⟩
/-- Rotation entry 581 in the panel certificates modulo 47. -/
def e47_581 : Entry := ⟨((-640,-295,20),(-95,160,-680),(280,-620,-185)),1,0,13⟩
/-- Rotation entry 582 in the panel certificates modulo 47. -/
def e47_582 : Entry := ⟨((-486,-402,-315),(27,414,-570),(-510,405,270)),0,4,12⟩
/-- Rotation entry 583 in the panel certificates modulo 47. -/
def e47_583 : Entry := ⟨((220,-655,-140),(580,260,-305),(335,-20,620)),3,0,15⟩
/-- Rotation entry 584 in the panel certificates modulo 47. -/
def e47_584 : Entry := ⟨((80,-440,545),(220,-505,-440),(-665,-220,-80)),3,0,42⟩
/-- Rotation entry 585 in the panel certificates modulo 47. -/
def e47_585 : Entry := ⟨((305,-140,620),(-580,220,335),(-260,-655,-20)),3,0,43⟩
/-- Rotation entry 586 in the panel certificates modulo 47. -/
def e47_586 : Entry := ⟨((-699,18,90),(-18,651,-270),(-90,-270,-645)),0,1,2⟩
/-- Rotation entry 587 in the panel certificates modulo 47. -/
def e47_587 : Entry := ⟨((-666,-213,-90),(-165,630,-270),(162,-234,-645)),0,1,46⟩
/-- Rotation entry 588 in the panel certificates modulo 47. -/
def e47_588 : Entry := ⟨((-558,315,294),(-315,30,-630),(-294,-630,117)),0,3,39⟩
/-- Rotation entry 589 in the panel certificates modulo 47. -/
def e47_589 : Entry := ⟨((0,705,0),(-564,0,-423),(-423,0,564)),0,3,0⟩
/-- Rotation entry 590 in the panel certificates modulo 47. -/
def e47_590 : Entry := ⟨((235,470,470),(-94,517,-470),(658,-94,-235)),4,4,0⟩
/-- Rotation entry 591 in the panel certificates modulo 47. -/
def e47_591 : Entry := ⟨((-400,80,575),(-580,-25,-400),(25,700,-80)),1,0,15⟩
/-- Rotation entry 592 in the panel certificates modulo 47. -/
def e47_592 : Entry := ⟨((-655,260,20),(-220,-580,335),(140,305,620)),1,0,27⟩
/-- Rotation entry 593 in the panel certificates modulo 47. -/
def e47_593 : Entry := ⟨((-335,580,220),(20,260,-655),(620,305,140)),1,0,40⟩
/-- Rotation entry 594 in the panel certificates modulo 47. -/
def e47_594 : Entry := ⟨((200,500,455),(545,-400,200),(400,295,-500)),1,0,44⟩
/-- Rotation entry 595 in the panel certificates modulo 47. -/
def e47_595 : Entry := ⟨((570,90,405),(378,171,-570),(-171,678,90)),0,4,6⟩
/-- Rotation entry 596 in the panel certificates modulo 47. -/
def e47_596 : Entry := ⟨((90,405,570),(354,-522,315),(-603,-246,270)),0,4,13⟩
/-- Rotation entry 597 in the panel certificates modulo 47. -/
def e47_597 : Entry := ⟨((-162,666,165),(-645,-90,-270),(-234,-213,630)),0,4,16⟩
/-- Rotation entry 598 in the panel certificates modulo 47. -/
def e47_598 : Entry := ⟨((-171,378,570),(-678,-171,-90),(90,-570,405)),0,4,17⟩
/-- Rotation entry 599 in the panel certificates modulo 47. -/
def e47_599 : Entry := ⟨((18,651,270),(-699,-18,90),(-90,270,-645)),0,4,24⟩
/-- Rotation entry 600 in the panel certificates modulo 47. -/
def e47_600 : Entry := ⟨((165,630,270),(-666,213,-90),(162,234,-645)),0,4,25⟩
/-- Rotation entry 601 in the panel certificates modulo 47. -/
def e47_601 : Entry := ⟨((117,294,630),(-294,-558,315),(-630,315,-30)),0,4,26⟩
/-- Rotation entry 602 in the panel certificates modulo 47. -/
def e47_602 : Entry := ⟨((267,594,270),(-594,342,-165),(270,165,-630)),0,4,43⟩
/-- Rotation entry 603 in the panel certificates modulo 47. -/
def e47_603 : Entry := ⟨((165,630,-270),(666,-213,-90),(162,234,645)),0,4,47⟩
/-- Rotation entry 604 in the panel certificates modulo 47. -/
def e47_604 : Entry := ⟨((94,235,658),(517,-470,94),(470,470,-235)),1,3,0⟩
/-- Rotation entry 605 in the panel certificates modulo 47. -/
def e47_605 : Entry := ⟨((414,-405,402),(27,510,486),(570,270,-315)),0,2,29⟩
/-- Rotation entry 606 in the panel certificates modulo 47. -/
def e47_606 : Entry := ⟨((0,705,0),(564,0,-423),(423,0,564)),0,2,0⟩
/-- Rotation entry 607 in the panel certificates modulo 47. -/
def e47_607 : Entry := ⟨((-235,470,470),(94,517,-470),(-658,-94,-235)),1,1,0⟩
/-- Rotation entry 608 in the panel certificates modulo 47. -/
def e47_608 : Entry := ⟨((90,-270,645),(570,405,90),(-405,510,270)),0,0,24⟩
/-- Rotation entry 609 in the panel certificates modulo 47. -/
def e47_609 : Entry := ⟨((400,80,575),(580,-25,-400),(-25,700,-80)),4,0,18⟩
/-- Rotation entry 610 in the panel certificates modulo 47. -/
def e47_610 : Entry := ⟨((655,260,20),(220,-580,335),(-140,305,620)),4,0,26⟩
/-- Rotation entry 611 in the panel certificates modulo 47. -/
def e47_611 : Entry := ⟨((-200,500,455),(-545,-400,200),(-400,295,-500)),4,0,37⟩
/-- Rotation entry 612 in the panel certificates modulo 47. -/
def e47_612 : Entry := ⟨((335,580,220),(-20,260,-655),(-620,305,140)),4,0,41⟩
/-- Rotation entry 613 in the panel certificates modulo 47. -/
def e47_613 : Entry := ⟨((-570,90,405),(-378,171,-570),(171,678,90)),0,1,3⟩
/-- Rotation entry 614 in the panel certificates modulo 47. -/
def e47_614 : Entry := ⟨((171,378,570),(678,-171,-90),(-90,-570,405)),0,1,16⟩
/-- Rotation entry 615 in the panel certificates modulo 47. -/
def e47_615 : Entry := ⟨((162,666,165),(645,-90,-270),(234,-213,630)),0,1,17⟩
/-- Rotation entry 616 in the panel certificates modulo 47. -/
def e47_616 : Entry := ⟨((-90,405,570),(-354,-522,315),(603,-246,270)),0,1,20⟩
/-- Rotation entry 617 in the panel certificates modulo 47. -/
def e47_617 : Entry := ⟨((-18,651,270),(699,-18,90),(90,270,-645)),0,1,21⟩
/-- Rotation entry 618 in the panel certificates modulo 47. -/
def e47_618 : Entry := ⟨((-117,294,630),(294,-558,315),(630,315,-30)),0,1,27⟩
/-- Rotation entry 619 in the panel certificates modulo 47. -/
def e47_619 : Entry := ⟨((-165,630,270),(666,213,-90),(-162,234,-645)),0,1,28⟩
/-- Rotation entry 620 in the panel certificates modulo 47. -/
def e47_620 : Entry := ⟨((-267,594,270),(594,342,-165),(-270,165,-630)),0,1,38⟩
/-- Rotation entry 621 in the panel certificates modulo 47. -/
def e47_621 : Entry := ⟨((-165,630,-270),(-666,-213,-90),(-162,234,645)),0,1,46⟩
/-- Rotation entry 622 in the panel certificates modulo 47. -/
def e47_622 : Entry := ⟨((-94,235,658),(-517,-470,94),(-470,470,-235)),4,2,0⟩
/-- Rotation entry 623 in the panel certificates modulo 47. -/
def e47_623 : Entry := ⟨((-414,-405,402),(-27,510,486),(-570,270,-315)),0,3,36⟩
/-- Rotation entry 624 in the panel certificates modulo 47. -/
def e47_624 : Entry := ⟨((0,705,0),(0,0,705),(705,0,0)),0,0,0⟩
/-- Rotation entry 625 in the panel certificates modulo 47. -/
def e47_625 : Entry := ⟨((0,0,705),(0,705,0),(705,0,0)),0,0,0⟩
/-- Rotation entry 626 in the panel certificates modulo 47. -/
def e47_626 : Entry := ⟨((235,-470,-470),(-470,235,-470),(-470,-470,235)),1,0,0⟩
/-- Rotation entry 627 in the panel certificates modulo 47. -/
def e47_627 : Entry := ⟨((470,470,235),(-470,235,470),(235,-470,470)),2,0,0⟩
/-- Rotation entry 628 in the panel certificates modulo 47. -/
def e47_628 : Entry := ⟨((470,235,470),(-470,470,235),(235,470,-470)),3,0,0⟩
/-- Rotation entry 629 in the panel certificates modulo 47. -/
def e47_629 : Entry := ⟨((470,235,-470),(-235,-470,-470),(-470,470,-235)),4,0,0⟩
/-- Rotation entry 630 in the panel certificates modulo 47. -/
def e47_630 : Entry := ⟨((0,0,-705),(423,564,0),(564,-423,0)),0,1,0⟩
/-- Rotation entry 631 in the panel certificates modulo 47. -/
def e47_631 : Entry := ⟨((0,-705,0),(423,0,564),(564,0,-423)),0,2,0⟩
/-- Rotation entry 632 in the panel certificates modulo 47. -/
def e47_632 : Entry := ⟨((705,0,0),(0,-564,423),(0,-423,-564)),0,5,0⟩
/-- Rotation entry 633 in the panel certificates modulo 47. -/
def e47_633 : Entry := ⟨((705,0,0),(0,423,-564),(0,-564,-423)),0,6,0⟩
/-- Rotation entry 634 in the panel certificates modulo 47. -/
def e47_634 : Entry := ⟨((235,-470,470),(-658,-235,94),(94,-470,-517)),2,3,0⟩
/-- Rotation entry 635 in the panel certificates modulo 47. -/
def e47_635 : Entry := ⟨((235,470,-470),(-658,94,-235),(94,-517,-470)),3,4,0⟩
/-- Rotation entry 636 in the panel certificates modulo 47. -/
def e47_636 : Entry := ⟨((94,470,-517),(235,470,470),(658,-235,-94)),4,3,0⟩
/-- Rotation entry 637 in the panel certificates modulo 47. -/
def e47_637 : Entry := ⟨((94,-517,470),(235,470,470),(658,-94,-235)),4,4,0⟩
/-- Rotation entry 638 in the panel certificates modulo 47. -/
def e47_638 : Entry := ⟨((270,-90,-645),(-405,-570,-90),(510,-405,270)),0,0,1⟩
/-- Rotation entry 639 in the panel certificates modulo 47. -/
def e47_639 : Entry := ⟨((270,-645,90),(-405,-90,570),(-510,-270,-405)),0,0,4⟩
/-- Rotation entry 640 in the panel certificates modulo 47. -/
def e47_640 : Entry := ⟨((510,-270,-405),(-270,-645,90),(-405,90,-570)),0,0,5⟩
/-- Rotation entry 641 in the panel certificates modulo 47. -/
def e47_641 : Entry := ⟨((405,-270,-510),(90,645,-270),(570,90,405)),0,0,6⟩
/-- Rotation entry 642 in the panel certificates modulo 47. -/
def e47_642 : Entry := ⟨((90,-270,-645),(-570,-405,90),(-405,510,-270)),0,0,7⟩
/-- Rotation entry 643 in the panel certificates modulo 47. -/
def e47_643 : Entry := ⟨((405,-570,-90),(-270,-90,-645),(510,405,-270)),0,0,8⟩
/-- Rotation entry 644 in the panel certificates modulo 47. -/
def e47_644 : Entry := ⟨((270,90,-645),(-405,570,-90),(-510,-405,-270)),0,0,9⟩
/-- Rotation entry 645 in the panel certificates modulo 47. -/
def e47_645 : Entry := ⟨((270,-645,-90),(405,90,570),(510,270,-405)),0,0,10⟩
/-- Rotation entry 646 in the panel certificates modulo 47. -/
def e47_646 : Entry := ⟨((405,-90,-570),(-270,-645,-90),(510,-270,405)),0,0,11⟩
/-- Rotation entry 647 in the panel certificates modulo 47. -/
def e47_647 : Entry := ⟨((510,-405,-270),(-270,90,-645),(-405,-570,90)),0,0,12⟩
/-- Rotation entry 648 in the panel certificates modulo 47. -/
def e47_648 : Entry := ⟨((270,510,-405),(90,405,570),(645,-270,90)),0,0,13⟩
/-- Rotation entry 649 in the panel certificates modulo 47. -/
def e47_649 : Entry := ⟨((90,405,-570),(270,510,405),(645,-270,-90)),0,0,15⟩
/-- Rotation entry 650 in the panel certificates modulo 47. -/
def e47_650 : Entry := ⟨((90,-570,405),(270,405,510),(645,-90,-270)),0,0,17⟩
/-- Rotation entry 651 in the panel certificates modulo 47. -/
def e47_651 : Entry := ⟨((270,-405,510),(90,570,405),(645,90,-270)),0,0,19⟩
/-- Rotation entry 652 in the panel certificates modulo 47. -/
def e47_652 : Entry := ⟨((90,-645,-270),(-570,90,-405),(-405,-270,510)),0,0,22⟩
/-- Rotation entry 653 in the panel certificates modulo 47. -/
def e47_653 : Entry := ⟨((405,-510,-270),(90,-270,645),(-570,-405,-90)),0,0,24⟩
/-- Rotation entry 654 in the panel certificates modulo 47. -/
def e47_654 : Entry := ⟨((630,315,-30),(-165,270,-630),(270,-570,-315)),0,0,27⟩
/-- Rotation entry 655 in the panel certificates modulo 47. -/
def e47_655 : Entry := ⟨((630,30,315),(-165,630,270),(-270,-315,570)),0,0,28⟩
/-- Rotation entry 656 in the panel certificates modulo 47. -/
def e47_656 : Entry := ⟨((315,-630,30),(-270,-165,-630),(570,270,-315)),0,0,29⟩
/-- Rotation entry 657 in the panel certificates modulo 47. -/
def e47_657 : Entry := ⟨((315,-270,570),(-30,630,315),(630,165,-270)),0,0,30⟩
/-- Rotation entry 658 in the panel certificates modulo 47. -/
def e47_658 : Entry := ⟨((630,270,165),(-30,-315,630),(315,-570,-270)),0,0,31⟩
/-- Rotation entry 659 in the panel certificates modulo 47. -/
def e47_659 : Entry := ⟨((570,315,270),(-315,30,630),(270,-630,165)),0,0,33⟩
/-- Rotation entry 660 in the panel certificates modulo 47. -/
def e47_660 : Entry := ⟨((315,270,-570),(-630,165,-270),(-30,-630,-315)),0,0,35⟩
/-- Rotation entry 661 in the panel certificates modulo 47. -/
def e47_661 : Entry := ⟨((270,-165,-630),(-315,-630,30),(570,-270,315)),0,0,36⟩
/-- Rotation entry 662 in the panel certificates modulo 47. -/
def e47_662 : Entry := ⟨((270,-630,-165),(-315,30,-630),(570,315,-270)),0,0,39⟩
/-- Rotation entry 663 in the panel certificates modulo 47. -/
def e47_663 : Entry := ⟨((315,570,-270),(-30,315,630),(630,-270,165)),0,0,40⟩
/-- Rotation entry 664 in the panel certificates modulo 47. -/
def e47_664 : Entry := ⟨((315,-570,270),(-630,-270,165),(-30,-315,-630)),0,0,41⟩
/-- Rotation entry 665 in the panel certificates modulo 47. -/
def e47_665 : Entry := ⟨((315,30,-630),(-270,-630,-165),(570,-315,270)),0,0,42⟩
/-- Rotation entry 666 in the panel certificates modulo 47. -/
def e47_666 : Entry := ⟨((570,270,315),(-315,630,30),(270,165,-630)),0,0,43⟩
/-- Rotation entry 667 in the panel certificates modulo 47. -/
def e47_667 : Entry := ⟨((630,165,270),(-30,630,-315),(315,-270,-570)),0,0,44⟩
/-- Rotation entry 668 in the panel certificates modulo 47. -/
def e47_668 : Entry := ⟨((630,315,30),(-165,270,630),(-270,570,-315)),0,0,45⟩
/-- Rotation entry 669 in the panel certificates modulo 47. -/
def e47_669 : Entry := ⟨((630,-30,315),(-165,-630,270),(270,-315,-570)),0,0,47⟩
/-- Rotation entry 670 in the panel certificates modulo 47. -/
def e47_670 : Entry := ⟨((305,-580,-260),(140,-220,655),(-620,-335,20)),2,0,3⟩
/-- Rotation entry 671 in the panel certificates modulo 47. -/
def e47_671 : Entry := ⟨((25,-80,-700),(580,400,-25),(400,-575,80)),2,0,14⟩
/-- Rotation entry 672 in the panel certificates modulo 47. -/
def e47_672 : Entry := ⟨((-95,-680,-160),(280,-185,620),(640,-20,-295)),2,0,16⟩
/-- Rotation entry 673 in the panel certificates modulo 47. -/
def e47_673 : Entry := ⟨((455,-520,-140),(-460,-280,-455),(-280,-385,520)),2,0,20⟩
/-- Rotation entry 674 in the panel certificates modulo 47. -/
def e47_674 : Entry := ⟨((520,385,-280),(-455,280,-460),(-140,520,455)),2,0,21⟩
/-- Rotation entry 675 in the panel certificates modulo 47. -/
def e47_675 : Entry := ⟨((655,-20,260),(-140,-620,305),(220,-335,-580)),2,0,25⟩
/-- Rotation entry 676 in the panel certificates modulo 47. -/
def e47_676 : Entry := ⟨((400,-200,545),(-295,500,400),(500,455,-200)),2,0,26⟩
/-- Rotation entry 677 in the panel certificates modulo 47. -/
def e47_677 : Entry := ⟨((620,305,-140),(20,260,655),(335,-580,220)),2,0,34⟩
/-- Rotation entry 678 in the panel certificates modulo 47. -/
def e47_678 : Entry := ⟨((260,-655,-20),(-580,-220,-335),(305,140,-620)),2,0,38⟩
/-- Rotation entry 679 in the panel certificates modulo 47. -/
def e47_679 : Entry := ⟨((520,-280,385),(-455,-460,280),(-140,455,520)),3,0,3⟩
/-- Rotation entry 680 in the panel certificates modulo 47. -/
def e47_680 : Entry := ⟨((455,-140,-520),(-460,-455,-280),(-280,520,-385)),3,0,14⟩
/-- Rotation entry 681 in the panel certificates modulo 47. -/
def e47_681 : Entry := ⟨((-95,-160,-680),(280,620,-185),(640,-295,-20)),3,0,18⟩
/-- Rotation entry 682 in the panel certificates modulo 47. -/
def e47_682 : Entry := ⟨((25,-700,-80),(580,-25,400),(400,80,-575)),3,0,20⟩
/-- Rotation entry 683 in the panel certificates modulo 47. -/
def e47_683 : Entry := ⟨((305,-260,-580),(140,655,-220),(-620,20,-335)),3,0,21⟩
/-- Rotation entry 684 in the panel certificates modulo 47. -/
def e47_684 : Entry := ⟨((260,-20,-655),(-580,-335,-220),(305,-620,140)),3,0,32⟩
/-- Rotation entry 685 in the panel certificates modulo 47. -/
def e47_685 : Entry := ⟨((620,-140,305),(20,655,260),(335,220,-580)),3,0,37⟩
/-- Rotation entry 686 in the panel certificates modulo 47. -/
def e47_686 : Entry := ⟨((400,545,-200),(-295,400,500),(500,-200,455)),3,0,46⟩
/-- Rotation entry 687 in the panel certificates modulo 47. -/
def e47_687 : Entry := ⟨((655,260,-20),(-140,305,-620),(220,-580,-335)),3,0,48⟩
/-- Rotation entry 688 in the panel certificates modulo 47. -/
def e47_688 : Entry := ⟨((171,90,-678),(-570,405,-90),(-378,-570,-171)),0,3,2⟩
/-- Rotation entry 689 in the panel certificates modulo 47. -/
def e47_689 : Entry := ⟨((270,-405,-510),(-459,-510,162),(-462,270,-459)),0,3,16⟩
/-- Rotation entry 690 in the panel certificates modulo 47. -/
def e47_690 : Entry := ⟨((414,570,-27),(405,-270,510),(402,-315,-486)),0,3,23⟩
/-- Rotation entry 691 in the panel certificates modulo 47. -/
def e47_691 : Entry := ⟨((630,-30,-315),(-117,630,-294),(294,315,558)),0,3,25⟩
/-- Rotation entry 692 in the panel certificates modulo 47. -/
def e47_692 : Entry := ⟨((603,-90,-354),(-270,-570,-315),(-246,405,-522)),0,3,26⟩
/-- Rotation entry 693 in the panel certificates modulo 47. -/
def e47_693 : Entry := ⟨((-213,-90,-666),(234,645,-162),(630,-270,-165)),0,3,34⟩
/-- Rotation entry 694 in the panel certificates modulo 47. -/
def e47_694 : Entry := ⟨((414,-27,570),(405,510,-270),(402,-486,-315)),0,4,2⟩
/-- Rotation entry 695 in the panel certificates modulo 47. -/
def e47_695 : Entry := ⟨((270,-510,-405),(-459,162,-510),(-462,-459,270)),0,4,18⟩
/-- Rotation entry 696 in the panel certificates modulo 47. -/
def e47_696 : Entry := ⟨((171,-678,90),(-570,-90,405),(-378,-171,-570)),0,4,23⟩
/-- Rotation entry 697 in the panel certificates modulo 47. -/
def e47_697 : Entry := ⟨((-213,-666,-90),(234,-162,645),(630,-165,-270)),0,4,37⟩
/-- Rotation entry 698 in the panel certificates modulo 47. -/
def e47_698 : Entry := ⟨((603,-354,-90),(-270,-315,-570),(-246,-522,405)),0,4,46⟩
/-- Rotation entry 699 in the panel certificates modulo 47. -/
def e47_699 : Entry := ⟨((630,-315,-30),(-117,-294,630),(294,558,315)),0,4,48⟩
/-- Rotation entry 700 in the panel certificates modulo 47. -/
def e47_700 : Entry := ⟨((470,-470,235),(-235,-470,-470),(-470,-235,470)),4,0,0⟩
/-- Rotation entry 701 in the panel certificates modulo 47. -/
def e47_701 : Entry := ⟨((0,-705,0),(-423,0,564),(-564,0,-423)),0,3,0⟩
/-- Rotation entry 702 in the panel certificates modulo 47. -/
def e47_702 : Entry := ⟨((0,0,-705),(-423,564,0),(-564,-423,0)),0,4,0⟩
/-- Rotation entry 703 in the panel certificates modulo 47. -/
def e47_703 : Entry := ⟨((-235,-470,-470),(470,-470,235),(470,235,-470)),4,0,0⟩
/-- Rotation entry 704 in the panel certificates modulo 47. -/
def e47_704 : Entry := ⟨((470,-94,517),(-235,-658,94),(470,-235,-470)),2,6,0⟩
/-- Rotation entry 705 in the panel certificates modulo 47. -/
def e47_705 : Entry := ⟨((-90,-270,-645),(570,-405,90),(405,510,-270)),0,0,2⟩
/-- Rotation entry 706 in the panel certificates modulo 47. -/
def e47_706 : Entry := ⟨((-405,-270,-510),(-90,645,-270),(570,-90,-405)),0,0,3⟩
/-- Rotation entry 707 in the panel certificates modulo 47. -/
def e47_707 : Entry := ⟨((405,-270,-510),(90,645,-270),(-570,-90,-405)),0,0,6⟩
/-- Rotation entry 708 in the panel certificates modulo 47. -/
def e47_708 : Entry := ⟨((-90,570,-405),(270,405,510),(645,-90,-270)),0,0,17⟩
/-- Rotation entry 709 in the panel certificates modulo 47. -/
def e47_709 : Entry := ⟨((570,90,-405),(405,-270,510),(90,645,270)),0,0,23⟩
/-- Rotation entry 710 in the panel certificates modulo 47. -/
def e47_710 : Entry := ⟨((165,270,-630),(-630,315,-30),(270,570,315)),0,0,26⟩
/-- Rotation entry 711 in the panel certificates modulo 47. -/
def e47_711 : Entry := ⟨((570,270,315),(315,-630,-30),(270,165,-630)),0,0,43⟩
/-- Rotation entry 712 in the panel certificates modulo 47. -/
def e47_712 : Entry := ⟨((335,20,-620),(-220,-655,-140),(-580,260,-305)),2,0,18⟩
/-- Rotation entry 713 in the panel certificates modulo 47. -/
def e47_713 : Entry := ⟨((-80,25,-700),(-400,-580,25),(575,-400,-80)),2,0,22⟩
/-- Rotation entry 714 in the panel certificates modulo 47. -/
def e47_714 : Entry := ⟨((185,20,-680),(-280,-640,-95),(-620,295,-160)),2,0,46⟩
/-- Rotation entry 715 in the panel certificates modulo 47. -/
def e47_715 : Entry := ⟨((545,80,-440),(440,-220,505),(80,665,220)),2,0,48⟩
/-- Rotation entry 716 in the panel certificates modulo 47. -/
def e47_716 : Entry := ⟨((280,-460,-455),(-520,-455,140),(385,-280,520)),3,0,4⟩
/-- Rotation entry 717 in the panel certificates modulo 47. -/
def e47_717 : Entry := ⟨((-220,-140,-655),(335,-620,20),(580,305,-260)),3,0,16⟩
/-- Rotation entry 718 in the panel certificates modulo 47. -/
def e47_718 : Entry := ⟨((680,-95,-160),(20,640,-295),(185,280,620)),3,0,22⟩
/-- Rotation entry 719 in the panel certificates modulo 47. -/
def e47_719 : Entry := ⟨((459,-510,-162),(462,270,459),(-270,-405,510)),0,3,14⟩
/-- Rotation entry 720 in the panel certificates modulo 47. -/
def e47_720 : Entry := ⟨((-117,630,-294),(-294,-315,-558),(630,-30,-315)),0,3,25⟩
/-- Rotation entry 721 in the panel certificates modulo 47. -/
def e47_721 : Entry := ⟨((294,-630,-117),(-558,-315,294),(-315,-30,-630)),0,3,32⟩
/-- Rotation entry 722 in the panel certificates modulo 47. -/
def e47_722 : Entry := ⟨((405,-402,-414),(-510,-486,-27),(-270,315,-570)),0,6,25⟩
/-- Rotation entry 723 in the panel certificates modulo 47. -/
def e47_723 : Entry := ⟨((405,246,522),(-90,-603,354),(570,-270,-315)),0,6,38⟩
/-- Rotation entry 724 in the panel certificates modulo 47. -/
def e47_724 : Entry := ⟨((524,335,-332),(-295,620,160),(368,20,601)),2,3,37⟩
/-- Rotation entry 725 in the panel certificates modulo 47. -/
def e47_725 : Entry := ⟨((423,0,-564),(564,0,423),(0,705,0)),0,3,0⟩
/-- Rotation entry 726 in the panel certificates modulo 47. -/
def e47_726 : Entry := ⟨((564,423,0),(423,-564,0),(0,0,-705)),0,4,0⟩
/-- Rotation entry 727 in the panel certificates modulo 47. -/
def e47_727 : Entry := ⟨((0,423,-564),(-705,0,0),(0,564,423)),0,6,0⟩
/-- Rotation entry 728 in the panel certificates modulo 47. -/
def e47_728 : Entry := ⟨((645,90,-270),(270,-405,510),(-90,-570,-405)),0,0,19⟩
/-- Rotation entry 729 in the panel certificates modulo 47. -/
def e47_729 : Entry := ⟨((630,165,-270),(-315,270,-570),(-30,630,315)),0,0,30⟩
/-- Rotation entry 730 in the panel certificates modulo 47. -/
def e47_730 : Entry := ⟨((315,-570,-270),(630,270,165),(30,315,-630)),0,0,31⟩
/-- Rotation entry 731 in the panel certificates modulo 47. -/
def e47_731 : Entry := ⟨((-315,-30,-630),(-570,315,270),(270,630,-165)),0,0,32⟩
/-- Rotation entry 732 in the panel certificates modulo 47. -/
def e47_732 : Entry := ⟨((-165,630,-270),(270,315,570),(630,30,-315)),0,0,46⟩
/-- Rotation entry 733 in the panel certificates modulo 47. -/
def e47_733 : Entry := ⟨((455,-460,280),(-520,-280,385),(-140,-455,-520)),2,0,6⟩
/-- Rotation entry 734 in the panel certificates modulo 47. -/
def e47_734 : Entry := ⟨((545,440,-80),(-80,220,665),(440,-505,220)),2,0,28⟩
/-- Rotation entry 735 in the panel certificates modulo 47. -/
def e47_735 : Entry := ⟨((295,-620,-160),(640,280,95),(20,185,-680)),2,0,37⟩
/-- Rotation entry 736 in the panel certificates modulo 47. -/
def e47_736 : Entry := ⟨((200,455,-500),(-400,500,295),(545,200,400)),2,0,41⟩
/-- Rotation entry 737 in the panel certificates modulo 47. -/
def e47_737 : Entry := ⟨((440,505,-220),(545,-440,80),(-80,-220,-665)),3,0,25⟩
/-- Rotation entry 738 in the panel certificates modulo 47. -/
def e47_738 : Entry := ⟨((699,-90,18),(18,270,651),(-90,-645,270)),0,3,6⟩
/-- Rotation entry 739 in the panel certificates modulo 47. -/
def e47_739 : Entry := ⟨((-342,165,-594),(165,-630,-270),(594,270,-267)),0,3,28⟩
/-- Rotation entry 740 in the panel certificates modulo 47. -/
def e47_740 : Entry := ⟨((315,630,30),(-618,315,-126),(126,-30,-693)),0,3,38⟩
/-- Rotation entry 741 in the panel certificates modulo 47. -/
def e47_741 : Entry := ⟨((-270,-645,90),(405,-90,570),(510,-270,-405)),0,0,5⟩
/-- Rotation entry 742 in the panel certificates modulo 47. -/
def e47_742 : Entry := ⟨((630,30,-315),(294,-315,558),(117,630,294)),0,3,46⟩
/-- Rotation entry 743 in the panel certificates modulo 47. -/
def e47_743 : Entry := ⟨((-235,-470,-470),(470,235,-470),(470,-470,235)),4,0,0⟩
/-- Rotation entry 744 in the panel certificates modulo 47. -/
def e47_744 : Entry := ⟨((470,517,-94),(-235,94,-658),(470,-470,-235)),3,5,0⟩
/-- Rotation entry 745 in the panel certificates modulo 47. -/
def e47_745 : Entry := ⟨((570,-405,90),(405,510,-270),(90,270,645)),0,0,2⟩
/-- Rotation entry 746 in the panel certificates modulo 47. -/
def e47_746 : Entry := ⟨((270,-645,-90),(-405,-90,-570),(510,270,-405)),0,0,10⟩
/-- Rotation entry 747 in the panel certificates modulo 47. -/
def e47_747 : Entry := ⟨((-90,-405,570),(270,510,405),(645,-270,-90)),0,0,15⟩
/-- Rotation entry 748 in the panel certificates modulo 47. -/
def e47_748 : Entry := ⟨((-405,-510,-270),(-90,-270,645),(570,-405,-90)),0,0,21⟩
/-- Rotation entry 749 in the panel certificates modulo 47. -/
def e47_749 : Entry := ⟨((-90,-645,-270),(570,90,-405),(405,-270,510)),0,0,23⟩
/-- Rotation entry 750 in the panel certificates modulo 47. -/
def e47_750 : Entry := ⟨((570,315,270),(315,-30,-630),(270,-630,165)),0,0,33⟩
/-- Rotation entry 751 in the panel certificates modulo 47. -/
def e47_751 : Entry := ⟨((165,-630,270),(-630,-30,315),(270,315,570)),0,0,46⟩
/-- Rotation entry 752 in the panel certificates modulo 47. -/
def e47_752 : Entry := ⟨((680,-160,-95),(20,-295,640),(185,620,280)),2,0,7⟩
/-- Rotation entry 753 in the panel certificates modulo 47. -/
def e47_753 : Entry := ⟨((280,-455,-460),(-520,140,-455),(385,520,-280)),2,0,9⟩
/-- Rotation entry 754 in the panel certificates modulo 47. -/
def e47_754 : Entry := ⟨((-220,-655,-140),(335,20,-620),(580,-260,305)),2,0,18⟩
/-- Rotation entry 755 in the panel certificates modulo 47. -/
def e47_755 : Entry := ⟨((-80,-700,25),(-400,25,-580),(575,-80,-400)),3,0,7⟩
/-- Rotation entry 756 in the panel certificates modulo 47. -/
def e47_756 : Entry := ⟨((335,-620,20),(-220,-140,-655),(-580,-305,260)),3,0,16⟩
/-- Rotation entry 757 in the panel certificates modulo 47. -/
def e47_757 : Entry := ⟨((545,-440,80),(440,505,-220),(80,220,665)),3,0,25⟩
/-- Rotation entry 758 in the panel certificates modulo 47. -/
def e47_758 : Entry := ⟨((185,-680,20),(-280,-95,-640),(-620,-160,295)),3,0,26⟩
/-- Rotation entry 759 in the panel certificates modulo 47. -/
def e47_759 : Entry := ⟨((459,-162,-510),(462,459,270),(-270,510,-405)),0,4,20⟩
/-- Rotation entry 760 in the panel certificates modulo 47. -/
def e47_760 : Entry := ⟨((315,30,630),(-618,-126,315),(126,-693,-30)),0,4,32⟩
/-- Rotation entry 761 in the panel certificates modulo 47. -/
def e47_761 : Entry := ⟨((294,-117,-630),(-558,294,-315),(-315,-630,-30)),0,4,38⟩
/-- Rotation entry 762 in the panel certificates modulo 47. -/
def e47_762 : Entry := ⟨((405,522,246),(-90,354,-603),(570,-315,-270)),0,5,32⟩
/-- Rotation entry 763 in the panel certificates modulo 47. -/
def e47_763 : Entry := ⟨((405,-414,-402),(-510,-27,-486),(-270,-570,315)),0,5,48⟩
/-- Rotation entry 764 in the panel certificates modulo 47. -/
def e47_764 : Entry := ⟨((524,-332,335),(-295,160,620),(368,601,20)),3,4,34⟩
/-- Rotation entry 765 in the panel certificates modulo 47. -/
def e47_765 : Entry := ⟨((423,-564,0),(564,423,0),(0,0,705)),0,4,0⟩
/-- Rotation entry 766 in the panel certificates modulo 47. -/
def e47_766 : Entry := ⟨((645,-270,90),(270,510,-405),(-90,-405,-570)),0,0,13⟩
/-- Rotation entry 767 in the panel certificates modulo 47. -/
def e47_767 : Entry := ⟨((630,-315,30),(294,558,-315),(117,294,630)),0,4,26⟩
/-- Rotation entry 768 in the panel certificates modulo 47. -/
def e47_768 : Entry := ⟨((0,-564,423),(-705,0,0),(0,423,564)),0,5,0⟩
/-- Rotation entry 769 in the panel certificates modulo 47. -/
def e47_769 : Entry := ⟨((-165,-270,630),(270,570,315),(630,-315,30)),0,0,26⟩
/-- Rotation entry 770 in the panel certificates modulo 47. -/
def e47_770 : Entry := ⟨((-315,-630,-30),(-570,270,315),(270,-165,630)),0,0,38⟩
/-- Rotation entry 771 in the panel certificates modulo 47. -/
def e47_771 : Entry := ⟨((630,-270,165),(-315,-570,270),(-30,315,630)),0,0,40⟩
/-- Rotation entry 772 in the panel certificates modulo 47. -/
def e47_772 : Entry := ⟨((315,-270,-570),(630,165,270),(30,-630,315)),0,0,44⟩
/-- Rotation entry 773 in the panel certificates modulo 47. -/
def e47_773 : Entry := ⟨((440,-220,505),(545,80,-440),(-80,-665,-220)),2,0,48⟩
/-- Rotation entry 774 in the panel certificates modulo 47. -/
def e47_774 : Entry := ⟨((455,280,-460),(-520,385,-280),(-140,-520,-455)),3,0,24⟩
/-- Rotation entry 775 in the panel certificates modulo 47. -/
def e47_775 : Entry := ⟨((295,-160,-620),(640,95,280),(20,-680,185)),3,0,34⟩
/-- Rotation entry 776 in the panel certificates modulo 47. -/
def e47_776 : Entry := ⟨((400,-295,-500),(-545,-400,-200),(-200,500,-455)),3,0,35⟩
/-- Rotation entry 777 in the panel certificates modulo 47. -/
def e47_777 : Entry := ⟨((545,-80,440),(-80,665,220),(440,220,-505)),3,0,45⟩
/-- Rotation entry 778 in the panel certificates modulo 47. -/
def e47_778 : Entry := ⟨((699,18,-90),(18,651,270),(-90,270,-645)),0,4,24⟩
/-- Rotation entry 779 in the panel certificates modulo 47. -/
def e47_779 : Entry := ⟨((-342,-594,165),(165,-270,-630),(594,-267,270)),0,4,45⟩
/-- Rotation entry 780 in the panel certificates modulo 47. -/
def e47_780 : Entry := ⟨((0,705,0),(0,0,705),(-705,0,0)),0,0,0⟩
/-- Rotation entry 781 in the panel certificates modulo 47. -/
def e47_781 : Entry := ⟨((0,0,705),(0,705,0),(-705,0,0)),0,0,0⟩
/-- Rotation entry 782 in the panel certificates modulo 47. -/
def e47_782 : Entry := ⟨((-470,235,-470),(235,-470,-470),(470,470,-235)),1,0,0⟩
/-- Rotation entry 783 in the panel certificates modulo 47. -/
def e47_783 : Entry := ⟨((-470,235,470),(470,470,235),(235,-470,470)),2,0,0⟩
/-- Rotation entry 784 in the panel certificates modulo 47. -/
def e47_784 : Entry := ⟨((-470,470,235),(470,235,470),(235,470,-470)),3,0,0⟩
/-- Rotation entry 785 in the panel certificates modulo 47. -/
def e47_785 : Entry := ⟨((-705,0,0),(0,-564,423),(0,-423,-564)),0,5,0⟩
/-- Rotation entry 786 in the panel certificates modulo 47. -/
def e47_786 : Entry := ⟨((-705,0,0),(0,423,-564),(0,-564,-423)),0,6,0⟩
/-- Rotation entry 787 in the panel certificates modulo 47. -/
def e47_787 : Entry := ⟨((-94,-517,470),(-235,470,470),(-658,-94,-235)),1,1,0⟩
/-- Rotation entry 788 in the panel certificates modulo 47. -/
def e47_788 : Entry := ⟨((-94,470,-517),(-235,470,470),(-658,-235,-94)),1,2,0⟩
/-- Rotation entry 789 in the panel certificates modulo 47. -/
def e47_789 : Entry := ⟨((-235,470,-470),(658,94,-235),(-94,-517,-470)),2,1,0⟩
/-- Rotation entry 790 in the panel certificates modulo 47. -/
def e47_790 : Entry := ⟨((-235,-470,470),(658,-235,94),(-94,-470,-517)),3,2,0⟩
/-- Rotation entry 791 in the panel certificates modulo 47. -/
def e47_791 : Entry := ⟨((-405,-570,-90),(270,-90,-645),(-510,405,-270)),0,0,1⟩
/-- Rotation entry 792 in the panel certificates modulo 47. -/
def e47_792 : Entry := ⟨((-405,-270,-510),(-90,645,-270),(-570,90,405)),0,0,3⟩
/-- Rotation entry 793 in the panel certificates modulo 47. -/
def e47_793 : Entry := ⟨((-510,-270,-405),(270,-645,90),(405,90,-570)),0,0,4⟩
/-- Rotation entry 794 in the panel certificates modulo 47. -/
def e47_794 : Entry := ⟨((-270,-90,-645),(-405,570,90),(-510,-405,270)),0,0,8⟩
/-- Rotation entry 795 in the panel certificates modulo 47. -/
def e47_795 : Entry := ⟨((-510,-405,-270),(270,90,-645),(405,-570,90)),0,0,9⟩
/-- Rotation entry 796 in the panel certificates modulo 47. -/
def e47_796 : Entry := ⟨((-405,-90,-570),(270,-645,-90),(-510,-270,405)),0,0,10⟩
/-- Rotation entry 797 in the panel certificates modulo 47. -/
def e47_797 : Entry := ⟨((-270,-645,-90),(405,-90,-570),(-510,270,-405)),0,0,11⟩
/-- Rotation entry 798 in the panel certificates modulo 47. -/
def e47_798 : Entry := ⟨((-270,90,-645),(405,570,-90),(510,-405,-270)),0,0,12⟩
/-- Rotation entry 799 in the panel certificates modulo 47. -/
def e47_799 : Entry := ⟨((-270,-405,510),(-90,570,405),(-645,90,-270)),0,0,14⟩
/-- Rotation entry 800 in the panel certificates modulo 47. -/
def e47_800 : Entry := ⟨((-90,-570,405),(-270,405,510),(-645,-90,-270)),0,0,16⟩
/-- Rotation entry 801 in the panel certificates modulo 47. -/
def e47_801 : Entry := ⟨((-90,405,-570),(-270,510,405),(-645,-270,-90)),0,0,18⟩
/-- Rotation entry 802 in the panel certificates modulo 47. -/
def e47_802 : Entry := ⟨((-270,510,-405),(-90,405,570),(-645,-270,90)),0,0,20⟩
/-- Rotation entry 803 in the panel certificates modulo 47. -/
def e47_803 : Entry := ⟨((-630,30,315),(165,630,270),(270,-315,570)),0,0,25⟩
/-- Rotation entry 804 in the panel certificates modulo 47. -/
def e47_804 : Entry := ⟨((-630,315,-30),(165,270,-630),(-270,-570,-315)),0,0,26⟩
/-- Rotation entry 805 in the panel certificates modulo 47. -/
def e47_805 : Entry := ⟨((-270,-165,-630),(315,-630,30),(-570,-270,315)),0,0,29⟩
/-- Rotation entry 806 in the panel certificates modulo 47. -/
def e47_806 : Entry := ⟨((-315,270,-570),(630,165,-270),(30,-630,-315)),0,0,30⟩
/-- Rotation entry 807 in the panel certificates modulo 47. -/
def e47_807 : Entry := ⟨((-570,315,270),(315,30,630),(-270,-630,165)),0,0,32⟩
/-- Rotation entry 808 in the panel certificates modulo 47. -/
def e47_808 : Entry := ⟨((-630,270,165),(30,-315,630),(-315,-570,-270)),0,0,34⟩
/-- Rotation entry 809 in the panel certificates modulo 47. -/
def e47_809 : Entry := ⟨((-315,-270,570),(30,630,315),(-630,165,-270)),0,0,35⟩
/-- Rotation entry 810 in the panel certificates modulo 47. -/
def e47_810 : Entry := ⟨((-315,-630,30),(270,-165,-630),(-570,270,-315)),0,0,36⟩
/-- Rotation entry 811 in the panel certificates modulo 47. -/
def e47_811 : Entry := ⟨((-630,165,270),(30,630,-315),(-315,-270,-570)),0,0,37⟩
/-- Rotation entry 812 in the panel certificates modulo 47. -/
def e47_812 : Entry := ⟨((-570,270,315),(315,630,30),(-270,165,-630)),0,0,38⟩
/-- Rotation entry 813 in the panel certificates modulo 47. -/
def e47_813 : Entry := ⟨((-315,30,-630),(270,-630,-165),(-570,-315,270)),0,0,39⟩
/-- Rotation entry 814 in the panel certificates modulo 47. -/
def e47_814 : Entry := ⟨((-315,-570,270),(630,-270,165),(30,-315,-630)),0,0,40⟩
/-- Rotation entry 815 in the panel certificates modulo 47. -/
def e47_815 : Entry := ⟨((-315,570,-270),(30,315,630),(-630,-270,165)),0,0,41⟩
/-- Rotation entry 816 in the panel certificates modulo 47. -/
def e47_816 : Entry := ⟨((-270,-630,-165),(315,30,-630),(-570,315,-270)),0,0,42⟩
/-- Rotation entry 817 in the panel certificates modulo 47. -/
def e47_817 : Entry := ⟨((-630,-30,315),(165,-630,270),(-270,-315,-570)),0,0,46⟩
/-- Rotation entry 818 in the panel certificates modulo 47. -/
def e47_818 : Entry := ⟨((-630,315,30),(165,270,630),(270,570,-315)),0,0,48⟩
/-- Rotation entry 819 in the panel certificates modulo 47. -/
def e47_819 : Entry := ⟨((-520,-280,385),(455,-460,280),(140,455,520)),2,0,6⟩
/-- Rotation entry 820 in the panel certificates modulo 47. -/
def e47_820 : Entry := ⟨((-25,-700,-80),(-580,-25,400),(-400,80,-575)),2,0,13⟩
/-- Rotation entry 821 in the panel certificates modulo 47. -/
def e47_821 : Entry := ⟨((95,-160,-680),(-280,620,-185),(-640,-295,-20)),2,0,15⟩
/-- Rotation entry 822 in the panel certificates modulo 47. -/
def e47_822 : Entry := ⟨((-455,-140,-520),(460,-455,-280),(280,520,-385)),2,0,19⟩
/-- Rotation entry 823 in the panel certificates modulo 47. -/
def e47_823 : Entry := ⟨((-305,-260,-580),(-140,655,-220),(620,20,-335)),2,0,24⟩
/-- Rotation entry 824 in the panel certificates modulo 47. -/
def e47_824 : Entry := ⟨((-260,-20,-655),(580,-335,-220),(-305,-620,140)),2,0,33⟩
/-- Rotation entry 825 in the panel certificates modulo 47. -/
def e47_825 : Entry := ⟨((-620,-140,305),(-20,655,260),(-335,220,-580)),2,0,44⟩
/-- Rotation entry 826 in the panel certificates modulo 47. -/
def e47_826 : Entry := ⟨((-655,260,-20),(140,305,-620),(-220,-580,-335)),2,0,45⟩
/-- Rotation entry 827 in the panel certificates modulo 47. -/
def e47_827 : Entry := ⟨((-400,545,-200),(295,400,500),(-500,-200,455)),2,0,47⟩
/-- Rotation entry 828 in the panel certificates modulo 47. -/
def e47_828 : Entry := ⟨((-305,-580,-260),(-140,-220,655),(620,-335,20)),3,0,6⟩
/-- Rotation entry 829 in the panel certificates modulo 47. -/
def e47_829 : Entry := ⟨((-455,-520,-140),(460,-280,-455),(280,-385,520)),3,0,13⟩
/-- Rotation entry 830 in the panel certificates modulo 47. -/
def e47_830 : Entry := ⟨((95,-680,-160),(-280,-185,620),(-640,-20,-295)),3,0,17⟩
/-- Rotation entry 831 in the panel certificates modulo 47. -/
def e47_831 : Entry := ⟨((-25,-80,-700),(-580,400,-25),(-400,-575,80)),3,0,19⟩
/-- Rotation entry 832 in the panel certificates modulo 47. -/
def e47_832 : Entry := ⟨((-520,385,-280),(455,280,-460),(140,520,455)),3,0,24⟩
/-- Rotation entry 833 in the panel certificates modulo 47. -/
def e47_833 : Entry := ⟨((-400,-200,545),(295,500,400),(-500,455,-200)),3,0,27⟩
/-- Rotation entry 834 in the panel certificates modulo 47. -/
def e47_834 : Entry := ⟨((-655,-20,260),(140,-620,305),(-220,-335,-580)),3,0,28⟩
/-- Rotation entry 835 in the panel certificates modulo 47. -/
def e47_835 : Entry := ⟨((-620,305,-140),(-20,260,655),(-335,-580,220)),3,0,31⟩
/-- Rotation entry 836 in the panel certificates modulo 47. -/
def e47_836 : Entry := ⟨((-260,-655,-20),(580,-220,-335),(-305,140,-620)),3,0,43⟩
/-- Rotation entry 837 in the panel certificates modulo 47. -/
def e47_837 : Entry := ⟨((-414,-27,570),(-405,510,-270),(-402,-486,-315)),0,1,7⟩
/-- Rotation entry 838 in the panel certificates modulo 47. -/
def e47_838 : Entry := ⟨((-270,-510,-405),(459,162,-510),(462,-459,270)),0,1,15⟩
/-- Rotation entry 839 in the panel certificates modulo 47. -/
def e47_839 : Entry := ⟨((-171,-678,90),(570,-90,405),(378,-171,-570)),0,1,22⟩
/-- Rotation entry 840 in the panel certificates modulo 47. -/
def e47_840 : Entry := ⟨((213,-666,-90),(-234,-162,645),(-630,-165,-270)),0,1,44⟩
/-- Rotation entry 841 in the panel certificates modulo 47. -/
def e47_841 : Entry := ⟨((-630,-315,-30),(117,-294,630),(-294,558,315)),0,1,45⟩
/-- Rotation entry 842 in the panel certificates modulo 47. -/
def e47_842 : Entry := ⟨((-603,-354,-90),(270,-315,-570),(246,-522,405)),0,1,47⟩
/-- Rotation entry 843 in the panel certificates modulo 47. -/
def e47_843 : Entry := ⟨((-171,90,-678),(570,405,-90),(378,-570,-171)),0,2,7⟩
/-- Rotation entry 844 in the panel certificates modulo 47. -/
def e47_844 : Entry := ⟨((-270,-405,-510),(459,-510,162),(462,270,-459)),0,2,17⟩
/-- Rotation entry 845 in the panel certificates modulo 47. -/
def e47_845 : Entry := ⟨((-414,570,-27),(-405,-270,510),(-402,-315,-486)),0,2,22⟩
/-- Rotation entry 846 in the panel certificates modulo 47. -/
def e47_846 : Entry := ⟨((-603,-90,-354),(270,-570,-315),(246,405,-522)),0,2,27⟩
/-- Rotation entry 847 in the panel certificates modulo 47. -/
def e47_847 : Entry := ⟨((-630,-30,-315),(117,630,-294),(-294,315,558)),0,2,28⟩
/-- Rotation entry 848 in the panel certificates modulo 47. -/
def e47_848 : Entry := ⟨((213,-90,-666),(-234,645,-162),(-630,-270,-165)),0,2,31⟩
/-- Rotation entry 849 in the panel certificates modulo 47. -/
def e47_849 : Entry := ⟨((-470,235,470),(470,470,235),(-235,470,-470)),2,0,0⟩
/-- Rotation entry 850 in the panel certificates modulo 47. -/
def e47_850 : Entry := ⟨((-470,-470,235),(235,-470,-470),(470,-235,470)),1,0,0⟩
/-- Rotation entry 851 in the panel certificates modulo 47. -/
def e47_851 : Entry := ⟨((-470,470,235),(470,235,470),(-235,-470,470)),3,0,0⟩
/-- Rotation entry 852 in the panel certificates modulo 47. -/
def e47_852 : Entry := ⟨((235,-470,-470),(-470,-470,235),(-470,235,-470)),1,0,0⟩
/-- Rotation entry 853 in the panel certificates modulo 47. -/
def e47_853 : Entry := ⟨((-470,-94,517),(235,-658,94),(-470,-235,-470)),3,6,0⟩
/-- Rotation entry 854 in the panel certificates modulo 47. -/
def e47_854 : Entry := ⟨((-270,-90,-645),(405,-570,-90),(-510,-405,270)),0,0,8⟩
/-- Rotation entry 855 in the panel certificates modulo 47. -/
def e47_855 : Entry := ⟨((90,570,-405),(-270,405,510),(-645,-90,-270)),0,0,16⟩
/-- Rotation entry 856 in the panel certificates modulo 47. -/
def e47_856 : Entry := ⟨((-570,90,-405),(-405,-270,510),(-90,645,270)),0,0,22⟩
/-- Rotation entry 857 in the panel certificates modulo 47. -/
def e47_857 : Entry := ⟨((-165,270,-630),(630,315,-30),(-270,570,315)),0,0,27⟩
/-- Rotation entry 858 in the panel certificates modulo 47. -/
def e47_858 : Entry := ⟨((-280,-460,-455),(520,-455,140),(-385,-280,520)),2,0,5⟩
/-- Rotation entry 859 in the panel certificates modulo 47. -/
def e47_859 : Entry := ⟨((220,-140,-655),(-335,-620,20),(-580,305,-260)),2,0,17⟩
/-- Rotation entry 860 in the panel certificates modulo 47. -/
def e47_860 : Entry := ⟨((-680,-95,-160),(-20,640,-295),(-185,280,620)),2,0,23⟩
/-- Rotation entry 861 in the panel certificates modulo 47. -/
def e47_861 : Entry := ⟨((-335,20,-620),(220,-655,-140),(580,260,-305)),3,0,15⟩
/-- Rotation entry 862 in the panel certificates modulo 47. -/
def e47_862 : Entry := ⟨((80,25,-700),(400,-580,25),(-575,-400,-80)),3,0,23⟩
/-- Rotation entry 863 in the panel certificates modulo 47. -/
def e47_863 : Entry := ⟨((-545,80,-440),(-440,-220,505),(-80,665,220)),3,0,45⟩
/-- Rotation entry 864 in the panel certificates modulo 47. -/
def e47_864 : Entry := ⟨((-185,20,-680),(280,-640,-95),(620,295,-160)),3,0,47⟩
/-- Rotation entry 865 in the panel certificates modulo 47. -/
def e47_865 : Entry := ⟨((-459,-510,-162),(-462,270,459),(270,-405,510)),0,2,19⟩
/-- Rotation entry 866 in the panel certificates modulo 47. -/
def e47_866 : Entry := ⟨((117,630,-294),(294,-315,-558),(-630,-30,-315)),0,2,28⟩
/-- Rotation entry 867 in the panel certificates modulo 47. -/
def e47_867 : Entry := ⟨((-294,-630,-117),(558,-315,294),(-315,30,630)),0,2,33⟩
/-- Rotation entry 868 in the panel certificates modulo 47. -/
def e47_868 : Entry := ⟨((-405,-402,-414),(510,-486,-27),(270,315,-570)),0,6,28⟩
/-- Rotation entry 869 in the panel certificates modulo 47. -/
def e47_869 : Entry := ⟨((-405,246,522),(90,-603,354),(-570,-270,-315)),0,6,43⟩
/-- Rotation entry 870 in the panel certificates modulo 47. -/
def e47_870 : Entry := ⟨((-524,335,-332),(295,620,160),(-368,20,601)),3,2,44⟩
/-- Rotation entry 871 in the panel certificates modulo 47. -/
def e47_871 : Entry := ⟨((-564,423,0),(-423,-564,0),(0,0,-705)),0,1,0⟩
/-- Rotation entry 872 in the panel certificates modulo 47. -/
def e47_872 : Entry := ⟨((-423,0,-564),(-564,0,423),(0,705,0)),0,2,0⟩
/-- Rotation entry 873 in the panel certificates modulo 47. -/
def e47_873 : Entry := ⟨((0,423,-564),(705,0,0),(0,564,423)),0,6,0⟩
/-- Rotation entry 874 in the panel certificates modulo 47. -/
def e47_874 : Entry := ⟨((-645,90,-270),(-270,-405,510),(90,-570,-405)),0,0,14⟩
/-- Rotation entry 875 in the panel certificates modulo 47. -/
def e47_875 : Entry := ⟨((315,-30,-630),(570,315,270),(-270,630,-165)),0,0,33⟩
/-- Rotation entry 876 in the panel certificates modulo 47. -/
def e47_876 : Entry := ⟨((-315,-570,-270),(-630,270,165),(-30,315,-630)),0,0,34⟩
/-- Rotation entry 877 in the panel certificates modulo 47. -/
def e47_877 : Entry := ⟨((-630,165,-270),(315,270,-570),(30,630,315)),0,0,35⟩
/-- Rotation entry 878 in the panel certificates modulo 47. -/
def e47_878 : Entry := ⟨((165,630,-270),(-270,315,570),(-630,30,-315)),0,0,47⟩
/-- Rotation entry 879 in the panel certificates modulo 47. -/
def e47_879 : Entry := ⟨((-440,505,-220),(-545,-440,80),(80,-220,-665)),2,0,28⟩
/-- Rotation entry 880 in the panel certificates modulo 47. -/
def e47_880 : Entry := ⟨((-455,-460,280),(520,-280,385),(140,-455,-520)),3,0,3⟩
/-- Rotation entry 881 in the panel certificates modulo 47. -/
def e47_881 : Entry := ⟨((-545,440,-80),(80,220,665),(-440,-505,220)),3,0,25⟩
/-- Rotation entry 882 in the panel certificates modulo 47. -/
def e47_882 : Entry := ⟨((-200,455,-500),(400,500,295),(-545,200,400)),3,0,40⟩
/-- Rotation entry 883 in the panel certificates modulo 47. -/
def e47_883 : Entry := ⟨((-295,-620,-160),(-640,280,95),(-20,185,-680)),3,0,44⟩
/-- Rotation entry 884 in the panel certificates modulo 47. -/
def e47_884 : Entry := ⟨((-699,-90,18),(-18,270,651),(90,-645,270)),0,2,3⟩
/-- Rotation entry 885 in the panel certificates modulo 47. -/
def e47_885 : Entry := ⟨((342,165,-594),(-165,-630,-270),(-594,270,-267)),0,2,25⟩
/-- Rotation entry 886 in the panel certificates modulo 47. -/
def e47_886 : Entry := ⟨((-315,630,30),(618,315,-126),(-126,-30,-693)),0,2,43⟩
/-- Rotation entry 887 in the panel certificates modulo 47. -/
def e47_887 : Entry := ⟨((-630,30,-315),(-294,-315,558),(-117,630,294)),0,2,47⟩
/-- Rotation entry 888 in the panel certificates modulo 47. -/
def e47_888 : Entry := ⟨((-470,517,-94),(235,94,-658),(-470,-470,-235)),2,5,0⟩
/-- Rotation entry 889 in the panel certificates modulo 47. -/
def e47_889 : Entry := ⟨((-570,-405,90),(-405,510,-270),(-90,270,645)),0,0,7⟩
/-- Rotation entry 890 in the panel certificates modulo 47. -/
def e47_890 : Entry := ⟨((90,-405,570),(-270,510,405),(-645,-270,-90)),0,0,18⟩
/-- Rotation entry 891 in the panel certificates modulo 47. -/
def e47_891 : Entry := ⟨((-165,-630,270),(630,-30,315),(-270,315,570)),0,0,47⟩
/-- Rotation entry 892 in the panel certificates modulo 47. -/
def e47_892 : Entry := ⟨((80,-700,25),(400,25,-580),(-575,-80,-400)),2,0,2⟩
/-- Rotation entry 893 in the panel certificates modulo 47. -/
def e47_893 : Entry := ⟨((-335,-620,20),(220,-140,-655),(580,-305,260)),2,0,17⟩
/-- Rotation entry 894 in the panel certificates modulo 47. -/
def e47_894 : Entry := ⟨((-185,-680,20),(280,-95,-640),(620,-160,295)),2,0,27⟩
/-- Rotation entry 895 in the panel certificates modulo 47. -/
def e47_895 : Entry := ⟨((-545,-440,80),(-440,505,-220),(-80,220,665)),2,0,28⟩
/-- Rotation entry 896 in the panel certificates modulo 47. -/
def e47_896 : Entry := ⟨((-680,-160,-95),(-20,-295,640),(-185,620,280)),3,0,2⟩
/-- Rotation entry 897 in the panel certificates modulo 47. -/
def e47_897 : Entry := ⟨((-280,-455,-460),(520,140,-455),(-385,520,-280)),3,0,12⟩
/-- Rotation entry 898 in the panel certificates modulo 47. -/
def e47_898 : Entry := ⟨((220,-655,-140),(-335,20,-620),(-580,-260,305)),3,0,15⟩
/-- Rotation entry 899 in the panel certificates modulo 47. -/
def e47_899 : Entry := ⟨((-459,-162,-510),(-462,459,270),(270,510,-405)),0,1,13⟩
/-- Rotation entry 900 in the panel certificates modulo 47. -/
def e47_900 : Entry := ⟨((-315,30,630),(618,-126,315),(-126,-693,-30)),0,1,33⟩
/-- Rotation entry 901 in the panel certificates modulo 47. -/
def e47_901 : Entry := ⟨((-294,-117,-630),(558,294,-315),(-315,630,30)),0,1,43⟩
/-- Rotation entry 902 in the panel certificates modulo 47. -/
def e47_902 : Entry := ⟨((-405,522,246),(90,354,-603),(-570,-315,-270)),0,5,33⟩
/-- Rotation entry 903 in the panel certificates modulo 47. -/
def e47_903 : Entry := ⟨((-405,-414,-402),(510,-27,-486),(270,-570,315)),0,5,45⟩
/-- Rotation entry 904 in the panel certificates modulo 47. -/
def e47_904 : Entry := ⟨((-524,-332,335),(295,160,620),(-368,601,20)),2,1,31⟩
/-- Rotation entry 905 in the panel certificates modulo 47. -/
def e47_905 : Entry := ⟨((-423,-564,0),(-564,423,0),(0,0,705)),0,1,0⟩
/-- Rotation entry 906 in the panel certificates modulo 47. -/
def e47_906 : Entry := ⟨((-645,-270,90),(-270,510,-405),(90,-405,-570)),0,0,20⟩
/-- Rotation entry 907 in the panel certificates modulo 47. -/
def e47_907 : Entry := ⟨((-630,-315,30),(-294,558,-315),(-117,294,630)),0,1,27⟩
/-- Rotation entry 908 in the panel certificates modulo 47. -/
def e47_908 : Entry := ⟨((0,-564,423),(705,0,0),(0,423,564)),0,5,0⟩
/-- Rotation entry 909 in the panel certificates modulo 47. -/
def e47_909 : Entry := ⟨((165,-270,630),(-270,570,315),(-630,-315,30)),0,0,27⟩
/-- Rotation entry 910 in the panel certificates modulo 47. -/
def e47_910 : Entry := ⟨((-315,-270,-570),(-630,165,270),(-30,-630,315)),0,0,37⟩
/-- Rotation entry 911 in the panel certificates modulo 47. -/
def e47_911 : Entry := ⟨((-630,-270,165),(315,-570,270),(30,315,630)),0,0,41⟩
/-- Rotation entry 912 in the panel certificates modulo 47. -/
def e47_912 : Entry := ⟨((315,-630,-30),(570,270,315),(-270,-165,630)),0,0,43⟩
/-- Rotation entry 913 in the panel certificates modulo 47. -/
def e47_913 : Entry := ⟨((-455,280,-460),(520,385,-280),(140,-520,-455)),2,0,21⟩
/-- Rotation entry 914 in the panel certificates modulo 47. -/
def e47_914 : Entry := ⟨((-400,-295,-500),(545,-400,-200),(200,500,-455)),2,0,30⟩
/-- Rotation entry 915 in the panel certificates modulo 47. -/
def e47_915 : Entry := ⟨((-295,-160,-620),(-640,95,280),(-20,-680,185)),2,0,31⟩
/-- Rotation entry 916 in the panel certificates modulo 47. -/
def e47_916 : Entry := ⟨((-545,-80,440),(80,665,220),(-440,220,-505)),2,0,48⟩
/-- Rotation entry 917 in the panel certificates modulo 47. -/
def e47_917 : Entry := ⟨((-440,-220,505),(-545,80,-440),(80,-665,-220)),3,0,45⟩
/-- Rotation entry 918 in the panel certificates modulo 47. -/
def e47_918 : Entry := ⟨((-699,18,-90),(-18,651,270),(90,270,-645)),0,1,21⟩
/-- Rotation entry 919 in the panel certificates modulo 47. -/
def e47_919 : Entry := ⟨((342,-594,165),(-165,-270,-630),(-594,-267,270)),0,1,48⟩
/-- Rotation entry 920 in the panel certificates modulo 47. -/
def e47_920 : Entry := ⟨((423,564,0),(0,0,-705),(-564,423,0)),0,1,0⟩
/-- Rotation entry 921 in the panel certificates modulo 47. -/
def e47_921 : Entry := ⟨((423,0,564),(0,-705,0),(-564,0,423)),0,2,0⟩
/-- Rotation entry 922 in the panel certificates modulo 47. -/
def e47_922 : Entry := ⟨((564,0,423),(423,0,-564),(0,-705,0)),0,3,0⟩
/-- Rotation entry 923 in the panel certificates modulo 47. -/
def e47_923 : Entry := ⟨((-423,564,0),(0,0,-705),(564,423,0)),0,4,0⟩
/-- Rotation entry 924 in the panel certificates modulo 47. -/
def e47_924 : Entry := ⟨((235,-94,658),(470,-470,-235),(470,517,-94)),3,5,0⟩
/-- Rotation entry 925 in the panel certificates modulo 47. -/
def e47_925 : Entry := ⟨((470,94,517),(235,-658,-94),(470,235,-470)),4,5,0⟩
/-- Rotation entry 926 in the panel certificates modulo 47. -/
def e47_926 : Entry := ⟨((405,570,90),(270,-90,-645),(-510,405,-270)),0,0,1⟩
/-- Rotation entry 927 in the panel certificates modulo 47. -/
def e47_927 : Entry := ⟨((-90,645,-270),(-405,-270,-510),(-570,90,405)),0,0,3⟩
/-- Rotation entry 928 in the panel certificates modulo 47. -/
def e47_928 : Entry := ⟨((-405,-90,570),(270,-645,90),(510,270,405)),0,0,4⟩
/-- Rotation entry 929 in the panel certificates modulo 47. -/
def e47_929 : Entry := ⟨((405,-90,570),(-270,-645,90),(-510,270,405)),0,0,5⟩
/-- Rotation entry 930 in the panel certificates modulo 47. -/
def e47_930 : Entry := ⟨((90,645,-270),(405,-270,-510),(570,90,405)),0,0,6⟩
/-- Rotation entry 931 in the panel certificates modulo 47. -/
def e47_931 : Entry := ⟨((-405,570,90),(-270,-90,-645),(510,405,-270)),0,0,8⟩
/-- Rotation entry 932 in the panel certificates modulo 47. -/
def e47_932 : Entry := ⟨((-405,570,-90),(270,90,-645),(510,405,270)),0,0,9⟩
/-- Rotation entry 933 in the panel certificates modulo 47. -/
def e47_933 : Entry := ⟨((405,90,570),(270,-645,-90),(-510,-270,405)),0,0,10⟩
/-- Rotation entry 934 in the panel certificates modulo 47. -/
def e47_934 : Entry := ⟨((405,570,-90),(-270,90,-645),(-510,405,270)),0,0,12⟩
/-- Rotation entry 935 in the panel certificates modulo 47. -/
def e47_935 : Entry := ⟨((270,510,-405),(645,-270,90),(90,405,570)),0,0,13⟩
/-- Rotation entry 936 in the panel certificates modulo 47. -/
def e47_936 : Entry := ⟨((-90,570,405),(-270,-405,510),(645,-90,270)),0,0,14⟩
/-- Rotation entry 937 in the panel certificates modulo 47. -/
def e47_937 : Entry := ⟨((270,510,405),(90,405,-570),(-645,270,90)),0,0,15⟩
/-- Rotation entry 938 in the panel certificates modulo 47. -/
def e47_938 : Entry := ⟨((-270,405,510),(90,570,-405),(645,90,270)),0,0,16⟩
/-- Rotation entry 939 in the panel certificates modulo 47. -/
def e47_939 : Entry := ⟨((270,405,510),(90,-570,405),(-645,90,270)),0,0,17⟩
/-- Rotation entry 940 in the panel certificates modulo 47. -/
def e47_940 : Entry := ⟨((-270,510,405),(-90,405,-570),(645,270,90)),0,0,18⟩
/-- Rotation entry 941 in the panel certificates modulo 47. -/
def e47_941 : Entry := ⟨((270,-405,510),(645,90,-270),(90,570,405)),0,0,19⟩
/-- Rotation entry 942 in the panel certificates modulo 47. -/
def e47_942 : Entry := ⟨((-90,405,570),(-270,510,-405),(645,270,-90)),0,0,20⟩
/-- Rotation entry 943 in the panel certificates modulo 47. -/
def e47_943 : Entry := ⟨((90,-270,645),(405,-510,-270),(570,405,90)),0,0,24⟩
/-- Rotation entry 944 in the panel certificates modulo 47. -/
def e47_944 : Entry := ⟨((165,630,270),(-630,30,315),(-270,315,-570)),0,0,25⟩
/-- Rotation entry 945 in the panel certificates modulo 47. -/
def e47_945 : Entry := ⟨((630,270,165),(315,-570,-270),(-30,-315,630)),0,0,31⟩
/-- Rotation entry 946 in the panel certificates modulo 47. -/
def e47_946 : Entry := ⟨((315,30,630),(-570,315,270),(270,630,-165)),0,0,32⟩
/-- Rotation entry 947 in the panel certificates modulo 47. -/
def e47_947 : Entry := ⟨((30,-315,630),(-630,270,165),(315,570,270)),0,0,34⟩
/-- Rotation entry 948 in the panel certificates modulo 47. -/
def e47_948 : Entry := ⟨((30,630,315),(-315,-270,570),(630,-165,270)),0,0,35⟩
/-- Rotation entry 949 in the panel certificates modulo 47. -/
def e47_949 : Entry := ⟨((30,630,-315),(-630,165,270),(315,270,570)),0,0,37⟩
/-- Rotation entry 950 in the panel certificates modulo 47. -/
def e47_950 : Entry := ⟨((315,630,30),(-570,270,315),(270,-165,630)),0,0,38⟩
/-- Rotation entry 951 in the panel certificates modulo 47. -/
def e47_951 : Entry := ⟨((-270,630,165),(-570,-315,270),(-315,30,-630)),0,0,39⟩
/-- Rotation entry 952 in the panel certificates modulo 47. -/
def e47_952 : Entry := ⟨((30,315,630),(-315,570,-270),(630,270,-165)),0,0,41⟩
/-- Rotation entry 953 in the panel certificates modulo 47. -/
def e47_953 : Entry := ⟨((270,630,165),(570,-315,270),(315,30,-630)),0,0,42⟩
/-- Rotation entry 954 in the panel certificates modulo 47. -/
def e47_954 : Entry := ⟨((630,165,270),(315,-270,-570),(-30,630,-315)),0,0,44⟩
/-- Rotation entry 955 in the panel certificates modulo 47. -/
def e47_955 : Entry := ⟨((630,315,30),(270,-570,315),(165,-270,-630)),0,0,45⟩
/-- Rotation entry 956 in the panel certificates modulo 47. -/
def e47_956 : Entry := ⟨((-270,315,570),(165,630,-270),(630,-30,315)),0,0,47⟩
/-- Rotation entry 957 in the panel certificates modulo 47. -/
def e47_957 : Entry := ⟨((165,270,630),(-630,315,30),(-270,-570,315)),0,0,48⟩
/-- Rotation entry 958 in the panel certificates modulo 47. -/
def e47_958 : Entry := ⟨((-455,280,460),(-140,520,-455),(520,385,280)),1,0,2⟩
/-- Rotation entry 959 in the panel certificates modulo 47. -/
def e47_959 : Entry := ⟨((620,335,20),(305,-580,260),(140,-220,-655)),1,0,22⟩
/-- Rotation entry 960 in the panel certificates modulo 47. -/
def e47_960 : Entry := ⟨((280,640,-95),(620,-295,-160),(185,20,680)),1,0,28⟩
/-- Rotation entry 961 in the panel certificates modulo 47. -/
def e47_961 : Entry := ⟨((-260,655,-20),(-580,-220,335),(305,140,620)),1,0,36⟩
/-- Rotation entry 962 in the panel certificates modulo 47. -/
def e47_962 : Entry := ⟨((80,-220,665),(-545,-440,-80),(-440,505,220)),1,0,46⟩
/-- Rotation entry 963 in the panel certificates modulo 47. -/
def e47_963 : Entry := ⟨((575,80,400),(400,25,-580),(-80,700,-25)),2,0,2⟩
/-- Rotation entry 964 in the panel certificates modulo 47. -/
def e47_964 : Entry := ⟨((-160,620,295),(-680,-185,20),(95,-280,640)),2,0,36⟩
/-- Rotation entry 965 in the panel certificates modulo 47. -/
def e47_965 : Entry := ⟨((-90,678,-171),(-570,-171,-378),(405,-90,-570)),0,5,11⟩
/-- Rotation entry 966 in the panel certificates modulo 47. -/
def e47_966 : Entry := ⟨((270,246,603),(-570,405,90),(-315,-522,354)),0,5,21⟩
/-- Rotation entry 967 in the panel certificates modulo 47. -/
def e47_967 : Entry := ⟨((-315,354,522),(-270,-603,246),(-570,90,-405)),0,5,22⟩
/-- Rotation entry 968 in the panel certificates modulo 47. -/
def e47_968 : Entry := ⟨((-315,126,618),(30,693,-126),(630,30,315)),0,5,28⟩
/-- Rotation entry 969 in the panel certificates modulo 47. -/
def e47_969 : Entry := ⟨((405,-246,522),(-570,-270,315),(-90,603,354)),0,5,29⟩
/-- Rotation entry 970 in the panel certificates modulo 47. -/
def e47_970 : Entry := ⟨((-423,0,564),(0,-705,0),(564,0,423)),0,3,0⟩
/-- Rotation entry 971 in the panel certificates modulo 47. -/
def e47_971 : Entry := ⟨((235,658,-94),(470,-235,-470),(470,-94,517)),2,6,0⟩
/-- Rotation entry 972 in the panel certificates modulo 47. -/
def e47_972 : Entry := ⟨((-235,658,-94),(-470,-235,-470),(-470,-94,517)),3,6,0⟩
/-- Rotation entry 973 in the panel certificates modulo 47. -/
def e47_973 : Entry := ⟨((470,517,94),(235,-94,-658),(470,-470,235)),4,6,0⟩
/-- Rotation entry 974 in the panel certificates modulo 47. -/
def e47_974 : Entry := ⟨((-405,90,570),(-270,-645,-90),(510,-270,405)),0,0,11⟩
/-- Rotation entry 975 in the panel certificates modulo 47. -/
def e47_975 : Entry := ⟨((270,405,510),(-90,570,-405),(-645,90,270)),0,0,17⟩
/-- Rotation entry 976 in the panel certificates modulo 47. -/
def e47_976 : Entry := ⟨((630,30,315),(270,315,-570),(165,-630,-270)),0,0,28⟩
/-- Rotation entry 977 in the panel certificates modulo 47. -/
def e47_977 : Entry := ⟨((-270,165,630),(-570,270,-315),(-315,-630,30)),0,0,36⟩
/-- Rotation entry 978 in the panel certificates modulo 47. -/
def e47_978 : Entry := ⟨((620,20,335),(305,260,-580),(140,-655,-220)),1,0,7⟩
/-- Rotation entry 979 in the panel certificates modulo 47. -/
def e47_979 : Entry := ⟨((545,80,440),(-440,220,505),(80,665,-220)),1,0,26⟩
/-- Rotation entry 980 in the panel certificates modulo 47. -/
def e47_980 : Entry := ⟨((400,-200,545),(-500,-455,200),(295,-500,-400)),2,0,26⟩
/-- Rotation entry 981 in the panel certificates modulo 47. -/
def e47_981 : Entry := ⟨((-185,-20,680),(-280,-640,-95),(-620,295,-160)),2,0,46⟩
/-- Rotation entry 982 in the panel certificates modulo 47. -/
def e47_982 : Entry := ⟨((405,510,270),(270,-459,462),(510,-162,-459)),0,6,21⟩
/-- Rotation entry 983 in the panel certificates modulo 47. -/
def e47_983 : Entry := ⟨((470,470,-235),(517,-470,94),(94,235,658)),1,3,0⟩
/-- Rotation entry 984 in the panel certificates modulo 47. -/
def e47_984 : Entry := ⟨((517,470,94),(470,-470,-235),(94,-235,658)),3,3,0⟩
/-- Rotation entry 985 in the panel certificates modulo 47. -/
def e47_985 : Entry := ⟨((405,510,-270),(570,-405,90),(-90,-270,-645)),0,0,2⟩
/-- Rotation entry 986 in the panel certificates modulo 47. -/
def e47_986 : Entry := ⟨((270,510,405),(-90,-405,570),(-645,270,90)),0,0,15⟩
/-- Rotation entry 987 in the panel certificates modulo 47. -/
def e47_987 : Entry := ⟨((270,315,-570),(630,30,315),(-165,630,270)),0,0,28⟩
/-- Rotation entry 988 in the panel certificates modulo 47. -/
def e47_988 : Entry := ⟨((570,270,-315),(270,165,630),(-315,630,-30)),0,0,29⟩
/-- Rotation entry 989 in the panel certificates modulo 47. -/
def e47_989 : Entry := ⟨((25,580,400),(-80,400,-575),(-700,-25,80)),1,0,4⟩
/-- Rotation entry 990 in the panel certificates modulo 47. -/
def e47_990 : Entry := ⟨((305,260,-580),(620,20,335),(-140,655,220)),1,0,7⟩
/-- Rotation entry 991 in the panel certificates modulo 47. -/
def e47_991 : Entry := ⟨((-160,620,-295),(-95,280,640),(680,185,20)),1,0,38⟩
/-- Rotation entry 992 in the panel certificates modulo 47. -/
def e47_992 : Entry := ⟨((160,-95,680),(-295,-640,-20),(620,-280,-185)),2,0,4⟩
/-- Rotation entry 993 in the panel certificates modulo 47. -/
def e47_993 : Entry := ⟨((185,620,280),(20,-295,640),(680,-160,-95)),2,0,7⟩
/-- Rotation entry 994 in the panel certificates modulo 47. -/
def e47_994 : Entry := ⟨((-575,400,80),(-400,-580,25),(80,-25,700)),2,0,22⟩
/-- Rotation entry 995 in the panel certificates modulo 47. -/
def e47_995 : Entry := ⟨((651,-270,-18),(-18,-90,699),(270,645,90)),0,3,11⟩
/-- Rotation entry 996 in the panel certificates modulo 47. -/
def e47_996 : Entry := ⟨((645,162,-234),(-270,165,-630),(-90,666,213)),0,5,38⟩
/-- Rotation entry 997 in the panel certificates modulo 47. -/
def e47_997 : Entry := ⟨((-470,235,-470),(-470,94,517),(235,658,94)),1,5,0⟩
/-- Rotation entry 998 in the panel certificates modulo 47. -/
def e47_998 : Entry := ⟨((470,235,-470),(470,94,517),(-235,658,94)),4,5,0⟩
/-- Rotation entry 999 in the panel certificates modulo 47. -/
def e47_999 : Entry := ⟨((-630,165,270),(-315,-270,-570),(30,630,-315)),0,0,37⟩
/-- Rotation entry 1000 in the panel certificates modulo 47. -/
def e47_1000 : Entry := ⟨((-220,665,-80),(-505,-220,-440),(440,80,-545)),2,0,40⟩
/-- Rotation entry 1001 in the panel certificates modulo 47. -/
def e47_1001 : Entry := ⟨((500,200,-455),(-400,545,-200),(295,400,500)),2,0,47⟩
/-- Rotation entry 1002 in the panel certificates modulo 47. -/
def e47_1002 : Entry := ⟨((260,580,-305),(20,-335,-620),(-655,220,-140)),4,0,4⟩
/-- Rotation entry 1003 in the panel certificates modulo 47. -/
def e47_1003 : Entry := ⟨((-520,385,280),(-455,-280,-460),(140,520,-455)),4,0,7⟩
/-- Rotation entry 1004 in the panel certificates modulo 47. -/
def e47_1004 : Entry := ⟨((620,280,-185),(-160,-95,-680),(-295,640,-20)),4,0,11⟩
/-- Rotation entry 1005 in the panel certificates modulo 47. -/
def e47_1005 : Entry := ⟨((455,460,280),(140,-455,520),(-520,280,385)),4,0,22⟩
/-- Rotation entry 1006 in the panel certificates modulo 47. -/
def e47_1006 : Entry := ⟨((665,-80,220),(80,-545,-440),(220,440,-505)),4,0,38⟩
/-- Rotation entry 1007 in the panel certificates modulo 47. -/
def e47_1007 : Entry := ⟨((220,335,-580),(655,20,260),(-140,620,305)),4,0,46⟩
/-- Rotation entry 1008 in the panel certificates modulo 47. -/
def e47_1008 : Entry := ⟨((-80,-220,665),(545,-440,-80),(440,505,220)),4,0,47⟩
/-- Rotation entry 1009 in the panel certificates modulo 47. -/
def e47_1009 : Entry := ⟨((651,270,-18),(18,-90,-699),(270,-645,90)),0,3,4⟩
/-- Rotation entry 1010 in the panel certificates modulo 47. -/
def e47_1010 : Entry := ⟨((666,165,162),(213,-630,-234),(-90,-270,645)),0,3,21⟩
/-- Rotation entry 1011 in the panel certificates modulo 47. -/
def e47_1011 : Entry := ⟨((-522,405,246),(-354,-90,-603),(-315,-570,270)),0,3,40⟩
/-- Rotation entry 1012 in the panel certificates modulo 47. -/
def e47_1012 : Entry := ⟨((165,162,666),(630,234,-213),(-270,645,-90)),0,5,4⟩
/-- Rotation entry 1013 in the panel certificates modulo 47. -/
def e47_1013 : Entry := ⟨((-235,-94,658),(-470,-470,-235),(-470,517,-94)),2,5,0⟩
/-- Rotation entry 1014 in the panel certificates modulo 47. -/
def e47_1014 : Entry := ⟨((-405,510,-270),(-570,-405,90),(90,-270,-645)),0,0,7⟩
/-- Rotation entry 1015 in the panel certificates modulo 47. -/
def e47_1015 : Entry := ⟨((-270,405,510),(-90,-570,405),(645,90,270)),0,0,16⟩
/-- Rotation entry 1016 in the panel certificates modulo 47. -/
def e47_1016 : Entry := ⟨((90,570,405),(270,-405,510),(-645,-90,270)),0,0,19⟩
/-- Rotation entry 1017 in the panel certificates modulo 47. -/
def e47_1017 : Entry := ⟨((-270,570,315),(165,-270,630),(630,315,-30)),0,0,27⟩
/-- Rotation entry 1018 in the panel certificates modulo 47. -/
def e47_1018 : Entry := ⟨((-570,270,-315),(-270,165,630),(315,630,-30)),0,0,36⟩
/-- Rotation entry 1019 in the panel certificates modulo 47. -/
def e47_1019 : Entry := ⟨((-570,270,315),(-315,-630,-30),(-270,165,-630)),0,0,38⟩
/-- Rotation entry 1020 in the panel certificates modulo 47. -/
def e47_1020 : Entry := ⟨((-140,655,-220),(-305,-260,-580),(-620,-20,335)),2,0,24⟩
/-- Rotation entry 1021 in the panel certificates modulo 47. -/
def e47_1021 : Entry := ⟨((20,260,655),(620,305,-140),(-335,580,-220)),2,0,34⟩
/-- Rotation entry 1022 in the panel certificates modulo 47. -/
def e47_1022 : Entry := ⟨((270,645,90),(-18,-90,699),(651,-270,-18)),0,3,11⟩
/-- Rotation entry 1023 in the panel certificates modulo 47. -/
def e47_1023 : Entry := ⟨((-517,470,94),(-470,-470,-235),(-94,-235,658)),2,2,0⟩
/-- Rotation entry 1024 in the panel certificates modulo 47. -/
def e47_1024 : Entry := ⟨((-470,470,-235),(-517,-470,94),(-94,235,658)),4,2,0⟩
/-- Rotation entry 1025 in the panel certificates modulo 47. -/
def e47_1025 : Entry := ⟨((-270,510,-405),(-645,-270,90),(-90,405,570)),0,0,20⟩
/-- Rotation entry 1026 in the panel certificates modulo 47. -/
def e47_1026 : Entry := ⟨((-270,315,-570),(-630,30,315),(165,630,270)),0,0,25⟩
/-- Rotation entry 1027 in the panel certificates modulo 47. -/
def e47_1027 : Entry := ⟨((-315,30,630),(570,315,270),(-270,630,-165)),0,0,33⟩
/-- Rotation entry 1028 in the panel certificates modulo 47. -/
def e47_1028 : Entry := ⟨((-630,270,165),(-315,-570,-270),(30,-315,630)),0,0,34⟩
/-- Rotation entry 1029 in the panel certificates modulo 47. -/
def e47_1029 : Entry := ⟨((-260,580,-305),(-20,-335,-620),(655,220,-140)),1,0,5⟩
/-- Rotation entry 1030 in the panel certificates modulo 47. -/
def e47_1030 : Entry := ⟨((385,280,520),(280,460,-455),(-520,455,140)),1,0,11⟩
/-- Rotation entry 1031 in the panel certificates modulo 47. -/
def e47_1031 : Entry := ⟨((-220,335,-580),(-655,20,260),(140,620,305)),1,0,47⟩
/-- Rotation entry 1032 in the panel certificates modulo 47. -/
def e47_1032 : Entry := ⟨((295,640,20),(160,-95,680),(-620,280,185)),2,0,4⟩
/-- Rotation entry 1033 in the panel certificates modulo 47. -/
def e47_1033 : Entry := ⟨((-295,640,20),(-160,-95,680),(620,280,185)),3,0,5⟩
/-- Rotation entry 1034 in the panel certificates modulo 47. -/
def e47_1034 : Entry := ⟨((80,400,575),(-700,25,80),(-25,580,-400)),3,0,11⟩
/-- Rotation entry 1035 in the panel certificates modulo 47. -/
def e47_1035 : Entry := ⟨((140,655,-220),(305,-260,-580),(620,-20,335)),3,0,21⟩
/-- Rotation entry 1036 in the panel certificates modulo 47. -/
def e47_1036 : Entry := ⟨((220,665,-80),(505,-220,-440),(-440,80,-545)),3,0,41⟩
/-- Rotation entry 1037 in the panel certificates modulo 47. -/
def e47_1037 : Entry := ⟨((400,545,-200),(-500,200,-455),(295,-400,-500)),3,0,46⟩
/-- Rotation entry 1038 in the panel certificates modulo 47. -/
def e47_1038 : Entry := ⟨((185,-20,680),(280,-640,-95),(620,295,-160)),3,0,47⟩
/-- Rotation entry 1039 in the panel certificates modulo 47. -/
def e47_1039 : Entry := ⟨((510,270,405),(-27,-570,414),(-486,315,402)),0,2,4⟩
/-- Rotation entry 1040 in the panel certificates modulo 47. -/
def e47_1040 : Entry := ⟨((-570,405,90),(-171,-90,-678),(378,570,-171)),0,2,21⟩
/-- Rotation entry 1041 in the panel certificates modulo 47. -/
def e47_1041 : Entry := ⟨((-90,270,-645),(666,-165,-162),(213,630,234)),0,2,24⟩
/-- Rotation entry 1042 in the panel certificates modulo 47. -/
def e47_1042 : Entry := ⟨((522,405,246),(354,-90,-603),(315,-570,270)),0,2,41⟩
/-- Rotation entry 1043 in the panel certificates modulo 47. -/
def e47_1043 : Entry := ⟨((-342,165,594),(-594,-270,-267),(165,-630,270)),0,2,46⟩
/-- Rotation entry 1044 in the panel certificates modulo 47. -/
def e47_1044 : Entry := ⟨((-510,270,405),(27,-570,414),(486,315,402)),0,3,5⟩
/-- Rotation entry 1045 in the panel certificates modulo 47. -/
def e47_1045 : Entry := ⟨((570,405,90),(171,-90,-678),(-378,570,-171)),0,3,24⟩
/-- Rotation entry 1046 in the panel certificates modulo 47. -/
def e47_1046 : Entry := ⟨((342,165,594),(594,-270,-267),(-165,-630,270)),0,3,47⟩
/-- Rotation entry 1047 in the panel certificates modulo 47. -/
def e47_1047 : Entry := ⟨((270,165,630),(570,270,-315),(315,-630,30)),0,0,29⟩
/-- Rotation entry 1048 in the panel certificates modulo 47. -/
def e47_1048 : Entry := ⟨((-455,460,280),(-140,-455,520),(520,280,385)),1,0,23⟩
/-- Rotation entry 1049 in the panel certificates modulo 47. -/
def e47_1049 : Entry := ⟨((80,665,-220),(-545,-80,-440),(-440,220,505)),1,0,26⟩
/-- Rotation entry 1050 in the panel certificates modulo 47. -/
def e47_1050 : Entry := ⟨((-295,620,-160),(-20,-185,-680),(640,280,-95)),1,0,35⟩
/-- Rotation entry 1051 in the panel certificates modulo 47. -/
def e47_1051 : Entry := ⟨((-295,-160,620),(-20,-680,-185),(640,-95,280)),1,0,41⟩
/-- Rotation entry 1052 in the panel certificates modulo 47. -/
def e47_1052 : Entry := ⟨((405,-510,270),(-510,-162,459),(270,459,462)),0,5,7⟩
/-- Rotation entry 1053 in the panel certificates modulo 47. -/
def e47_1053 : Entry := ⟨((-160,620,-295),(680,185,20),(-95,280,640)),1,0,38⟩
/-- Rotation entry 1054 in the panel certificates modulo 47. -/
def e47_1054 : Entry := ⟨((640,-95,280),(-20,-680,-185),(-295,-160,620)),1,0,41⟩
/-- Rotation entry 1055 in the panel certificates modulo 47. -/
def e47_1055 : Entry := ⟨((30,693,-126),(-630,-30,-315),(-315,126,618)),0,5,28⟩
/-- Rotation entry 1056 in the panel certificates modulo 47. -/
def e47_1056 : Entry := ⟨((-270,-267,594),(630,-270,165),(165,594,342)),0,5,40⟩
/-- Rotation entry 1057 in the panel certificates modulo 47. -/
def e47_1057 : Entry := ⟨((270,-267,594),(-630,-270,165),(-165,594,342)),0,5,41⟩
/-- Rotation entry 1058 in the panel certificates modulo 47. -/
def e47_1058 : Entry := ⟨((-470,94,517),(-235,-658,-94),(-470,235,-470)),1,5,0⟩
/-- Rotation entry 1059 in the panel certificates modulo 47. -/
def e47_1059 : Entry := ⟨((90,405,570),(270,510,-405),(-645,270,-90)),0,0,13⟩
/-- Rotation entry 1060 in the panel certificates modulo 47. -/
def e47_1060 : Entry := ⟨((-270,-405,510),(-645,90,-270),(-90,570,405)),0,0,14⟩
/-- Rotation entry 1061 in the panel certificates modulo 47. -/
def e47_1061 : Entry := ⟨((-270,510,405),(90,-405,570),(645,270,90)),0,0,18⟩
/-- Rotation entry 1062 in the panel certificates modulo 47. -/
def e47_1062 : Entry := ⟨((-90,-270,645),(-405,-510,-270),(-570,405,90)),0,0,21⟩
/-- Rotation entry 1063 in the panel certificates modulo 47. -/
def e47_1063 : Entry := ⟨((-165,630,270),(630,30,315),(270,315,-570)),0,0,28⟩
/-- Rotation entry 1064 in the panel certificates modulo 47. -/
def e47_1064 : Entry := ⟨((-30,630,315),(315,-270,570),(-630,-165,270)),0,0,30⟩
/-- Rotation entry 1065 in the panel certificates modulo 47. -/
def e47_1065 : Entry := ⟨((-30,-315,630),(630,270,165),(-315,570,270)),0,0,31⟩
/-- Rotation entry 1066 in the panel certificates modulo 47. -/
def e47_1066 : Entry := ⟨((-570,315,270),(-315,-30,-630),(-270,-630,165)),0,0,32⟩
/-- Rotation entry 1067 in the panel certificates modulo 47. -/
def e47_1067 : Entry := ⟨((-30,630,-315),(630,165,270),(-315,270,570)),0,0,44⟩
/-- Rotation entry 1068 in the panel certificates modulo 47. -/
def e47_1068 : Entry := ⟨((-165,270,630),(630,315,30),(270,-570,315)),0,0,45⟩
/-- Rotation entry 1069 in the panel certificates modulo 47. -/
def e47_1069 : Entry := ⟨((-630,315,30),(-270,-570,315),(-165,-270,-630)),0,0,48⟩
/-- Rotation entry 1070 in the panel certificates modulo 47. -/
def e47_1070 : Entry := ⟨((-575,80,400),(-400,25,-580),(80,700,-25)),3,0,7⟩
/-- Rotation entry 1071 in the panel certificates modulo 47. -/
def e47_1071 : Entry := ⟨((575,400,80),(400,-580,25),(-80,-25,700)),3,0,23⟩
/-- Rotation entry 1072 in the panel certificates modulo 47. -/
def e47_1072 : Entry := ⟨((160,620,295),(680,-185,20),(-95,-280,640)),3,0,29⟩
/-- Rotation entry 1073 in the panel certificates modulo 47. -/
def e47_1073 : Entry := ⟨((455,280,460),(140,520,-455),(-520,385,280)),4,0,7⟩
/-- Rotation entry 1074 in the panel certificates modulo 47. -/
def e47_1074 : Entry := ⟨((-620,335,20),(-305,-580,260),(-140,-220,-655)),4,0,23⟩
/-- Rotation entry 1075 in the panel certificates modulo 47. -/
def e47_1075 : Entry := ⟨((-280,640,-95),(-620,-295,-160),(-185,20,680)),4,0,25⟩
/-- Rotation entry 1076 in the panel certificates modulo 47. -/
def e47_1076 : Entry := ⟨((260,655,-20),(580,-220,335),(-305,140,620)),4,0,29⟩
/-- Rotation entry 1077 in the panel certificates modulo 47. -/
def e47_1077 : Entry := ⟨((-640,-95,280),(20,-680,-185),(295,-160,620)),4,0,40⟩
/-- Rotation entry 1078 in the panel certificates modulo 47. -/
def e47_1078 : Entry := ⟨((160,620,-295),(-680,185,20),(95,280,640)),4,0,43⟩
/-- Rotation entry 1079 in the panel certificates modulo 47. -/
def e47_1079 : Entry := ⟨((-270,246,603),(570,405,90),(315,-522,354)),0,5,24⟩
/-- Rotation entry 1080 in the panel certificates modulo 47. -/
def e47_1080 : Entry := ⟨((-30,693,-126),(630,-30,-315),(315,126,618)),0,5,25⟩
/-- Rotation entry 1081 in the panel certificates modulo 47. -/
def e47_1081 : Entry := ⟨((-405,-246,522),(570,-270,315),(90,603,354)),0,5,36⟩
/-- Rotation entry 1082 in the panel certificates modulo 47. -/
def e47_1082 : Entry := ⟨((-645,162,-234),(270,165,-630),(90,666,213)),0,5,43⟩
/-- Rotation entry 1083 in the panel certificates modulo 47. -/
def e47_1083 : Entry := ⟨((-315,630,30),(570,270,315),(-270,-165,630)),0,0,43⟩
/-- Rotation entry 1084 in the panel certificates modulo 47. -/
def e47_1084 : Entry := ⟨((-80,665,-220),(545,-80,-440),(440,220,505)),4,0,27⟩
/-- Rotation entry 1085 in the panel certificates modulo 47. -/
def e47_1085 : Entry := ⟨((295,620,-160),(20,-185,-680),(-640,280,-95)),4,0,30⟩
/-- Rotation entry 1086 in the panel certificates modulo 47. -/
def e47_1086 : Entry := ⟨((295,-160,620),(20,-680,-185),(-640,-95,280)),4,0,40⟩
/-- Rotation entry 1087 in the panel certificates modulo 47. -/
def e47_1087 : Entry := ⟨((-405,-510,270),(510,-162,459),(-270,459,462)),0,5,2⟩
/-- Rotation entry 1088 in the panel certificates modulo 47. -/
def e47_1088 : Entry := ⟨((-620,280,-185),(160,-95,-680),(295,640,-20)),1,0,10⟩
/-- Rotation entry 1089 in the panel certificates modulo 47. -/
def e47_1089 : Entry := ⟨((-80,400,575),(700,25,80),(25,580,-400)),2,0,10⟩
/-- Rotation entry 1090 in the panel certificates modulo 47. -/
def e47_1090 : Entry := ⟨((-400,545,-200),(500,200,-455),(-295,-400,-500)),2,0,47⟩
/-- Rotation entry 1091 in the panel certificates modulo 47. -/
def e47_1091 : Entry := ⟨((-385,280,520),(-280,460,-455),(520,455,140)),4,0,10⟩
/-- Rotation entry 1092 in the panel certificates modulo 47. -/
def e47_1092 : Entry := ⟨((-270,645,90),(18,-90,699),(-651,-270,-18)),0,2,10⟩
/-- Rotation entry 1093 in the panel certificates modulo 47. -/
def e47_1093 : Entry := ⟨((-666,165,162),(-213,-630,-234),(90,-270,645)),0,2,24⟩
/-- Rotation entry 1094 in the panel certificates modulo 47. -/
def e47_1094 : Entry := ⟨((90,270,-645),(-666,-165,-162),(-213,630,234)),0,3,21⟩
/-- Rotation entry 1095 in the panel certificates modulo 47. -/
def e47_1095 : Entry := ⟨((270,570,315),(-165,-270,630),(-630,315,-30)),0,0,26⟩
/-- Rotation entry 1096 in the panel certificates modulo 47. -/
def e47_1096 : Entry := ⟨((-20,260,655),(-620,305,-140),(335,580,-220)),3,0,31⟩
/-- Rotation entry 1097 in the panel certificates modulo 47. -/
def e47_1097 : Entry := ⟨((-500,200,-455),(400,545,-200),(-295,400,500)),3,0,46⟩
/-- Rotation entry 1098 in the panel certificates modulo 47. -/
def e47_1098 : Entry := ⟨((-651,270,-18),(-18,-90,-699),(-270,-645,90)),0,2,5⟩
/-- Rotation entry 1099 in the panel certificates modulo 47. -/
def e47_1099 : Entry := ⟨((-165,162,666),(-630,234,-213),(270,645,-90)),0,5,5⟩
/-- Rotation entry 1100 in the panel certificates modulo 47. -/
def e47_1100 : Entry := ⟨((90,678,-171),(570,-171,-378),(405,90,570)),0,5,10⟩
/-- Rotation entry 1101 in the panel certificates modulo 47. -/
def e47_1101 : Entry := ⟨((-30,315,630),(315,570,-270),(-630,270,-165)),0,0,40⟩
/-- Rotation entry 1102 in the panel certificates modulo 47. -/
def e47_1102 : Entry := ⟨((520,385,280),(455,-280,-460),(-140,520,-455)),1,0,2⟩
/-- Rotation entry 1103 in the panel certificates modulo 47. -/
def e47_1103 : Entry := ⟨((-665,-80,220),(-80,-545,-440),(-220,440,-505)),1,0,43⟩
/-- Rotation entry 1104 in the panel certificates modulo 47. -/
def e47_1104 : Entry := ⟨((-185,620,280),(-20,-295,640),(-680,-160,-95)),3,0,2⟩
/-- Rotation entry 1105 in the panel certificates modulo 47. -/
def e47_1105 : Entry := ⟨((-651,-270,-18),(18,-90,699),(-270,645,90)),0,2,10⟩
/-- Rotation entry 1106 in the panel certificates modulo 47. -/
def e47_1106 : Entry := ⟨((-160,-95,680),(295,-640,-20),(-620,-280,-185)),3,0,5⟩
/-- Rotation entry 1107 in the panel certificates modulo 47. -/
def e47_1107 : Entry := ⟨((-305,260,-580),(-620,20,335),(140,655,220)),4,0,2⟩
/-- Rotation entry 1108 in the panel certificates modulo 47. -/
def e47_1108 : Entry := ⟨((-25,580,400),(80,400,-575),(700,-25,80)),4,0,5⟩
/-- Rotation entry 1109 in the panel certificates modulo 47. -/
def e47_1109 : Entry := ⟨((160,620,-295),(95,280,640),(-680,185,20)),4,0,43⟩
/-- Rotation entry 1110 in the panel certificates modulo 47. -/
def e47_1110 : Entry := ⟨((-470,517,94),(-235,-94,-658),(-470,-470,235)),1,6,0⟩
/-- Rotation entry 1111 in the panel certificates modulo 47. -/
def e47_1111 : Entry := ⟨((-630,30,315),(-270,315,-570),(-165,-630,-270)),0,0,25⟩
/-- Rotation entry 1112 in the panel certificates modulo 47. -/
def e47_1112 : Entry := ⟨((270,315,570),(-165,630,-270),(-630,-30,315)),0,0,46⟩
/-- Rotation entry 1113 in the panel certificates modulo 47. -/
def e47_1113 : Entry := ⟨((-400,-200,545),(500,-455,200),(-295,-500,-400)),3,0,27⟩
/-- Rotation entry 1114 in the panel certificates modulo 47. -/
def e47_1114 : Entry := ⟨((-620,20,335),(-305,260,-580),(-140,-655,-220)),4,0,2⟩
/-- Rotation entry 1115 in the panel certificates modulo 47. -/
def e47_1115 : Entry := ⟨((-545,80,440),(440,220,505),(-80,665,-220)),4,0,27⟩
/-- Rotation entry 1116 in the panel certificates modulo 47. -/
def e47_1116 : Entry := ⟨((315,354,522),(270,-603,246),(570,90,-405)),0,5,23⟩
/-- Rotation entry 1117 in the panel certificates modulo 47. -/
def e47_1117 : Entry := ⟨((-405,510,270),(-270,-459,462),(-510,-162,-459)),0,6,24⟩
/-- Rotation entry 1118 in the panel certificates modulo 47. -/
def e47_1118 : Entry := ⟨((-564,0,423),(-423,0,-564),(0,-705,0)),0,2,0⟩
/-- Rotation entry 1119 in the panel certificates modulo 47. -/
def e47_1119 : Entry := ⟨((315,126,618),(-30,693,-126),(-630,30,315)),0,5,25⟩
/-- Rotation entry 1120 in the panel certificates modulo 47. -/
def e47_1120 : Entry := ⟨((658,94,-235),(-235,470,-470),(94,517,470)),2,1,0⟩
/-- Rotation entry 1121 in the panel certificates modulo 47. -/
def e47_1121 : Entry := ⟨((517,-94,-470),(-94,658,-235),(470,235,470)),3,1,0⟩
/-- Rotation entry 1122 in the panel certificates modulo 47. -/
def e47_1122 : Entry := ⟨((658,-235,94),(235,470,-470),(94,470,517)),3,2,0⟩
/-- Rotation entry 1123 in the panel certificates modulo 47. -/
def e47_1123 : Entry := ⟨((405,-270,510),(570,90,-405),(-90,-645,-270)),0,0,23⟩
/-- Rotation entry 1124 in the panel certificates modulo 47. -/
def e47_1124 : Entry := ⟨((270,-570,315),(630,315,30),(-165,270,630)),0,0,45⟩
/-- Rotation entry 1125 in the panel certificates modulo 47. -/
def e47_1125 : Entry := ⟨((-270,-570,315),(-630,315,30),(165,270,630)),0,0,48⟩
/-- Rotation entry 1126 in the panel certificates modulo 47. -/
def e47_1126 : Entry := ⟨((140,-220,655),(620,335,-20),(305,-580,-260)),2,0,3⟩
/-- Rotation entry 1127 in the panel certificates modulo 47. -/
def e47_1127 : Entry := ⟨((220,-335,-580),(-140,-620,305),(655,-20,260)),2,0,25⟩
/-- Rotation entry 1128 in the panel certificates modulo 47. -/
def e47_1128 : Entry := ⟨((500,-400,295),(455,200,-500),(200,545,400)),2,0,32⟩
/-- Rotation entry 1129 in the panel certificates modulo 47. -/
def e47_1129 : Entry := ⟨((220,-80,665),(-505,440,220),(-440,-545,80)),2,0,35⟩
/-- Rotation entry 1130 in the panel certificates modulo 47. -/
def e47_1130 : Entry := ⟨((378,-570,-171),(-171,90,-678),(-570,-405,90)),0,2,7⟩
/-- Rotation entry 1131 in the panel certificates modulo 47. -/
def e47_1131 : Entry := ⟨((-213,-630,-234),(-666,165,162),(-90,270,-645)),0,2,24⟩
/-- Rotation entry 1132 in the panel certificates modulo 47. -/
def e47_1132 : Entry := ⟨((315,270,570),(-402,-405,414),(486,-510,-27)),0,2,37⟩
/-- Rotation entry 1133 in the panel certificates modulo 47. -/
def e47_1133 : Entry := ⟨((-234,-645,-162),(-630,270,-165),(-213,-90,666)),0,2,40⟩
/-- Rotation entry 1134 in the panel certificates modulo 47. -/
def e47_1134 : Entry := ⟨((-294,-315,558),(-630,30,-315),(117,-630,-294)),0,2,47⟩
/-- Rotation entry 1135 in the panel certificates modulo 47. -/
def e47_1135 : Entry := ⟨((-570,-405,90),(90,-270,-645),(405,-510,270)),0,0,7⟩
/-- Rotation entry 1136 in the panel certificates modulo 47. -/
def e47_1136 : Entry := ⟨((-405,-270,510),(-570,90,-405),(90,-645,-270)),0,0,22⟩
/-- Rotation entry 1137 in the panel certificates modulo 47. -/
def e47_1137 : Entry := ⟨((570,-315,270),(270,630,165),(-315,-30,630)),0,0,42⟩
/-- Rotation entry 1138 in the panel certificates modulo 47. -/
def e47_1138 : Entry := ⟨((-455,-500,200),(-500,295,-400),(200,-400,-545)),2,0,43⟩
/-- Rotation entry 1139 in the panel certificates modulo 47. -/
def e47_1139 : Entry := ⟨((-165,-630,-270),(342,165,-594),(594,-270,267)),0,2,25⟩
/-- Rotation entry 1140 in the panel certificates modulo 47. -/
def e47_1140 : Entry := ⟨((270,-90,-645),(405,570,90),(510,-405,270)),0,0,1⟩
/-- Rotation entry 1141 in the panel certificates modulo 47. -/
def e47_1141 : Entry := ⟨((-270,-645,-90),(-405,90,570),(-510,270,-405)),0,0,11⟩
/-- Rotation entry 1142 in the panel certificates modulo 47. -/
def e47_1142 : Entry := ⟨((-455,-200,500),(200,545,400),(500,-400,295)),2,0,32⟩
/-- Rotation entry 1143 in the panel certificates modulo 47. -/
def e47_1143 : Entry := ⟨((580,-335,-220),(305,620,-140),(-260,-20,-655)),2,0,33⟩
/-- Rotation entry 1144 in the panel certificates modulo 47. -/
def e47_1144 : Entry := ⟨((400,-500,-295),(-545,-200,-400),(-200,-455,500)),2,0,41⟩
/-- Rotation entry 1145 in the panel certificates modulo 47. -/
def e47_1145 : Entry := ⟨((-315,-630,30),(-126,30,-693),(618,-315,-126)),0,2,36⟩
/-- Rotation entry 1146 in the panel certificates modulo 47. -/
def e47_1146 : Entry := ⟨((235,-658,94),(-470,-94,517),(470,235,470)),3,6,0⟩
/-- Rotation entry 1147 in the panel certificates modulo 47. -/
def e47_1147 : Entry := ⟨((-570,-315,270),(-270,630,165),(315,-30,630)),0,0,39⟩
/-- Rotation entry 1148 in the panel certificates modulo 47. -/
def e47_1148 : Entry := ⟨((-295,-640,-20),(160,-95,680),(-620,280,185)),2,0,4⟩
/-- Rotation entry 1149 in the panel certificates modulo 47. -/
def e47_1149 : Entry := ⟨((-140,-620,305),(655,-20,260),(-220,335,580)),2,0,25⟩
/-- Rotation entry 1150 in the panel certificates modulo 47. -/
def e47_1150 : Entry := ⟨((-570,-171,378),(-405,90,-570),(90,-678,-171)),0,6,5⟩
/-- Rotation entry 1151 in the panel certificates modulo 47. -/
def e47_1151 : Entry := ⟨((-270,-459,462),(-405,510,270),(510,162,459)),0,6,24⟩
/-- Rotation entry 1152 in the panel certificates modulo 47. -/
def e47_1152 : Entry := ⟨((-470,-470,-235),(-517,470,94),(94,235,-658)),2,2,0⟩
/-- Rotation entry 1153 in the panel certificates modulo 47. -/
def e47_1153 : Entry := ⟨((-470,-470,-235),(-235,-94,658),(470,-517,94)),2,5,0⟩
/-- Rotation entry 1154 in the panel certificates modulo 47. -/
def e47_1154 : Entry := ⟨((470,-470,-235),(235,-94,658),(-470,-517,94)),3,5,0⟩
/-- Rotation entry 1155 in the panel certificates modulo 47. -/
def e47_1155 : Entry := ⟨((470,-470,-235),(517,470,94),(-94,235,-658)),3,3,0⟩
/-- Rotation entry 1156 in the panel certificates modulo 47. -/
def e47_1156 : Entry := ⟨((-235,-658,94),(470,-94,517),(-470,235,470)),2,6,0⟩
/-- Rotation entry 1157 in the panel certificates modulo 47. -/
def e47_1157 : Entry := ⟨((295,-640,-20),(-160,-95,680),(620,280,185)),3,0,5⟩
/-- Rotation entry 1158 in the panel certificates modulo 47. -/
def e47_1158 : Entry := ⟨((-140,-220,655),(-620,335,-20),(-305,-580,-260)),3,0,6⟩
/-- Rotation entry 1159 in the panel certificates modulo 47. -/
def e47_1159 : Entry := ⟨((140,-620,305),(-655,-20,260),(220,335,580)),3,0,28⟩
/-- Rotation entry 1160 in the panel certificates modulo 47. -/
def e47_1160 : Entry := ⟨((-220,-80,665),(505,440,220),(440,-545,80)),3,0,30⟩
/-- Rotation entry 1161 in the panel certificates modulo 47. -/
def e47_1161 : Entry := ⟨((-580,-335,-220),(-305,620,-140),(260,-20,-655)),3,0,32⟩
/-- Rotation entry 1162 in the panel certificates modulo 47. -/
def e47_1162 : Entry := ⟨((455,-200,500),(-200,545,400),(-500,-400,295)),3,0,33⟩
/-- Rotation entry 1163 in the panel certificates modulo 47. -/
def e47_1163 : Entry := ⟨((-400,-500,-295),(545,-200,-400),(200,-455,500)),3,0,40⟩
/-- Rotation entry 1164 in the panel certificates modulo 47. -/
def e47_1164 : Entry := ⟨((570,-171,378),(405,90,-570),(-90,-678,-171)),0,6,4⟩
/-- Rotation entry 1165 in the panel certificates modulo 47. -/
def e47_1165 : Entry := ⟨((270,-459,462),(405,510,270),(-510,162,459)),0,6,21⟩
/-- Rotation entry 1166 in the panel certificates modulo 47. -/
def e47_1166 : Entry := ⟨((-658,-235,94),(-235,470,-470),(-94,470,517)),2,3,0⟩
/-- Rotation entry 1167 in the panel certificates modulo 47. -/
def e47_1167 : Entry := ⟨((570,-405,90),(-90,-270,-645),(-405,-510,270)),0,0,2⟩
/-- Rotation entry 1168 in the panel certificates modulo 47. -/
def e47_1168 : Entry := ⟨((213,-630,-234),(666,165,162),(90,270,-645)),0,3,21⟩
/-- Rotation entry 1169 in the panel certificates modulo 47. -/
def e47_1169 : Entry := ⟨((165,-630,-270),(-342,165,-594),(-594,-270,267)),0,3,28⟩
/-- Rotation entry 1170 in the panel certificates modulo 47. -/
def e47_1170 : Entry := ⟨((315,-630,30),(126,30,-693),(-618,-315,-126)),0,3,29⟩
/-- Rotation entry 1171 in the panel certificates modulo 47. -/
def e47_1171 : Entry := ⟨((234,-645,-162),(630,270,-165),(213,-90,666)),0,3,41⟩
/-- Rotation entry 1172 in the panel certificates modulo 47. -/
def e47_1172 : Entry := ⟨((294,-315,558),(630,30,-315),(-117,-630,-294)),0,3,46⟩
/-- Rotation entry 1173 in the panel certificates modulo 47. -/
def e47_1173 : Entry := ⟨((-500,-400,295),(-455,200,-500),(-200,545,400)),3,0,33⟩
/-- Rotation entry 1174 in the panel certificates modulo 47. -/
def e47_1174 : Entry := ⟨((455,-500,200),(500,295,-400),(-200,-400,-545)),3,0,38⟩
/-- Rotation entry 1175 in the panel certificates modulo 47. -/
def e47_1175 : Entry := ⟨((-517,-94,-470),(94,658,-235),(-470,235,470)),2,4,0⟩
/-- Rotation entry 1176 in the panel certificates modulo 47. -/
def e47_1176 : Entry := ⟨((-658,94,-235),(235,470,-470),(-94,517,470)),3,4,0⟩
/-- Rotation entry 1177 in the panel certificates modulo 47. -/
def e47_1177 : Entry := ⟨((-220,-335,-580),(140,-620,305),(-655,-20,260)),3,0,28⟩
/-- Rotation entry 1178 in the panel certificates modulo 47. -/
def e47_1178 : Entry := ⟨((-378,-570,-171),(171,90,-678),(570,-405,90)),0,3,2⟩
/-- Rotation entry 1179 in the panel certificates modulo 47. -/
def e47_1179 : Entry := ⟨((-315,270,570),(402,-405,414),(-486,-510,-27)),0,3,44⟩
/-- Rotation entry 1180 in the panel certificates modulo 47. -/
def e47_1180 : Entry := ⟨((-90,-270,645),(-405,-510,-270),(570,-405,-90)),0,0,21⟩
/-- Rotation entry 1181 in the panel certificates modulo 47. -/
def e47_1181 : Entry := ⟨((90,-270,645),(405,-510,-270),(-570,-405,-90)),0,0,24⟩
/-- Rotation entry 1182 in the panel certificates modulo 47. -/
def e47_1182 : Entry := ⟨((545,440,80),(-440,505,220),(80,-220,665)),1,0,46⟩
/-- Rotation entry 1183 in the panel certificates modulo 47. -/
def e47_1183 : Entry := ⟨((-185,680,-20),(-280,-95,-640),(-620,-160,295)),3,0,26⟩
/-- Rotation entry 1184 in the panel certificates modulo 47. -/
def e47_1184 : Entry := ⟨((405,270,510),(270,462,-459),(510,-459,-162)),0,5,3⟩
/-- Rotation entry 1185 in the panel certificates modulo 47. -/
def e47_1185 : Entry := ⟨((270,603,246),(570,-90,-405),(-315,354,-522)),0,6,3⟩
/-- Rotation entry 1186 in the panel certificates modulo 47. -/
def e47_1186 : Entry := ⟨((-315,522,354),(-270,246,-603),(-570,-405,90)),0,6,7⟩
/-- Rotation entry 1187 in the panel certificates modulo 47. -/
def e47_1187 : Entry := ⟨((-260,-20,655),(-580,335,-220),(305,620,140)),1,0,39⟩
/-- Rotation entry 1188 in the panel certificates modulo 47. -/
def e47_1188 : Entry := ⟨((280,-95,640),(620,-160,-295),(185,680,20)),1,0,45⟩
/-- Rotation entry 1189 in the panel certificates modulo 47. -/
def e47_1189 : Entry := ⟨((-160,295,620),(-680,20,-185),(95,640,-280)),3,0,39⟩
/-- Rotation entry 1190 in the panel certificates modulo 47. -/
def e47_1190 : Entry := ⟨((-90,-171,678),(-570,-378,-171),(-405,570,90)),0,6,8⟩
/-- Rotation entry 1191 in the panel certificates modulo 47. -/
def e47_1191 : Entry := ⟨((405,522,-246),(-570,315,-270),(-90,354,603)),0,6,42⟩
/-- Rotation entry 1192 in the panel certificates modulo 47. -/
def e47_1192 : Entry := ⟨((-315,618,126),(30,-126,693),(630,315,30)),0,6,45⟩
/-- Rotation entry 1193 in the panel certificates modulo 47. -/
def e47_1193 : Entry := ⟨((-160,-295,620),(680,20,185),(-95,640,280)),1,0,32⟩
/-- Rotation entry 1194 in the panel certificates modulo 47. -/
def e47_1194 : Entry := ⟨((640,280,-95),(-20,-185,-680),(-295,620,-160)),1,0,35⟩
/-- Rotation entry 1195 in the panel certificates modulo 47. -/
def e47_1195 : Entry := ⟨((-220,-80,665),(-505,-440,-220),(440,-545,80)),3,0,30⟩
/-- Rotation entry 1196 in the panel certificates modulo 47. -/
def e47_1196 : Entry := ⟨((-270,594,-267),(630,165,-270),(165,342,594)),0,6,30⟩
/-- Rotation entry 1197 in the panel certificates modulo 47. -/
def e47_1197 : Entry := ⟨((645,-234,162),(-270,-630,165),(-90,213,666)),0,6,32⟩
/-- Rotation entry 1198 in the panel certificates modulo 47. -/
def e47_1198 : Entry := ⟨((270,594,-267),(-630,165,-270),(-165,342,594)),0,6,35⟩
/-- Rotation entry 1199 in the panel certificates modulo 47. -/
def e47_1199 : Entry := ⟨((30,-126,693),(-630,-315,-30),(-315,618,126)),0,6,45⟩
/-- Rotation entry 1200 in the panel certificates modulo 47. -/
def e47_1200 : Entry := ⟨((470,-235,470),(517,94,-470),(94,658,235)),1,4,0⟩
/-- Rotation entry 1201 in the panel certificates modulo 47. -/
def e47_1201 : Entry := ⟨((517,94,470),(470,-235,-470),(94,658,-235)),2,4,0⟩
/-- Rotation entry 1202 in the panel certificates modulo 47. -/
def e47_1202 : Entry := ⟨((25,400,580),(-80,-575,400),(-700,80,-25)),1,0,9⟩
/-- Rotation entry 1203 in the panel certificates modulo 47. -/
def e47_1203 : Entry := ⟨((305,-580,260),(620,335,20),(-140,220,655)),1,0,22⟩
/-- Rotation entry 1204 in the panel certificates modulo 47. -/
def e47_1204 : Entry := ⟨((-160,-295,620),(-95,640,280),(680,20,185)),1,0,32⟩
/-- Rotation entry 1205 in the panel certificates modulo 47. -/
def e47_1205 : Entry := ⟨((160,680,-95),(-295,-20,-640),(620,-185,-280)),3,0,9⟩
/-- Rotation entry 1206 in the panel certificates modulo 47. -/
def e47_1206 : Entry := ⟨((185,280,620),(20,640,-295),(680,-95,-160)),3,0,22⟩
/-- Rotation entry 1207 in the panel certificates modulo 47. -/
def e47_1207 : Entry := ⟨((651,-18,-270),(-18,699,-90),(270,90,645)),0,4,8⟩
/-- Rotation entry 1208 in the panel certificates modulo 47. -/
def e47_1208 : Entry := ⟨((405,-414,402),(510,27,-486),(-270,-570,-315)),0,6,26⟩
/-- Rotation entry 1209 in the panel certificates modulo 47. -/
def e47_1209 : Entry := ⟨((-470,-470,235),(-470,517,94),(235,94,658)),1,6,0⟩
/-- Rotation entry 1210 in the panel certificates modulo 47. -/
def e47_1210 : Entry := ⟨((500,-455,200),(-400,-200,545),(295,500,400)),3,0,27⟩
/-- Rotation entry 1211 in the panel certificates modulo 47. -/
def e47_1211 : Entry := ⟨((620,-185,280),(-160,-680,-95),(-295,-20,640)),4,0,8⟩
/-- Rotation entry 1212 in the panel certificates modulo 47. -/
def e47_1212 : Entry := ⟨((260,-305,580),(20,-620,-335),(-655,-140,220)),4,0,9⟩
/-- Rotation entry 1213 in the panel certificates modulo 47. -/
def e47_1213 : Entry := ⟨((-520,280,385),(-455,-460,-280),(140,-455,520)),4,0,22⟩
/-- Rotation entry 1214 in the panel certificates modulo 47. -/
def e47_1214 : Entry := ⟨((220,-580,335),(655,260,20),(-140,305,620)),4,0,26⟩
/-- Rotation entry 1215 in the panel certificates modulo 47. -/
def e47_1215 : Entry := ⟨((665,220,-80),(80,-440,-545),(220,-505,440)),4,0,32⟩
/-- Rotation entry 1216 in the panel certificates modulo 47. -/
def e47_1216 : Entry := ⟨((90,-645,270),(-666,-162,-165),(-213,234,630)),0,4,3⟩
/-- Rotation entry 1217 in the panel certificates modulo 47. -/
def e47_1217 : Entry := ⟨((651,-18,270),(18,-699,-90),(270,90,-645)),0,4,9⟩
/-- Rotation entry 1218 in the panel certificates modulo 47. -/
def e47_1218 : Entry := ⟨((354,603,90),(-522,246,405),(315,-270,570)),0,4,30⟩
/-- Rotation entry 1219 in the panel certificates modulo 47. -/
def e47_1219 : Entry := ⟨((165,666,162),(630,-213,234),(-270,-90,645)),0,6,9⟩
/-- Rotation entry 1220 in the panel certificates modulo 47. -/
def e47_1220 : Entry := ⟨((-140,-220,655),(-305,-580,-260),(-620,335,-20)),3,0,6⟩
/-- Rotation entry 1221 in the panel certificates modulo 47. -/
def e47_1221 : Entry := ⟨((200,-500,455),(-400,295,500),(545,400,200)),3,0,35⟩
/-- Rotation entry 1222 in the panel certificates modulo 47. -/
def e47_1222 : Entry := ⟨((20,655,260),(-620,140,-305),(-335,-220,580)),3,0,37⟩
/-- Rotation entry 1223 in the panel certificates modulo 47. -/
def e47_1223 : Entry := ⟨((270,90,645),(-18,699,-90),(651,-18,-270)),0,4,8⟩
/-- Rotation entry 1224 in the panel certificates modulo 47. -/
def e47_1224 : Entry := ⟨((-517,94,470),(-470,-235,-470),(-94,658,-235)),3,1,0⟩
/-- Rotation entry 1225 in the panel certificates modulo 47. -/
def e47_1225 : Entry := ⟨((-470,-235,470),(-517,94,-470),(-94,658,235)),4,1,0⟩
/-- Rotation entry 1226 in the panel certificates modulo 47. -/
def e47_1226 : Entry := ⟨((385,520,280),(280,-455,460),(-520,140,455)),1,0,8⟩
/-- Rotation entry 1227 in the panel certificates modulo 47. -/
def e47_1227 : Entry := ⟨((-260,-305,580),(-20,-620,-335),(655,-140,220)),1,0,12⟩
/-- Rotation entry 1228 in the panel certificates modulo 47. -/
def e47_1228 : Entry := ⟨((-220,-580,335),(-655,260,20),(140,305,620)),1,0,27⟩
/-- Rotation entry 1229 in the panel certificates modulo 47. -/
def e47_1229 : Entry := ⟨((140,-220,655),(305,-580,-260),(620,335,-20)),2,0,3⟩
/-- Rotation entry 1230 in the panel certificates modulo 47. -/
def e47_1230 : Entry := ⟨((80,575,400),(-700,80,25),(-25,-400,580)),2,0,8⟩
/-- Rotation entry 1231 in the panel certificates modulo 47. -/
def e47_1231 : Entry := ⟨((-295,20,640),(-160,680,-95),(620,185,280)),2,0,12⟩
/-- Rotation entry 1232 in the panel certificates modulo 47. -/
def e47_1232 : Entry := ⟨((185,680,-20),(280,-95,-640),(620,-160,295)),2,0,27⟩
/-- Rotation entry 1233 in the panel certificates modulo 47. -/
def e47_1233 : Entry := ⟨((220,-80,665),(505,-440,-220),(-440,-545,80)),2,0,35⟩
/-- Rotation entry 1234 in the panel certificates modulo 47. -/
def e47_1234 : Entry := ⟨((295,20,640),(160,680,-95),(-620,185,280)),3,0,9⟩
/-- Rotation entry 1235 in the panel certificates modulo 47. -/
def e47_1235 : Entry := ⟨((-570,90,405),(-171,-678,-90),(378,-171,570)),0,1,3⟩
/-- Rotation entry 1236 in the panel certificates modulo 47. -/
def e47_1236 : Entry := ⟨((-90,-645,270),(666,-162,-165),(213,234,630)),0,1,6⟩
/-- Rotation entry 1237 in the panel certificates modulo 47. -/
def e47_1237 : Entry := ⟨((510,405,270),(-27,414,-570),(-486,402,315)),0,1,9⟩
/-- Rotation entry 1238 in the panel certificates modulo 47. -/
def e47_1238 : Entry := ⟨((-342,594,165),(-594,-267,-270),(165,270,-630)),0,1,26⟩
/-- Rotation entry 1239 in the panel certificates modulo 47. -/
def e47_1239 : Entry := ⟨((-354,603,90),(522,246,405),(-315,-270,570)),0,1,35⟩
/-- Rotation entry 1240 in the panel certificates modulo 47. -/
def e47_1240 : Entry := ⟨((570,90,405),(171,-678,-90),(-378,-171,570)),0,4,6⟩
/-- Rotation entry 1241 in the panel certificates modulo 47. -/
def e47_1241 : Entry := ⟨((-510,405,270),(27,414,-570),(486,402,315)),0,4,12⟩
/-- Rotation entry 1242 in the panel certificates modulo 47. -/
def e47_1242 : Entry := ⟨((342,594,165),(594,-267,-270),(-165,270,-630)),0,4,27⟩
/-- Rotation entry 1243 in the panel certificates modulo 47. -/
def e47_1243 : Entry := ⟨((-280,-95,640),(-620,-160,-295),(-185,680,20)),4,0,48⟩
/-- Rotation entry 1244 in the panel certificates modulo 47. -/
def e47_1244 : Entry := ⟨((-270,603,246),(-570,-90,-405),(315,354,-522)),0,6,6⟩
/-- Rotation entry 1245 in the panel certificates modulo 47. -/
def e47_1245 : Entry := ⟨((160,295,620),(680,20,-185),(-95,640,-280)),2,0,42⟩
/-- Rotation entry 1246 in the panel certificates modulo 47. -/
def e47_1246 : Entry := ⟨((-640,280,-95),(20,-185,-680),(295,620,-160)),4,0,30⟩
/-- Rotation entry 1247 in the panel certificates modulo 47. -/
def e47_1247 : Entry := ⟨((160,-295,620),(-680,20,185),(95,640,280)),4,0,33⟩
/-- Rotation entry 1248 in the panel certificates modulo 47. -/
def e47_1248 : Entry := ⟨((260,-20,655),(580,335,-220),(-305,620,140)),4,0,42⟩
/-- Rotation entry 1249 in the panel certificates modulo 47. -/
def e47_1249 : Entry := ⟨((-645,-234,162),(270,-630,165),(90,213,666)),0,6,33⟩
/-- Rotation entry 1250 in the panel certificates modulo 47. -/
def e47_1250 : Entry := ⟨((-405,522,-246),(570,315,-270),(90,354,603)),0,6,39⟩
/-- Rotation entry 1251 in the panel certificates modulo 47. -/
def e47_1251 : Entry := ⟨((-30,-126,693),(630,-315,-30),(315,618,126)),0,6,48⟩
/-- Rotation entry 1252 in the panel certificates modulo 47. -/
def e47_1252 : Entry := ⟨((-620,-185,280),(160,-680,-95),(295,-20,640)),1,0,1⟩
/-- Rotation entry 1253 in the panel certificates modulo 47. -/
def e47_1253 : Entry := ⟨((-80,575,400),(700,80,25),(25,-400,580)),3,0,1⟩
/-- Rotation entry 1254 in the panel certificates modulo 47. -/
def e47_1254 : Entry := ⟨((-385,520,280),(-280,-455,460),(520,140,455)),4,0,1⟩
/-- Rotation entry 1255 in the panel certificates modulo 47. -/
def e47_1255 : Entry := ⟨((-270,90,645),(18,699,-90),(-651,-18,-270)),0,1,1⟩
/-- Rotation entry 1256 in the panel certificates modulo 47. -/
def e47_1256 : Entry := ⟨((470,-470,235),(470,517,94),(-235,94,658)),4,6,0⟩
/-- Rotation entry 1257 in the panel certificates modulo 47. -/
def e47_1257 : Entry := ⟨((-500,-455,200),(400,-200,545),(-295,500,400)),2,0,26⟩
/-- Rotation entry 1258 in the panel certificates modulo 47. -/
def e47_1258 : Entry := ⟨((-200,-500,455),(400,295,500),(-545,400,200)),2,0,30⟩
/-- Rotation entry 1259 in the panel certificates modulo 47. -/
def e47_1259 : Entry := ⟨((-20,655,260),(620,140,-305),(335,-220,580)),2,0,44⟩
/-- Rotation entry 1260 in the panel certificates modulo 47. -/
def e47_1260 : Entry := ⟨((-651,-18,270),(-18,-699,-90),(-270,90,-645)),0,1,12⟩
/-- Rotation entry 1261 in the panel certificates modulo 47. -/
def e47_1261 : Entry := ⟨((90,-171,678),(570,-378,-171),(-405,-570,-90)),0,6,1⟩
/-- Rotation entry 1262 in the panel certificates modulo 47. -/
def e47_1262 : Entry := ⟨((-165,666,162),(-630,-213,234),(270,-90,645)),0,6,12⟩
/-- Rotation entry 1263 in the panel certificates modulo 47. -/
def e47_1263 : Entry := ⟨((520,280,385),(455,-460,-280),(-140,-455,520)),1,0,23⟩
/-- Rotation entry 1264 in the panel certificates modulo 47. -/
def e47_1264 : Entry := ⟨((-665,220,-80),(-80,-440,-545),(-220,-505,440)),1,0,33⟩
/-- Rotation entry 1265 in the panel certificates modulo 47. -/
def e47_1265 : Entry := ⟨((-185,280,620),(-20,640,-295),(-680,-95,-160)),2,0,23⟩
/-- Rotation entry 1266 in the panel certificates modulo 47. -/
def e47_1266 : Entry := ⟨((-651,-18,-270),(18,699,-90),(-270,90,645)),0,1,1⟩
/-- Rotation entry 1267 in the panel certificates modulo 47. -/
def e47_1267 : Entry := ⟨((-405,-414,402),(-510,27,-486),(270,-570,-315)),0,6,27⟩
/-- Rotation entry 1268 in the panel certificates modulo 47. -/
def e47_1268 : Entry := ⟨((-160,680,-95),(295,-20,-640),(-620,-185,-280)),2,0,12⟩
/-- Rotation entry 1269 in the panel certificates modulo 47. -/
def e47_1269 : Entry := ⟨((-25,400,580),(80,-575,400),(700,80,-25)),4,0,12⟩
/-- Rotation entry 1270 in the panel certificates modulo 47. -/
def e47_1270 : Entry := ⟨((-305,-580,260),(-620,335,20),(140,220,655)),4,0,23⟩
/-- Rotation entry 1271 in the panel certificates modulo 47. -/
def e47_1271 : Entry := ⟨((160,-295,620),(95,640,280),(-680,20,185)),4,0,33⟩
/-- Rotation entry 1272 in the panel certificates modulo 47. -/
def e47_1272 : Entry := ⟨((-545,440,80),(440,505,220),(-80,-220,665)),4,0,47⟩
/-- Rotation entry 1273 in the panel certificates modulo 47. -/
def e47_1273 : Entry := ⟨((-405,270,510),(-270,462,-459),(-510,-459,-162)),0,5,6⟩
/-- Rotation entry 1274 in the panel certificates modulo 47. -/
def e47_1274 : Entry := ⟨((315,522,354),(270,246,-603),(570,-405,90)),0,6,2⟩
/-- Rotation entry 1275 in the panel certificates modulo 47. -/
def e47_1275 : Entry := ⟨((315,618,126),(-30,-126,693),(-630,315,30)),0,6,48⟩
/-- Rotation entry 1276 in the panel certificates modulo 47. -/
def e47_1276 : Entry := ⟨((658,94,-235),(235,-470,470),(94,517,470)),2,1,0⟩
/-- Rotation entry 1277 in the panel certificates modulo 47. -/
def e47_1277 : Entry := ⟨((517,-470,-94),(-94,-235,658),(470,470,235)),2,2,0⟩
/-- Rotation entry 1278 in the panel certificates modulo 47. -/
def e47_1278 : Entry := ⟨((658,-235,94),(-235,-470,470),(94,470,517)),3,2,0⟩
/-- Rotation entry 1279 in the panel certificates modulo 47. -/
def e47_1279 : Entry := ⟨((140,655,-220),(620,-20,335),(305,-260,-580)),3,0,21⟩
/-- Rotation entry 1280 in the panel certificates modulo 47. -/
def e47_1280 : Entry := ⟨((500,295,-400),(455,-500,200),(200,400,545)),3,0,38⟩
/-- Rotation entry 1281 in the panel certificates modulo 47. -/
def e47_1281 : Entry := ⟨((220,665,-80),(-505,220,440),(-440,80,-545)),3,0,41⟩
/-- Rotation entry 1282 in the panel certificates modulo 47. -/
def e47_1282 : Entry := ⟨((220,-580,-335),(-140,305,-620),(655,260,-20)),3,0,48⟩
/-- Rotation entry 1283 in the panel certificates modulo 47. -/
def e47_1283 : Entry := ⟨((-213,-234,-630),(-666,162,165),(-90,-645,270)),0,1,6⟩
/-- Rotation entry 1284 in the panel certificates modulo 47. -/
def e47_1284 : Entry := ⟨((378,-171,-570),(-171,-678,90),(-570,90,-405)),0,1,22⟩
/-- Rotation entry 1285 in the panel certificates modulo 47. -/
def e47_1285 : Entry := ⟨((-294,558,-315),(-630,-315,30),(117,-294,-630)),0,1,27⟩
/-- Rotation entry 1286 in the panel certificates modulo 47. -/
def e47_1286 : Entry := ⟨((-234,-162,-645),(-630,-165,270),(-213,666,-90)),0,1,30⟩
/-- Rotation entry 1287 in the panel certificates modulo 47. -/
def e47_1287 : Entry := ⟨((315,570,270),(-402,414,-405),(486,-27,-510)),0,1,34⟩
/-- Rotation entry 1288 in the panel certificates modulo 47. -/
def e47_1288 : Entry := ⟨((-570,90,-405),(90,-645,-270),(405,270,-510)),0,0,22⟩
/-- Rotation entry 1289 in the panel certificates modulo 47. -/
def e47_1289 : Entry := ⟨((-455,200,-500),(-500,-400,295),(200,-545,-400)),3,0,33⟩
/-- Rotation entry 1290 in the panel certificates modulo 47. -/
def e47_1290 : Entry := ⟨((-455,500,-200),(200,400,545),(500,295,-400)),3,0,38⟩
/-- Rotation entry 1291 in the panel certificates modulo 47. -/
def e47_1291 : Entry := ⟨((580,-220,-335),(305,-140,620),(-260,-655,-20)),3,0,43⟩
/-- Rotation entry 1292 in the panel certificates modulo 47. -/
def e47_1292 : Entry := ⟨((-315,30,-630),(-126,-693,30),(618,-126,-315)),0,1,39⟩
/-- Rotation entry 1293 in the panel certificates modulo 47. -/
def e47_1293 : Entry := ⟨((-165,-270,-630),(342,-594,165),(594,267,-270)),0,1,48⟩
/-- Rotation entry 1294 in the panel certificates modulo 47. -/
def e47_1294 : Entry := ⟨((235,94,-658),(-470,517,-94),(470,470,235)),2,5,0⟩
/-- Rotation entry 1295 in the panel certificates modulo 47. -/
def e47_1295 : Entry := ⟨((-295,-20,-640),(160,680,-95),(-620,185,280)),3,0,9⟩
/-- Rotation entry 1296 in the panel certificates modulo 47. -/
def e47_1296 : Entry := ⟨((-140,305,-620),(655,260,-20),(-220,580,335)),3,0,48⟩
/-- Rotation entry 1297 in the panel certificates modulo 47. -/
def e47_1297 : Entry := ⟨((-270,462,-459),(-405,270,510),(510,459,162)),0,5,6⟩
/-- Rotation entry 1298 in the panel certificates modulo 47. -/
def e47_1298 : Entry := ⟨((90,-171,-678),(-405,-570,90),(-570,378,-171)),0,5,12⟩
/-- Rotation entry 1299 in the panel certificates modulo 47. -/
def e47_1299 : Entry := ⟨((470,-235,-470),(235,658,-94),(-470,94,-517)),2,6,0⟩
/-- Rotation entry 1300 in the panel certificates modulo 47. -/
def e47_1300 : Entry := ⟨((-470,-235,-470),(-517,94,470),(94,-658,235)),3,1,0⟩
/-- Rotation entry 1301 in the panel certificates modulo 47. -/
def e47_1301 : Entry := ⟨((-470,-235,-470),(-235,658,-94),(470,94,-517)),3,6,0⟩
/-- Rotation entry 1302 in the panel certificates modulo 47. -/
def e47_1302 : Entry := ⟨((-235,94,-658),(470,517,-94),(-470,470,235)),3,5,0⟩
/-- Rotation entry 1303 in the panel certificates modulo 47. -/
def e47_1303 : Entry := ⟨((295,-20,-640),(-160,680,-95),(620,185,280)),2,0,12⟩
/-- Rotation entry 1304 in the panel certificates modulo 47. -/
def e47_1304 : Entry := ⟨((-140,655,-220),(-620,-20,335),(-305,-260,-580)),2,0,24⟩
/-- Rotation entry 1305 in the panel certificates modulo 47. -/
def e47_1305 : Entry := ⟨((-580,-220,-335),(-305,-140,620),(260,-655,-20)),2,0,38⟩
/-- Rotation entry 1306 in the panel certificates modulo 47. -/
def e47_1306 : Entry := ⟨((-220,665,-80),(505,220,440),(440,80,-545)),2,0,40⟩
/-- Rotation entry 1307 in the panel certificates modulo 47. -/
def e47_1307 : Entry := ⟨((455,500,-200),(-200,400,545),(-500,295,-400)),2,0,43⟩
/-- Rotation entry 1308 in the panel certificates modulo 47. -/
def e47_1308 : Entry := ⟨((140,305,-620),(-655,260,-20),(220,580,335)),2,0,45⟩
/-- Rotation entry 1309 in the panel certificates modulo 47. -/
def e47_1309 : Entry := ⟨((270,462,-459),(405,270,510),(-510,459,162)),0,5,3⟩
/-- Rotation entry 1310 in the panel certificates modulo 47. -/
def e47_1310 : Entry := ⟨((-90,-171,-678),(405,-570,90),(570,378,-171)),0,5,9⟩
/-- Rotation entry 1311 in the panel certificates modulo 47. -/
def e47_1311 : Entry := ⟨((-658,94,-235),(-235,-470,470),(-94,517,470)),3,4,0⟩
/-- Rotation entry 1312 in the panel certificates modulo 47. -/
def e47_1312 : Entry := ⟨((570,90,-405),(-90,-645,-270),(-405,270,-510)),0,0,23⟩
/-- Rotation entry 1313 in the panel certificates modulo 47. -/
def e47_1313 : Entry := ⟨((213,-234,-630),(666,162,165),(90,-645,270)),0,4,3⟩
/-- Rotation entry 1314 in the panel certificates modulo 47. -/
def e47_1314 : Entry := ⟨((294,558,-315),(630,-315,30),(-117,-294,-630)),0,4,26⟩
/-- Rotation entry 1315 in the panel certificates modulo 47. -/
def e47_1315 : Entry := ⟨((234,-162,-645),(630,-165,270),(213,666,-90)),0,4,35⟩
/-- Rotation entry 1316 in the panel certificates modulo 47. -/
def e47_1316 : Entry := ⟨((315,30,-630),(126,-693,30),(-618,-126,-315)),0,4,42⟩
/-- Rotation entry 1317 in the panel certificates modulo 47. -/
def e47_1317 : Entry := ⟨((165,-270,-630),(-342,-594,165),(-594,267,-270)),0,4,45⟩
/-- Rotation entry 1318 in the panel certificates modulo 47. -/
def e47_1318 : Entry := ⟨((455,200,-500),(500,-400,295),(-200,-545,-400)),2,0,32⟩
/-- Rotation entry 1319 in the panel certificates modulo 47. -/
def e47_1319 : Entry := ⟨((-500,295,-400),(-455,-500,200),(-200,400,545)),2,0,43⟩
/-- Rotation entry 1320 in the panel certificates modulo 47. -/
def e47_1320 : Entry := ⟨((-658,-235,94),(235,-470,470),(-94,470,517)),2,3,0⟩
/-- Rotation entry 1321 in the panel certificates modulo 47. -/
def e47_1321 : Entry := ⟨((-517,-470,-94),(94,-235,658),(-470,470,235)),3,3,0⟩
/-- Rotation entry 1322 in the panel certificates modulo 47. -/
def e47_1322 : Entry := ⟨((-220,-580,-335),(140,305,-620),(-655,260,-20)),2,0,45⟩
/-- Rotation entry 1323 in the panel certificates modulo 47. -/
def e47_1323 : Entry := ⟨((-378,-171,-570),(171,-678,90),(570,90,-405)),0,4,23⟩
/-- Rotation entry 1324 in the panel certificates modulo 47. -/
def e47_1324 : Entry := ⟨((-315,570,270),(402,414,-405),(-486,-27,-510)),0,4,31⟩
/-- Rotation entry 1325 in the panel certificates modulo 47. -/
def e47_1325 : Entry := ⟨((470,-235,-470),(517,94,470),(-94,-658,235)),2,4,0⟩
/-- Rotation entry 1326 in the panel certificates modulo 47. -/
def e47_1326 : Entry := ⟨((405,-510,-270),(90,-270,645),(570,405,90)),0,0,24⟩
/-- Rotation entry 1327 in the panel certificates modulo 47. -/
def e47_1327 : Entry := ⟨((400,575,80),(-580,400,25),(25,80,-700)),4,0,16⟩
/-- Rotation entry 1328 in the panel certificates modulo 47. -/
def e47_1328 : Entry := ⟨((400,80,575),(-580,25,400),(25,-700,80)),4,0,18⟩
/-- Rotation entry 1329 in the panel certificates modulo 47. -/
def e47_1329 : Entry := ⟨((570,-90,-405),(-171,-678,-90),(378,-171,570)),0,1,3⟩
/-- Rotation entry 1330 in the panel certificates modulo 47. -/
def e47_1330 : Entry := ⟨((90,-405,-570),(354,522,-315),(603,-246,270)),0,1,20⟩
/-- Rotation entry 1331 in the panel certificates modulo 47. -/
def e47_1331 : Entry := ⟨((90,270,-645),(18,-651,-270),(699,-18,90)),0,1,21⟩
/-- Rotation entry 1332 in the panel certificates modulo 47. -/
def e47_1332 : Entry := ⟨((570,-90,405),(-171,-678,90),(-378,171,570)),0,1,22⟩
/-- Rotation entry 1333 in the panel certificates modulo 47. -/
def e47_1333 : Entry := ⟨((270,-315,570),(-603,-354,90),(246,-522,-405)),0,1,25⟩
/-- Rotation entry 1334 in the panel certificates modulo 47. -/
def e47_1334 : Entry := ⟨((342,-594,-165),(-594,-267,-270),(165,270,-630)),0,1,26⟩
/-- Rotation entry 1335 in the panel certificates modulo 47. -/
def e47_1335 : Entry := ⟨((315,570,270),(-486,27,510),(402,-414,405)),0,1,34⟩
/-- Rotation entry 1336 in the panel certificates modulo 47. -/
def e47_1336 : Entry := ⟨((522,246,-405),(-315,-270,-570),(-354,603,-90)),0,1,37⟩
/-- Rotation entry 1337 in the panel certificates modulo 47. -/
def e47_1337 : Entry := ⟨((570,405,-90),(-171,90,-678),(-378,570,171)),0,2,7⟩
/-- Rotation entry 1338 in the panel certificates modulo 47. -/
def e47_1338 : Entry := ⟨((90,-570,-405),(354,-315,522),(603,270,-246)),0,2,14⟩
/-- Rotation entry 1339 in the panel certificates modulo 47. -/
def e47_1339 : Entry := ⟨((342,-165,-594),(-594,-270,-267),(165,-630,270)),0,2,46⟩
/-- Rotation entry 1340 in the panel certificates modulo 47. -/
def e47_1340 : Entry := ⟨((-25,-80,-700),(-580,400,-25),(400,575,-80)),3,0,19⟩
/-- Rotation entry 1341 in the panel certificates modulo 47. -/
def e47_1341 : Entry := ⟨((580,-25,400),(25,-700,-80),(400,80,-575)),3,0,20⟩
/-- Rotation entry 1342 in the panel certificates modulo 47. -/
def e47_1342 : Entry := ⟨((570,-90,-405),(270,603,246),(315,-354,522)),0,6,3⟩
/-- Rotation entry 1343 in the panel certificates modulo 47. -/
def e47_1343 : Entry := ⟨((570,-270,-315),(-90,-603,354),(405,246,522)),0,6,38⟩
/-- Rotation entry 1344 in the panel certificates modulo 47. -/
def e47_1344 : Entry := ⟨((-30,-315,-630),(-630,294,-117),(-315,-558,294)),0,6,41⟩
/-- Rotation entry 1345 in the panel certificates modulo 47. -/
def e47_1345 : Entry := ⟨((392,-185,-556),(-569,-280,-308),(140,-620,305)),3,3,28⟩
/-- Rotation entry 1346 in the panel certificates modulo 47. -/
def e47_1346 : Entry := ⟨((580,400,-25),(25,-80,-700),(400,-575,80)),2,0,14⟩
/-- Rotation entry 1347 in the panel certificates modulo 47. -/
def e47_1347 : Entry := ⟨((570,-405,-90),(270,246,603),(315,522,-354)),0,5,21⟩
/-- Rotation entry 1348 in the panel certificates modulo 47. -/
def e47_1348 : Entry := ⟨((570,-315,-270),(-90,354,-603),(405,522,246)),0,5,32⟩
/-- Rotation entry 1349 in the panel certificates modulo 47. -/
def e47_1349 : Entry := ⟨((-30,-630,-315),(-630,-117,294),(-315,294,-558)),0,5,35⟩
/-- Rotation entry 1350 in the panel certificates modulo 47. -/
def e47_1350 : Entry := ⟨((392,-556,-185),(-569,-308,-280),(140,305,-620)),2,4,45⟩
/-- Rotation entry 1351 in the panel certificates modulo 47. -/
def e47_1351 : Entry := ⟨((-405,-510,-270),(-90,-270,645),(-570,405,90)),0,0,21⟩
/-- Rotation entry 1352 in the panel certificates modulo 47. -/
def e47_1352 : Entry := ⟨((-400,80,575),(580,25,400),(-25,-700,80)),1,0,15⟩
/-- Rotation entry 1353 in the panel certificates modulo 47. -/
def e47_1353 : Entry := ⟨((-400,575,80),(580,400,25),(-25,80,-700)),1,0,17⟩
/-- Rotation entry 1354 in the panel certificates modulo 47. -/
def e47_1354 : Entry := ⟨((-570,405,-90),(171,90,-678),(378,570,171)),0,3,2⟩
/-- Rotation entry 1355 in the panel certificates modulo 47. -/
def e47_1355 : Entry := ⟨((-90,-645,270),(-18,-270,-651),(-699,90,-18)),0,3,6⟩
/-- Rotation entry 1356 in the panel certificates modulo 47. -/
def e47_1356 : Entry := ⟨((-90,-570,-405),(-354,-315,522),(-603,270,-246)),0,3,19⟩
/-- Rotation entry 1357 in the panel certificates modulo 47. -/
def e47_1357 : Entry := ⟨((-570,-405,-90),(171,-90,-678),(-378,570,-171)),0,3,24⟩
/-- Rotation entry 1358 in the panel certificates modulo 47. -/
def e47_1358 : Entry := ⟨((-522,-405,246),(315,-570,-270),(354,-90,603)),0,3,31⟩
/-- Rotation entry 1359 in the panel certificates modulo 47. -/
def e47_1359 : Entry := ⟨((-270,570,-315),(603,90,-354),(-246,-405,-522)),0,3,45⟩
/-- Rotation entry 1360 in the panel certificates modulo 47. -/
def e47_1360 : Entry := ⟨((-342,-165,-594),(594,-270,-267),(-165,-630,270)),0,3,47⟩
/-- Rotation entry 1361 in the panel certificates modulo 47. -/
def e47_1361 : Entry := ⟨((-90,-405,-570),(-354,522,-315),(-603,-246,270)),0,4,13⟩
/-- Rotation entry 1362 in the panel certificates modulo 47. -/
def e47_1362 : Entry := ⟨((-570,-90,405),(171,-678,90),(378,171,570)),0,4,23⟩
/-- Rotation entry 1363 in the panel certificates modulo 47. -/
def e47_1363 : Entry := ⟨((-342,-594,-165),(594,-267,-270),(-165,270,-630)),0,4,27⟩
/-- Rotation entry 1364 in the panel certificates modulo 47. -/
def e47_1364 : Entry := ⟨((-580,-25,400),(-25,-700,-80),(-400,80,-575)),2,0,13⟩
/-- Rotation entry 1365 in the panel certificates modulo 47. -/
def e47_1365 : Entry := ⟨((25,-80,-700),(580,400,-25),(-400,575,-80)),2,0,14⟩
/-- Rotation entry 1366 in the panel certificates modulo 47. -/
def e47_1366 : Entry := ⟨((-570,-90,-405),(-270,603,246),(-315,-354,522)),0,6,6⟩
/-- Rotation entry 1367 in the panel certificates modulo 47. -/
def e47_1367 : Entry := ⟨((30,-315,-630),(630,294,-117),(-315,558,-294)),0,6,40⟩
/-- Rotation entry 1368 in the panel certificates modulo 47. -/
def e47_1368 : Entry := ⟨((-570,-270,-315),(90,-603,354),(-405,246,522)),0,6,43⟩
/-- Rotation entry 1369 in the panel certificates modulo 47. -/
def e47_1369 : Entry := ⟨((-392,-185,-556),(569,-280,-308),(-140,-620,305)),2,2,25⟩
/-- Rotation entry 1370 in the panel certificates modulo 47. -/
def e47_1370 : Entry := ⟨((-580,400,-25),(-25,-80,-700),(-400,-575,80)),3,0,19⟩
/-- Rotation entry 1371 in the panel certificates modulo 47. -/
def e47_1371 : Entry := ⟨((-570,-405,-90),(-270,246,603),(-315,522,-354)),0,5,24⟩
/-- Rotation entry 1372 in the panel certificates modulo 47. -/
def e47_1372 : Entry := ⟨((30,-630,-315),(630,-117,294),(-315,-294,558)),0,5,30⟩
/-- Rotation entry 1373 in the panel certificates modulo 47. -/
def e47_1373 : Entry := ⟨((-570,-315,-270),(90,354,-603),(-405,522,246)),0,5,33⟩
/-- Rotation entry 1374 in the panel certificates modulo 47. -/
def e47_1374 : Entry := ⟨((-392,-556,-185),(569,-308,-280),(-140,305,-620)),3,1,48⟩
/-- Rotation entry 1375 in the panel certificates modulo 47. -/
def e47_1375 : Entry := ⟨((-90,645,-270),(-405,-270,-510),(570,-90,-405)),0,0,3⟩
/-- Rotation entry 1376 in the panel certificates modulo 47. -/
def e47_1376 : Entry := ⟨((25,580,400),(-80,400,-575),(700,25,-80)),1,0,4⟩
/-- Rotation entry 1377 in the panel certificates modulo 47. -/
def e47_1377 : Entry := ⟨((160,295,620),(-680,-20,185),(-95,640,-280)),2,0,42⟩
/-- Rotation entry 1378 in the panel certificates modulo 47. -/
def e47_1378 : Entry := ⟨((342,-165,594),(165,-630,-270),(594,270,-267)),0,3,28⟩
/-- Rotation entry 1379 in the panel certificates modulo 47. -/
def e47_1379 : Entry := ⟨((294,-315,558),(630,30,-315),(117,630,294)),0,3,46⟩
/-- Rotation entry 1380 in the panel certificates modulo 47. -/
def e47_1380 : Entry := ⟨((570,-90,405),(-270,-603,246),(315,-354,-522)),0,5,22⟩
/-- Rotation entry 1381 in the panel certificates modulo 47. -/
def e47_1381 : Entry := ⟨((570,405,-90),(-270,246,-603),(315,-522,-354)),0,6,7⟩
/-- Rotation entry 1382 in the panel certificates modulo 47. -/
def e47_1382 : Entry := ⟨((20,260,655),(-620,-305,140),(-335,580,-220)),2,0,34⟩
/-- Rotation entry 1383 in the panel certificates modulo 47. -/
def e47_1383 : Entry := ⟨((220,505,-440),(665,-220,80),(80,440,545)),1,0,33⟩
/-- Rotation entry 1384 in the panel certificates modulo 47. -/
def e47_1384 : Entry := ⟨((-400,200,545),(-500,-455,-200),(-295,500,-400)),1,0,48⟩
/-- Rotation entry 1385 in the panel certificates modulo 47. -/
def e47_1385 : Entry := ⟨((-295,500,400),(400,-200,545),(-500,-455,200)),2,0,26⟩
/-- Rotation entry 1386 in the panel certificates modulo 47. -/
def e47_1386 : Entry := ⟨((-220,440,505),(665,80,220),(80,545,-440)),2,0,29⟩
/-- Rotation entry 1387 in the panel certificates modulo 47. -/
def e47_1387 : Entry := ⟨((305,620,-140),(580,-335,-220),(260,20,655)),2,0,33⟩
/-- Rotation entry 1388 in the panel certificates modulo 47. -/
def e47_1388 : Entry := ⟨((570,270,-315),(-414,405,-402),(27,510,486)),0,2,29⟩
/-- Rotation entry 1389 in the panel certificates modulo 47. -/
def e47_1389 : Entry := ⟨((-354,-90,603),(522,-405,246),(315,570,270)),0,2,34⟩
/-- Rotation entry 1390 in the panel certificates modulo 47. -/
def e47_1390 : Entry := ⟨((-185,556,-392),(280,-308,-569),(-620,-305,-140)),1,5,40⟩
/-- Rotation entry 1391 in the panel certificates modulo 47. -/
def e47_1391 : Entry := ⟨((-647,280,-4),(-200,-455,500),(196,460,497)),2,3,41⟩
/-- Rotation entry 1392 in the panel certificates modulo 47. -/
def e47_1392 : Entry := ⟨((295,500,400),(-400,-200,545),(500,-455,200)),3,0,27⟩
/-- Rotation entry 1393 in the panel certificates modulo 47. -/
def e47_1393 : Entry := ⟨((-305,620,-140),(-580,-335,-220),(-260,20,655)),3,0,32⟩
/-- Rotation entry 1394 in the panel certificates modulo 47. -/
def e47_1394 : Entry := ⟨((220,440,505),(-665,80,220),(-80,545,-440)),3,0,36⟩
/-- Rotation entry 1395 in the panel certificates modulo 47. -/
def e47_1395 : Entry := ⟨((-220,505,-440),(-665,-220,80),(-80,440,545)),4,0,32⟩
/-- Rotation entry 1396 in the panel certificates modulo 47. -/
def e47_1396 : Entry := ⟨((400,200,545),(500,-455,-200),(295,500,-400)),4,0,45⟩
/-- Rotation entry 1397 in the panel certificates modulo 47. -/
def e47_1397 : Entry := ⟨((354,-90,603),(-522,-405,246),(-315,570,270)),0,3,31⟩
/-- Rotation entry 1398 in the panel certificates modulo 47. -/
def e47_1398 : Entry := ⟨((-570,270,-315),(414,405,-402),(-27,510,486)),0,3,36⟩
/-- Rotation entry 1399 in the panel certificates modulo 47. -/
def e47_1399 : Entry := ⟨((647,280,-4),(200,-455,500),(-196,460,497)),3,2,40⟩
/-- Rotation entry 1400 in the panel certificates modulo 47. -/
def e47_1400 : Entry := ⟨((185,556,-392),(-280,-308,-569),(620,-305,-140)),4,5,41⟩
/-- Rotation entry 1401 in the panel certificates modulo 47. -/
def e47_1401 : Entry := ⟨((-20,260,655),(620,-305,140),(335,580,-220)),3,0,31⟩
/-- Rotation entry 1402 in the panel certificates modulo 47. -/
def e47_1402 : Entry := ⟨((90,645,-270),(405,-270,-510),(-570,-90,-405)),0,0,6⟩
/-- Rotation entry 1403 in the panel certificates modulo 47. -/
def e47_1403 : Entry := ⟨((-160,295,620),(680,-20,185),(95,640,-280)),3,0,39⟩
/-- Rotation entry 1404 in the panel certificates modulo 47. -/
def e47_1404 : Entry := ⟨((-25,580,400),(80,400,-575),(-700,25,-80)),4,0,5⟩
/-- Rotation entry 1405 in the panel certificates modulo 47. -/
def e47_1405 : Entry := ⟨((-342,-165,594),(-165,-630,-270),(-594,270,-267)),0,2,25⟩
/-- Rotation entry 1406 in the panel certificates modulo 47. -/
def e47_1406 : Entry := ⟨((-294,-315,558),(-630,30,-315),(-117,630,294)),0,2,47⟩
/-- Rotation entry 1407 in the panel certificates modulo 47. -/
def e47_1407 : Entry := ⟨((-570,-90,405),(270,-603,246),(-315,-354,-522)),0,5,23⟩
/-- Rotation entry 1408 in the panel certificates modulo 47. -/
def e47_1408 : Entry := ⟨((-570,405,-90),(270,246,-603),(-315,-522,-354)),0,6,2⟩
/-- Rotation entry 1409 in the panel certificates modulo 47. -/
def e47_1409 : Entry := ⟨((-235,-470,470),(-658,94,-235),(94,-517,-470)),3,4,0⟩
/-- Rotation entry 1410 in the panel certificates modulo 47. -/
def e47_1410 : Entry := ⟨((-20,-335,620),(-655,-220,-140),(260,-580,-305)),2,0,11⟩
/-- Rotation entry 1411 in the panel certificates modulo 47. -/
def e47_1411 : Entry := ⟨((414,27,570),(-405,510,270),(-402,-486,315)),0,1,24⟩
/-- Rotation entry 1412 in the panel certificates modulo 47. -/
def e47_1412 : Entry := ⟨((270,-315,570),(603,354,-90),(246,-522,-405)),0,1,25⟩
/-- Rotation entry 1413 in the panel certificates modulo 47. -/
def e47_1413 : Entry := ⟨((693,-126,-30),(30,315,-630),(126,618,315)),0,1,31⟩
/-- Rotation entry 1414 in the panel certificates modulo 47. -/
def e47_1414 : Entry := ⟨((486,-27,510),(315,570,-270),(402,-414,-405)),0,1,40⟩
/-- Rotation entry 1415 in the panel certificates modulo 47. -/
def e47_1415 : Entry := ⟨((117,-294,630),(-630,-315,-30),(294,-558,-315)),0,1,45⟩
/-- Rotation entry 1416 in the panel certificates modulo 47. -/
def e47_1416 : Entry := ⟨((584,-88,385),(385,280,-520),(88,-641,-280)),2,1,5⟩
/-- Rotation entry 1417 in the panel certificates modulo 47. -/
def e47_1417 : Entry := ⟨((200,-400,-545),(64,577,-400),(673,64,200)),2,1,43⟩
/-- Rotation entry 1418 in the panel certificates modulo 47. -/
def e47_1418 : Entry := ⟨((161,-520,448),(-248,385,536),(-640,-280,-95)),2,2,37⟩
/-- Rotation entry 1419 in the panel certificates modulo 47. -/
def e47_1419 : Entry := ⟨((235,-470,470),(658,94,-235),(-94,-517,-470)),2,1,0⟩
/-- Rotation entry 1420 in the panel certificates modulo 47. -/
def e47_1420 : Entry := ⟨((20,-335,620),(655,-220,-140),(-260,-580,-305)),3,0,10⟩
/-- Rotation entry 1421 in the panel certificates modulo 47. -/
def e47_1421 : Entry := ⟨((-666,-165,-162),(90,270,-645),(213,-630,-234)),0,3,21⟩
/-- Rotation entry 1422 in the panel certificates modulo 47. -/
def e47_1422 : Entry := ⟨((-693,-126,-30),(-30,315,-630),(-126,618,315)),0,4,34⟩
/-- Rotation entry 1423 in the panel certificates modulo 47. -/
def e47_1423 : Entry := ⟨((-117,-294,630),(630,-315,-30),(-294,-558,-315)),0,4,48⟩
/-- Rotation entry 1424 in the panel certificates modulo 47. -/
def e47_1424 : Entry := ⟨((-536,95,448),(385,-280,520),(-248,-640,-161)),3,3,4⟩
/-- Rotation entry 1425 in the panel certificates modulo 47. -/
def e47_1425 : Entry := ⟨((-161,-520,448),(248,385,536),(640,-280,-95)),3,3,44⟩
/-- Rotation entry 1426 in the panel certificates modulo 47. -/
def e47_1426 : Entry := ⟨((-200,-400,-545),(-64,577,-400),(-673,64,200)),3,4,38⟩
/-- Rotation entry 1427 in the panel certificates modulo 47. -/
def e47_1427 : Entry := ⟨((160,620,295),(-680,185,-20),(-95,-280,640)),3,0,29⟩
/-- Rotation entry 1428 in the panel certificates modulo 47. -/
def e47_1428 : Entry := ⟨((342,594,-165),(165,-270,-630),(594,-267,270)),0,4,45⟩
/-- Rotation entry 1429 in the panel certificates modulo 47. -/
def e47_1429 : Entry := ⟨((165,666,-162),(630,-213,-234),(270,90,645)),0,5,8⟩
/-- Rotation entry 1430 in the panel certificates modulo 47. -/
def e47_1430 : Entry := ⟨((-400,545,200),(-500,-200,-455),(-295,-400,500)),1,0,25⟩
/-- Rotation entry 1431 in the panel certificates modulo 47. -/
def e47_1431 : Entry := ⟨((220,-440,505),(665,80,-220),(80,545,440)),1,0,43⟩
/-- Rotation entry 1432 in the panel certificates modulo 47. -/
def e47_1432 : Entry := ⟨((-220,505,440),(665,220,80),(80,-440,545)),3,0,42⟩
/-- Rotation entry 1433 in the panel certificates modulo 47. -/
def e47_1433 : Entry := ⟨((305,-140,620),(580,-220,-335),(260,655,20)),3,0,43⟩
/-- Rotation entry 1434 in the panel certificates modulo 47. -/
def e47_1434 : Entry := ⟨((-295,400,500),(400,545,-200),(-500,200,-455)),3,0,46⟩
/-- Rotation entry 1435 in the panel certificates modulo 47. -/
def e47_1435 : Entry := ⟨((522,246,405),(354,-603,-90),(315,270,-570)),0,1,35⟩
/-- Rotation entry 1436 in the panel certificates modulo 47. -/
def e47_1436 : Entry := ⟨((-354,603,-90),(522,246,-405),(315,270,570)),0,1,37⟩
/-- Rotation entry 1437 in the panel certificates modulo 47. -/
def e47_1437 : Entry := ⟨((570,-315,270),(-414,-402,405),(27,486,510)),0,1,42⟩
/-- Rotation entry 1438 in the panel certificates modulo 47. -/
def e47_1438 : Entry := ⟨((-185,-392,556),(280,-569,-308),(-620,-140,-305)),1,6,30⟩
/-- Rotation entry 1439 in the panel certificates modulo 47. -/
def e47_1439 : Entry := ⟨((536,127,440),(400,200,-545),(-223,664,80)),3,4,27⟩
/-- Rotation entry 1440 in the panel certificates modulo 47. -/
def e47_1440 : Entry := ⟨((-305,-140,620),(-580,-220,-335),(-260,655,20)),2,0,38⟩
/-- Rotation entry 1441 in the panel certificates modulo 47. -/
def e47_1441 : Entry := ⟨((220,505,440),(-665,220,80),(-80,-440,545)),2,0,39⟩
/-- Rotation entry 1442 in the panel certificates modulo 47. -/
def e47_1442 : Entry := ⟨((295,400,500),(-400,545,-200),(500,200,-455)),2,0,47⟩
/-- Rotation entry 1443 in the panel certificates modulo 47. -/
def e47_1443 : Entry := ⟨((400,545,200),(500,-200,-455),(295,-400,500)),4,0,28⟩
/-- Rotation entry 1444 in the panel certificates modulo 47. -/
def e47_1444 : Entry := ⟨((-220,-440,505),(-665,80,-220),(-80,545,440)),4,0,38⟩
/-- Rotation entry 1445 in the panel certificates modulo 47. -/
def e47_1445 : Entry := ⟨((-522,246,405),(-354,-603,-90),(-315,270,-570)),0,4,30⟩
/-- Rotation entry 1446 in the panel certificates modulo 47. -/
def e47_1446 : Entry := ⟨((-570,-315,270),(414,-402,405),(-27,486,510)),0,4,39⟩
/-- Rotation entry 1447 in the panel certificates modulo 47. -/
def e47_1447 : Entry := ⟨((354,603,-90),(-522,246,-405),(-315,270,570)),0,4,44⟩
/-- Rotation entry 1448 in the panel certificates modulo 47. -/
def e47_1448 : Entry := ⟨((-536,127,440),(-400,200,-545),(223,664,80)),2,1,26⟩
/-- Rotation entry 1449 in the panel certificates modulo 47. -/
def e47_1449 : Entry := ⟨((185,-392,556),(-280,-569,-308),(620,-140,-305)),4,6,35⟩
/-- Rotation entry 1450 in the panel certificates modulo 47. -/
def e47_1450 : Entry := ⟨((-160,620,295),(680,185,-20),(95,-280,640)),2,0,36⟩
/-- Rotation entry 1451 in the panel certificates modulo 47. -/
def e47_1451 : Entry := ⟨((-342,594,-165),(-165,-270,-630),(-594,-267,270)),0,1,48⟩
/-- Rotation entry 1452 in the panel certificates modulo 47. -/
def e47_1452 : Entry := ⟨((-165,666,-162),(-630,-213,-234),(-270,90,645)),0,5,1⟩
/-- Rotation entry 1453 in the panel certificates modulo 47. -/
def e47_1453 : Entry := ⟨((-235,470,-470),(-658,-235,94),(94,-470,-517)),2,3,0⟩
/-- Rotation entry 1454 in the panel certificates modulo 47. -/
def e47_1454 : Entry := ⟨((-20,620,-335),(-655,-140,-220),(260,-305,-580)),3,0,8⟩
/-- Rotation entry 1455 in the panel certificates modulo 47. -/
def e47_1455 : Entry := ⟨((666,-162,-165),(-90,-645,270),(-213,-234,-630)),0,1,6⟩
/-- Rotation entry 1456 in the panel certificates modulo 47. -/
def e47_1456 : Entry := ⟨((117,630,-294),(-630,-30,-315),(294,-315,-558)),0,2,28⟩
/-- Rotation entry 1457 in the panel certificates modulo 47. -/
def e47_1457 : Entry := ⟨((693,-30,-126),(30,-630,315),(126,315,618)),0,2,44⟩
/-- Rotation entry 1458 in the panel certificates modulo 47. -/
def e47_1458 : Entry := ⟨((536,448,95),(-385,520,-280),(248,-161,-640)),3,1,12⟩
/-- Rotation entry 1459 in the panel certificates modulo 47. -/
def e47_1459 : Entry := ⟨((161,448,-520),(-248,536,385),(-640,-95,-280)),3,1,34⟩
/-- Rotation entry 1460 in the panel certificates modulo 47. -/
def e47_1460 : Entry := ⟨((200,-545,-400),(64,-400,577),(673,200,64)),3,2,33⟩
/-- Rotation entry 1461 in the panel certificates modulo 47. -/
def e47_1461 : Entry := ⟨((235,470,-470),(658,-235,94),(-94,-470,-517)),3,2,0⟩
/-- Rotation entry 1462 in the panel certificates modulo 47. -/
def e47_1462 : Entry := ⟨((20,620,-335),(655,-140,-220),(-260,-305,-580)),2,0,1⟩
/-- Rotation entry 1463 in the panel certificates modulo 47. -/
def e47_1463 : Entry := ⟨((-414,570,27),(405,270,510),(402,315,-486)),0,3,3⟩
/-- Rotation entry 1464 in the panel certificates modulo 47. -/
def e47_1464 : Entry := ⟨((-117,630,-294),(630,-30,-315),(-294,-315,-558)),0,3,25⟩
/-- Rotation entry 1465 in the panel certificates modulo 47. -/
def e47_1465 : Entry := ⟨((-486,510,-27),(-315,-270,570),(-402,-405,-414)),0,3,35⟩
/-- Rotation entry 1466 in the panel certificates modulo 47. -/
def e47_1466 : Entry := ⟨((-693,-30,-126),(-30,-630,315),(-126,315,618)),0,3,37⟩
/-- Rotation entry 1467 in the panel certificates modulo 47. -/
def e47_1467 : Entry := ⟨((-584,385,-88),(-385,-520,280),(-88,-280,-641)),2,3,9⟩
/-- Rotation entry 1468 in the panel certificates modulo 47. -/
def e47_1468 : Entry := ⟨((-200,-545,-400),(-64,-400,577),(-673,200,64)),2,3,32⟩
/-- Rotation entry 1469 in the panel certificates modulo 47. -/
def e47_1469 : Entry := ⟨((-161,448,-520),(248,536,385),(640,-95,-280)),2,4,31⟩
/-- Rotation entry 1470 in the panel certificates modulo 47. -/
def e47_1470 : Entry := ⟨((705,0,0),(0,0,-705),(0,-705,0)),0,0,0⟩
/-- Rotation entry 1471 in the panel certificates modulo 47. -/
def e47_1471 : Entry := ⟨((470,470,-235),(235,-470,-470),(470,-235,470)),1,0,0⟩
/-- Rotation entry 1472 in the panel certificates modulo 47. -/
def e47_1472 : Entry := ⟨((235,-470,470),(-470,235,470),(470,470,235)),2,0,0⟩
/-- Rotation entry 1473 in the panel certificates modulo 47. -/
def e47_1473 : Entry := ⟨((564,-423,0),(0,0,705),(-423,-564,0)),0,1,0⟩
/-- Rotation entry 1474 in the panel certificates modulo 47. -/
def e47_1474 : Entry := ⟨((423,0,564),(0,705,0),(564,0,-423)),0,2,0⟩
/-- Rotation entry 1475 in the panel certificates modulo 47. -/
def e47_1475 : Entry := ⟨((564,0,423),(-423,0,564),(0,-705,0)),0,3,0⟩
/-- Rotation entry 1476 in the panel certificates modulo 47. -/
def e47_1476 : Entry := ⟨((423,-564,0),(-564,-423,0),(0,0,705)),0,4,0⟩
/-- Rotation entry 1477 in the panel certificates modulo 47. -/
def e47_1477 : Entry := ⟨((0,-423,-564),(0,564,-423),(705,0,0)),0,5,0⟩
/-- Rotation entry 1478 in the panel certificates modulo 47. -/
def e47_1478 : Entry := ⟨((470,-470,235),(-235,94,658),(470,517,94)),4,6,0⟩
/-- Rotation entry 1479 in the panel certificates modulo 47. -/
def e47_1479 : Entry := ⟨((510,-405,270),(-405,-570,-90),(-270,90,645)),0,0,1⟩
/-- Rotation entry 1480 in the panel certificates modulo 47. -/
def e47_1480 : Entry := ⟨((570,-405,90),(90,270,645),(405,510,-270)),0,0,2⟩
/-- Rotation entry 1481 in the panel certificates modulo 47. -/
def e47_1481 : Entry := ⟨((510,270,405),(-270,645,-90),(405,90,-570)),0,0,4⟩
/-- Rotation entry 1482 in the panel certificates modulo 47. -/
def e47_1482 : Entry := ⟨((405,-90,570),(-510,270,405),(-270,-645,90)),0,0,5⟩
/-- Rotation entry 1483 in the panel certificates modulo 47. -/
def e47_1483 : Entry := ⟨((570,90,405),(90,645,-270),(-405,270,510)),0,0,6⟩
/-- Rotation entry 1484 in the panel certificates modulo 47. -/
def e47_1484 : Entry := ⟨((405,-510,270),(-90,270,645),(-570,-405,90)),0,0,7⟩
/-- Rotation entry 1485 in the panel certificates modulo 47. -/
def e47_1485 : Entry := ⟨((405,-570,90),(-510,-405,-270),(270,90,-645)),0,0,9⟩
/-- Rotation entry 1486 in the panel certificates modulo 47. -/
def e47_1486 : Entry := ⟨((510,270,-405),(-405,-90,-570),(270,-645,-90)),0,0,10⟩
/-- Rotation entry 1487 in the panel certificates modulo 47. -/
def e47_1487 : Entry := ⟨((405,-90,-570),(270,645,90),(510,-270,405)),0,0,11⟩
/-- Rotation entry 1488 in the panel certificates modulo 47. -/
def e47_1488 : Entry := ⟨((645,-90,270),(-270,-405,510),(-90,570,405)),0,0,14⟩
/-- Rotation entry 1489 in the panel certificates modulo 47. -/
def e47_1489 : Entry := ⟨((645,90,270),(-270,405,510),(90,570,-405)),0,0,16⟩
/-- Rotation entry 1490 in the panel certificates modulo 47. -/
def e47_1490 : Entry := ⟨((270,-510,-405),(-90,405,-570),(645,270,90)),0,0,18⟩
/-- Rotation entry 1491 in the panel certificates modulo 47. -/
def e47_1491 : Entry := ⟨((645,90,-270),(-90,-570,-405),(-270,405,-510)),0,0,19⟩
/-- Rotation entry 1492 in the panel certificates modulo 47. -/
def e47_1492 : Entry := ⟨((645,270,-90),(-90,405,570),(270,-510,405)),0,0,20⟩
/-- Rotation entry 1493 in the panel certificates modulo 47. -/
def e47_1493 : Entry := ⟨((570,-405,-90),(-405,-510,-270),(90,270,-645)),0,0,21⟩
/-- Rotation entry 1494 in the panel certificates modulo 47. -/
def e47_1494 : Entry := ⟨((405,270,-510),(-90,645,270),(570,-90,405)),0,0,22⟩
/-- Rotation entry 1495 in the panel certificates modulo 47. -/
def e47_1495 : Entry := ⟨((570,90,-405),(-405,270,-510),(-90,-645,-270)),0,0,23⟩
/-- Rotation entry 1496 in the panel certificates modulo 47. -/
def e47_1496 : Entry := ⟨((405,-510,-270),(-570,-405,-90),(-90,270,-645)),0,0,24⟩
/-- Rotation entry 1497 in the panel certificates modulo 47. -/
def e47_1497 : Entry := ⟨((630,-30,-315),(-270,315,-570),(-165,-630,-270)),0,0,25⟩
/-- Rotation entry 1498 in the panel certificates modulo 47. -/
def e47_1498 : Entry := ⟨((270,570,315),(-165,-270,630),(630,-315,30)),0,0,26⟩
/-- Rotation entry 1499 in the panel certificates modulo 47. -/
def e47_1499 : Entry := ⟨((270,-570,-315),(-630,-315,30),(-165,270,-630)),0,0,27⟩
/-- Rotation entry 1500 in the panel certificates modulo 47. -/
def e47_1500 : Entry := ⟨((165,-630,-270),(-270,-315,570),(630,30,315)),0,0,28⟩
/-- Rotation entry 1501 in the panel certificates modulo 47. -/
def e47_1501 : Entry := ⟨((570,270,-315),(-270,-165,-630),(315,-630,30)),0,0,29⟩
/-- Rotation entry 1502 in the panel certificates modulo 47. -/
def e47_1502 : Entry := ⟨((315,-270,570),(-630,-165,270),(30,-630,-315)),0,0,30⟩
/-- Rotation entry 1503 in the panel certificates modulo 47. -/
def e47_1503 : Entry := ⟨((270,-630,165),(-570,-315,-270),(315,-30,-630)),0,0,33⟩
/-- Rotation entry 1504 in the panel certificates modulo 47. -/
def e47_1504 : Entry := ⟨((630,-270,-165),(-315,-570,-270),(30,-315,630)),0,0,34⟩
/-- Rotation entry 1505 in the panel certificates modulo 47. -/
def e47_1505 : Entry := ⟨((315,630,-30),(270,-165,-630),(570,-270,315)),0,0,36⟩
/-- Rotation entry 1506 in the panel certificates modulo 47. -/
def e47_1506 : Entry := ⟨((315,270,570),(30,630,-315),(630,-165,-270)),0,0,37⟩
/-- Rotation entry 1507 in the panel certificates modulo 47. -/
def e47_1507 : Entry := ⟨((270,-165,630),(315,630,30),(570,-270,-315)),0,0,38⟩
/-- Rotation entry 1508 in the panel certificates modulo 47. -/
def e47_1508 : Entry := ⟨((-30,-315,-630),(-315,570,-270),(630,270,-165)),0,0,41⟩
/-- Rotation entry 1509 in the panel certificates modulo 47. -/
def e47_1509 : Entry := ⟨((570,-315,270),(-315,-30,630),(-270,-630,-165)),0,0,42⟩
/-- Rotation entry 1510 in the panel certificates modulo 47. -/
def e47_1510 : Entry := ⟨((315,-630,-30),(-270,-165,630),(-570,-270,-315)),0,0,43⟩
/-- Rotation entry 1511 in the panel certificates modulo 47. -/
def e47_1511 : Entry := ⟨((630,165,270),(-30,630,-315),(-315,270,570)),0,0,44⟩
/-- Rotation entry 1512 in the panel certificates modulo 47. -/
def e47_1512 : Entry := ⟨((165,-630,270),(270,315,570),(630,30,-315)),0,0,46⟩
/-- Rotation entry 1513 in the panel certificates modulo 47. -/
def e47_1513 : Entry := ⟨((630,-30,315),(165,630,-270),(-270,315,570)),0,0,47⟩
/-- Rotation entry 1514 in the panel certificates modulo 47. -/
def e47_1514 : Entry := ⟨((140,-455,-520),(-455,-460,280),(520,-280,385)),3,0,3⟩
/-- Rotation entry 1515 in the panel certificates modulo 47. -/
def e47_1515 : Entry := ⟨((655,140,220),(-260,305,580),(-20,620,-335)),3,0,8⟩
/-- Rotation entry 1516 in the panel certificates modulo 47. -/
def e47_1516 : Entry := ⟨((385,-520,280),(280,455,460),(520,140,-455)),3,0,12⟩
/-- Rotation entry 1517 in the panel certificates modulo 47. -/
def e47_1517 : Entry := ⟨((280,-385,520),(-455,-520,-140),(460,-280,-455)),3,0,13⟩
/-- Rotation entry 1518 in the panel certificates modulo 47. -/
def e47_1518 : Entry := ⟨((220,-655,-140),(-335,20,-620),(580,260,-305)),3,0,15⟩
/-- Rotation entry 1519 in the panel certificates modulo 47. -/
def e47_1519 : Entry := ⟨((95,-680,-160),(-640,-20,-295),(280,185,-620)),3,0,17⟩
/-- Rotation entry 1520 in the panel certificates modulo 47. -/
def e47_1520 : Entry := ⟨((580,335,220),(-305,620,-140),(-260,20,655)),3,0,32⟩
/-- Rotation entry 1521 in the panel certificates modulo 47. -/
def e47_1521 : Entry := ⟨((200,-500,455),(-545,-400,-200),(400,-295,-500)),3,0,35⟩
/-- Rotation entry 1522 in the panel certificates modulo 47. -/
def e47_1522 : Entry := ⟨((440,220,-505),(80,-665,-220),(545,-80,440)),3,0,45⟩
/-- Rotation entry 1523 in the panel certificates modulo 47. -/
def e47_1523 : Entry := ⟨((630,270,165),(165,-594,342),(270,-267,-594)),0,6,31⟩
/-- Rotation entry 1524 in the panel certificates modulo 47. -/
def e47_1524 : Entry := ⟨((570,315,-270),(90,354,603),(405,-522,246)),0,6,39⟩
/-- Rotation entry 1525 in the panel certificates modulo 47. -/
def e47_1525 : Entry := ⟨((220,-580,-335),(-440,-391,388),(505,-88,484)),3,6,48⟩
/-- Rotation entry 1526 in the panel certificates modulo 47. -/
def e47_1526 : Entry := ⟨((0,-705,0),(-705,0,0),(0,0,-705)),0,0,0⟩
/-- Rotation entry 1527 in the panel certificates modulo 47. -/
def e47_1527 : Entry := ⟨((470,470,-235),(-235,470,470),(470,-235,470)),1,0,0⟩
/-- Rotation entry 1528 in the panel certificates modulo 47. -/
def e47_1528 : Entry := ⟨((235,658,-94),(-470,235,470),(470,-94,517)),2,6,0⟩
/-- Rotation entry 1529 in the panel certificates modulo 47. -/
def e47_1529 : Entry := ⟨((470,94,-517),(235,-658,94),(-470,-235,-470)),3,6,0⟩
/-- Rotation entry 1530 in the panel certificates modulo 47. -/
def e47_1530 : Entry := ⟨((0,423,-564),(-705,0,0),(0,-564,-423)),0,6,0⟩
/-- Rotation entry 1531 in the panel certificates modulo 47. -/
def e47_1531 : Entry := ⟨((270,510,-405),(-645,270,-90),(90,405,570)),0,0,13⟩
/-- Rotation entry 1532 in the panel certificates modulo 47. -/
def e47_1532 : Entry := ⟨((645,-90,-270),(270,405,510),(90,-570,405)),0,0,17⟩
/-- Rotation entry 1533 in the panel certificates modulo 47. -/
def e47_1533 : Entry := ⟨((-165,-630,-270),(-270,315,-570),(630,-30,-315)),0,0,25⟩
/-- Rotation entry 1534 in the panel certificates modulo 47. -/
def e47_1534 : Entry := ⟨((270,-630,-165),(-315,30,-630),(-570,-315,270)),0,0,39⟩
/-- Rotation entry 1535 in the panel certificates modulo 47. -/
def e47_1535 : Entry := ⟨((295,-640,-20),(160,95,-680),(620,280,185)),3,0,5⟩
/-- Rotation entry 1536 in the panel certificates modulo 47. -/
def e47_1536 : Entry := ⟨((80,-665,-220),(440,220,-505),(545,-80,440)),3,0,45⟩
/-- Rotation entry 1537 in the panel certificates modulo 47. -/
def e47_1537 : Entry := ⟨((315,354,-522),(-270,603,246),(-570,-90,-405)),0,6,6⟩
/-- Rotation entry 1538 in the panel certificates modulo 47. -/
def e47_1538 : Entry := ⟨((94,-470,-517),(-658,-235,94),(235,-470,470)),2,3,0⟩
/-- Rotation entry 1539 in the panel certificates modulo 47. -/
def e47_1539 : Entry := ⟨((270,-90,-645),(-510,405,-270),(405,570,90)),0,0,1⟩
/-- Rotation entry 1540 in the panel certificates modulo 47. -/
def e47_1540 : Entry := ⟨((-405,-270,-510),(90,-645,270),(570,-90,-405)),0,0,3⟩
/-- Rotation entry 1541 in the panel certificates modulo 47. -/
def e47_1541 : Entry := ⟨((510,-270,-405),(405,-90,570),(270,645,-90)),0,0,5⟩
/-- Rotation entry 1542 in the panel certificates modulo 47. -/
def e47_1542 : Entry := ⟨((90,645,-270),(570,90,405),(405,-270,-510)),0,0,6⟩
/-- Rotation entry 1543 in the panel certificates modulo 47. -/
def e47_1543 : Entry := ⟨((-270,-90,-645),(-510,-405,270),(405,-570,-90)),0,0,8⟩
/-- Rotation entry 1544 in the panel certificates modulo 47. -/
def e47_1544 : Entry := ⟨((90,405,-570),(-645,270,90),(-270,-510,-405)),0,0,15⟩
/-- Rotation entry 1545 in the panel certificates modulo 47. -/
def e47_1545 : Entry := ⟨((-90,405,-570),(-645,-270,-90),(270,-510,-405)),0,0,18⟩
/-- Rotation entry 1546 in the panel certificates modulo 47. -/
def e47_1546 : Entry := ⟨((165,270,-630),(270,570,315),(-630,315,-30)),0,0,26⟩
/-- Rotation entry 1547 in the panel certificates modulo 47. -/
def e47_1547 : Entry := ⟨((570,270,-315),(-270,-165,-630),(-315,630,-30)),0,0,29⟩
/-- Rotation entry 1548 in the panel certificates modulo 47. -/
def e47_1548 : Entry := ⟨((270,630,-165),(-570,315,270),(-315,-30,-630)),0,0,32⟩
/-- Rotation entry 1549 in the panel certificates modulo 47. -/
def e47_1549 : Entry := ⟨((270,-165,-630),(315,630,-30),(-570,270,-315)),0,0,36⟩
/-- Rotation entry 1550 in the panel certificates modulo 47. -/
def e47_1550 : Entry := ⟨((-315,-270,-570),(30,630,-315),(630,-165,-270)),0,0,37⟩
/-- Rotation entry 1551 in the panel certificates modulo 47. -/
def e47_1551 : Entry := ⟨((-315,30,-630),(270,-630,-165),(570,315,-270)),0,0,39⟩
/-- Rotation entry 1552 in the panel certificates modulo 47. -/
def e47_1552 : Entry := ⟨((315,570,-270),(-30,315,630),(-630,270,-165)),0,0,40⟩
/-- Rotation entry 1553 in the panel certificates modulo 47. -/
def e47_1553 : Entry := ⟨((-30,630,-315),(630,165,270),(315,-270,-570)),0,0,44⟩
/-- Rotation entry 1554 in the panel certificates modulo 47. -/
def e47_1554 : Entry := ⟨((165,630,-270),(630,-30,315),(270,-315,-570)),0,0,47⟩
/-- Rotation entry 1555 in the panel certificates modulo 47. -/
def e47_1555 : Entry := ⟨((-165,-270,-630),(-630,315,30),(270,570,-315)),0,0,48⟩
/-- Rotation entry 1556 in the panel certificates modulo 47. -/
def e47_1556 : Entry := ⟨((575,-80,-400),(80,700,-25),(-400,25,-580)),3,0,7⟩
/-- Rotation entry 1557 in the panel certificates modulo 47. -/
def e47_1557 : Entry := ⟨((-25,580,-400),(-700,25,80),(-80,-400,-575)),3,0,11⟩
/-- Rotation entry 1558 in the panel certificates modulo 47. -/
def e47_1558 : Entry := ⟨((400,575,-80),(-580,400,-25),(-25,-80,-700)),3,0,19⟩
/-- Rotation entry 1559 in the panel certificates modulo 47. -/
def e47_1559 : Entry := ⟨((220,80,-665),(-440,545,-80),(505,440,220)),3,0,30⟩
/-- Rotation entry 1560 in the panel certificates modulo 47. -/
def e47_1560 : Entry := ⟨((335,580,-220),(620,-305,140),(20,-260,-655)),3,0,31⟩
/-- Rotation entry 1561 in the panel certificates modulo 47. -/
def e47_1561 : Entry := ⟨((500,295,-400),(200,400,545),(455,-500,200)),3,0,38⟩
/-- Rotation entry 1562 in the panel certificates modulo 47. -/
def e47_1562 : Entry := ⟨((455,280,460),(-140,-520,455),(520,-385,-280)),4,0,7⟩
/-- Rotation entry 1563 in the panel certificates modulo 47. -/
def e47_1563 : Entry := ⟨((295,-640,20),(-620,-280,185),(-160,-95,-680)),4,0,11⟩
/-- Rotation entry 1564 in the panel certificates modulo 47. -/
def e47_1564 : Entry := ⟨((-80,575,-400),(-700,-80,25),(25,-400,-580)),4,0,12⟩
/-- Rotation entry 1565 in the panel certificates modulo 47. -/
def e47_1565 : Entry := ⟨((20,655,-260),(335,220,580),(620,-140,-305)),4,0,35⟩
/-- Rotation entry 1566 in the panel certificates modulo 47. -/
def e47_1566 : Entry := ⟨((665,-80,220),(-80,545,440),(220,440,-505)),4,0,38⟩
/-- Rotation entry 1567 in the panel certificates modulo 47. -/
def e47_1567 : Entry := ⟨((500,-455,-200),(-295,-500,400),(-400,-200,-545)),4,0,45⟩
/-- Rotation entry 1568 in the panel certificates modulo 47. -/
def e47_1568 : Entry := ⟨((354,315,-522),(90,570,405),(603,-270,246)),0,3,19⟩
/-- Rotation entry 1569 in the panel certificates modulo 47. -/
def e47_1569 : Entry := ⟨((693,-30,126),(-30,630,315),(-126,-315,618)),0,3,30⟩
/-- Rotation entry 1570 in the panel certificates modulo 47. -/
def e47_1570 : Entry := ⟨((315,270,-570),(-402,-405,-414),(-486,510,-27)),0,3,35⟩
/-- Rotation entry 1571 in the panel certificates modulo 47. -/
def e47_1571 : Entry := ⟨((0,0,-705),(-423,564,0),(564,423,0)),0,4,0⟩
/-- Rotation entry 1572 in the panel certificates modulo 47. -/
def e47_1572 : Entry := ⟨((705,0,0),(0,-564,-423),(0,423,-564)),0,6,0⟩
/-- Rotation entry 1573 in the panel certificates modulo 47. -/
def e47_1573 : Entry := ⟨((517,470,94),(94,-235,658),(-470,470,235)),3,3,0⟩
/-- Rotation entry 1574 in the panel certificates modulo 47. -/
def e47_1574 : Entry := ⟨((405,270,-510),(-570,90,-405),(90,-645,-270)),0,0,22⟩
/-- Rotation entry 1575 in the panel certificates modulo 47. -/
def e47_1575 : Entry := ⟨((630,30,315),(-270,-315,570),(165,-630,-270)),0,0,28⟩
/-- Rotation entry 1576 in the panel certificates modulo 47. -/
def e47_1576 : Entry := ⟨((30,315,-630),(315,-570,-270),(630,270,165)),0,0,31⟩
/-- Rotation entry 1577 in the panel certificates modulo 47. -/
def e47_1577 : Entry := ⟨((700,-80,-25),(-80,-575,-400),(25,400,-580)),2,0,8⟩
/-- Rotation entry 1578 in the panel certificates modulo 47. -/
def e47_1578 : Entry := ⟨((25,580,-400),(80,-400,-575),(700,25,80)),2,0,10⟩
/-- Rotation entry 1579 in the panel certificates modulo 47. -/
def e47_1579 : Entry := ⟨((280,520,-385),(-460,455,280),(-455,-140,-520)),2,0,19⟩
/-- Rotation entry 1580 in the panel certificates modulo 47. -/
def e47_1580 : Entry := ⟨((220,-335,-580),(-655,20,-260),(140,620,-305)),2,0,25⟩
/-- Rotation entry 1581 in the panel certificates modulo 47. -/
def e47_1581 : Entry := ⟨((305,620,-140),(-580,335,220),(260,20,655)),2,0,33⟩
/-- Rotation entry 1582 in the panel certificates modulo 47. -/
def e47_1582 : Entry := ⟨((-220,80,-665),(-440,-545,80),(505,-440,-220)),2,0,35⟩
/-- Rotation entry 1583 in the panel certificates modulo 47. -/
def e47_1583 : Entry := ⟨((640,280,95),(-295,620,160),(20,185,-680)),2,0,37⟩
/-- Rotation entry 1584 in the panel certificates modulo 47. -/
def e47_1584 : Entry := ⟨((200,-400,-545),(-455,-500,200),(500,-295,400)),2,0,43⟩
/-- Rotation entry 1585 in the panel certificates modulo 47. -/
def e47_1585 : Entry := ⟨((620,-295,160),(-185,-20,680),(280,640,95)),2,0,46⟩
/-- Rotation entry 1586 in the panel certificates modulo 47. -/
def e47_1586 : Entry := ⟨((185,280,-620),(20,640,295),(-680,95,-160)),4,0,3⟩
/-- Rotation entry 1587 in the panel certificates modulo 47. -/
def e47_1587 : Entry := ⟨((185,-20,-680),(-620,-295,-160),(-280,640,-95)),4,0,25⟩
/-- Rotation entry 1588 in the panel certificates modulo 47. -/
def e47_1588 : Entry := ⟨((140,-305,-620),(-655,-260,-20),(-220,580,-335)),4,0,26⟩
/-- Rotation entry 1589 in the panel certificates modulo 47. -/
def e47_1589 : Entry := ⟨((580,-220,335),(-305,140,620),(260,655,-20)),4,0,29⟩
/-- Rotation entry 1590 in the panel certificates modulo 47. -/
def e47_1590 : Entry := ⟨((680,-20,-185),(95,640,280),(160,-295,620)),4,0,33⟩
/-- Rotation entry 1591 in the panel certificates modulo 47. -/
def e47_1591 : Entry := ⟨((545,400,-200),(-200,500,455),(-400,295,-500)),4,0,37⟩
/-- Rotation entry 1592 in the panel certificates modulo 47. -/
def e47_1592 : Entry := ⟨((-260,20,-655),(-305,620,140),(580,335,-220)),4,0,42⟩
/-- Rotation entry 1593 in the panel certificates modulo 47. -/
def e47_1593 : Entry := ⟨((-95,-280,-640),(-160,-620,295),(680,-185,-20)),4,0,43⟩
/-- Rotation entry 1594 in the panel certificates modulo 47. -/
def e47_1594 : Entry := ⟨((655,20,260),(-220,-335,580),(-140,620,305)),4,0,46⟩
/-- Rotation entry 1595 in the panel certificates modulo 47. -/
def e47_1595 : Entry := ⟨((402,315,-486),(-405,-270,-510),(-414,570,27)),0,3,3⟩
/-- Rotation entry 1596 in the panel certificates modulo 47. -/
def e47_1596 : Entry := ⟨((90,-270,-645),(-213,-630,234),(666,-165,162)),0,3,7⟩
/-- Rotation entry 1597 in the panel certificates modulo 47. -/
def e47_1597 : Entry := ⟨((246,270,-603),(-405,570,90),(-522,-315,-354)),0,3,8⟩
/-- Rotation entry 1598 in the panel certificates modulo 47. -/
def e47_1598 : Entry := ⟨((651,-270,-18),(-18,-90,699),(-270,-645,-90)),0,3,11⟩
/-- Rotation entry 1599 in the panel certificates modulo 47. -/
def e47_1599 : Entry := ⟨((405,570,-90),(-246,270,603),(522,-315,354)),0,3,12⟩
/-- Rotation entry 1600 in the panel certificates modulo 47. -/
def e47_1600 : Entry := ⟨((-246,405,-522),(-270,-570,-315),(603,-90,-354)),0,3,26⟩
/-- Rotation entry 1601 in the panel certificates modulo 47. -/
def e47_1601 : Entry := ⟨((693,-30,126),(-30,630,315),(126,315,-618)),0,3,30⟩
/-- Rotation entry 1602 in the panel certificates modulo 47. -/
def e47_1602 : Entry := ⟨((27,-510,-486),(-570,270,-315),(414,405,-402)),0,3,36⟩
/-- Rotation entry 1603 in the panel certificates modulo 47. -/
def e47_1603 : Entry := ⟨((-267,270,-594),(-270,-630,-165),(594,-165,-342)),0,3,42⟩
/-- Rotation entry 1604 in the panel certificates modulo 47. -/
def e47_1604 : Entry := ⟨((-270,570,-315),(-246,-405,-522),(603,90,-354)),0,3,45⟩
/-- Rotation entry 1605 in the panel certificates modulo 47. -/
def e47_1605 : Entry := ⟨((664,-200,-127),(223,400,536),(-80,-545,440)),2,3,29⟩
/-- Rotation entry 1606 in the panel certificates modulo 47. -/
def e47_1606 : Entry := ⟨((520,455,140),(-7,-200,676),(476,-500,-143)),4,3,10⟩
/-- Rotation entry 1607 in the panel certificates modulo 47. -/
def e47_1607 : Entry := ⟨((0,0,-705),(705,0,0),(0,705,0)),0,0,0⟩
/-- Rotation entry 1608 in the panel certificates modulo 47. -/
def e47_1608 : Entry := ⟨((564,-423,0),(0,0,705),(423,564,0)),0,1,0⟩
/-- Rotation entry 1609 in the panel certificates modulo 47. -/
def e47_1609 : Entry := ⟨((0,705,0),(-564,0,423),(423,0,564)),0,2,0⟩
/-- Rotation entry 1610 in the panel certificates modulo 47. -/
def e47_1610 : Entry := ⟨((0,564,-423),(0,423,564),(-705,0,0)),0,5,0⟩
/-- Rotation entry 1611 in the panel certificates modulo 47. -/
def e47_1611 : Entry := ⟨((94,470,-517),(235,470,470),(-658,235,94)),4,3,0⟩
/-- Rotation entry 1612 in the panel certificates modulo 47. -/
def e47_1612 : Entry := ⟨((-90,645,-270),(-570,90,405),(405,270,510)),0,0,3⟩
/-- Rotation entry 1613 in the panel certificates modulo 47. -/
def e47_1613 : Entry := ⟨((405,-270,-510),(570,90,405),(90,645,-270)),0,0,6⟩
/-- Rotation entry 1614 in the panel certificates modulo 47. -/
def e47_1614 : Entry := ⟨((405,-90,-570),(510,-270,405),(270,645,90)),0,0,11⟩
/-- Rotation entry 1615 in the panel certificates modulo 47. -/
def e47_1615 : Entry := ⟨((630,165,-270),(30,-630,-315),(315,-270,570)),0,0,30⟩
/-- Rotation entry 1616 in the panel certificates modulo 47. -/
def e47_1616 : Entry := ⟨((-270,630,-165),(-570,-315,-270),(315,-30,-630)),0,0,33⟩
/-- Rotation entry 1617 in the panel certificates modulo 47. -/
def e47_1617 : Entry := ⟨((30,630,-315),(315,270,570),(-630,165,270)),0,0,37⟩
/-- Rotation entry 1618 in the panel certificates modulo 47. -/
def e47_1618 : Entry := ⟨((315,630,30),(270,-165,630),(-570,270,315)),0,0,38⟩
/-- Rotation entry 1619 in the panel certificates modulo 47. -/
def e47_1619 : Entry := ⟨((315,30,-630),(570,-315,270),(270,630,165)),0,0,42⟩
/-- Rotation entry 1620 in the panel certificates modulo 47. -/
def e47_1620 : Entry := ⟨((315,-270,-570),(630,165,270),(-30,630,-315)),0,0,44⟩
/-- Rotation entry 1621 in the panel certificates modulo 47. -/
def e47_1621 : Entry := ⟨((-270,570,-315),(-165,270,630),(630,315,30)),0,0,45⟩
/-- Rotation entry 1622 in the panel certificates modulo 47. -/
def e47_1622 : Entry := ⟨((165,630,-270),(630,-30,315),(-270,315,570)),0,0,47⟩
/-- Rotation entry 1623 in the panel certificates modulo 47. -/
def e47_1623 : Entry := ⟨((-20,295,-640),(-185,-620,-280),(-680,160,95)),2,0,7⟩
/-- Rotation entry 1624 in the panel certificates modulo 47. -/
def e47_1624 : Entry := ⟨((280,-455,-460),(-385,-520,280),(-520,140,-455)),2,0,9⟩
/-- Rotation entry 1625 in the panel certificates modulo 47. -/
def e47_1625 : Entry := ⟨((-160,680,-95),(-620,-185,-280),(295,-20,-640)),2,0,12⟩
/-- Rotation entry 1626 in the panel certificates modulo 47. -/
def e47_1626 : Entry := ⟨((185,680,-20),(-280,95,640),(620,-160,295)),2,0,27⟩
/-- Rotation entry 1627 in the panel certificates modulo 47. -/
def e47_1627 : Entry := ⟨((80,545,-440),(220,-440,-505),(665,80,220)),2,0,29⟩
/-- Rotation entry 1628 in the panel certificates modulo 47. -/
def e47_1628 : Entry := ⟨((680,185,-20),(160,-620,-295),(-95,280,-640)),2,0,36⟩
/-- Rotation entry 1629 in the panel certificates modulo 47. -/
def e47_1629 : Entry := ⟨((235,470,470),(-94,-470,517),(658,-235,-94)),4,3,0⟩
/-- Rotation entry 1630 in the panel certificates modulo 47. -/
def e47_1630 : Entry := ⟨((570,-270,315),(270,-165,-630),(315,630,-30)),0,0,36⟩
/-- Rotation entry 1631 in the panel certificates modulo 47. -/
def e47_1631 : Entry := ⟨((30,630,-315),(-315,-270,-570),(-630,165,270)),0,0,37⟩
/-- Rotation entry 1632 in the panel certificates modulo 47. -/
def e47_1632 : Entry := ⟨((280,-455,-460),(520,-140,455),(385,520,-280)),2,0,9⟩
/-- Rotation entry 1633 in the panel certificates modulo 47. -/
def e47_1633 : Entry := ⟨((440,545,-80),(-220,80,-665),(-505,440,220)),2,0,35⟩
/-- Rotation entry 1634 in the panel certificates modulo 47. -/
def e47_1634 : Entry := ⟨((594,-270,-267),(-342,-165,-594),(-165,-630,270)),0,3,47⟩
/-- Rotation entry 1635 in the panel certificates modulo 47. -/
def e47_1635 : Entry := ⟨((470,470,235),(-470,517,-94),(235,94,-658)),2,5,0⟩
/-- Rotation entry 1636 in the panel certificates modulo 47. -/
def e47_1636 : Entry := ⟨((470,517,-94),(-470,470,235),(-235,94,-658)),3,5,0⟩
/-- Rotation entry 1637 in the panel certificates modulo 47. -/
def e47_1637 : Entry := ⟨((470,235,-470),(-470,-94,-517),(-235,658,94)),4,5,0⟩
/-- Rotation entry 1638 in the panel certificates modulo 47. -/
def e47_1638 : Entry := ⟨((-705,0,0),(0,-705,0),(0,0,705)),0,0,0⟩
/-- Rotation entry 1639 in the panel certificates modulo 47. -/
def e47_1639 : Entry := ⟨((235,-470,-470),(470,470,-235),(-470,235,-470)),1,0,0⟩
/-- Rotation entry 1640 in the panel certificates modulo 47. -/
def e47_1640 : Entry := ⟨((-470,235,470),(235,-470,470),(-470,-470,-235)),2,0,0⟩
/-- Rotation entry 1641 in the panel certificates modulo 47. -/
def e47_1641 : Entry := ⟨((-470,470,-235),(-470,-235,470),(-235,-470,-470)),4,0,0⟩
/-- Rotation entry 1642 in the panel certificates modulo 47. -/
def e47_1642 : Entry := ⟨((-564,0,423),(0,705,0),(-423,0,-564)),0,2,0⟩
/-- Rotation entry 1643 in the panel certificates modulo 47. -/
def e47_1643 : Entry := ⟨((-423,564,0),(0,0,-705),(-564,-423,0)),0,4,0⟩
/-- Rotation entry 1644 in the panel certificates modulo 47. -/
def e47_1644 : Entry := ⟨((-705,0,0),(0,423,-564),(0,564,423)),0,6,0⟩
/-- Rotation entry 1645 in the panel certificates modulo 47. -/
def e47_1645 : Entry := ⟨((-94,235,-658),(470,-470,-235),(-517,-470,-94)),3,3,0⟩
/-- Rotation entry 1646 in the panel certificates modulo 47. -/
def e47_1646 : Entry := ⟨((-405,-570,-90),(510,-405,270),(270,-90,-645)),0,0,1⟩
/-- Rotation entry 1647 in the panel certificates modulo 47. -/
def e47_1647 : Entry := ⟨((-570,-405,90),(-90,270,645),(405,-510,270)),0,0,7⟩
/-- Rotation entry 1648 in the panel certificates modulo 47. -/
def e47_1648 : Entry := ⟨((-510,-405,270),(-405,570,90),(-270,-90,-645)),0,0,8⟩
/-- Rotation entry 1649 in the panel certificates modulo 47. -/
def e47_1649 : Entry := ⟨((-405,570,-90),(-270,-90,645),(-510,-405,-270)),0,0,9⟩
/-- Rotation entry 1650 in the panel certificates modulo 47. -/
def e47_1650 : Entry := ⟨((-405,-90,-570),(510,270,-405),(-270,645,90)),0,0,10⟩
/-- Rotation entry 1651 in the panel certificates modulo 47. -/
def e47_1651 : Entry := ⟨((-405,-570,90),(-510,405,270),(-270,90,-645)),0,0,12⟩
/-- Rotation entry 1652 in the panel certificates modulo 47. -/
def e47_1652 : Entry := ⟨((-645,270,-90),(-270,-510,405),(-90,-405,-570)),0,0,13⟩
/-- Rotation entry 1653 in the panel certificates modulo 47. -/
def e47_1653 : Entry := ⟨((90,-570,-405),(645,-90,270),(-270,-405,510)),0,0,14⟩
/-- Rotation entry 1654 in the panel certificates modulo 47. -/
def e47_1654 : Entry := ⟨((-645,270,90),(270,510,405),(90,405,-570)),0,0,15⟩
/-- Rotation entry 1655 in the panel certificates modulo 47. -/
def e47_1655 : Entry := ⟨((-645,90,270),(90,-570,405),(-270,-405,-510)),0,0,17⟩
/-- Rotation entry 1656 in the panel certificates modulo 47. -/
def e47_1656 : Entry := ⟨((-90,405,-570),(270,-510,-405),(-645,-270,-90)),0,0,18⟩
/-- Rotation entry 1657 in the panel certificates modulo 47. -/
def e47_1657 : Entry := ⟨((-270,405,-510),(90,570,405),(-645,-90,270)),0,0,19⟩
/-- Rotation entry 1658 in the panel certificates modulo 47. -/
def e47_1658 : Entry := ⟨((-645,-270,90),(-90,405,570),(270,-510,405)),0,0,20⟩
/-- Rotation entry 1659 in the panel certificates modulo 47. -/
def e47_1659 : Entry := ⟨((-405,-510,-270),(570,-405,-90),(-90,-270,645)),0,0,21⟩
/-- Rotation entry 1660 in the panel certificates modulo 47. -/
def e47_1660 : Entry := ⟨((-570,90,-405),(405,270,-510),(-90,645,270)),0,0,22⟩
/-- Rotation entry 1661 in the panel certificates modulo 47. -/
def e47_1661 : Entry := ⟨((-405,270,-510),(570,90,-405),(90,645,270)),0,0,23⟩
/-- Rotation entry 1662 in the panel certificates modulo 47. -/
def e47_1662 : Entry := ⟨((-405,510,270),(90,-270,645),(-570,-405,-90)),0,0,24⟩
/-- Rotation entry 1663 in the panel certificates modulo 47. -/
def e47_1663 : Entry := ⟨((-270,315,-570),(-165,-630,-270),(-630,30,315)),0,0,25⟩
/-- Rotation entry 1664 in the panel certificates modulo 47. -/
def e47_1664 : Entry := ⟨((-630,-315,30),(270,-570,-315),(165,-270,630)),0,0,27⟩
/-- Rotation entry 1665 in the panel certificates modulo 47. -/
def e47_1665 : Entry := ⟨((-270,-315,570),(165,-630,-270),(-630,-30,-315)),0,0,28⟩
/-- Rotation entry 1666 in the panel certificates modulo 47. -/
def e47_1666 : Entry := ⟨((-270,-165,-630),(570,270,-315),(315,-630,30)),0,0,29⟩
/-- Rotation entry 1667 in the panel certificates modulo 47. -/
def e47_1667 : Entry := ⟨((-630,-165,270),(315,-270,570),(-30,630,315)),0,0,30⟩
/-- Rotation entry 1668 in the panel certificates modulo 47. -/
def e47_1668 : Entry := ⟨((315,-570,-270),(30,315,-630),(-630,-270,-165)),0,0,31⟩
/-- Rotation entry 1669 in the panel certificates modulo 47. -/
def e47_1669 : Entry := ⟨((-570,-315,-270),(270,-630,165),(-315,30,630)),0,0,33⟩
/-- Rotation entry 1670 in the panel certificates modulo 47. -/
def e47_1670 : Entry := ⟨((-315,-570,-270),(630,-270,-165),(-30,315,-630)),0,0,34⟩
/-- Rotation entry 1671 in the panel certificates modulo 47. -/
def e47_1671 : Entry := ⟨((-30,-630,-315),(-315,-270,570),(-630,165,-270)),0,0,35⟩
/-- Rotation entry 1672 in the panel certificates modulo 47. -/
def e47_1672 : Entry := ⟨((-315,-630,-30),(-570,270,315),(-270,165,-630)),0,0,38⟩
/-- Rotation entry 1673 in the panel certificates modulo 47. -/
def e47_1673 : Entry := ⟨((-315,30,-630),(-270,630,165),(570,315,-270)),0,0,39⟩
/-- Rotation entry 1674 in the panel certificates modulo 47. -/
def e47_1674 : Entry := ⟨((-315,570,-270),(-30,-315,-630),(-630,-270,165)),0,0,41⟩
/-- Rotation entry 1675 in the panel certificates modulo 47. -/
def e47_1675 : Entry := ⟨((-570,-270,-315),(315,-630,-30),(270,165,-630)),0,0,43⟩
/-- Rotation entry 1676 in the panel certificates modulo 47. -/
def e47_1676 : Entry := ⟨((-630,-315,-30),(-165,270,630),(270,-570,315)),0,0,45⟩
/-- Rotation entry 1677 in the panel certificates modulo 47. -/
def e47_1677 : Entry := ⟨((160,95,-680),(295,-640,-20),(-620,-280,-185)),3,0,5⟩
/-- Rotation entry 1678 in the panel certificates modulo 47. -/
def e47_1678 : Entry := ⟨((-305,-580,-260),(-140,-220,655),(-620,335,-20)),3,0,6⟩
/-- Rotation entry 1679 in the panel certificates modulo 47. -/
def e47_1679 : Entry := ⟨((-700,25,80),(-25,580,-400),(80,400,575)),3,0,11⟩
/-- Rotation entry 1680 in the panel certificates modulo 47. -/
def e47_1680 : Entry := ⟨((-280,-95,-640),(620,160,-295),(185,-680,20)),3,0,26⟩
/-- Rotation entry 1681 in the panel certificates modulo 47. -/
def e47_1681 : Entry := ⟨((-665,80,220),(220,440,505),(-80,545,-440)),3,0,36⟩
/-- Rotation entry 1682 in the panel certificates modulo 47. -/
def e47_1682 : Entry := ⟨((-400,-500,-295),(200,-455,500),(545,-200,-400)),3,0,40⟩
/-- Rotation entry 1683 in the panel certificates modulo 47. -/
def e47_1683 : Entry := ⟨((-80,440,-545),(220,-505,-440),(-665,-220,-80)),3,0,42⟩
/-- Rotation entry 1684 in the panel certificates modulo 47. -/
def e47_1684 : Entry := ⟨((-295,-620,-160),(20,-185,680),(-640,280,95)),3,0,44⟩
/-- Rotation entry 1685 in the panel certificates modulo 47. -/
def e47_1685 : Entry := ⟨((-500,200,-455),(295,-400,-500),(400,545,-200)),3,0,46⟩
/-- Rotation entry 1686 in the panel certificates modulo 47. -/
def e47_1686 : Entry := ⟨((-620,-295,160),(280,-640,-95),(-185,20,-680)),3,0,47⟩
/-- Rotation entry 1687 in the panel certificates modulo 47. -/
def e47_1687 : Entry := ⟨((-655,-260,20),(-220,580,335),(140,-305,620)),3,0,48⟩
/-- Rotation entry 1688 in the panel certificates modulo 47. -/
def e47_1688 : Entry := ⟨((-90,-270,-645),(699,-18,-90),(-18,651,-270)),0,1,2⟩
/-- Rotation entry 1689 in the panel certificates modulo 47. -/
def e47_1689 : Entry := ⟨((-405,-90,570),(522,-354,315),(-246,-603,-270)),0,1,4⟩
/-- Rotation entry 1690 in the panel certificates modulo 47. -/
def e47_1690 : Entry := ⟨((-678,171,90),(171,378,570),(90,570,-405)),0,1,16⟩
/-- Rotation entry 1691 in the panel certificates modulo 47. -/
def e47_1691 : Entry := ⟨((-405,-510,270),(270,-459,-462),(-510,162,-459)),0,5,2⟩
/-- Rotation entry 1692 in the panel certificates modulo 47. -/
def e47_1692 : Entry := ⟨((-165,-162,-666),(630,234,-213),(-270,645,-90)),0,5,4⟩
/-- Rotation entry 1693 in the panel certificates modulo 47. -/
def e47_1693 : Entry := ⟨((270,18,-651),(90,-699,18),(-645,-90,-270)),0,5,16⟩
/-- Rotation entry 1694 in the panel certificates modulo 47. -/
def e47_1694 : Entry := ⟨((-423,0,564),(564,0,423),(0,705,0)),0,3,0⟩
/-- Rotation entry 1695 in the panel certificates modulo 47. -/
def e47_1695 : Entry := ⟨((-235,-658,-94),(470,-235,470),(470,-94,-517)),1,5,0⟩
/-- Rotation entry 1696 in the panel certificates modulo 47. -/
def e47_1696 : Entry := ⟨((-510,270,405),(405,-90,570),(270,645,-90)),0,0,5⟩
/-- Rotation entry 1697 in the panel certificates modulo 47. -/
def e47_1697 : Entry := ⟨((-270,90,-645),(-510,405,270),(-405,-570,90)),0,0,12⟩
/-- Rotation entry 1698 in the panel certificates modulo 47. -/
def e47_1698 : Entry := ⟨((-645,270,-90),(270,510,-405),(-90,-405,-570)),0,0,13⟩
/-- Rotation entry 1699 in the panel certificates modulo 47. -/
def e47_1699 : Entry := ⟨((-270,-405,510),(645,-90,270),(90,-570,-405)),0,0,14⟩
/-- Rotation entry 1700 in the panel certificates modulo 47. -/
def e47_1700 : Entry := ⟨((-645,270,90),(90,405,-570),(270,510,405)),0,0,15⟩
/-- Rotation entry 1701 in the panel certificates modulo 47. -/
def e47_1701 : Entry := ⟨((-645,-270,-90),(-90,405,-570),(-270,510,405)),0,0,18⟩
/-- Rotation entry 1702 in the panel certificates modulo 47. -/
def e47_1702 : Entry := ⟨((-165,-270,630),(270,570,315),(-630,315,-30)),0,0,26⟩
/-- Rotation entry 1703 in the panel certificates modulo 47. -/
def e47_1703 : Entry := ⟨((-630,-315,30),(270,-570,-315),(-165,270,-630)),0,0,27⟩
/-- Rotation entry 1704 in the panel certificates modulo 47. -/
def e47_1704 : Entry := ⟨((-570,315,270),(270,630,-165),(315,30,630)),0,0,32⟩
/-- Rotation entry 1705 in the panel certificates modulo 47. -/
def e47_1705 : Entry := ⟨((-165,270,630),(-270,570,-315),(-630,-315,-30)),0,0,45⟩
/-- Rotation entry 1706 in the panel certificates modulo 47. -/
def e47_1706 : Entry := ⟨((-630,315,30),(-165,-270,-630),(-270,-570,315)),0,0,48⟩
/-- Rotation entry 1707 in the panel certificates modulo 47. -/
def e47_1707 : Entry := ⟨((-680,-95,160),(-185,280,-620),(-20,640,295)),1,0,6⟩
/-- Rotation entry 1708 in the panel certificates modulo 47. -/
def e47_1708 : Entry := ⟨((-520,455,140),(-280,-460,455),(-385,-280,-520)),1,0,11⟩
/-- Rotation entry 1709 in the panel certificates modulo 47. -/
def e47_1709 : Entry := ⟨((-280,-520,-385),(455,140,-520),(-460,455,-280)),1,0,16⟩
/-- Rotation entry 1710 in the panel certificates modulo 47. -/
def e47_1710 : Entry := ⟨((-200,-455,-500),(545,200,-400),(-400,500,-295)),1,0,31⟩
/-- Rotation entry 1711 in the panel certificates modulo 47. -/
def e47_1711 : Entry := ⟨((-220,-505,440),(665,-220,80),(-80,-440,-545)),1,0,33⟩
/-- Rotation entry 1712 in the panel certificates modulo 47. -/
def e47_1712 : Entry := ⟨((-580,-220,335),(305,140,620),(260,-655,20)),1,0,36⟩
/-- Rotation entry 1713 in the panel certificates modulo 47. -/
def e47_1713 : Entry := ⟨((-305,-620,-140),(260,20,-655),(-580,335,-220)),1,0,39⟩
/-- Rotation entry 1714 in the panel certificates modulo 47. -/
def e47_1714 : Entry := ⟨((-200,-545,400),(455,200,500),(-500,400,295)),1,0,42⟩
/-- Rotation entry 1715 in the panel certificates modulo 47. -/
def e47_1715 : Entry := ⟨((-80,220,-665),(-440,505,220),(-545,-440,-80)),1,0,46⟩
/-- Rotation entry 1716 in the panel certificates modulo 47. -/
def e47_1716 : Entry := ⟨((-335,-580,220),(-20,260,655),(620,-305,140)),3,0,31⟩
/-- Rotation entry 1717 in the panel certificates modulo 47. -/
def e47_1717 : Entry := ⟨((-500,-400,295),(200,-545,-400),(455,-200,500)),3,0,33⟩
/-- Rotation entry 1718 in the panel certificates modulo 47. -/
def e47_1718 : Entry := ⟨((-200,-400,-545),(-455,500,-200),(-500,-295,400)),3,0,38⟩
/-- Rotation entry 1719 in the panel certificates modulo 47. -/
def e47_1719 : Entry := ⟨((-680,20,-185),(95,640,-280),(160,-295,-620)),3,0,39⟩
/-- Rotation entry 1720 in the panel certificates modulo 47. -/
def e47_1720 : Entry := ⟨((-594,-342,165),(-267,594,270),(270,-165,630)),0,1,38⟩
/-- Rotation entry 1721 in the panel certificates modulo 47. -/
def e47_1721 : Entry := ⟨((-630,-165,-270),(234,162,-645),(-213,666,90)),0,1,44⟩
/-- Rotation entry 1722 in the panel certificates modulo 47. -/
def e47_1722 : Entry := ⟨((-165,630,-270),(-162,234,645),(-666,-213,-90)),0,1,46⟩
/-- Rotation entry 1723 in the panel certificates modulo 47. -/
def e47_1723 : Entry := ⟨((-270,315,570),(246,-522,405),(-603,-354,-90)),0,1,47⟩
/-- Rotation entry 1724 in the panel certificates modulo 47. -/
def e47_1724 : Entry := ⟨((-405,-402,414),(270,315,570),(-510,486,-27)),0,5,46⟩
/-- Rotation entry 1725 in the panel certificates modulo 47. -/
def e47_1725 : Entry := ⟨((-270,315,570),(-405,402,-414),(-510,-486,27)),0,5,47⟩
/-- Rotation entry 1726 in the panel certificates modulo 47. -/
def e47_1726 : Entry := ⟨((-697,104,20),(20,260,-655),(104,647,260)),1,1,40⟩
/-- Rotation entry 1727 in the panel certificates modulo 47. -/
def e47_1727 : Entry := ⟨((-470,-235,470),(-470,470,-235),(235,470,470)),4,0,0⟩
/-- Rotation entry 1728 in the panel certificates modulo 47. -/
def e47_1728 : Entry := ⟨((0,0,705),(564,-423,0),(-423,-564,0)),0,1,0⟩
/-- Rotation entry 1729 in the panel certificates modulo 47. -/
def e47_1729 : Entry := ⟨((-570,-90,405),(90,645,270),(-405,270,-510)),0,0,23⟩
/-- Rotation entry 1730 in the panel certificates modulo 47. -/
def e47_1730 : Entry := ⟨((-570,-315,-270),(-270,630,-165),(-315,30,630)),0,0,33⟩
/-- Rotation entry 1731 in the panel certificates modulo 47. -/
def e47_1731 : Entry := ⟨((-80,-220,-665),(440,505,-220),(-545,440,-80)),3,0,25⟩
/-- Rotation entry 1732 in the panel certificates modulo 47. -/
def e47_1732 : Entry := ⟨((94,-658,235),(470,235,470),(-517,94,470)),3,1,0⟩
/-- Rotation entry 1733 in the panel certificates modulo 47. -/
def e47_1733 : Entry := ⟨((-405,-510,270),(-570,405,-90),(-90,-270,-645)),0,0,2⟩
/-- Rotation entry 1734 in the panel certificates modulo 47. -/
def e47_1734 : Entry := ⟨((305,-620,140),(260,-20,-655),(-580,-335,-220)),3,0,32⟩
/-- Rotation entry 1735 in the panel certificates modulo 47. -/
def e47_1735 : Entry := ⟨((295,-400,-500),(-500,200,-455),(-400,-545,200)),3,0,46⟩
/-- Rotation entry 1736 in the panel certificates modulo 47. -/
def e47_1736 : Entry := ⟨((-645,-90,-270),(-270,-18,651),(90,-699,18)),0,5,16⟩
/-- Rotation entry 1737 in the panel certificates modulo 47. -/
def e47_1737 : Entry := ⟨((-94,-517,470),(658,94,235),(-235,470,470)),1,1,0⟩
/-- Rotation entry 1738 in the panel certificates modulo 47. -/
def e47_1738 : Entry := ⟨((270,-645,90),(510,270,405),(-405,-90,570)),0,0,4⟩
/-- Rotation entry 1739 in the panel certificates modulo 47. -/
def e47_1739 : Entry := ⟨((185,-620,-280),(680,160,95),(-20,-295,640)),3,0,2⟩
/-- Rotation entry 1740 in the panel certificates modulo 47. -/
def e47_1740 : Entry := ⟨((235,-94,658),(-470,470,235),(-470,-517,94)),3,5,0⟩
/-- Rotation entry 1741 in the panel certificates modulo 47. -/
def e47_1741 : Entry := ⟨((470,-470,-235),(235,470,-470),(-470,-235,-470)),3,0,0⟩
/-- Rotation entry 1742 in the panel certificates modulo 47. -/
def e47_1742 : Entry := ⟨((-630,-270,165),(30,315,630),(315,-570,270)),0,0,41⟩
/-- Rotation entry 1743 in the panel certificates modulo 47. -/
def e47_1743 : Entry := ⟨((-517,470,-94),(-94,-235,-658),(-470,-470,235)),1,3,0⟩
/-- Rotation entry 1744 in the panel certificates modulo 47. -/
def e47_1744 : Entry := ⟨((94,-658,235),(470,235,470),(517,-94,-470)),3,1,0⟩
/-- Rotation entry 1745 in the panel certificates modulo 47. -/
def e47_1745 : Entry := ⟨((-517,94,-470),(470,235,-470),(-94,658,235)),4,1,0⟩
/-- Rotation entry 1746 in the panel certificates modulo 47. -/
def e47_1746 : Entry := ⟨((-94,-470,517),(235,470,470),(-658,235,94)),4,3,0⟩
/-- Rotation entry 1747 in the panel certificates modulo 47. -/
def e47_1747 : Entry := ⟨((90,-645,270),(-405,-270,-510),(-570,90,405)),0,0,3⟩
/-- Rotation entry 1748 in the panel certificates modulo 47. -/
def e47_1748 : Entry := ⟨((-315,-30,630),(570,-315,270),(270,630,165)),0,0,42⟩
/-- Rotation entry 1749 in the panel certificates modulo 47. -/
def e47_1749 : Entry := ⟨((-20,-295,640),(680,160,95),(185,-620,-280)),3,0,2⟩
/-- Rotation entry 1750 in the panel certificates modulo 47. -/
def e47_1750 : Entry := ⟨((-655,-140,-220),(-260,305,580),(-20,620,-335)),3,0,8⟩
/-- Rotation entry 1751 in the panel certificates modulo 47. -/
def e47_1751 : Entry := ⟨((-235,470,470),(470,470,-235),(-470,235,-470)),1,0,0⟩
/-- Rotation entry 1752 in the panel certificates modulo 47. -/
def e47_1752 : Entry := ⟨((-470,-235,-470),(-235,-470,470),(-470,470,235)),3,0,0⟩
/-- Rotation entry 1753 in the panel certificates modulo 47. -/
def e47_1753 : Entry := ⟨((-470,-235,470),(-235,-470,-470),(470,-470,235)),4,0,0⟩
/-- Rotation entry 1754 in the panel certificates modulo 47. -/
def e47_1754 : Entry := ⟨((-470,470,235),(470,517,-94),(235,-94,658)),3,5,0⟩
/-- Rotation entry 1755 in the panel certificates modulo 47. -/
def e47_1755 : Entry := ⟨((-470,-94,-517),(470,235,-470),(235,-658,-94)),4,5,0⟩
/-- Rotation entry 1756 in the panel certificates modulo 47. -/
def e47_1756 : Entry := ⟨((-470,235,-470),(470,-94,-517),(-235,-658,-94)),1,5,0⟩
/-- Rotation entry 1757 in the panel certificates modulo 47. -/
def e47_1757 : Entry := ⟨((-564,-423,0),(423,-564,0),(0,0,-705)),0,4,0⟩
/-- Rotation entry 1758 in the panel certificates modulo 47. -/
def e47_1758 : Entry := ⟨((90,270,645),(570,-405,90),(-405,-510,270)),0,0,2⟩
/-- Rotation entry 1759 in the panel certificates modulo 47. -/
def e47_1759 : Entry := ⟨((-510,-405,-270),(405,-570,90),(-270,-90,645)),0,0,9⟩
/-- Rotation entry 1760 in the panel certificates modulo 47. -/
def e47_1760 : Entry := ⟨((-270,405,510),(645,90,270),(-90,-570,405)),0,0,16⟩
/-- Rotation entry 1761 in the panel certificates modulo 47. -/
def e47_1761 : Entry := ⟨((-315,-270,570),(-30,-630,-315),(630,-165,270)),0,0,35⟩
/-- Rotation entry 1762 in the panel certificates modulo 47. -/
def e47_1762 : Entry := ⟨((-270,-165,630),(315,-630,-30),(570,270,315)),0,0,43⟩
/-- Rotation entry 1763 in the panel certificates modulo 47. -/
def e47_1763 : Entry := ⟨((-630,-30,315),(-270,-315,-570),(165,-630,270)),0,0,46⟩
/-- Rotation entry 1764 in the panel certificates modulo 47. -/
def e47_1764 : Entry := ⟨((-160,95,680),(620,-280,185),(-295,-640,20)),1,0,10⟩
/-- Rotation entry 1765 in the panel certificates modulo 47. -/
def e47_1765 : Entry := ⟨((-580,-400,-25),(-400,575,80),(-25,80,-700)),1,0,17⟩
/-- Rotation entry 1766 in the panel certificates modulo 47. -/
def e47_1766 : Entry := ⟨((-95,-680,160),(640,-20,295),(280,-185,-620)),1,0,19⟩
/-- Rotation entry 1767 in the panel certificates modulo 47. -/
def e47_1767 : Entry := ⟨((-295,-400,500),(-400,545,200),(500,200,455)),1,0,25⟩
/-- Rotation entry 1768 in the panel certificates modulo 47. -/
def e47_1768 : Entry := ⟨((-505,440,-220),(220,-80,-665),(-440,-545,-80)),1,0,37⟩
/-- Rotation entry 1769 in the panel certificates modulo 47. -/
def e47_1769 : Entry := ⟨((-95,280,640),(680,185,20),(160,-620,295)),1,0,38⟩
/-- Rotation entry 1770 in the panel certificates modulo 47. -/
def e47_1770 : Entry := ⟨((-640,95,-280),(295,160,-620),(-20,-680,-185)),1,0,41⟩
/-- Rotation entry 1771 in the panel certificates modulo 47. -/
def e47_1771 : Entry := ⟨((-165,162,666),(270,645,-90),(630,-234,213)),0,5,5⟩
/-- Rotation entry 1772 in the panel certificates modulo 47. -/
def e47_1772 : Entry := ⟨((-405,90,570),(-90,678,-171),(-570,-171,-378)),0,5,11⟩
/-- Rotation entry 1773 in the panel certificates modulo 47. -/
def e47_1773 : Entry := ⟨((-270,-603,246),(315,-354,-522),(-570,90,-405)),0,5,22⟩
/-- Rotation entry 1774 in the panel certificates modulo 47. -/
def e47_1774 : Entry := ⟨((90,-603,-354),(405,-246,522),(-570,-270,315)),0,5,29⟩
/-- Rotation entry 1775 in the panel certificates modulo 47. -/
def e47_1775 : Entry := ⟨((-315,-558,-294),(-630,294,117),(-30,-315,630)),0,5,31⟩
/-- Rotation entry 1776 in the panel certificates modulo 47. -/
def e47_1776 : Entry := ⟨((-630,-165,-270),(165,342,-594),(270,-594,-267)),0,5,44⟩
/-- Rotation entry 1777 in the panel certificates modulo 47. -/
def e47_1777 : Entry := ⟨((25,-512,484),(400,409,412),(580,-260,-305)),1,5,20⟩
/-- Rotation entry 1778 in the panel certificates modulo 47. -/
def e47_1778 : Entry := ⟨((185,-556,392),(-280,308,569),(-620,-305,-140)),1,5,40⟩
/-- Rotation entry 1779 in the panel certificates modulo 47. -/
def e47_1779 : Entry := ⟨((235,470,-470),(470,-470,-235),(470,235,470)),3,0,0⟩
/-- Rotation entry 1780 in the panel certificates modulo 47. -/
def e47_1780 : Entry := ⟨((0,564,-423),(0,-423,-564),(-705,0,0)),0,5,0⟩
/-- Rotation entry 1781 in the panel certificates modulo 47. -/
def e47_1781 : Entry := ⟨((-94,470,517),(235,-470,470),(658,235,-94)),2,3,0⟩
/-- Rotation entry 1782 in the panel certificates modulo 47. -/
def e47_1782 : Entry := ⟨((94,658,-235),(-517,-94,-470),(-470,235,470)),2,4,0⟩
/-- Rotation entry 1783 in the panel certificates modulo 47. -/
def e47_1783 : Entry := ⟨((510,270,405),(270,-645,90),(405,90,-570)),0,0,4⟩
/-- Rotation entry 1784 in the panel certificates modulo 47. -/
def e47_1784 : Entry := ⟨((-90,270,645),(405,-510,270),(570,405,-90)),0,0,7⟩
/-- Rotation entry 1785 in the panel certificates modulo 47. -/
def e47_1785 : Entry := ⟨((-405,570,90),(-510,-405,270),(270,90,645)),0,0,8⟩
/-- Rotation entry 1786 in the panel certificates modulo 47. -/
def e47_1786 : Entry := ⟨((-510,405,270),(-270,90,-645),(405,570,-90)),0,0,12⟩
/-- Rotation entry 1787 in the panel certificates modulo 47. -/
def e47_1787 : Entry := ⟨((270,510,405),(-645,270,90),(-90,-405,570)),0,0,15⟩
/-- Rotation entry 1788 in the panel certificates modulo 47. -/
def e47_1788 : Entry := ⟨((270,405,510),(645,-90,-270),(-90,570,-405)),0,0,17⟩
/-- Rotation entry 1789 in the panel certificates modulo 47. -/
def e47_1789 : Entry := ⟨((-90,405,570),(-645,-270,90),(-270,510,-405)),0,0,20⟩
/-- Rotation entry 1790 in the panel certificates modulo 47. -/
def e47_1790 : Entry := ⟨((90,645,270),(-570,-90,405),(405,-270,510)),0,0,23⟩
/-- Rotation entry 1791 in the panel certificates modulo 47. -/
def e47_1791 : Entry := ⟨((-270,315,-570),(630,-30,-315),(165,630,270)),0,0,25⟩
/-- Rotation entry 1792 in the panel certificates modulo 47. -/
def e47_1792 : Entry := ⟨((-270,630,165),(-315,30,-630),(-570,-315,270)),0,0,39⟩
/-- Rotation entry 1793 in the panel certificates modulo 47. -/
def e47_1793 : Entry := ⟨((30,315,630),(-630,-270,165),(-315,570,-270)),0,0,41⟩
/-- Rotation entry 1794 in the panel certificates modulo 47. -/
def e47_1794 : Entry := ⟨((630,165,270),(315,-270,-570),(30,-630,315)),0,0,44⟩
/-- Rotation entry 1795 in the panel certificates modulo 47. -/
def e47_1795 : Entry := ⟨((-165,270,630),(-630,-315,-30),(-270,570,-315)),0,0,45⟩
/-- Rotation entry 1796 in the panel certificates modulo 47. -/
def e47_1796 : Entry := ⟨((270,315,570),(165,-630,270),(-630,-30,315)),0,0,46⟩
/-- Rotation entry 1797 in the panel certificates modulo 47. -/
def e47_1797 : Entry := ⟨((270,570,-315),(630,-315,-30),(165,270,630)),0,0,48⟩
/-- Rotation entry 1798 in the panel certificates modulo 47. -/
def e47_1798 : Entry := ⟨((575,400,-80),(400,-580,-25),(80,25,700)),4,0,6⟩
/-- Rotation entry 1799 in the panel certificates modulo 47. -/
def e47_1799 : Entry := ⟨((-20,620,335),(-655,-140,220),(-260,305,-580)),4,0,9⟩
/-- Rotation entry 1800 in the panel certificates modulo 47. -/
def e47_1800 : Entry := ⟨((580,-25,-400),(400,80,575),(-25,700,-80)),4,0,18⟩
/-- Rotation entry 1801 in the panel certificates modulo 47. -/
def e47_1801 : Entry := ⟨((-185,620,-280),(-680,-160,95),(-20,-295,-640)),4,0,21⟩
/-- Rotation entry 1802 in the panel certificates modulo 47. -/
def e47_1802 : Entry := ⟨((80,700,25),(-400,25,580),(575,-80,400)),4,0,24⟩
/-- Rotation entry 1803 in the panel certificates modulo 47. -/
def e47_1803 : Entry := ⟨((-200,455,500),(-545,200,-400),(400,500,-295)),4,0,34⟩
/-- Rotation entry 1804 in the panel certificates modulo 47. -/
def e47_1804 : Entry := ⟨((160,620,-295),(-95,-280,-640),(-680,185,20)),4,0,43⟩
/-- Rotation entry 1805 in the panel certificates modulo 47. -/
def e47_1805 : Entry := ⟨((-165,270,-630),(-594,267,270),(342,594,165)),0,4,27⟩
/-- Rotation entry 1806 in the panel certificates modulo 47. -/
def e47_1806 : Entry := ⟨((630,-165,270),(234,-162,-645),(213,666,-90)),0,4,35⟩
/-- Rotation entry 1807 in the panel certificates modulo 47. -/
def e47_1807 : Entry := ⟨((-126,618,-315),(30,-315,-630),(693,126,-30)),0,4,40⟩
/-- Rotation entry 1808 in the panel certificates modulo 47. -/
def e47_1808 : Entry := ⟨((666,-213,-90),(-165,-630,270),(162,234,645)),0,4,47⟩
/-- Rotation entry 1809 in the panel certificates modulo 47. -/
def e47_1809 : Entry := ⟨((470,470,235),(470,-235,-470),(-235,470,-470)),2,0,0⟩
/-- Rotation entry 1810 in the panel certificates modulo 47. -/
def e47_1810 : Entry := ⟨((0,0,705),(564,-423,0),(423,564,0)),0,1,0⟩
/-- Rotation entry 1811 in the panel certificates modulo 47. -/
def e47_1811 : Entry := ⟨((570,90,405),(405,-270,-510),(-90,-645,270)),0,0,6⟩
/-- Rotation entry 1812 in the panel certificates modulo 47. -/
def e47_1812 : Entry := ⟨((-510,405,270),(-405,-570,90),(270,-90,645)),0,0,12⟩
/-- Rotation entry 1813 in the panel certificates modulo 47. -/
def e47_1813 : Entry := ⟨((570,-405,-90),(-90,-270,645),(405,510,270)),0,0,21⟩
/-- Rotation entry 1814 in the panel certificates modulo 47. -/
def e47_1814 : Entry := ⟨((30,-315,630),(630,-270,-165),(315,570,270)),0,0,34⟩
/-- Rotation entry 1815 in the panel certificates modulo 47. -/
def e47_1815 : Entry := ⟨((666,162,-165),(90,-645,-270),(-213,234,-630)),0,4,22⟩
/-- Rotation entry 1816 in the panel certificates modulo 47. -/
def e47_1816 : Entry := ⟨((165,-270,630),(-594,267,270),(342,594,165)),0,4,27⟩
/-- Rotation entry 1817 in the panel certificates modulo 47. -/
def e47_1817 : Entry := ⟨((630,-165,270),(-213,-666,90),(-234,162,645)),0,4,35⟩
/-- Rotation entry 1818 in the panel certificates modulo 47. -/
def e47_1818 : Entry := ⟨((-270,-90,645),(-405,570,-90),(510,405,270)),0,0,9⟩
/-- Rotation entry 1819 in the panel certificates modulo 47. -/
def e47_1819 : Entry := ⟨((-90,645,270),(405,270,-510),(-570,90,-405)),0,0,22⟩
/-- Rotation entry 1820 in the panel certificates modulo 47. -/
def e47_1820 : Entry := ⟨((90,-270,645),(-405,510,270),(570,405,90)),0,0,24⟩
/-- Rotation entry 1821 in the panel certificates modulo 47. -/
def e47_1821 : Entry := ⟨((280,455,-460),(-520,-140,-455),(-385,520,280)),4,0,1⟩
/-- Rotation entry 1822 in the panel certificates modulo 47. -/
def e47_1822 : Entry := ⟨((580,-25,-400),(-400,-80,-575),(-25,700,-80)),4,0,18⟩
/-- Rotation entry 1823 in the panel certificates modulo 47. -/
def e47_1823 : Entry := ⟨((-570,405,-90),(-405,-510,270),(90,270,645)),0,0,2⟩
/-- Rotation entry 1824 in the panel certificates modulo 47. -/
def e47_1824 : Entry := ⟨((270,645,90),(405,-90,-570),(-510,270,-405)),0,0,11⟩
/-- Rotation entry 1825 in the panel certificates modulo 47. -/
def e47_1825 : Entry := ⟨((-280,460,-455),(385,-280,-520),(520,455,140)),4,0,10⟩
/-- Rotation entry 1826 in the panel certificates modulo 47. -/
def e47_1826 : Entry := ⟨((-80,545,440),(665,-80,220),(-220,-440,505)),4,0,38⟩
/-- Rotation entry 1827 in the panel certificates modulo 47. -/
def e47_1827 : Entry := ⟨((505,440,-220),(440,-545,-80),(220,80,665)),4,0,44⟩
/-- Rotation entry 1828 in the panel certificates modulo 47. -/
def e47_1828 : Entry := ⟨((-545,440,80),(-440,-505,-220),(80,220,-665)),4,0,47⟩
/-- Rotation entry 1829 in the panel certificates modulo 47. -/
def e47_1829 : Entry := ⟨((246,522,405),(603,-354,90),(-270,-315,570)),0,4,28⟩
/-- Rotation entry 1830 in the panel certificates modulo 47. -/
def e47_1830 : Entry := ⟨((510,270,-405),(270,-645,-90),(-405,-90,-570)),0,0,10⟩
/-- Rotation entry 1831 in the panel certificates modulo 47. -/
def e47_1831 : Entry := ⟨((-90,405,570),(645,270,-90),(-270,510,-405)),0,0,20⟩
/-- Rotation entry 1832 in the panel certificates modulo 47. -/
def e47_1832 : Entry := ⟨((-630,270,-165),(-315,-570,270),(-30,315,630)),0,0,40⟩
/-- Rotation entry 1833 in the panel certificates modulo 47. -/
def e47_1833 : Entry := ⟨((-20,185,680),(-295,-620,160),(640,-280,95)),4,0,30⟩
/-- Rotation entry 1834 in the panel certificates modulo 47. -/
def e47_1834 : Entry := ⟨((-200,455,500),(-545,200,-400),(-400,-500,295)),4,0,34⟩
/-- Rotation entry 1835 in the panel certificates modulo 47. -/
def e47_1835 : Entry := ⟨((270,18,651),(-645,-90,270),(-90,699,18)),0,6,19⟩
/-- Rotation entry 1836 in the panel certificates modulo 47. -/
def e47_1836 : Entry := ⟨((-510,459,-162),(-270,-462,-459),(-405,-270,510)),0,6,22⟩
/-- Rotation entry 1837 in the panel certificates modulo 47. -/
def e47_1837 : Entry := ⟨((405,414,-402),(-510,27,-486),(270,-570,-315)),0,6,27⟩
/-- Rotation entry 1838 in the panel certificates modulo 47. -/
def e47_1838 : Entry := ⟨((270,315,-570),(510,-486,-27),(405,402,414)),0,6,28⟩
/-- Rotation entry 1839 in the panel certificates modulo 47. -/
def e47_1839 : Entry := ⟨((-645,234,-162),(-90,213,666),(270,630,-165)),0,6,32⟩
/-- Rotation entry 1840 in the panel certificates modulo 47. -/
def e47_1840 : Entry := ⟨((-470,470,-235),(-94,235,658),(517,470,-94)),4,2,0⟩
/-- Rotation entry 1841 in the panel certificates modulo 47. -/
def e47_1841 : Entry := ⟨((645,90,270),(90,570,-405),(-270,405,510)),0,0,16⟩
/-- Rotation entry 1842 in the panel certificates modulo 47. -/
def e47_1842 : Entry := ⟨((-570,270,315),(-315,-630,-30),(270,-165,630)),0,0,38⟩
/-- Rotation entry 1843 in the panel certificates modulo 47. -/
def e47_1843 : Entry := ⟨((-270,570,315),(-405,-414,402),(510,-27,486)),0,6,27⟩
/-- Rotation entry 1844 in the panel certificates modulo 47. -/
def e47_1844 : Entry := ⟨((-165,342,594),(-630,165,-270),(-270,-594,267)),0,6,35⟩
/-- Rotation entry 1845 in the panel certificates modulo 47. -/
def e47_1845 : Entry := ⟨((335,484,388),(220,-505,440),(-580,88,391)),4,6,32⟩
/-- Rotation entry 1846 in the panel certificates modulo 47. -/
def e47_1846 : Entry := ⟨((90,570,405),(-270,405,-510),(645,90,-270)),0,0,19⟩
/-- Rotation entry 1847 in the panel certificates modulo 47. -/
def e47_1847 : Entry := ⟨((455,-140,520),(460,455,-280),(-280,520,385)),4,0,17⟩
/-- Rotation entry 1848 in the panel certificates modulo 47. -/
def e47_1848 : Entry := ⟨((400,80,575),(580,-25,-400),(25,-700,80)),4,0,18⟩
/-- Rotation entry 1849 in the panel certificates modulo 47. -/
def e47_1849 : Entry := ⟨((-80,440,545),(-220,505,-440),(665,220,-80)),4,0,32⟩
/-- Rotation entry 1850 in the panel certificates modulo 47. -/
def e47_1850 : Entry := ⟨((-20,680,185),(640,95,-280),(-295,160,-620)),4,0,40⟩
/-- Rotation entry 1851 in the panel certificates modulo 47. -/
def e47_1851 : Entry := ⟨((405,510,270),(510,-162,-459),(-270,459,-462)),0,6,21⟩
/-- Rotation entry 1852 in the panel certificates modulo 47. -/
def e47_1852 : Entry := ⟨((510,162,459),(-270,-459,462),(405,-510,-270)),0,6,24⟩
/-- Rotation entry 1853 in the panel certificates modulo 47. -/
def e47_1853 : Entry := ⟨((510,486,27),(405,-402,-414),(-270,315,-570)),0,6,25⟩
/-- Rotation entry 1854 in the panel certificates modulo 47. -/
def e47_1854 : Entry := ⟨((0,705,0),(423,0,564),(-564,0,423)),0,2,0⟩
/-- Rotation entry 1855 in the panel certificates modulo 47. -/
def e47_1855 : Entry := ⟨((0,423,564),(0,564,-423),(705,0,0)),0,5,0⟩
/-- Rotation entry 1856 in the panel certificates modulo 47. -/
def e47_1856 : Entry := ⟨((-270,-315,570),(630,30,315),(-165,630,270)),0,0,28⟩
/-- Rotation entry 1857 in the panel certificates modulo 47. -/
def e47_1857 : Entry := ⟨((-620,-185,280),(295,-20,640),(-160,680,95)),1,0,1⟩
/-- Rotation entry 1858 in the panel certificates modulo 47. -/
def e47_1858 : Entry := ⟨((-455,520,-140),(-280,-385,-520),(460,280,-455)),1,0,18⟩
/-- Rotation entry 1859 in the panel certificates modulo 47. -/
def e47_1859 : Entry := ⟨((400,25,580),(80,-700,-25),(-575,-80,400)),1,0,21⟩
/-- Rotation entry 1860 in the panel certificates modulo 47. -/
def e47_1860 : Entry := ⟨((-455,460,280),(-140,-455,520),(-520,-280,-385)),1,0,23⟩
/-- Rotation entry 1861 in the panel certificates modulo 47. -/
def e47_1861 : Entry := ⟨((-400,545,200),(-295,-400,500),(-500,-200,-455)),1,0,25⟩
/-- Rotation entry 1862 in the panel certificates modulo 47. -/
def e47_1862 : Entry := ⟨((25,-400,580),(700,80,25),(-80,575,400)),3,0,1⟩
/-- Rotation entry 1863 in the panel certificates modulo 47. -/
def e47_1863 : Entry := ⟨((-655,220,140),(20,-335,620),(260,580,305)),3,0,10⟩
/-- Rotation entry 1864 in the panel certificates modulo 47. -/
def e47_1864 : Entry := ⟨((-640,295,20),(-95,-160,-680),(280,620,-185)),3,0,18⟩
/-- Rotation entry 1865 in the panel certificates modulo 47. -/
def e47_1865 : Entry := ⟨((620,-20,335),(-140,-655,220),(-305,260,580)),3,0,21⟩
/-- Rotation entry 1866 in the panel certificates modulo 47. -/
def e47_1866 : Entry := ⟨((-80,-25,700),(400,-580,25),(-575,-400,-80)),3,0,23⟩
/-- Rotation entry 1867 in the panel certificates modulo 47. -/
def e47_1867 : Entry := ⟨((80,220,665),(545,-440,80),(440,505,-220)),3,0,25⟩
/-- Rotation entry 1868 in the panel certificates modulo 47. -/
def e47_1868 : Entry := ⟨((295,500,400),(400,200,-545),(-500,455,-200)),3,0,27⟩
/-- Rotation entry 1869 in the panel certificates modulo 47. -/
def e47_1869 : Entry := ⟨((-95,-280,640),(-680,185,-20),(160,620,295)),3,0,29⟩
/-- Rotation entry 1870 in the panel certificates modulo 47. -/
def e47_1870 : Entry := ⟨((-20,260,655),(-335,-580,220),(-620,305,-140)),3,0,31⟩
/-- Rotation entry 1871 in the panel certificates modulo 47. -/
def e47_1871 : Entry := ⟨((-246,-405,522),(603,90,354),(-270,570,315)),0,2,27⟩
/-- Rotation entry 1872 in the panel certificates modulo 47. -/
def e47_1872 : Entry := ⟨((27,510,486),(-414,405,-402),(570,270,-315)),0,2,29⟩
/-- Rotation entry 1873 in the panel certificates modulo 47. -/
def e47_1873 : Entry := ⟨((-234,645,-162),(-630,-270,-165),(213,-90,-666)),0,2,31⟩
/-- Rotation entry 1874 in the panel certificates modulo 47. -/
def e47_1874 : Entry := ⟨((-315,618,-126),(30,-126,-693),(-630,-315,30)),0,5,27⟩
/-- Rotation entry 1875 in the panel certificates modulo 47. -/
def e47_1875 : Entry := ⟨((-570,-270,315),(-405,246,-522),(-90,603,354)),0,5,29⟩
/-- Rotation entry 1876 in the panel certificates modulo 47. -/
def e47_1876 : Entry := ⟨((-630,294,117),(-315,-558,-294),(30,315,-630)),0,5,31⟩
/-- Rotation entry 1877 in the panel certificates modulo 47. -/
def e47_1877 : Entry := ⟨((545,400,200),(200,-500,455),(-400,295,500)),3,0,35⟩
/-- Rotation entry 1878 in the panel certificates modulo 47. -/
def e47_1878 : Entry := ⟨((-270,570,315),(-603,-90,-354),(246,405,-522)),0,2,27⟩
/-- Rotation entry 1879 in the panel certificates modulo 47. -/
def e47_1879 : Entry := ⟨((-267,270,594),(-270,-630,165),(-594,165,-342)),0,2,32⟩
/-- Rotation entry 1880 in the panel certificates modulo 47. -/
def e47_1880 : Entry := ⟨((-126,315,-618),(693,30,-126),(30,630,315)),0,2,35⟩
/-- Rotation entry 1881 in the panel certificates modulo 47. -/
def e47_1881 : Entry := ⟨((-510,405,-270),(270,-90,-645),(-405,-570,-90)),0,0,1⟩
/-- Rotation entry 1882 in the panel certificates modulo 47. -/
def e47_1882 : Entry := ⟨((20,640,295),(185,280,-620),(680,-95,160)),4,0,3⟩
/-- Rotation entry 1883 in the panel certificates modulo 47. -/
def e47_1883 : Entry := ⟨((280,185,620),(95,-680,160),(-640,-20,295)),4,0,14⟩
/-- Rotation entry 1884 in the panel certificates modulo 47. -/
def e47_1884 : Entry := ⟨((-440,80,545),(-220,-665,-80),(505,-220,440)),4,0,31⟩
/-- Rotation entry 1885 in the panel certificates modulo 47. -/
def e47_1885 : Entry := ⟨((171,570,378),(678,-90,-171),(-90,405,-570)),0,2,18⟩
/-- Rotation entry 1886 in the panel certificates modulo 47. -/
def e47_1886 : Entry := ⟨((459,510,162),(270,-405,510),(462,-270,-459)),0,2,19⟩
/-- Rotation entry 1887 in the panel certificates modulo 47. -/
def e47_1887 : Entry := ⟨((470,-235,-470),(470,470,235),(235,-470,470)),2,0,0⟩
/-- Rotation entry 1888 in the panel certificates modulo 47. -/
def e47_1888 : Entry := ⟨((-235,-470,470),(-470,-235,-470),(470,-470,-235)),3,0,0⟩
/-- Rotation entry 1889 in the panel certificates modulo 47. -/
def e47_1889 : Entry := ⟨((0,-564,-423),(705,0,0),(0,-423,564)),0,6,0⟩
/-- Rotation entry 1890 in the panel certificates modulo 47. -/
def e47_1890 : Entry := ⟨((270,-645,-90),(510,270,-405),(405,90,570)),0,0,10⟩
/-- Rotation entry 1891 in the panel certificates modulo 47. -/
def e47_1891 : Entry := ⟨((510,-270,405),(405,-90,-570),(-270,-645,-90)),0,0,11⟩
/-- Rotation entry 1892 in the panel certificates modulo 47. -/
def e47_1892 : Entry := ⟨((-270,-510,405),(-645,270,-90),(90,405,570)),0,0,13⟩
/-- Rotation entry 1893 in the panel certificates modulo 47. -/
def e47_1893 : Entry := ⟨((90,-570,405),(-645,90,270),(270,405,510)),0,0,17⟩
/-- Rotation entry 1894 in the panel certificates modulo 47. -/
def e47_1894 : Entry := ⟨((-90,-570,-405),(645,90,-270),(270,-405,510)),0,0,19⟩
/-- Rotation entry 1895 in the panel certificates modulo 47. -/
def e47_1895 : Entry := ⟨((-90,-270,645),(570,-405,-90),(-405,-510,-270)),0,0,21⟩
/-- Rotation entry 1896 in the panel certificates modulo 47. -/
def e47_1896 : Entry := ⟨((630,-270,-165),(30,-315,630),(-315,-570,-270)),0,0,34⟩
/-- Rotation entry 1897 in the panel certificates modulo 47. -/
def e47_1897 : Entry := ⟨((270,-165,-630),(570,-270,315),(-315,-630,30)),0,0,36⟩
/-- Rotation entry 1898 in the panel certificates modulo 47. -/
def e47_1898 : Entry := ⟨((-315,-570,270),(-630,270,-165),(30,-315,-630)),0,0,40⟩
/-- Rotation entry 1899 in the panel certificates modulo 47. -/
def e47_1899 : Entry := ⟨((570,-315,270),(315,30,-630),(-270,-630,-165)),0,0,42⟩
/-- Rotation entry 1900 in the panel certificates modulo 47. -/
def e47_1900 : Entry := ⟨((630,-315,-30),(270,570,-315),(-165,-270,-630)),0,0,48⟩
/-- Rotation entry 1901 in the panel certificates modulo 47. -/
def e47_1901 : Entry := ⟨((-520,-140,-455),(280,455,-460),(385,-520,-280)),4,0,1⟩
/-- Rotation entry 1902 in the panel certificates modulo 47. -/
def e47_1902 : Entry := ⟨((-80,-400,575),(-25,580,400),(-700,25,-80)),4,0,5⟩
/-- Rotation entry 1903 in the panel certificates modulo 47. -/
def e47_1903 : Entry := ⟨((-575,-400,80),(-80,-25,-700),(400,-580,-25)),4,0,6⟩
/-- Rotation entry 1904 in the panel certificates modulo 47. -/
def e47_1904 : Entry := ⟨((280,-385,-520),(460,-280,455),(-455,-520,140)),4,0,15⟩
/-- Rotation entry 1905 in the panel certificates modulo 47. -/
def e47_1905 : Entry := ⟨((-400,-575,-80),(-25,-80,700),(-580,400,25)),4,0,16⟩
/-- Rotation entry 1906 in the panel certificates modulo 47. -/
def e47_1906 : Entry := ⟨((400,-25,-580),(-575,80,-400),(-80,-700,-25)),4,0,24⟩
/-- Rotation entry 1907 in the panel certificates modulo 47. -/
def e47_1907 : Entry := ⟨((-655,-260,-20),(140,-305,-620),(220,-580,335)),4,0,26⟩
/-- Rotation entry 1908 in the panel certificates modulo 47. -/
def e47_1908 : Entry := ⟨((-505,-440,220),(-220,-80,-665),(440,-545,-80)),4,0,44⟩
/-- Rotation entry 1909 in the panel certificates modulo 47. -/
def e47_1909 : Entry := ⟨((-440,-505,-220),(-545,440,80),(-80,-220,665)),4,0,47⟩
/-- Rotation entry 1910 in the panel certificates modulo 47. -/
def e47_1910 : Entry := ⟨((18,-270,-651),(-90,645,-270),(-699,-90,18)),0,2,3⟩
/-- Rotation entry 1911 in the panel certificates modulo 47. -/
def e47_1911 : Entry := ⟨((-405,-270,510),(-414,570,-27),(-402,-315,-486)),0,2,22⟩
/-- Rotation entry 1912 in the panel certificates modulo 47. -/
def e47_1912 : Entry := ⟨((-90,-645,-270),(-699,90,18),(18,270,-651)),0,2,23⟩
/-- Rotation entry 1913 in the panel certificates modulo 47. -/
def e47_1913 : Entry := ⟨((-603,-90,-354),(-270,570,315),(-246,-405,522)),0,2,27⟩
/-- Rotation entry 1914 in the panel certificates modulo 47. -/
def e47_1914 : Entry := ⟨((-270,-630,165),(-267,270,594),(594,-165,342)),0,2,32⟩
/-- Rotation entry 1915 in the panel certificates modulo 47. -/
def e47_1915 : Entry := ⟨((-666,-162,-165),(213,-234,-630),(90,-645,270)),0,4,3⟩
/-- Rotation entry 1916 in the panel certificates modulo 47. -/
def e47_1916 : Entry := ⟨((90,-645,-270),(666,162,-165),(213,-234,630)),0,4,22⟩
/-- Rotation entry 1917 in the panel certificates modulo 47. -/
def e47_1917 : Entry := ⟨((171,-678,90),(378,171,570),(-570,-90,405)),0,4,23⟩
/-- Rotation entry 1918 in the panel certificates modulo 47. -/
def e47_1918 : Entry := ⟨((126,-693,-30),(315,30,630),(-618,-126,315)),0,4,32⟩
/-- Rotation entry 1919 in the panel certificates modulo 47. -/
def e47_1919 : Entry := ⟨((234,-162,-645),(630,-165,270),(-213,-666,90)),0,4,35⟩
/-- Rotation entry 1920 in the panel certificates modulo 47. -/
def e47_1920 : Entry := ⟨((-377,-580,-136),(-260,305,-580),(-536,260,377)),4,2,9⟩
/-- Rotation entry 1921 in the panel certificates modulo 47. -/
def e47_1921 : Entry := ⟨((-335,-220,-580),(388,440,-391),(484,-505,-88)),4,2,35⟩
/-- Rotation entry 1922 in the panel certificates modulo 47. -/
def e47_1922 : Entry := ⟨((409,-412,-400),(-260,305,-580),(512,484,25)),4,4,9⟩
/-- Rotation entry 1923 in the panel certificates modulo 47. -/
def e47_1923 : Entry := ⟨((-679,-128,-140),(-80,665,-220),(172,-196,-655)),4,4,27⟩
/-- Rotation entry 1924 in the panel certificates modulo 47. -/
def e47_1924 : Entry := ⟨((-235,-470,-470),(-470,-235,470),(-470,470,-235)),4,0,0⟩
/-- Rotation entry 1925 in the panel certificates modulo 47. -/
def e47_1925 : Entry := ⟨((-280,-455,460),(385,-520,-280),(-520,-140,-455)),4,0,1⟩
/-- Rotation entry 1926 in the panel certificates modulo 47. -/
def e47_1926 : Entry := ⟨((-655,-140,220),(-20,620,335),(260,-305,580)),4,0,9⟩
/-- Rotation entry 1927 in the panel certificates modulo 47. -/
def e47_1927 : Entry := ⟨((-140,-220,-655),(305,580,-260),(-620,335,20)),4,0,23⟩
/-- Rotation entry 1928 in the panel certificates modulo 47. -/
def e47_1928 : Entry := ⟨((90,-645,270),(-699,-90,18),(18,-270,-651)),0,2,3⟩
/-- Rotation entry 1929 in the panel certificates modulo 47. -/
def e47_1929 : Entry := ⟨((459,-510,162),(-462,-270,459),(-270,-405,-510)),0,2,17⟩
/-- Rotation entry 1930 in the panel certificates modulo 47. -/
def e47_1930 : Entry := ⟨((213,-234,-630),(666,162,165),(-90,645,-270)),0,4,3⟩
/-- Rotation entry 1931 in the panel certificates modulo 47. -/
def e47_1931 : Entry := ⟨((171,-378,-570),(-90,570,-405),(678,171,90)),0,4,17⟩
/-- Rotation entry 1932 in the panel certificates modulo 47. -/
def e47_1932 : Entry := ⟨((-213,-666,90),(630,-165,270),(234,-162,-645)),0,4,35⟩
/-- Rotation entry 1933 in the panel certificates modulo 47. -/
def e47_1933 : Entry := ⟨((30,-630,-315),(630,165,-270),(-315,270,-570)),0,0,30⟩
/-- Rotation entry 1934 in the panel certificates modulo 47. -/
def e47_1934 : Entry := ⟨((-680,95,-160),(20,640,295),(185,280,-620)),4,0,3⟩
/-- Rotation entry 1935 in the panel certificates modulo 47. -/
def e47_1935 : Entry := ⟨((162,-645,-234),(666,90,213),(-165,-270,630)),0,2,26⟩
/-- Rotation entry 1936 in the panel certificates modulo 47. -/
def e47_1936 : Entry := ⟨((-594,165,-342),(270,630,-165),(267,-270,-594)),0,2,32⟩
/-- Rotation entry 1937 in the panel certificates modulo 47. -/
def e47_1937 : Entry := ⟨((-117,-294,-630),(630,-315,30),(294,558,-315)),0,4,26⟩
/-- Rotation entry 1938 in the panel certificates modulo 47. -/
def e47_1938 : Entry := ⟨((-594,267,270),(-165,270,-630),(-342,-594,-165)),0,4,27⟩
/-- Rotation entry 1939 in the panel certificates modulo 47. -/
def e47_1939 : Entry := ⟨((235,-470,470),(-94,470,517),(-658,-235,94)),2,3,0⟩
/-- Rotation entry 1940 in the panel certificates modulo 47. -/
def e47_1940 : Entry := ⟨((-517,-94,-470),(94,658,-235),(470,-235,-470)),2,4,0⟩
/-- Rotation entry 1941 in the panel certificates modulo 47. -/
def e47_1941 : Entry := ⟨((305,-580,-260),(620,335,-20),(140,-220,655)),2,0,3⟩
/-- Rotation entry 1942 in the panel certificates modulo 47. -/
def e47_1942 : Entry := ⟨((455,-460,280),(520,280,-385),(-140,-455,-520)),2,0,6⟩
/-- Rotation entry 1943 in the panel certificates modulo 47. -/
def e47_1943 : Entry := ⟨((280,-620,185),(-95,160,680),(640,295,20)),2,0,15⟩
/-- Rotation entry 1944 in the panel certificates modulo 47. -/
def e47_1944 : Entry := ⟨((-400,-580,25),(575,-400,-80),(80,-25,700)),2,0,22⟩
/-- Rotation entry 1945 in the panel certificates modulo 47. -/
def e47_1945 : Entry := ⟨((185,-280,-620),(680,95,160),(20,-640,295)),2,0,23⟩
/-- Rotation entry 1946 in the panel certificates modulo 47. -/
def e47_1946 : Entry := ⟨((-620,-20,335),(305,260,580),(140,-655,220)),2,0,24⟩
/-- Rotation entry 1947 in the panel certificates modulo 47. -/
def e47_1947 : Entry := ⟨((-500,-455,200),(400,-200,545),(295,-500,-400)),2,0,26⟩
/-- Rotation entry 1948 in the panel certificates modulo 47. -/
def e47_1948 : Entry := ⟨((-440,-545,80),(-220,80,-665),(-505,440,220)),2,0,35⟩
/-- Rotation entry 1949 in the panel certificates modulo 47. -/
def e47_1949 : Entry := ⟨((-335,220,-580),(-620,-140,305),(20,-655,-260)),2,0,44⟩
/-- Rotation entry 1950 in the panel certificates modulo 47. -/
def e47_1950 : Entry := ⟨((440,-545,-80),(505,440,-220),(-220,-80,-665)),4,0,44⟩
/-- Rotation entry 1951 in the panel certificates modulo 47. -/
def e47_1951 : Entry := ⟨((-90,-570,405),(603,-270,-246),(-354,-315,-522)),0,2,16⟩
/-- Rotation entry 1952 in the panel certificates modulo 47. -/
def e47_1952 : Entry := ⟨((-630,30,-315),(294,315,-558),(117,-630,-294)),0,2,47⟩
/-- Rotation entry 1953 in the panel certificates modulo 47. -/
def e47_1953 : Entry := ⟨((-594,267,270),(165,-270,630),(-342,-594,-165)),0,4,27⟩
/-- Rotation entry 1954 in the panel certificates modulo 47. -/
def e47_1954 : Entry := ⟨((-260,-305,-580),(20,620,-335),(655,-140,-220)),2,0,1⟩
/-- Rotation entry 1955 in the panel certificates modulo 47. -/
def e47_1955 : Entry := ⟨((-385,-280,520),(280,460,455),(-520,455,-140)),2,0,5⟩
/-- Rotation entry 1956 in the panel certificates modulo 47. -/
def e47_1956 : Entry := ⟨((-335,-620,20),(-220,140,655),(580,-305,260)),2,0,17⟩
/-- Rotation entry 1957 in the panel certificates modulo 47. -/
def e47_1957 : Entry := ⟨((440,-505,220),(-80,220,665),(-545,-440,80)),2,0,28⟩
/-- Rotation entry 1958 in the panel certificates modulo 47. -/
def e47_1958 : Entry := ⟨((-522,-315,354),(246,270,603),(-405,570,-90)),0,2,9⟩
/-- Rotation entry 1959 in the panel certificates modulo 47. -/
def e47_1959 : Entry := ⟨((-666,165,162),(-90,270,-645),(-213,-630,-234)),0,2,24⟩
/-- Rotation entry 1960 in the panel certificates modulo 47. -/
def e47_1960 : Entry := ⟨((-294,-315,558),(-117,630,294),(630,-30,315)),0,2,47⟩
/-- Rotation entry 1961 in the panel certificates modulo 47. -/
def e47_1961 : Entry := ⟨((246,-405,-522),(-603,90,-354),(-270,-570,315)),0,2,48⟩
/-- Rotation entry 1962 in the panel certificates modulo 47. -/
def e47_1962 : Entry := ⟨((-117,-294,630),(294,558,315),(630,-315,-30)),0,4,48⟩
/-- Rotation entry 1963 in the panel certificates modulo 47. -/
def e47_1963 : Entry := ⟨((281,-608,220),(508,356,335),(-400,25,580)),4,4,24⟩
/-- Rotation entry 1964 in the panel certificates modulo 47. -/
def e47_1964 : Entry := ⟨((-570,90,405),(-90,645,-270),(-405,-270,-510)),0,0,3⟩
/-- Rotation entry 1965 in the panel certificates modulo 47. -/
def e47_1965 : Entry := ⟨((-700,25,-80),(80,400,-575),(-25,580,400)),4,0,5⟩
/-- Rotation entry 1966 in the panel certificates modulo 47. -/
def e47_1966 : Entry := ⟨((400,-580,-25),(575,400,-80),(-80,-25,-700)),4,0,6⟩
/-- Rotation entry 1967 in the panel certificates modulo 47. -/
def e47_1967 : Entry := ⟨((295,-640,20),(620,280,-185),(-160,-95,-680)),4,0,11⟩
/-- Rotation entry 1968 in the panel certificates modulo 47. -/
def e47_1968 : Entry := ⟨((20,-680,-185),(-295,160,-620),(-640,-95,280)),4,0,40⟩
/-- Rotation entry 1969 in the panel certificates modulo 47. -/
def e47_1969 : Entry := ⟨((-295,400,-500),(500,-200,-455),(-400,-545,-200)),4,0,28⟩
/-- Rotation entry 1970 in the panel certificates modulo 47. -/
def e47_1970 : Entry := ⟨((305,-620,-140),(580,335,-220),(-260,20,-655)),4,0,42⟩
/-- Rotation entry 1971 in the panel certificates modulo 47. -/
def e47_1971 : Entry := ⟨((-235,-470,-470),(94,-517,470),(658,-94,-235)),4,4,0⟩
/-- Rotation entry 1972 in the panel certificates modulo 47. -/
def e47_1972 : Entry := ⟨((-400,25,580),(80,700,25),(-575,80,-400)),4,0,24⟩
/-- Rotation entry 1973 in the panel certificates modulo 47. -/
def e47_1973 : Entry := ⟨((-220,-440,505),(-665,80,-220),(80,-545,-440)),4,0,38⟩
/-- Rotation entry 1974 in the panel certificates modulo 47. -/
def e47_1974 : Entry := ⟨((171,-678,-90),(378,171,-570),(570,90,405)),0,4,6⟩
/-- Rotation entry 1975 in the panel certificates modulo 47. -/
def e47_1975 : Entry := ⟨((-165,-630,270),(666,-213,-90),(-162,-234,-645)),0,4,47⟩
/-- Rotation entry 1976 in the panel certificates modulo 47. -/
def e47_1976 : Entry := ⟨((-30,-630,-315),(-630,165,-270),(-315,-270,570)),0,0,35⟩
/-- Rotation entry 1977 in the panel certificates modulo 47. -/
def e47_1977 : Entry := ⟨((80,-25,700),(575,-400,-80),(-400,-580,25)),2,0,22⟩
/-- Rotation entry 1978 in the panel certificates modulo 47. -/
def e47_1978 : Entry := ⟨((500,-400,295),(200,545,400),(-455,-200,500)),2,0,32⟩
/-- Rotation entry 1979 in the panel certificates modulo 47. -/
def e47_1979 : Entry := ⟨((-440,-80,545),(-505,-220,-440),(220,-665,80)),2,0,40⟩
/-- Rotation entry 1980 in the panel certificates modulo 47. -/
def e47_1980 : Entry := ⟨((-645,-90,-270),(234,213,-630),(162,-666,-165)),0,4,16⟩
/-- Rotation entry 1981 in the panel certificates modulo 47. -/
def e47_1981 : Entry := ⟨((-316,-487,400),(-113,484,500),(620,-160,295)),2,4,27⟩
/-- Rotation entry 1982 in the panel certificates modulo 47. -/
def e47_1982 : Entry := ⟨((-620,-140,305),(-217,656,-140),(-256,-217,-620)),2,4,44⟩
/-- Rotation entry 1983 in the panel certificates modulo 47. -/
def e47_1983 : Entry := ⟨((4,-647,-280),(497,-196,460),(500,200,-455)),2,4,47⟩
/-- Rotation entry 1984 in the panel certificates modulo 47. -/
def e47_1984 : Entry := ⟨((0,-705,0),(-564,0,-423),(-423,0,564)),0,3,0⟩
/-- Rotation entry 1985 in the panel certificates modulo 47. -/
def e47_1985 : Entry := ⟨((470,-235,470),(-517,-94,470),(-94,-658,-235)),1,4,0⟩
/-- Rotation entry 1986 in the panel certificates modulo 47. -/
def e47_1986 : Entry := ⟨((470,-517,94),(-235,-94,658),(-470,-470,-235)),2,5,0⟩
/-- Rotation entry 1987 in the panel certificates modulo 47. -/
def e47_1987 : Entry := ⟨((-570,-405,-90),(405,-510,-270),(90,-270,645)),0,0,24⟩
/-- Rotation entry 1988 in the panel certificates modulo 47. -/
def e47_1988 : Entry := ⟨((-270,-630,165),(-315,-30,-630),(570,-315,-270)),0,0,32⟩
/-- Rotation entry 1989 in the panel certificates modulo 47. -/
def e47_1989 : Entry := ⟨((315,-630,-30),(-570,-270,-315),(-270,-165,630)),0,0,43⟩
/-- Rotation entry 1990 in the panel certificates modulo 47. -/
def e47_1990 : Entry := ⟨((-95,160,680),(-280,620,-185),(-640,-295,-20)),2,0,15⟩
/-- Rotation entry 1991 in the panel certificates modulo 47. -/
def e47_1991 : Entry := ⟨((160,-620,-295),(680,185,-20),(95,-280,640)),2,0,36⟩
/-- Rotation entry 1992 in the panel certificates modulo 47. -/
def e47_1992 : Entry := ⟨((295,-620,-160),(-20,-185,680),(-640,-280,-95)),2,0,37⟩
/-- Rotation entry 1993 in the panel certificates modulo 47. -/
def e47_1993 : Entry := ⟨((-620,-140,305),(-335,220,-580),(-20,655,260)),2,0,44⟩
/-- Rotation entry 1994 in the panel certificates modulo 47. -/
def e47_1994 : Entry := ⟨((-140,-220,655),(-620,335,-20),(305,580,260)),3,0,6⟩
/-- Rotation entry 1995 in the panel certificates modulo 47. -/
def e47_1995 : Entry := ⟨((-20,-655,-260),(-620,140,-305),(-335,-220,580)),3,0,37⟩
/-- Rotation entry 1996 in the panel certificates modulo 47. -/
def e47_1996 : Entry := ⟨((-620,-295,160),(-185,20,-680),(280,-640,-95)),3,0,47⟩
/-- Rotation entry 1997 in the panel certificates modulo 47. -/
def e47_1997 : Entry := ⟨((-678,-171,-90),(-90,570,-405),(-171,378,570)),0,4,17⟩
/-- Rotation entry 1998 in the panel certificates modulo 47. -/
def e47_1998 : Entry := ⟨((-267,-594,270),(594,-342,-165),(-270,-165,-630)),0,4,29⟩
/-- Rotation entry 1999 in the panel certificates modulo 47. -/
def e47_1999 : Entry := ⟨((-315,270,570),(-522,246,-405),(-354,-603,90)),0,4,44⟩
/-- Rotation entry 2000 in the panel certificates modulo 47. -/
def e47_2000 : Entry := ⟨((-580,-25,-400),(25,700,-80),(-400,80,575)),1,0,15⟩
/-- Rotation entry 2001 in the panel certificates modulo 47. -/
def e47_2001 : Entry := ⟨((-220,-580,335),(-140,-305,-620),(655,-260,-20)),1,0,27⟩
/-- Rotation entry 2002 in the panel certificates modulo 47. -/
def e47_2002 : Entry := ⟨((260,-655,20),(580,220,-335),(305,140,620)),1,0,36⟩
/-- Rotation entry 2003 in the panel certificates modulo 47. -/
def e47_2003 : Entry := ⟨((-440,-545,-80),(505,-440,220),(220,-80,-665)),1,0,37⟩
/-- Rotation entry 2004 in the panel certificates modulo 47. -/
def e47_2004 : Entry := ⟨((335,-580,-220),(620,305,140),(-20,-260,655)),1,0,40⟩
/-- Rotation entry 2005 in the panel certificates modulo 47. -/
def e47_2005 : Entry := ⟨((-580,-305,260),(-220,-140,-655),(335,-620,20)),3,0,16⟩
/-- Rotation entry 2006 in the panel certificates modulo 47. -/
def e47_2006 : Entry := ⟨((-640,-20,-295),(95,-680,-160),(-280,-185,620)),3,0,17⟩
/-- Rotation entry 2007 in the panel certificates modulo 47. -/
def e47_2007 : Entry := ⟨((-95,-280,640),(160,620,295),(-680,185,-20)),3,0,29⟩
/-- Rotation entry 2008 in the panel certificates modulo 47. -/
def e47_2008 : Entry := ⟨((-640,280,95),(20,-185,680),(-295,-620,-160)),3,0,44⟩
/-- Rotation entry 2009 in the panel certificates modulo 47. -/
def e47_2009 : Entry := ⟨((-90,-405,570),(-354,522,315),(603,246,270)),0,4,15⟩
/-- Rotation entry 2010 in the panel certificates modulo 47. -/
def e47_2010 : Entry := ⟨((-470,-470,235),(-94,-235,-658),(-517,470,-94)),1,3,0⟩
/-- Rotation entry 2011 in the panel certificates modulo 47. -/
def e47_2011 : Entry := ⟨((140,-220,-655),(-305,580,-260),(-620,-335,-20)),1,0,22⟩
/-- Rotation entry 2012 in the panel certificates modulo 47. -/
def e47_2012 : Entry := ⟨((-185,-620,280),(20,-295,-640),(680,-160,95)),1,0,24⟩
/-- Rotation entry 2013 in the panel certificates modulo 47. -/
def e47_2013 : Entry := ⟨((545,-400,200),(400,295,-500),(-200,-500,-455)),1,0,44⟩
/-- Rotation entry 2014 in the panel certificates modulo 47. -/
def e47_2014 : Entry := ⟨((-658,94,-235),(235,470,-470),(94,-517,-470)),3,4,0⟩
/-- Rotation entry 2015 in the panel certificates modulo 47. -/
def e47_2015 : Entry := ⟨((-517,-94,470),(470,-235,470),(94,658,235)),1,4,0⟩
/-- Rotation entry 2016 in the panel certificates modulo 47. -/
def e47_2016 : Entry := ⟨((405,-90,570),(510,-270,-405),(-270,-645,90)),0,0,5⟩
/-- Rotation entry 2017 in the panel certificates modulo 47. -/
def e47_2017 : Entry := ⟨((270,570,315),(165,270,-630),(630,-315,30)),0,0,26⟩
/-- Rotation entry 2018 in the panel certificates modulo 47. -/
def e47_2018 : Entry := ⟨((-30,-315,630),(-630,-270,-165),(315,-570,-270)),0,0,31⟩
/-- Rotation entry 2019 in the panel certificates modulo 47. -/
def e47_2019 : Entry := ⟨((20,-335,620),(-655,220,140),(260,580,305)),3,0,10⟩
/-- Rotation entry 2020 in the panel certificates modulo 47. -/
def e47_2020 : Entry := ⟨((95,160,680),(-640,295,20),(-280,-620,185)),3,0,18⟩
/-- Rotation entry 2021 in the panel certificates modulo 47. -/
def e47_2021 : Entry := ⟨((295,500,400),(-500,455,-200),(400,200,-545)),3,0,27⟩
/-- Rotation entry 2022 in the panel certificates modulo 47. -/
def e47_2022 : Entry := ⟨((-545,200,400),(-400,-500,-295),(200,-455,500)),3,0,40⟩
/-- Rotation entry 2023 in the panel certificates modulo 47. -/
def e47_2023 : Entry := ⟨((-630,30,315),(117,-630,294),(294,315,558)),0,3,25⟩
/-- Rotation entry 2024 in the panel certificates modulo 47. -/
def e47_2024 : Entry := ⟨((267,270,594),(-594,-165,342),(-270,630,-165)),0,3,33⟩
/-- Rotation entry 2025 in the panel certificates modulo 47. -/
def e47_2025 : Entry := ⟨((354,603,90),(-315,270,-570),(522,-246,-405)),0,4,30⟩
/-- Rotation entry 2026 in the panel certificates modulo 47. -/
def e47_2026 : Entry := ⟨((570,315,270),(-27,486,-510),(414,-402,-405)),0,4,33⟩
/-- Rotation entry 2027 in the panel certificates modulo 47. -/
def e47_2027 : Entry := ⟨((270,-315,570),(405,-402,-414),(-510,-486,-27)),0,6,25⟩
/-- Rotation entry 2028 in the panel certificates modulo 47. -/
def e47_2028 : Entry := ⟨((270,-594,267),(630,165,-270),(165,342,594)),0,6,30⟩
/-- Rotation entry 2029 in the panel certificates modulo 47. -/
def e47_2029 : Entry := ⟨((-235,658,-94),(-470,-235,-470),(470,94,-517)),3,6,0⟩
/-- Rotation entry 2030 in the panel certificates modulo 47. -/
def e47_2030 : Entry := ⟨((-90,270,645),(-570,-405,90),(-405,510,-270)),0,0,7⟩
/-- Rotation entry 2031 in the panel certificates modulo 47. -/
def e47_2031 : Entry := ⟨((140,520,455),(455,280,-460),(-520,385,-280)),3,0,24⟩
/-- Rotation entry 2032 in the panel certificates modulo 47. -/
def e47_2032 : Entry := ⟨((-30,630,315),(693,-30,126),(-126,-315,618)),0,3,30⟩
/-- Rotation entry 2033 in the panel certificates modulo 47. -/
def e47_2033 : Entry := ⟨((-270,630,-165),(-645,-234,162),(90,213,666)),0,6,33⟩
/-- Rotation entry 2034 in the panel certificates modulo 47. -/
def e47_2034 : Entry := ⟨((680,160,95),(185,-620,-280),(20,295,-640)),3,0,2⟩
/-- Rotation entry 2035 in the panel certificates modulo 47. -/
def e47_2035 : Entry := ⟨((-140,455,520),(-520,280,-385),(-455,-460,280)),3,0,3⟩
/-- Rotation entry 2036 in the panel certificates modulo 47. -/
def e47_2036 : Entry := ⟨((455,-200,500),(500,400,-295),(200,-545,-400)),3,0,33⟩
/-- Rotation entry 2037 in the panel certificates modulo 47. -/
def e47_2037 : Entry := ⟨((-160,295,620),(95,640,-280),(680,-20,185)),3,0,39⟩
/-- Rotation entry 2038 in the panel certificates modulo 47. -/
def e47_2038 : Entry := ⟨((117,630,294),(-294,315,-558),(-630,-30,315)),0,3,46⟩
/-- Rotation entry 2039 in the panel certificates modulo 47. -/
def e47_2039 : Entry := ⟨((-162,-234,645),(-666,213,-90),(-165,-630,-270)),0,4,25⟩
/-- Rotation entry 2040 in the panel certificates modulo 47. -/
def e47_2040 : Entry := ⟨((603,-354,90),(270,315,-570),(246,522,405)),0,4,28⟩
/-- Rotation entry 2041 in the panel certificates modulo 47. -/
def e47_2041 : Entry := ⟨((30,693,126),(630,30,-315),(315,-126,618)),0,6,46⟩
/-- Rotation entry 2042 in the panel certificates modulo 47. -/
def e47_2042 : Entry := ⟨((-470,517,94),(-470,-470,235),(235,94,658)),1,6,0⟩
/-- Rotation entry 2043 in the panel certificates modulo 47. -/
def e47_2043 : Entry := ⟨((-30,315,630),(315,570,-270),(630,-270,165)),0,0,40⟩
/-- Rotation entry 2044 in the panel certificates modulo 47. -/
def e47_2044 : Entry := ⟨((-455,280,460),(-520,-385,-280),(140,-520,455)),1,0,2⟩
/-- Rotation entry 2045 in the panel certificates modulo 47. -/
def e47_2045 : Entry := ⟨((620,-280,185),(160,-95,-680),(295,640,-20)),1,0,10⟩
/-- Rotation entry 2046 in the panel certificates modulo 47. -/
def e47_2046 : Entry := ⟨((620,335,20),(-305,580,-260),(-140,220,655)),1,0,22⟩
/-- Rotation entry 2047 in the panel certificates modulo 47. -/
def e47_2047 : Entry := ⟨((680,-160,95),(20,-295,-640),(-185,-620,280)),1,0,24⟩
/-- Rotation entry 2048 in the panel certificates modulo 47. -/
def e47_2048 : Entry := ⟨((665,-220,80),(-220,-505,440),(80,440,545)),1,0,33⟩
/-- Rotation entry 2049 in the panel certificates modulo 47. -/
def e47_2049 : Entry := ⟨((500,455,200),(400,-200,-545),(295,-500,400)),1,0,48⟩
/-- Rotation entry 2050 in the panel certificates modulo 47. -/
def e47_2050 : Entry := ⟨((-402,-315,486),(-414,570,27),(405,270,510)),0,3,3⟩
/-- Rotation entry 2051 in the panel certificates modulo 47. -/
def e47_2051 : Entry := ⟨((165,-270,630),(666,-90,-213),(162,645,234)),0,3,27⟩
/-- Rotation entry 2052 in the panel certificates modulo 47. -/
def e47_2052 : Entry := ⟨((315,-630,30),(-618,-315,-126),(-126,-30,693)),0,3,29⟩
/-- Rotation entry 2053 in the panel certificates modulo 47. -/
def e47_2053 : Entry := ⟨((-460,-280,455),(-49,620,332),(532,-185,424)),1,3,18⟩
/-- Rotation entry 2054 in the panel certificates modulo 47. -/
def e47_2054 : Entry := ⟨((-220,580,335),(-655,-260,20),(-140,305,-620)),3,0,48⟩
/-- Rotation entry 2055 in the panel certificates modulo 47. -/
def e47_2055 : Entry := ⟨((-522,246,405),(-315,270,-570),(-354,-603,-90)),0,4,30⟩
/-- Rotation entry 2056 in the panel certificates modulo 47. -/
def e47_2056 : Entry := ⟨((270,-630,165),(-645,-234,162),(90,213,666)),0,6,33⟩
/-- Rotation entry 2057 in the panel certificates modulo 47. -/
def e47_2057 : Entry := ⟨((-658,-94,235),(-235,470,-470),(94,517,470)),2,1,0⟩
/-- Rotation entry 2058 in the panel certificates modulo 47. -/
def e47_2058 : Entry := ⟨((470,-94,517),(470,-235,-470),(-235,-658,94)),2,6,0⟩
/-- Rotation entry 2059 in the panel certificates modulo 47. -/
def e47_2059 : Entry := ⟨((645,-90,270),(90,-570,-405),(270,405,-510)),0,0,14⟩
/-- Rotation entry 2060 in the panel certificates modulo 47. -/
def e47_2060 : Entry := ⟨((385,520,280),(520,-140,-455),(280,-455,460)),1,0,8⟩
/-- Rotation entry 2061 in the panel certificates modulo 47. -/
def e47_2061 : Entry := ⟨((-603,246,270),(354,522,315),(90,-405,570)),0,1,18⟩
/-- Rotation entry 2062 in the panel certificates modulo 47. -/
def e47_2062 : Entry := ⟨((315,-630,30),(558,294,315),(-294,-117,630)),0,1,29⟩
/-- Rotation entry 2063 in the panel certificates modulo 47. -/
def e47_2063 : Entry := ⟨((645,270,90),(-270,651,-18),(-90,-18,699)),0,6,18⟩
/-- Rotation entry 2064 in the panel certificates modulo 47. -/
def e47_2064 : Entry := ⟨((270,165,630),(645,-162,-234),(-90,-666,213)),0,6,29⟩
/-- Rotation entry 2065 in the panel certificates modulo 47. -/
def e47_2065 : Entry := ⟨((-510,-405,270),(-270,-90,-645),(-405,570,90)),0,0,8⟩
/-- Rotation entry 2066 in the panel certificates modulo 47. -/
def e47_2066 : Entry := ⟨((-280,185,620),(95,680,-160),(-640,20,-295)),1,0,19⟩
/-- Rotation entry 2067 in the panel certificates modulo 47. -/
def e47_2067 : Entry := ⟨((335,20,620),(220,655,-140),(-580,260,305)),1,0,20⟩
/-- Rotation entry 2068 in the panel certificates modulo 47. -/
def e47_2068 : Entry := ⟨((-335,220,580),(-620,-140,-305),(-20,655,-260)),1,0,30⟩
/-- Rotation entry 2069 in the panel certificates modulo 47. -/
def e47_2069 : Entry := ⟨((570,-90,405),(378,-171,-570),(-171,-678,90)),0,1,22⟩
/-- Rotation entry 2070 in the panel certificates modulo 47. -/
def e47_2070 : Entry := ⟨((-405,-270,510),(-510,459,-162),(270,462,459)),0,6,22⟩
/-- Rotation entry 2071 in the panel certificates modulo 47. -/
def e47_2071 : Entry := ⟨((-140,-455,520),(-455,460,280),(520,280,385)),1,0,23⟩
/-- Rotation entry 2072 in the panel certificates modulo 47. -/
def e47_2072 : Entry := ⟨((20,-295,640),(-680,160,95),(185,620,280)),2,0,7⟩
/-- Rotation entry 2073 in the panel certificates modulo 47. -/
def e47_2073 : Entry := ⟨((-280,-520,385),(-460,455,280),(-455,-140,-520)),2,0,19⟩
/-- Rotation entry 2074 in the panel certificates modulo 47. -/
def e47_2074 : Entry := ⟨((-80,-665,-220),(-545,-80,440),(440,-220,505)),2,0,48⟩
/-- Rotation entry 2075 in the panel certificates modulo 47. -/
def e47_2075 : Entry := ⟨((405,-510,270),(402,486,315),(414,27,-570)),0,1,7⟩
/-- Rotation entry 2076 in the panel certificates modulo 47. -/
def e47_2076 : Entry := ⟨((-234,213,630),(-162,-666,165),(645,-90,270)),0,1,14⟩
/-- Rotation entry 2077 in the panel certificates modulo 47. -/
def e47_2077 : Entry := ⟨((270,-315,570),(246,-522,-405),(603,354,-90)),0,1,25⟩
/-- Rotation entry 2078 in the panel certificates modulo 47. -/
def e47_2078 : Entry := ⟨((213,-666,90),(-234,-162,-645),(630,165,-270)),0,1,30⟩
/-- Rotation entry 2079 in the panel certificates modulo 47. -/
def e47_2079 : Entry := ⟨((-315,522,354),(570,405,-90),(270,-246,603)),0,6,7⟩
/-- Rotation entry 2080 in the panel certificates modulo 47. -/
def e47_2080 : Entry := ⟨((-510,162,459),(405,510,270),(270,-459,462)),0,6,21⟩
/-- Rotation entry 2081 in the panel certificates modulo 47. -/
def e47_2081 : Entry := ⟨((-520,-385,280),(-448,536,-95),(161,248,640)),2,1,21⟩
/-- Rotation entry 2082 in the panel certificates modulo 47. -/
def e47_2082 : Entry := ⟨((-470,235,470),(235,658,-94),(-470,94,-517)),2,6,0⟩
/-- Rotation entry 2083 in the panel certificates modulo 47. -/
def e47_2083 : Entry := ⟨((655,-140,220),(-20,-620,-335),(-260,-305,580)),1,0,12⟩
/-- Rotation entry 2084 in the panel certificates modulo 47. -/
def e47_2084 : Entry := ⟨((25,-80,700),(-580,-400,-25),(-400,575,80)),1,0,17⟩
/-- Rotation entry 2085 in the panel certificates modulo 47. -/
def e47_2085 : Entry := ⟨((-295,20,640),(-620,-185,-280),(160,-680,95)),2,0,12⟩
/-- Rotation entry 2086 in the panel certificates modulo 47. -/
def e47_2086 : Entry := ⟨((-162,-666,165),(-645,90,-270),(-234,213,630)),0,1,14⟩
/-- Rotation entry 2087 in the panel certificates modulo 47. -/
def e47_2087 : Entry := ⟨((570,-90,405),(-378,171,570),(-171,-678,90)),0,1,22⟩
/-- Rotation entry 2088 in the panel certificates modulo 47. -/
def e47_2088 : Entry := ⟨((-594,-267,270),(342,-594,165),(165,270,630)),0,1,48⟩
/-- Rotation entry 2089 in the panel certificates modulo 47. -/
def e47_2089 : Entry := ⟨((470,-235,470),(-235,-658,-94),(-470,94,517)),1,5,0⟩
/-- Rotation entry 2090 in the panel certificates modulo 47. -/
def e47_2090 : Entry := ⟨((580,-305,260),(335,620,-20),(-220,140,655)),2,0,17⟩
/-- Rotation entry 2091 in the panel certificates modulo 47. -/
def e47_2091 : Entry := ⟨((-545,400,200),(400,295,500),(-200,-500,455)),2,0,30⟩
/-- Rotation entry 2092 in the panel certificates modulo 47. -/
def e47_2092 : Entry := ⟨((440,-220,505),(545,80,-440),(80,665,220)),2,0,48⟩
/-- Rotation entry 2093 in the panel certificates modulo 47. -/
def e47_2093 : Entry := ⟨((-315,-486,402),(-570,27,-414),(270,-510,-405)),0,5,18⟩
/-- Rotation entry 2094 in the panel certificates modulo 47. -/
def e47_2094 : Entry := ⟨((315,126,618),(-30,693,-126),(630,-30,-315)),0,5,25⟩
/-- Rotation entry 2095 in the panel certificates modulo 47. -/
def e47_2095 : Entry := ⟨((405,-246,522),(90,-603,-354),(570,270,-315)),0,5,29⟩
/-- Rotation entry 2096 in the panel certificates modulo 47. -/
def e47_2096 : Entry := ⟨((405,-522,-246),(570,315,270),(-90,-354,603)),0,5,33⟩
/-- Rotation entry 2097 in the panel certificates modulo 47. -/
def e47_2097 : Entry := ⟨((505,-440,220),(-440,-545,-80),(-220,80,665)),1,0,37⟩
/-- Rotation entry 2098 in the panel certificates modulo 47. -/
def e47_2098 : Entry := ⟨((-20,-680,185),(-640,95,280),(-295,-160,-620)),2,0,31⟩
/-- Rotation entry 2099 in the panel certificates modulo 47. -/
def e47_2099 : Entry := ⟨((270,-18,651),(90,699,-18),(645,-90,-270)),0,5,17⟩
/-- Rotation entry 2100 in the panel certificates modulo 47. -/
def e47_2100 : Entry := ⟨((-270,-570,315),(405,-414,-402),(510,27,486)),0,5,48⟩
/-- Rotation entry 2101 in the panel certificates modulo 47. -/
def e47_2101 : Entry := ⟨((680,95,160),(185,-280,-620),(-20,640,-295)),2,0,23⟩
/-- Rotation entry 2102 in the panel certificates modulo 47. -/
def e47_2102 : Entry := ⟨((594,270,-267),(-165,630,270),(342,-165,594)),0,3,28⟩
/-- Rotation entry 2103 in the panel certificates modulo 47. -/
def e47_2103 : Entry := ⟨((-564,0,-423),(0,-705,0),(423,0,-564)),0,3,0⟩
/-- Rotation entry 2104 in the panel certificates modulo 47. -/
def e47_2104 : Entry := ⟨((-517,94,-470),(-94,658,235),(470,235,-470)),4,1,0⟩
/-- Rotation entry 2105 in the panel certificates modulo 47. -/
def e47_2105 : Entry := ⟨((-315,-30,-630),(-270,-630,165),(-570,315,270)),0,0,32⟩
/-- Rotation entry 2106 in the panel certificates modulo 47. -/
def e47_2106 : Entry := ⟨((-630,165,-270),(-30,-630,-315),(315,270,-570)),0,0,35⟩
/-- Rotation entry 2107 in the panel certificates modulo 47. -/
def e47_2107 : Entry := ⟨((-270,-315,-570),(-630,-30,315),(-165,630,-270)),0,0,46⟩
/-- Rotation entry 2108 in the panel certificates modulo 47. -/
def e47_2108 : Entry := ⟨((-400,25,-580),(80,700,-25),(575,-80,-400)),3,0,7⟩
/-- Rotation entry 2109 in the panel certificates modulo 47. -/
def e47_2109 : Entry := ⟨((-295,-20,-640),(620,-185,-280),(160,680,-95)),3,0,9⟩
/-- Rotation entry 2110 in the panel certificates modulo 47. -/
def e47_2110 : Entry := ⟨((295,-160,-620),(20,-680,185),(640,95,280)),3,0,34⟩
/-- Rotation entry 2111 in the panel certificates modulo 47. -/
def e47_2111 : Entry := ⟨((260,655,20),(305,-140,620),(-580,220,335)),3,0,43⟩
/-- Rotation entry 2112 in the panel certificates modulo 47. -/
def e47_2112 : Entry := ⟨((213,234,-630),(-666,162,-165),(90,645,270)),0,1,23⟩
/-- Rotation entry 2113 in the panel certificates modulo 47. -/
def e47_2113 : Entry := ⟨((-162,234,-645),(-666,-213,90),(165,-630,-270)),0,1,28⟩
/-- Rotation entry 2114 in the panel certificates modulo 47. -/
def e47_2114 : Entry := ⟨((517,-470,-94),(-470,-470,-235),(94,235,-658)),2,2,0⟩
/-- Rotation entry 2115 in the panel certificates modulo 47. -/
def e47_2115 : Entry := ⟨((517,470,-94),(-94,235,658),(-470,470,-235)),4,2,0⟩
/-- Rotation entry 2116 in the panel certificates modulo 47. -/
def e47_2116 : Entry := ⟨((594,-270,267),(165,630,270),(342,165,-594)),0,2,25⟩
/-- Rotation entry 2117 in the panel certificates modulo 47. -/
def e47_2117 : Entry := ⟨((400,-580,25),(-80,-25,700),(575,400,80)),3,0,23⟩
/-- Rotation entry 2118 in the panel certificates modulo 47. -/
def e47_2118 : Entry := ⟨((220,-505,-440),(665,220,80),(-80,440,-545)),3,0,42⟩
/-- Rotation entry 2119 in the panel certificates modulo 47. -/
def e47_2119 : Entry := ⟨((-18,90,-699),(-651,-270,-18),(-270,645,90)),0,2,10⟩
/-- Rotation entry 2120 in the panel certificates modulo 47. -/
def e47_2120 : Entry := ⟨((-27,-510,-486),(-570,-270,315),(-414,405,-402)),0,2,29⟩
/-- Rotation entry 2121 in the panel certificates modulo 47. -/
def e47_2121 : Entry := ⟨((117,630,-294),(-294,315,558),(630,30,315)),0,2,28⟩
/-- Rotation entry 2122 in the panel certificates modulo 47. -/
def e47_2122 : Entry := ⟨((-94,-470,-517),(-658,235,-94),(-235,-470,470)),3,2,0⟩
/-- Rotation entry 2123 in the panel certificates modulo 47. -/
def e47_2123 : Entry := ⟨((160,680,-95),(-620,185,280),(295,20,640)),3,0,9⟩
/-- Rotation entry 2124 in the panel certificates modulo 47. -/
def e47_2124 : Entry := ⟨((80,-575,-400),(25,-400,580),(700,80,25)),3,0,1⟩
/-- Rotation entry 2125 in the panel certificates modulo 47. -/
def e47_2125 : Entry := ⟨((-235,470,-470),(-658,-94,235),(-94,-517,-470)),2,1,0⟩
/-- Rotation entry 2126 in the panel certificates modulo 47. -/
def e47_2126 : Entry := ⟨((90,570,-405),(645,90,270),(270,-405,-510)),0,0,16⟩
/-- Rotation entry 2127 in the panel certificates modulo 47. -/
def e47_2127 : Entry := ⟨((700,80,25),(25,-400,580),(80,-575,-400)),3,0,1⟩
/-- Rotation entry 2128 in the panel certificates modulo 47. -/
def e47_2128 : Entry := ⟨((-385,280,-520),(-520,-455,140),(-280,460,455)),3,0,4⟩
/-- Rotation entry 2129 in the panel certificates modulo 47. -/
def e47_2129 : Entry := ⟨((455,-140,-520),(280,-520,385),(-460,-455,-280)),3,0,14⟩
/-- Rotation entry 2130 in the panel certificates modulo 47. -/
def e47_2130 : Entry := ⟨((220,80,-665),(440,-545,80),(505,440,220)),3,0,30⟩
/-- Rotation entry 2131 in the panel certificates modulo 47. -/
def e47_2131 : Entry := ⟨((-455,500,-200),(-200,-400,-545),(500,295,-400)),3,0,38⟩
/-- Rotation entry 2132 in the panel certificates modulo 47. -/
def e47_2132 : Entry := ⟨((165,-630,-270),(-666,-213,90),(-162,234,-645)),0,1,28⟩
/-- Rotation entry 2133 in the panel certificates modulo 47. -/
def e47_2133 : Entry := ⟨((655,20,-260),(-140,620,-305),(-220,-335,-580)),3,0,28⟩
/-- Rotation entry 2134 in the panel certificates modulo 47. -/
def e47_2134 : Entry := ⟨((246,-522,-405),(-603,-354,90),(270,-315,570)),0,1,25⟩
/-- Rotation entry 2135 in the panel certificates modulo 47. -/
def e47_2135 : Entry := ⟨((-594,270,-267),(165,630,270),(342,165,-594)),0,2,25⟩
/-- Rotation entry 2136 in the panel certificates modulo 47. -/
def e47_2136 : Entry := ⟨((94,658,-235),(517,94,470),(-470,235,470)),2,4,0⟩
/-- Rotation entry 2137 in the panel certificates modulo 47. -/
def e47_2137 : Entry := ⟨((-545,-400,-200),(200,-500,455),(-400,295,500)),3,0,35⟩
/-- Rotation entry 2138 in the panel certificates modulo 47. -/
def e47_2138 : Entry := ⟨((-620,140,-305),(335,220,-580),(-20,-655,-260)),3,0,37⟩
/-- Rotation entry 2139 in the panel certificates modulo 47. -/
def e47_2139 : Entry := ⟨((-510,270,405),(162,-459,510),(-459,-462,-270)),0,1,5⟩
/-- Rotation entry 2140 in the panel certificates modulo 47. -/
def e47_2140 : Entry := ⟨((-162,-666,165),(-234,213,630),(-645,90,-270)),0,1,14⟩
/-- Rotation entry 2141 in the panel certificates modulo 47. -/
def e47_2141 : Entry := ⟨((-126,-693,-30),(315,-30,-630),(-618,126,-315)),0,1,33⟩
/-- Rotation entry 2142 in the panel certificates modulo 47. -/
def e47_2142 : Entry := ⟨((-630,213,234),(165,666,-162),(270,90,645)),0,5,8⟩
/-- Rotation entry 2143 in the panel certificates modulo 47. -/
def e47_2143 : Entry := ⟨((-630,294,117),(315,558,294),(30,315,-630)),0,5,31⟩
/-- Rotation entry 2144 in the panel certificates modulo 47. -/
def e47_2144 : Entry := ⟨((-270,165,-630),(-90,666,213),(-645,-162,234)),0,5,38⟩
/-- Rotation entry 2145 in the panel certificates modulo 47. -/
def e47_2145 : Entry := ⟨((-620,-256,217),(140,217,656),(-305,620,-140)),3,5,32⟩
/-- Rotation entry 2146 in the panel certificates modulo 47. -/
def e47_2146 : Entry := ⟨((-570,315,-270),(414,402,-405),(27,486,510)),0,1,42⟩
/-- Rotation entry 2147 in the panel certificates modulo 47. -/
def e47_2147 : Entry := ⟨((-400,-580,-25),(575,-400,80),(-80,25,700)),1,0,3⟩
/-- Rotation entry 2148 in the panel certificates modulo 47. -/
def e47_2148 : Entry := ⟨((-305,-260,580),(620,20,335),(-140,655,220)),1,0,7⟩
/-- Rotation entry 2149 in the panel certificates modulo 47. -/
def e47_2149 : Entry := ⟨((-455,-460,280),(140,-455,-520),(-520,280,-385)),3,0,3⟩
/-- Rotation entry 2150 in the panel certificates modulo 47. -/
def e47_2150 : Entry := ⟨((-580,400,-25),(400,575,-80),(25,80,700)),3,0,19⟩
/-- Rotation entry 2151 in the panel certificates modulo 47. -/
def e47_2151 : Entry := ⟨((20,-680,185),(295,-160,-620),(-640,-95,-280)),3,0,34⟩
/-- Rotation entry 2152 in the panel certificates modulo 47. -/
def e47_2152 : Entry := ⟨((-655,220,-140),(260,580,-305),(20,-335,-620)),4,0,4⟩
/-- Rotation entry 2153 in the panel certificates modulo 47. -/
def e47_2153 : Entry := ⟨((-140,-520,455),(455,280,460),(-520,385,280)),4,0,7⟩
/-- Rotation entry 2154 in the panel certificates modulo 47. -/
def e47_2154 : Entry := ⟨((-385,280,520),(-280,460,-455),(-520,-455,-140)),4,0,10⟩
/-- Rotation entry 2155 in the panel certificates modulo 47. -/
def e47_2155 : Entry := ⟨((-620,-280,185),(295,-640,20),(160,95,680)),4,0,11⟩
/-- Rotation entry 2156 in the panel certificates modulo 47. -/
def e47_2156 : Entry := ⟨((-700,-80,25),(-80,575,-400),(-25,400,580)),4,0,12⟩
/-- Rotation entry 2157 in the panel certificates modulo 47. -/
def e47_2157 : Entry := ⟨((-580,-305,-260),(335,-620,-20),(220,140,-655)),4,0,19⟩
/-- Rotation entry 2158 in the panel certificates modulo 47. -/
def e47_2158 : Entry := ⟨((-185,20,680),(280,-640,95),(-620,-295,-160)),4,0,25⟩
/-- Rotation entry 2159 in the panel certificates modulo 47. -/
def e47_2159 : Entry := ⟨((-305,140,620),(580,-220,335),(-260,-655,20)),4,0,29⟩
/-- Rotation entry 2160 in the panel certificates modulo 47. -/
def e47_2160 : Entry := ⟨((-440,80,545),(220,665,80),(505,-220,440)),4,0,31⟩
/-- Rotation entry 2161 in the panel certificates modulo 47. -/
def e47_2161 : Entry := ⟨((-545,200,-400),(-200,455,500),(-400,-500,295)),4,0,34⟩
/-- Rotation entry 2162 in the panel certificates modulo 47. -/
def e47_2162 : Entry := ⟨((-500,-400,-295),(455,-200,-500),(-200,545,-400)),4,0,39⟩
/-- Rotation entry 2163 in the panel certificates modulo 47. -/
def e47_2163 : Entry := ⟨((-220,-335,580),(655,20,260),(140,-620,-305)),4,0,46⟩
/-- Rotation entry 2164 in the panel certificates modulo 47. -/
def e47_2164 : Entry := ⟨((-90,-645,270),(213,234,630),(-666,162,165)),0,1,6⟩
/-- Rotation entry 2165 in the panel certificates modulo 47. -/
def e47_2165 : Entry := ⟨((-246,-603,270),(522,-354,-315),(-405,-90,-570)),0,1,10⟩
/-- Rotation entry 2166 in the panel certificates modulo 47. -/
def e47_2166 : Entry := ⟨((-645,90,270),(162,666,165),(-234,213,-630)),0,1,17⟩
/-- Rotation entry 2167 in the panel certificates modulo 47. -/
def e47_2167 : Entry := ⟨((-354,-522,315),(603,-246,270),(-90,405,570)),0,1,20⟩
/-- Rotation entry 2168 in the panel certificates modulo 47. -/
def e47_2168 : Entry := ⟨((-603,-354,90),(246,-522,-405),(-270,315,-570)),0,1,25⟩
/-- Rotation entry 2169 in the panel certificates modulo 47. -/
def e47_2169 : Entry := ⟨((-693,126,30),(30,315,-630),(-126,-618,-315)),0,1,31⟩
/-- Rotation entry 2170 in the panel certificates modulo 47. -/
def e47_2170 : Entry := ⟨((-486,27,510),(402,-414,405),(-315,-570,-270)),0,1,34⟩
/-- Rotation entry 2171 in the panel certificates modulo 47. -/
def e47_2171 : Entry := ⟨((-162,234,645),(-165,630,-270),(-666,-213,-90)),0,1,46⟩
/-- Rotation entry 2172 in the panel certificates modulo 47. -/
def e47_2172 : Entry := ⟨((-510,270,-405),(27,-570,-414),(-486,-315,402)),0,2,11⟩
/-- Rotation entry 2173 in the panel certificates modulo 47. -/
def e47_2173 : Entry := ⟨((-459,510,-162),(270,405,510),(-462,-270,459)),0,2,17⟩
/-- Rotation entry 2174 in the panel certificates modulo 47. -/
def e47_2174 : Entry := ⟨((-414,405,-402),(27,510,486),(-570,-270,315)),0,2,29⟩
/-- Rotation entry 2175 in the panel certificates modulo 47. -/
def e47_2175 : Entry := ⟨((126,-315,618),(30,630,315),(-693,-30,126)),0,2,35⟩
/-- Rotation entry 2176 in the panel certificates modulo 47. -/
def e47_2176 : Entry := ⟨((-315,-630,30),(-126,30,-693),(-618,315,126)),0,2,36⟩
/-- Rotation entry 2177 in the panel certificates modulo 47. -/
def e47_2177 : Entry := ⟨((-414,-405,-402),(570,-270,-315),(27,-510,486)),0,2,38⟩
/-- Rotation entry 2178 in the panel certificates modulo 47. -/
def e47_2178 : Entry := ⟨((-234,-645,-162),(630,-270,165),(-213,-90,666)),0,2,40⟩
/-- Rotation entry 2179 in the panel certificates modulo 47. -/
def e47_2179 : Entry := ⟨((-693,30,126),(126,315,618),(-30,630,-315)),0,2,44⟩
/-- Rotation entry 2180 in the panel certificates modulo 47. -/
def e47_2180 : Entry := ⟨((-315,-486,402),(270,-510,-405),(-570,27,-414)),0,5,18⟩
/-- Rotation entry 2181 in the panel certificates modulo 47. -/
def e47_2181 : Entry := ⟨((-270,651,18),(-90,-18,-699),(-645,-270,90)),0,5,20⟩
/-- Rotation entry 2182 in the panel certificates modulo 47. -/
def e47_2182 : Entry := ⟨((-520,140,455),(476,143,500),(-7,-676,200)),1,1,8⟩
/-- Rotation entry 2183 in the panel certificates modulo 47. -/
def e47_2183 : Entry := ⟨((-512,484,25),(260,305,-580),(-409,-412,-400)),1,1,12⟩
/-- Rotation entry 2184 in the panel certificates modulo 47. -/
def e47_2184 : Entry := ⟨((-532,49,-460),(424,332,-455),(185,-620,-280)),3,1,2⟩
/-- Rotation entry 2185 in the panel certificates modulo 47. -/
def e47_2185 : Entry := ⟨((-196,-128,665),(655,140,220),(-172,679,80)),3,1,8⟩
/-- Rotation entry 2186 in the panel certificates modulo 47. -/
def e47_2186 : Entry := ⟨((-385,520,-280),(-88,280,641),(-584,-385,88)),3,2,12⟩
/-- Rotation entry 2187 in the panel certificates modulo 47. -/
def e47_2187 : Entry := ⟨((400,575,80),(-25,-80,700),(-580,400,25)),4,0,16⟩
/-- Rotation entry 2188 in the panel certificates modulo 47. -/
def e47_2188 : Entry := ⟨((-354,522,315),(-90,-405,570),(-603,-246,-270)),0,4,15⟩
/-- Rotation entry 2189 in the panel certificates modulo 47. -/
def e47_2189 : Entry := ⟨((234,213,630),(162,-666,165),(645,90,-270)),0,4,19⟩
/-- Rotation entry 2190 in the panel certificates modulo 47. -/
def e47_2190 : Entry := ⟨((-315,270,-570),(-522,246,405),(354,603,90)),0,4,30⟩
/-- Rotation entry 2191 in the panel certificates modulo 47. -/
def e47_2191 : Entry := ⟨((618,126,-315),(315,30,630),(-126,693,30)),0,4,32⟩
/-- Rotation entry 2192 in the panel certificates modulo 47. -/
def e47_2192 : Entry := ⟨((-165,342,594),(-270,-594,267),(-630,165,-270)),0,6,35⟩
/-- Rotation entry 2193 in the panel certificates modulo 47. -/
def e47_2193 : Entry := ⟨((-270,510,405),(-459,162,-510),(-462,-459,270)),0,4,18⟩
/-- Rotation entry 2194 in the panel certificates modulo 47. -/
def e47_2194 : Entry := ⟨((90,-270,645),(699,18,-90),(18,651,270)),0,4,24⟩
/-- Rotation entry 2195 in the panel certificates modulo 47. -/
def e47_2195 : Entry := ⟨((-315,570,270),(402,414,-405),(486,27,510)),0,4,31⟩
/-- Rotation entry 2196 in the panel certificates modulo 47. -/
def e47_2196 : Entry := ⟨((305,580,-260),(-140,-220,-655),(620,-335,-20)),4,0,23⟩
/-- Rotation entry 2197 in the panel certificates modulo 47. -/
def e47_2197 : Entry := ⟨((270,246,603),(-315,-522,354),(570,-405,-90)),0,5,21⟩
/-- Rotation entry 2198 in the panel certificates modulo 47. -/
def e47_2198 : Entry := ⟨((570,405,90),(270,-246,-603),(-315,522,-354)),0,5,24⟩
/-- Rotation entry 2199 in the panel certificates modulo 47. -/
def e47_2199 : Entry := ⟨((-570,315,270),(90,-354,603),(405,522,246)),0,5,32⟩
/-- Rotation entry 2200 in the panel certificates modulo 47. -/
def e47_2200 : Entry := ⟨((315,-294,558),(630,117,-294),(30,630,315)),0,5,35⟩
/-- Rotation entry 2201 in the panel certificates modulo 47. -/
def e47_2201 : Entry := ⟨((620,316,-113),(160,-487,-484),(295,-400,500)),4,6,28⟩
/-- Rotation entry 2202 in the panel certificates modulo 47. -/
def e47_2202 : Entry := ⟨((-25,580,400),(-80,-400,575),(700,-25,80)),4,0,5⟩
/-- Rotation entry 2203 in the panel certificates modulo 47. -/
def e47_2203 : Entry := ⟨((-18,651,-270),(-90,-270,-645),(-699,18,90)),0,1,2⟩
/-- Rotation entry 2204 in the panel certificates modulo 47. -/
def e47_2204 : Entry := ⟨((570,-90,-405),(378,-171,570),(171,678,90)),0,1,3⟩
/-- Rotation entry 2205 in the panel certificates modulo 47. -/
def e47_2205 : Entry := ⟨((405,90,-570),(-246,-603,-270),(-522,354,-315)),0,1,4⟩
/-- Rotation entry 2206 in the panel certificates modulo 47. -/
def e47_2206 : Entry := ⟨((402,486,315),(405,-510,270),(-414,-27,570)),0,1,7⟩
/-- Rotation entry 2207 in the panel certificates modulo 47. -/
def e47_2207 : Entry := ⟨((630,315,-30),(117,-294,-630),(-294,558,-315)),0,1,27⟩
/-- Rotation entry 2208 in the panel certificates modulo 47. -/
def e47_2208 : Entry := ⟨((-213,666,-90),(-234,-162,-645),(630,165,-270)),0,1,30⟩
/-- Rotation entry 2209 in the panel certificates modulo 47. -/
def e47_2209 : Entry := ⟨((27,486,-510),(570,-315,-270),(414,402,405)),0,1,32⟩
/-- Rotation entry 2210 in the panel certificates modulo 47. -/
def e47_2210 : Entry := ⟨((-354,603,90),(-315,-270,570),(-522,-246,-405)),0,1,35⟩
/-- Rotation entry 2211 in the panel certificates modulo 47. -/
def e47_2211 : Entry := ⟨((594,342,165),(-270,165,630),(-267,594,-270)),0,1,36⟩
/-- Rotation entry 2212 in the panel certificates modulo 47. -/
def e47_2212 : Entry := ⟨((-402,414,405),(486,-27,510),(315,570,-270)),0,1,40⟩
/-- Rotation entry 2213 in the panel certificates modulo 47. -/
def e47_2213 : Entry := ⟨((-459,462,270),(-510,-270,-405),(162,459,-510)),0,4,4⟩
/-- Rotation entry 2214 in the panel certificates modulo 47. -/
def e47_2214 : Entry := ⟨((-90,570,405),(-678,-171,90),(-171,378,-570)),0,4,14⟩
/-- Rotation entry 2215 in the panel certificates modulo 47. -/
def e47_2215 : Entry := ⟨((570,315,-270),(414,-402,405),(-27,486,510)),0,4,39⟩
/-- Rotation entry 2216 in the panel certificates modulo 47. -/
def e47_2216 : Entry := ⟨((-126,618,-315),(30,-315,-630),(-693,-126,30)),0,4,40⟩
/-- Rotation entry 2217 in the panel certificates modulo 47. -/
def e47_2217 : Entry := ⟨((270,246,-603),(-315,-522,-354),(-570,405,-90)),0,6,2⟩
/-- Rotation entry 2218 in the panel certificates modulo 47. -/
def e47_2218 : Entry := ⟨((270,603,246),(315,-354,522),(570,-90,-405)),0,6,3⟩
/-- Rotation entry 2219 in the panel certificates modulo 47. -/
def e47_2219 : Entry := ⟨((570,405,-90),(315,-522,-354),(-270,246,-603)),0,6,7⟩
/-- Rotation entry 2220 in the panel certificates modulo 47. -/
def e47_2220 : Entry := ⟨((270,510,-405),(-570,-27,-414),(315,-486,-402)),0,6,13⟩
/-- Rotation entry 2221 in the panel certificates modulo 47. -/
def e47_2221 : Entry := ⟨((-90,18,-699),(645,-270,-90),(270,651,-18)),0,6,15⟩
/-- Rotation entry 2222 in the panel certificates modulo 47. -/
def e47_2222 : Entry := ⟨((-405,522,-246),(-570,-315,270),(-90,-354,-603)),0,6,39⟩
/-- Rotation entry 2223 in the panel certificates modulo 47. -/
def e47_2223 : Entry := ⟨((630,30,-315),(-315,126,-618),(30,693,126)),0,6,46⟩
/-- Rotation entry 2224 in the panel certificates modulo 47. -/
def e47_2224 : Entry := ⟨((-280,385,520),(641,88,280),(88,584,-385)),4,1,15⟩
/-- Rotation entry 2225 in the panel certificates modulo 47. -/
def e47_2225 : Entry := ⟨((52,536,455),(140,-455,520),(689,52,-140)),4,1,22⟩
/-- Rotation entry 2226 in the panel certificates modulo 47. -/
def e47_2226 : Entry := ⟨((281,508,400),(-608,356,-25),(220,335,-580)),4,1,46⟩
/-- Rotation entry 2227 in the panel certificates modulo 47. -/
def e47_2227 : Entry := ⟨((-377,536,260),(-136,-377,580),(580,260,305)),4,4,13⟩
/-- Rotation entry 2228 in the panel certificates modulo 47. -/
def e47_2228 : Entry := ⟨((508,281,-400),(356,-608,25),(-335,-220,-580)),4,4,35⟩
/-- Rotation entry 2229 in the panel certificates modulo 47. -/
def e47_2229 : Entry := ⟨((-160,680,95),(-295,20,-640),(620,185,-280)),1,0,1⟩
/-- Rotation entry 2230 in the panel certificates modulo 47. -/
def e47_2230 : Entry := ⟨((-20,620,335),(655,140,-220),(-260,305,-580)),4,0,9⟩
/-- Rotation entry 2231 in the panel certificates modulo 47. -/
def e47_2231 : Entry := ⟨((-570,405,90),(-378,-570,171),(171,90,678)),0,2,21⟩
/-- Rotation entry 2232 in the panel certificates modulo 47. -/
def e47_2232 : Entry := ⟨((-378,-570,171),(-570,405,90),(-171,-90,-678)),0,2,21⟩
/-- Rotation entry 2233 in the panel certificates modulo 47. -/
def e47_2233 : Entry := ⟨((220,-655,140),(580,260,305),(-335,20,620)),4,0,13⟩
/-- Rotation entry 2234 in the panel certificates modulo 47. -/
def e47_2234 : Entry := ⟨((455,-200,-500),(200,-545,400),(-500,-400,-295)),4,0,39⟩
/-- Rotation entry 2235 in the panel certificates modulo 47. -/
def e47_2235 : Entry := ⟨((260,-580,-305),(655,220,140),(20,335,-620)),2,0,11⟩
/-- Rotation entry 2236 in the panel certificates modulo 47. -/
def e47_2236 : Entry := ⟨((95,-640,280),(160,295,620),(-680,-20,185)),2,0,42⟩
/-- Rotation entry 2237 in the panel certificates modulo 47. -/
def e47_2237 : Entry := ⟨((-308,-305,-556),(-569,-140,392),(-280,620,-185)),2,3,15⟩
/-- Rotation entry 2238 in the panel certificates modulo 47. -/
def e47_2238 : Entry := ⟨((645,-270,-90),(162,165,666),(-234,-630,213)),0,2,15⟩
/-- Rotation entry 2239 in the panel certificates modulo 47. -/
def e47_2239 : Entry := ⟨((220,-665,-80),(440,80,545),(-505,-220,440)),1,0,34⟩
/-- Rotation entry 2240 in the panel certificates modulo 47. -/
def e47_2240 : Entry := ⟨((-500,-455,-200),(-295,500,-400),(400,-200,-545)),1,0,48⟩
/-- Rotation entry 2241 in the panel certificates modulo 47. -/
def e47_2241 : Entry := ⟨((-213,-666,-90),(-630,165,270),(-234,162,-645)),0,4,37⟩
/-- Rotation entry 2242 in the panel certificates modulo 47. -/
def e47_2242 : Entry := ⟨((140,-520,455),(520,385,280),(455,-280,-460)),1,0,2⟩
/-- Rotation entry 2243 in the panel certificates modulo 47. -/
def e47_2243 : Entry := ⟨((260,-580,305),(655,220,-140),(-20,-335,-620)),1,0,5⟩
/-- Rotation entry 2244 in the panel certificates modulo 47. -/
def e47_2244 : Entry := ⟨((-700,80,-25),(25,400,580),(-80,-575,400)),1,0,9⟩
/-- Rotation entry 2245 in the panel certificates modulo 47. -/
def e47_2245 : Entry := ⟨((-280,-460,455),(-520,455,140),(385,280,520)),1,0,11⟩
/-- Rotation entry 2246 in the panel certificates modulo 47. -/
def e47_2246 : Entry := ⟨((-400,-25,580),(-575,-80,-400),(80,-700,25)),2,0,2⟩
/-- Rotation entry 2247 in the panel certificates modulo 47. -/
def e47_2247 : Entry := ⟨((-455,-280,460),(140,520,455),(520,-385,280)),3,0,24⟩
/-- Rotation entry 2248 in the panel certificates modulo 47. -/
def e47_2248 : Entry := ⟨((-655,-260,20),(-140,305,-620),(220,-580,-335)),3,0,48⟩
/-- Rotation entry 2249 in the panel certificates modulo 47. -/
def e47_2249 : Entry := ⟨((90,-570,405),(-354,315,522),(-603,-270,-246)),0,3,17⟩
/-- Rotation entry 2250 in the panel certificates modulo 47. -/
def e47_2250 : Entry := ⟨((-618,-315,-126),(-315,630,-30),(126,30,-693)),0,3,29⟩
/-- Rotation entry 2251 in the panel certificates modulo 47. -/
def e47_2251 : Entry := ⟨((294,-630,-117),(558,315,-294),(315,30,630)),0,3,32⟩
/-- Rotation entry 2252 in the panel certificates modulo 47. -/
def e47_2252 : Entry := ⟨((-315,-570,270),(354,90,603),(522,-405,-246)),0,3,40⟩
/-- Rotation entry 2253 in the panel certificates modulo 47. -/
def e47_2253 : Entry := ⟨((-270,-630,-165),(-267,270,-594),(-594,165,342)),0,3,42⟩
/-- Rotation entry 2254 in the panel certificates modulo 47. -/
def e47_2254 : Entry := ⟨((-165,-630,270),(342,165,594),(-594,270,267)),0,3,47⟩
/-- Rotation entry 2255 in the panel certificates modulo 47. -/
def e47_2255 : Entry := ⟨((-522,-354,-315),(-246,603,-270),(405,-90,-570)),0,4,11⟩
/-- Rotation entry 2256 in the panel certificates modulo 47. -/
def e47_2256 : Entry := ⟨((-315,-630,-30),(558,-294,315),(294,-117,-630)),0,4,38⟩
/-- Rotation entry 2257 in the panel certificates modulo 47. -/
def e47_2257 : Entry := ⟨((-267,-594,-270),(-594,342,-165),(270,165,-630)),0,4,43⟩
/-- Rotation entry 2258 in the panel certificates modulo 47. -/
def e47_2258 : Entry := ⟨((-570,-378,171),(-405,570,-90),(-90,-171,-678)),0,5,9⟩
/-- Rotation entry 2259 in the panel certificates modulo 47. -/
def e47_2259 : Entry := ⟨((-165,-594,-342),(270,267,-594),(630,-270,165)),0,5,40⟩
/-- Rotation entry 2260 in the panel certificates modulo 47. -/
def e47_2260 : Entry := ⟨((-665,80,220),(68,700,-49),(224,25,668)),3,3,36⟩
/-- Rotation entry 2261 in the panel certificates modulo 47. -/
def e47_2261 : Entry := ⟨((49,-532,460),(332,424,455),(-620,185,280)),3,4,9⟩
/-- Rotation entry 2262 in the panel certificates modulo 47. -/
def e47_2262 : Entry := ⟨((-580,-260,305),(136,377,580),(377,-536,260)),3,4,15⟩
/-- Rotation entry 2263 in the panel certificates modulo 47. -/
def e47_2263 : Entry := ⟨((94,658,235),(-470,235,-470),(517,94,-470)),1,4,0⟩
/-- Rotation entry 2264 in the panel certificates modulo 47. -/
def e47_2264 : Entry := ⟨((-460,280,455),(-455,-520,-140),(-280,385,-520)),3,0,13⟩
/-- Rotation entry 2265 in the panel certificates modulo 47. -/
def e47_2265 : Entry := ⟨((220,335,580),(140,-620,305),(655,20,-260)),3,0,28⟩
/-- Rotation entry 2266 in the panel certificates modulo 47. -/
def e47_2266 : Entry := ⟨((-630,165,270),(-213,-666,-90),(234,-162,645)),0,4,37⟩
/-- Rotation entry 2267 in the panel certificates modulo 47. -/
def e47_2267 : Entry := ⟨((630,117,294),(315,-294,-558),(30,630,-315)),0,6,37⟩
/-- Rotation entry 2268 in the panel certificates modulo 47. -/
def e47_2268 : Entry := ⟨((-90,645,270),(699,90,18),(18,-270,651)),0,3,22⟩
/-- Rotation entry 2269 in the panel certificates modulo 47. -/
def e47_2269 : Entry := ⟨((-246,-522,405),(603,-354,-90),(270,315,570)),0,4,46⟩
/-- Rotation entry 2270 in the panel certificates modulo 47. -/
def e47_2270 : Entry := ⟨((80,-400,575),(700,25,-80),(25,580,400)),1,0,4⟩
/-- Rotation entry 2271 in the panel certificates modulo 47. -/
def e47_2271 : Entry := ⟨((-220,-580,335),(-140,-305,-620),(-655,260,20)),1,0,27⟩
/-- Rotation entry 2272 in the panel certificates modulo 47. -/
def e47_2272 : Entry := ⟨((-220,-505,440),(-80,-440,-545),(665,-220,80)),1,0,33⟩
/-- Rotation entry 2273 in the panel certificates modulo 47. -/
def e47_2273 : Entry := ⟨((440,80,545),(220,-665,-80),(505,220,-440)),1,0,34⟩
/-- Rotation entry 2274 in the panel certificates modulo 47. -/
def e47_2274 : Entry := ⟨((-618,126,315),(-126,-693,30),(315,-30,630)),0,1,39⟩
/-- Rotation entry 2275 in the panel certificates modulo 47. -/
def e47_2275 : Entry := ⟨((462,270,459),(270,405,-510),(459,-510,-162)),0,3,14⟩
/-- Rotation entry 2276 in the panel certificates modulo 47. -/
def e47_2276 : Entry := ⟨((234,-630,213),(162,-165,-666),(-645,-270,-90)),0,3,18⟩
/-- Rotation entry 2277 in the panel certificates modulo 47. -/
def e47_2277 : Entry := ⟨((-126,-618,315),(-693,126,-30),(-30,-315,-630)),0,1,41⟩
/-- Rotation entry 2278 in the panel certificates modulo 47. -/
def e47_2278 : Entry := ⟨((-315,-522,354),(-570,405,90),(270,246,603)),0,5,21⟩
/-- Rotation entry 2279 in the panel certificates modulo 47. -/
def e47_2279 : Entry := ⟨((-400,80,575),(25,700,-80),(-580,-25,-400)),1,0,15⟩
/-- Rotation entry 2280 in the panel certificates modulo 47. -/
def e47_2280 : Entry := ⟨((400,-80,575),(580,25,-400),(-25,-700,-80)),2,0,13⟩
/-- Rotation entry 2281 in the panel certificates modulo 47. -/
def e47_2281 : Entry := ⟨((-18,-651,270),(699,18,90),(90,-270,-645)),0,4,7⟩
/-- Rotation entry 2282 in the panel certificates modulo 47. -/
def e47_2282 : Entry := ⟨((354,-522,315),(-90,-405,-570),(-603,-246,270)),0,4,13⟩
/-- Rotation entry 2283 in the panel certificates modulo 47. -/
def e47_2283 : Entry := ⟨((-678,-171,90),(-90,570,405),(171,-378,570)),0,4,14⟩
/-- Rotation entry 2284 in the panel certificates modulo 47. -/
def e47_2284 : Entry := ⟨((-165,-630,-270),(-666,213,-90),(-162,-234,645)),0,4,25⟩
/-- Rotation entry 2285 in the panel certificates modulo 47. -/
def e47_2285 : Entry := ⟨((486,27,510),(-315,570,270),(-402,-414,405)),0,4,31⟩
/-- Rotation entry 2286 in the panel certificates modulo 47. -/
def e47_2286 : Entry := ⟨((405,90,570),(570,-171,-378),(-90,-678,171)),0,5,10⟩
/-- Rotation entry 2287 in the panel certificates modulo 47. -/
def e47_2287 : Entry := ⟨((-90,18,699),(270,651,18),(645,-270,90)),0,5,13⟩
/-- Rotation entry 2288 in the panel certificates modulo 47. -/
def e47_2288 : Entry := ⟨((-570,-90,405),(-270,603,-246),(315,354,522)),0,5,23⟩
/-- Rotation entry 2289 in the panel certificates modulo 47. -/
def e47_2289 : Entry := ⟨((-315,126,618),(-630,-30,-315),(-30,-693,126)),0,5,28⟩
/-- Rotation entry 2290 in the panel certificates modulo 47. -/
def e47_2290 : Entry := ⟨((-90,-699,-18),(270,-18,-651),(-645,90,-270)),0,6,14⟩
/-- Rotation entry 2291 in the panel certificates modulo 47. -/
def e47_2291 : Entry := ⟨((570,-414,27),(-270,-405,-510),(-315,-402,486)),0,6,17⟩
/-- Rotation entry 2292 in the panel certificates modulo 47. -/
def e47_2292 : Entry := ⟨((30,-630,315),(-315,-294,-558),(-630,117,294)),0,6,44⟩
/-- Rotation entry 2293 in the panel certificates modulo 47. -/
def e47_2293 : Entry := ⟨((185,20,680),(664,148,-185),(148,-689,-20)),1,4,28⟩
/-- Rotation entry 2294 in the panel certificates modulo 47. -/
def e47_2294 : Entry := ⟨((-305,-620,140),(-620,256,-217),(140,-217,-656)),2,5,33⟩
/-- Rotation entry 2295 in the panel certificates modulo 47. -/
def e47_2295 : Entry := ⟨((470,-235,-470),(470,-94,517),(235,658,-94)),2,6,0⟩
/-- Rotation entry 2296 in the panel certificates modulo 47. -/
def e47_2296 : Entry := ⟨((235,-94,-658),(470,-470,235),(-470,-517,-94)),4,6,0⟩
/-- Rotation entry 2297 in the panel certificates modulo 47. -/
def e47_2297 : Entry := ⟨((280,185,-620),(640,20,295),(-95,680,160)),3,0,17⟩
/-- Rotation entry 2298 in the panel certificates modulo 47. -/
def e47_2298 : Entry := ⟨((-95,-160,-680),(-640,295,20),(-280,-620,185)),3,0,18⟩
/-- Rotation entry 2299 in the panel certificates modulo 47. -/
def e47_2299 : Entry := ⟨((400,80,-575),(25,-700,-80),(580,-25,400)),3,0,20⟩
/-- Rotation entry 2300 in the panel certificates modulo 47. -/
def e47_2300 : Entry := ⟨((-27,414,-570),(510,405,270),(-486,402,315)),0,1,9⟩
/-- Rotation entry 2301 in the panel certificates modulo 47. -/
def e47_2301 : Entry := ⟨((-459,-162,-510),(462,-459,-270),(270,510,-405)),0,1,13⟩
/-- Rotation entry 2302 in the panel certificates modulo 47. -/
def e47_2302 : Entry := ⟨((-522,-246,-405),(-354,603,90),(315,270,-570)),0,1,35⟩
/-- Rotation entry 2303 in the panel certificates modulo 47. -/
def e47_2303 : Entry := ⟨((666,165,-162),(-213,630,-234),(-90,-270,-645)),0,2,2⟩
/-- Rotation entry 2304 in the panel certificates modulo 47. -/
def e47_2304 : Entry := ⟨((522,315,-354),(246,270,603),(-405,570,-90)),0,2,9⟩
/-- Rotation entry 2305 in the panel certificates modulo 47. -/
def e47_2305 : Entry := ⟨((-171,570,-378),(90,405,570),(-678,-90,171)),0,2,13⟩
/-- Rotation entry 2306 in the panel certificates modulo 47. -/
def e47_2306 : Entry := ⟨((354,-90,-603),(315,-570,270),(-522,-405,-246)),0,2,41⟩
/-- Rotation entry 2307 in the panel certificates modulo 47. -/
def e47_2307 : Entry := ⟨((486,402,-315),(27,414,570),(510,-405,270)),0,4,1⟩
/-- Rotation entry 2308 in the panel certificates modulo 47. -/
def e47_2308 : Entry := ⟨((405,510,-270),(-402,486,315),(-414,27,-570)),0,4,2⟩
/-- Rotation entry 2309 in the panel certificates modulo 47. -/
def e47_2309 : Entry := ⟨((267,594,-270),(270,165,630),(594,-342,-165)),0,4,29⟩
/-- Rotation entry 2310 in the panel certificates modulo 47. -/
def e47_2310 : Entry := ⟨((-315,570,-270),(-402,-414,-405),(486,27,-510)),0,4,41⟩
/-- Rotation entry 2311 in the panel certificates modulo 47. -/
def e47_2311 : Entry := ⟨((-176,368,-575),(-575,-400,-80),(-368,449,400)),3,4,23⟩
/-- Rotation entry 2312 in the panel certificates modulo 47. -/
def e47_2312 : Entry := ⟨((705,0,0),(0,-705,0),(0,0,-705)),0,0,0⟩
/-- Rotation entry 2313 in the panel certificates modulo 47. -/
def e47_2313 : Entry := ⟨((470,-235,470),(235,-470,-470),(470,470,-235)),1,0,0⟩
/-- Rotation entry 2314 in the panel certificates modulo 47. -/
def e47_2314 : Entry := ⟨((235,470,-470),(-470,470,235),(470,235,470)),3,0,0⟩
/-- Rotation entry 2315 in the panel certificates modulo 47. -/
def e47_2315 : Entry := ⟨((423,564,0),(0,0,705),(564,-423,0)),0,1,0⟩
/-- Rotation entry 2316 in the panel certificates modulo 47. -/
def e47_2316 : Entry := ⟨((423,0,-564),(-564,0,-423),(0,705,0)),0,3,0⟩
/-- Rotation entry 2317 in the panel certificates modulo 47. -/
def e47_2317 : Entry := ⟨((235,-658,-94),(-470,-94,-517),(-470,-235,470)),4,5,0⟩
/-- Rotation entry 2318 in the panel certificates modulo 47. -/
def e47_2318 : Entry := ⟨((235,-94,-658),(-470,-517,-94),(-470,470,-235)),4,6,0⟩
/-- Rotation entry 2319 in the panel certificates modulo 47. -/
def e47_2319 : Entry := ⟨((470,-94,517),(-470,235,470),(-235,-658,94)),2,6,0⟩
/-- Rotation entry 2320 in the panel certificates modulo 47. -/
def e47_2320 : Entry := ⟨((470,235,470),(-470,-94,517),(235,-658,94)),3,6,0⟩
/-- Rotation entry 2321 in the panel certificates modulo 47. -/
def e47_2321 : Entry := ⟨((570,-405,90),(-405,-510,270),(-90,-270,-645)),0,0,2⟩
/-- Rotation entry 2322 in the panel certificates modulo 47. -/
def e47_2322 : Entry := ⟨((570,-90,-405),(-90,645,-270),(405,270,510)),0,0,3⟩
/-- Rotation entry 2323 in the panel certificates modulo 47. -/
def e47_2323 : Entry := ⟨((405,-510,270),(-570,-405,90),(90,-270,-645)),0,0,7⟩
/-- Rotation entry 2324 in the panel certificates modulo 47. -/
def e47_2324 : Entry := ⟨((510,405,270),(-270,-90,645),(405,-570,90)),0,0,9⟩
/-- Rotation entry 2325 in the panel certificates modulo 47. -/
def e47_2325 : Entry := ⟨((510,270,-405),(-405,-90,-570),(-270,645,90)),0,0,10⟩
/-- Rotation entry 2326 in the panel certificates modulo 47. -/
def e47_2326 : Entry := ⟨((645,270,90),(-270,510,405),(90,-405,570)),0,0,18⟩
/-- Rotation entry 2327 in the panel certificates modulo 47. -/
def e47_2327 : Entry := ⟨((645,270,-90),(-270,510,-405),(-90,405,570)),0,0,20⟩
/-- Rotation entry 2328 in the panel certificates modulo 47. -/
def e47_2328 : Entry := ⟨((165,270,-630),(270,570,315),(630,-315,30)),0,0,26⟩
/-- Rotation entry 2329 in the panel certificates modulo 47. -/
def e47_2329 : Entry := ⟨((630,315,-30),(165,-270,630),(270,-570,-315)),0,0,27⟩
/-- Rotation entry 2330 in the panel certificates modulo 47. -/
def e47_2330 : Entry := ⟨((270,630,-165),(315,30,630),(570,-315,-270)),0,0,32⟩
/-- Rotation entry 2331 in the panel certificates modulo 47. -/
def e47_2331 : Entry := ⟨((315,-30,-630),(-570,-315,-270),(-270,630,-165)),0,0,33⟩
/-- Rotation entry 2332 in the panel certificates modulo 47. -/
def e47_2332 : Entry := ⟨((315,570,270),(30,-315,630),(630,-270,-165)),0,0,34⟩
/-- Rotation entry 2333 in the panel certificates modulo 47. -/
def e47_2333 : Entry := ⟨((270,-165,-630),(-315,-630,30),(-570,270,-315)),0,0,36⟩
/-- Rotation entry 2334 in the panel certificates modulo 47. -/
def e47_2334 : Entry := ⟨((570,-315,270),(-270,-630,-165),(315,30,-630)),0,0,42⟩
/-- Rotation entry 2335 in the panel certificates modulo 47. -/
def e47_2335 : Entry := ⟨((315,-270,-570),(30,-630,315),(-630,-165,-270)),0,0,44⟩
/-- Rotation entry 2336 in the panel certificates modulo 47. -/
def e47_2336 : Entry := ⟨((165,-270,-630),(-270,570,-315),(630,315,30)),0,0,45⟩
/-- Rotation entry 2337 in the panel certificates modulo 47. -/
def e47_2337 : Entry := ⟨((270,-315,-570),(-630,30,-315),(165,630,-270)),0,0,47⟩
/-- Rotation entry 2338 in the panel certificates modulo 47. -/
def e47_2338 : Entry := ⟨((630,-315,-30),(-270,-570,315),(-165,-270,-630)),0,0,48⟩
/-- Rotation entry 2339 in the panel certificates modulo 47. -/
def e47_2339 : Entry := ⟨((520,-140,-455),(385,520,280),(-280,455,-460)),1,0,8⟩
/-- Rotation entry 2340 in the panel certificates modulo 47. -/
def e47_2340 : Entry := ⟨((520,-455,-140),(385,280,520),(-280,-460,455)),1,0,11⟩
/-- Rotation entry 2341 in the panel certificates modulo 47. -/
def e47_2341 : Entry := ⟨((640,295,-20),(-95,160,-680),(280,-620,-185)),1,0,13⟩
/-- Rotation entry 2342 in the panel certificates modulo 47. -/
def e47_2342 : Entry := ⟨((640,-20,295),(-95,-680,160),(280,-185,-620)),1,0,19⟩
/-- Rotation entry 2343 in the panel certificates modulo 47. -/
def e47_2343 : Entry := ⟨((620,140,305),(-335,220,580),(20,-655,260)),1,0,30⟩
/-- Rotation entry 2344 in the panel certificates modulo 47. -/
def e47_2344 : Entry := ⟨((295,-620,160),(-20,-185,-680),(640,280,-95)),1,0,35⟩
/-- Rotation entry 2345 in the panel certificates modulo 47. -/
def e47_2345 : Entry := ⟨((620,305,140),(-335,580,220),(20,260,-655)),1,0,40⟩
/-- Rotation entry 2346 in the panel certificates modulo 47. -/
def e47_2346 : Entry := ⟨((295,160,-620),(-20,-680,-185),(640,-95,280)),1,0,41⟩
/-- Rotation entry 2347 in the panel certificates modulo 47. -/
def e47_2347 : Entry := ⟨((270,645,-90),(-165,162,666),(630,-234,213)),0,5,5⟩
/-- Rotation entry 2348 in the panel certificates modulo 47. -/
def e47_2348 : Entry := ⟨((510,459,162),(270,-462,459),(405,-270,-510)),0,5,6⟩
/-- Rotation entry 2349 in the panel certificates modulo 47. -/
def e47_2349 : Entry := ⟨((570,-378,171),(-405,-570,90),(90,-171,-678)),0,5,12⟩
/-- Rotation entry 2350 in the panel certificates modulo 47. -/
def e47_2350 : Entry := ⟨((570,27,-414),(-270,-510,-405),(-315,486,-402)),0,5,15⟩
/-- Rotation entry 2351 in the panel certificates modulo 47. -/
def e47_2351 : Entry := ⟨((570,171,-378),(-405,90,-570),(90,-678,-171)),0,6,5⟩
/-- Rotation entry 2352 in the panel certificates modulo 47. -/
def e47_2352 : Entry := ⟨((270,-90,645),(-165,666,162),(630,213,-234)),0,6,12⟩
/-- Rotation entry 2353 in the panel certificates modulo 47. -/
def e47_2353 : Entry := ⟨((270,651,-18),(90,-18,699),(645,-270,-90)),0,6,15⟩
/-- Rotation entry 2354 in the panel certificates modulo 47. -/
def e47_2354 : Entry := ⟨((570,-414,27),(270,405,510),(-315,-402,486)),0,6,17⟩
/-- Rotation entry 2355 in the panel certificates modulo 47. -/
def e47_2355 : Entry := ⟨((470,-235,-470),(235,-470,470),(-470,-470,-235)),2,0,0⟩
/-- Rotation entry 2356 in the panel certificates modulo 47. -/
def e47_2356 : Entry := ⟨((470,235,-470),(-235,658,94),(470,94,517)),4,5,0⟩
/-- Rotation entry 2357 in the panel certificates modulo 47. -/
def e47_2357 : Entry := ⟨((564,0,-423),(0,705,0),(423,0,564)),0,2,0⟩
/-- Rotation entry 2358 in the panel certificates modulo 47. -/
def e47_2358 : Entry := ⟨((-235,-94,-658),(470,470,-235),(470,-517,-94)),1,6,0⟩
/-- Rotation entry 2359 in the panel certificates modulo 47. -/
def e47_2359 : Entry := ⟨((510,-405,270),(-405,-570,-90),(270,-90,-645)),0,0,1⟩
/-- Rotation entry 2360 in the panel certificates modulo 47. -/
def e47_2360 : Entry := ⟨((-270,-645,-90),(-510,270,-405),(405,-90,-570)),0,0,11⟩
/-- Rotation entry 2361 in the panel certificates modulo 47. -/
def e47_2361 : Entry := ⟨((510,-405,-270),(405,570,-90),(270,-90,645)),0,0,12⟩
/-- Rotation entry 2362 in the panel certificates modulo 47. -/
def e47_2362 : Entry := ⟨((-405,-510,-270),(90,270,-645),(570,-405,-90)),0,0,21⟩
/-- Rotation entry 2363 in the panel certificates modulo 47. -/
def e47_2363 : Entry := ⟨((270,-630,-165),(315,-30,630),(-570,-315,270)),0,0,39⟩
/-- Rotation entry 2364 in the panel certificates modulo 47. -/
def e47_2364 : Entry := ⟨((-30,-315,-630),(-630,-270,165),(-315,570,-270)),0,0,41⟩
/-- Rotation entry 2365 in the panel certificates modulo 47. -/
def e47_2365 : Entry := ⟨((580,25,-400),(400,-80,575),(25,700,80)),2,0,13⟩
/-- Rotation entry 2366 in the panel certificates modulo 47. -/
def e47_2366 : Entry := ⟨((400,-575,80),(-25,80,700),(580,400,-25)),2,0,14⟩
/-- Rotation entry 2367 in the panel certificates modulo 47. -/
def e47_2367 : Entry := ⟨((640,295,20),(280,-620,185),(95,-160,-680)),2,0,15⟩
/-- Rotation entry 2368 in the panel certificates modulo 47. -/
def e47_2368 : Entry := ⟨((-95,-680,-160),(-640,20,295),(-280,185,-620)),2,0,16⟩
/-- Rotation entry 2369 in the panel certificates modulo 47. -/
def e47_2369 : Entry := ⟨((-220,-655,-140),(-580,260,-305),(335,20,-620)),2,0,18⟩
/-- Rotation entry 2370 in the panel certificates modulo 47. -/
def e47_2370 : Entry := ⟨((-400,-295,-500),(200,500,-455),(545,-400,-200)),2,0,30⟩
/-- Rotation entry 2371 in the panel certificates modulo 47. -/
def e47_2371 : Entry := ⟨((-20,-260,-655),(-620,-305,140),(-335,580,-220)),2,0,34⟩
/-- Rotation entry 2372 in the panel certificates modulo 47. -/
def e47_2372 : Entry := ⟨((260,-655,-20),(-580,-220,-335),(-305,-140,620)),2,0,38⟩
/-- Rotation entry 2373 in the panel certificates modulo 47. -/
def e47_2373 : Entry := ⟨((580,305,-260),(-335,620,-20),(220,140,655)),3,0,16⟩
/-- Rotation entry 2374 in the panel certificates modulo 47. -/
def e47_2374 : Entry := ⟨((280,185,-620),(-95,680,160),(640,20,295)),3,0,17⟩
/-- Rotation entry 2375 in the panel certificates modulo 47. -/
def e47_2375 : Entry := ⟨((580,-400,25),(400,575,-80),(25,80,700)),3,0,19⟩
/-- Rotation entry 2376 in the panel certificates modulo 47. -/
def e47_2376 : Entry := ⟨((400,80,-575),(-25,700,80),(580,-25,400)),3,0,20⟩
/-- Rotation entry 2377 in the panel certificates modulo 47. -/
def e47_2377 : Entry := ⟨((260,-20,-655),(-580,-335,-220),(-305,620,-140)),3,0,32⟩
/-- Rotation entry 2378 in the panel certificates modulo 47. -/
def e47_2378 : Entry := ⟨((640,95,280),(-295,160,620),(20,-680,185)),3,0,34⟩
/-- Rotation entry 2379 in the panel certificates modulo 47. -/
def e47_2379 : Entry := ⟨((270,-645,90),(-630,-234,213),(-165,-162,-666)),0,5,4⟩
/-- Rotation entry 2380 in the panel certificates modulo 47. -/
def e47_2380 : Entry := ⟨((405,-570,90),(90,171,678),(570,378,-171)),0,5,9⟩
/-- Rotation entry 2381 in the panel certificates modulo 47. -/
def e47_2381 : Entry := ⟨((570,27,-414),(270,510,405),(-315,486,-402)),0,5,15⟩
/-- Rotation entry 2382 in the panel certificates modulo 47. -/
def e47_2382 : Entry := ⟨((270,-405,510),(-570,-414,-27),(315,-402,-486)),0,5,19⟩
/-- Rotation entry 2383 in the panel certificates modulo 47. -/
def e47_2383 : Entry := ⟨((570,405,90),(-315,522,-354),(270,-246,-603)),0,5,24⟩
/-- Rotation entry 2384 in the panel certificates modulo 47. -/
def e47_2384 : Entry := ⟨((630,-117,294),(-315,-294,558),(-30,630,315)),0,5,30⟩
/-- Rotation entry 2385 in the panel certificates modulo 47. -/
def e47_2385 : Entry := ⟨((-315,-558,-294),(30,315,-630),(630,-294,-117)),0,5,31⟩
/-- Rotation entry 2386 in the panel certificates modulo 47. -/
def e47_2386 : Entry := ⟨((-90,354,-603),(-405,-522,-246),(570,-315,-270)),0,5,32⟩
/-- Rotation entry 2387 in the panel certificates modulo 47. -/
def e47_2387 : Entry := ⟨((645,162,-234),(-90,666,213),(270,-165,630)),0,5,38⟩
/-- Rotation entry 2388 in the panel certificates modulo 47. -/
def e47_2388 : Entry := ⟨((-165,-594,-342),(-630,270,-165),(270,267,-594)),0,5,40⟩
/-- Rotation entry 2389 in the panel certificates modulo 47. -/
def e47_2389 : Entry := ⟨((165,342,-594),(630,165,270),(270,-594,-267)),0,5,44⟩
/-- Rotation entry 2390 in the panel certificates modulo 47. -/
def e47_2390 : Entry := ⟨((405,90,-570),(-570,171,-378),(-90,-678,-171)),0,6,4⟩
/-- Rotation entry 2391 in the panel certificates modulo 47. -/
def e47_2391 : Entry := ⟨((570,90,405),(-315,-354,522),(270,-603,-246)),0,6,6⟩
/-- Rotation entry 2392 in the panel certificates modulo 47. -/
def e47_2392 : Entry := ⟨((630,-213,234),(-165,-666,-162),(270,90,-645)),0,6,9⟩
/-- Rotation entry 2393 in the panel certificates modulo 47. -/
def e47_2393 : Entry := ⟨((-165,-342,-594),(-630,-165,270),(270,-594,267)),0,6,30⟩
/-- Rotation entry 2394 in the panel certificates modulo 47. -/
def e47_2394 : Entry := ⟨((165,-594,342),(630,270,165),(270,-267,-594)),0,6,31⟩
/-- Rotation entry 2395 in the panel certificates modulo 47. -/
def e47_2395 : Entry := ⟨((645,-234,162),(-90,213,666),(270,630,-165)),0,6,32⟩
/-- Rotation entry 2396 in the panel certificates modulo 47. -/
def e47_2396 : Entry := ⟨((-90,-603,354),(-405,-246,-522),(570,-270,-315)),0,6,38⟩
/-- Rotation entry 2397 in the panel certificates modulo 47. -/
def e47_2397 : Entry := ⟨((630,294,-117),(-315,558,-294),(-30,315,630)),0,6,40⟩
/-- Rotation entry 2398 in the panel certificates modulo 47. -/
def e47_2398 : Entry := ⟨((-315,-294,-558),(30,-630,315),(630,-117,-294)),0,6,44⟩
/-- Rotation entry 2399 in the panel certificates modulo 47. -/
def e47_2399 : Entry := ⟨((280,-641,-88),(-520,-280,385),(385,88,584)),2,5,6⟩
/-- Rotation entry 2400 in the panel certificates modulo 47. -/
def e47_2400 : Entry := ⟨((-25,-484,-512),(-580,305,-260),(-400,-412,409)),2,5,17⟩
/-- Rotation entry 2401 in the panel certificates modulo 47. -/
def e47_2401 : Entry := ⟨((95,-448,-536),(-280,-520,385),(-640,161,-248)),2,6,19⟩
/-- Rotation entry 2402 in the panel certificates modulo 47. -/
def e47_2402 : Entry := ⟨((620,20,-335),(160,601,332),(-295,368,-524)),2,6,24⟩
/-- Rotation entry 2403 in the panel certificates modulo 47. -/
def e47_2403 : Entry := ⟨((620,-335,20),(160,332,601),(-295,-524,368)),3,5,6⟩
/-- Rotation entry 2404 in the panel certificates modulo 47. -/
def e47_2404 : Entry := ⟨((95,-536,-448),(-280,385,-520),(-640,-248,161)),3,5,13⟩
/-- Rotation entry 2405 in the panel certificates modulo 47. -/
def e47_2405 : Entry := ⟨((280,-520,385),(-640,-161,248),(-95,-448,-536)),3,6,14⟩
/-- Rotation entry 2406 in the panel certificates modulo 47. -/
def e47_2406 : Entry := ⟨((-25,-512,-484),(-580,-260,305),(-400,409,-412)),3,6,15⟩
/-- Rotation entry 2407 in the panel certificates modulo 47. -/
def e47_2407 : Entry := ⟨((-470,470,235),(235,470,-470),(-470,-235,-470)),3,0,0⟩
/-- Rotation entry 2408 in the panel certificates modulo 47. -/
def e47_2408 : Entry := ⟨((0,0,705),(423,564,0),(-564,423,0)),0,1,0⟩
/-- Rotation entry 2409 in the panel certificates modulo 47. -/
def e47_2409 : Entry := ⟨((-705,0,0),(0,-564,423),(0,423,564)),0,5,0⟩
/-- Rotation entry 2410 in the panel certificates modulo 47. -/
def e47_2410 : Entry := ⟨((-470,-470,235),(94,235,658),(-517,470,-94)),1,3,0⟩
/-- Rotation entry 2411 in the panel certificates modulo 47. -/
def e47_2411 : Entry := ⟨((-470,235,-470),(94,658,235),(-517,-94,470)),1,4,0⟩
/-- Rotation entry 2412 in the panel certificates modulo 47. -/
def e47_2412 : Entry := ⟨((-270,645,-90),(510,270,405),(-405,-90,570)),0,0,4⟩
/-- Rotation entry 2413 in the panel certificates modulo 47. -/
def e47_2413 : Entry := ⟨((-510,270,405),(-270,-645,90),(405,-90,570)),0,0,5⟩
/-- Rotation entry 2414 in the panel certificates modulo 47. -/
def e47_2414 : Entry := ⟨((-570,-405,90),(405,-510,270),(-90,270,645)),0,0,7⟩
/-- Rotation entry 2415 in the panel certificates modulo 47. -/
def e47_2415 : Entry := ⟨((-270,-90,645),(510,405,270),(-405,570,-90)),0,0,9⟩
/-- Rotation entry 2416 in the panel certificates modulo 47. -/
def e47_2416 : Entry := ⟨((-510,270,-405),(-270,-645,-90),(-405,90,570)),0,0,11⟩
/-- Rotation entry 2417 in the panel certificates modulo 47. -/
def e47_2417 : Entry := ⟨((-645,270,90),(90,405,-570),(-270,-510,-405)),0,0,15⟩
/-- Rotation entry 2418 in the panel certificates modulo 47. -/
def e47_2418 : Entry := ⟨((-645,-90,-270),(-90,-570,405),(-270,405,510)),0,0,16⟩
/-- Rotation entry 2419 in the panel certificates modulo 47. -/
def e47_2419 : Entry := ⟨((-645,90,270),(90,-570,405),(270,405,510)),0,0,17⟩
/-- Rotation entry 2420 in the panel certificates modulo 47. -/
def e47_2420 : Entry := ⟨((90,645,270),(570,90,-405),(-405,270,-510)),0,0,23⟩
/-- Rotation entry 2421 in the panel certificates modulo 47. -/
def e47_2421 : Entry := ⟨((270,570,315),(165,270,-630),(-630,315,-30)),0,0,26⟩
/-- Rotation entry 2422 in the panel certificates modulo 47. -/
def e47_2422 : Entry := ⟨((165,-270,630),(630,315,-30),(-270,570,315)),0,0,27⟩
/-- Rotation entry 2423 in the panel certificates modulo 47. -/
def e47_2423 : Entry := ⟨((-30,630,315),(315,-270,570),(630,165,-270)),0,0,30⟩
/-- Rotation entry 2424 in the panel certificates modulo 47. -/
def e47_2424 : Entry := ⟨((315,30,630),(270,630,-165),(-570,315,270)),0,0,32⟩
/-- Rotation entry 2425 in the panel certificates modulo 47. -/
def e47_2425 : Entry := ⟨((30,-315,630),(315,570,270),(-630,270,165)),0,0,34⟩
/-- Rotation entry 2426 in the panel certificates modulo 47. -/
def e47_2426 : Entry := ⟨((-630,-270,165),(-30,-315,-630),(315,-570,270)),0,0,41⟩
/-- Rotation entry 2427 in the panel certificates modulo 47. -/
def e47_2427 : Entry := ⟨((-270,570,-315),(165,-270,-630),(-630,-315,-30)),0,0,45⟩
/-- Rotation entry 2428 in the panel certificates modulo 47. -/
def e47_2428 : Entry := ⟨((-680,95,-160),(-185,-280,620),(20,640,295)),4,0,3⟩
/-- Rotation entry 2429 in the panel certificates modulo 47. -/
def e47_2429 : Entry := ⟨((-575,-400,80),(400,-580,-25),(80,25,700)),4,0,6⟩
/-- Rotation entry 2430 in the panel certificates modulo 47. -/
def e47_2430 : Entry := ⟨((-335,20,620),(-580,-260,-305),(-220,655,-140)),4,0,13⟩
/-- Rotation entry 2431 in the panel certificates modulo 47. -/
def e47_2431 : Entry := ⟨((-335,620,20),(-580,-305,-260),(-220,-140,655)),4,0,19⟩
/-- Rotation entry 2432 in the panel certificates modulo 47. -/
def e47_2432 : Entry := ⟨((280,620,185),(95,160,-680),(-640,295,-20)),4,0,20⟩
/-- Rotation entry 2433 in the panel certificates modulo 47. -/
def e47_2433 : Entry := ⟨((20,295,640),(185,-620,280),(680,160,-95)),4,0,21⟩
/-- Rotation entry 2434 in the panel certificates modulo 47. -/
def e47_2434 : Entry := ⟨((-575,80,-400),(400,-25,-580),(80,700,25)),4,0,24⟩
/-- Rotation entry 2435 in the panel certificates modulo 47. -/
def e47_2435 : Entry := ⟨((-680,20,185),(-160,295,-620),(95,640,280)),4,0,33⟩
/-- Rotation entry 2436 in the panel certificates modulo 47. -/
def e47_2436 : Entry := ⟨((-200,-400,545),(-500,-295,-400),(-455,500,200)),4,0,36⟩
/-- Rotation entry 2437 in the panel certificates modulo 47. -/
def e47_2437 : Entry := ⟨((-200,545,-400),(-500,-400,-295),(-455,200,500)),4,0,39⟩
/-- Rotation entry 2438 in the panel certificates modulo 47. -/
def e47_2438 : Entry := ⟨((-305,620,140),(580,335,-220),(-260,20,-655)),4,0,42⟩
/-- Rotation entry 2439 in the panel certificates modulo 47. -/
def e47_2439 : Entry := ⟨((-680,185,20),(-160,-620,295),(95,280,640)),4,0,43⟩
/-- Rotation entry 2440 in the panel certificates modulo 47. -/
def e47_2440 : Entry := ⟨((-185,680,20),(280,95,-640),(-620,-160,-295)),4,0,48⟩
/-- Rotation entry 2441 in the panel certificates modulo 47. -/
def e47_2441 : Entry := ⟨((-510,405,-270),(-162,-510,-459),(459,270,-462)),0,3,1⟩
/-- Rotation entry 2442 in the panel certificates modulo 47. -/
def e47_2442 : Entry := ⟨((-510,-270,405),(-486,315,-402),(27,570,414)),0,3,10⟩
/-- Rotation entry 2443 in the panel certificates modulo 47. -/
def e47_2443 : Entry := ⟨((-315,570,270),(522,405,-246),(-354,90,-603)),0,3,31⟩
/-- Rotation entry 2444 in the panel certificates modulo 47. -/
def e47_2444 : Entry := ⟨((-510,405,-270),(-486,-402,315),(27,414,570)),0,4,1⟩
/-- Rotation entry 2445 in the panel certificates modulo 47. -/
def e47_2445 : Entry := ⟨((-510,-270,405),(-162,-459,-510),(459,-462,270)),0,4,10⟩
/-- Rotation entry 2446 in the panel certificates modulo 47. -/
def e47_2446 : Entry := ⟨((-564,0,-423),(423,0,-564),(0,-705,0)),0,3,0⟩
/-- Rotation entry 2447 in the panel certificates modulo 47. -/
def e47_2447 : Entry := ⟨((-470,517,94),(-235,-94,-658),(470,470,-235)),1,6,0⟩
/-- Rotation entry 2448 in the panel certificates modulo 47. -/
def e47_2448 : Entry := ⟨((-235,94,658),(470,-470,235),(-470,-517,-94)),4,6,0⟩
/-- Rotation entry 2449 in the panel certificates modulo 47. -/
def e47_2449 : Entry := ⟨((-470,94,517),(-235,-658,-94),(470,-235,470)),1,5,0⟩
/-- Rotation entry 2450 in the panel certificates modulo 47. -/
def e47_2450 : Entry := ⟨((-235,658,94),(470,235,-470),(-470,-94,-517)),4,5,0⟩
/-- Rotation entry 2451 in the panel certificates modulo 47. -/
def e47_2451 : Entry := ⟨((-90,645,-270),(570,-90,-405),(-405,-270,-510)),0,0,3⟩
/-- Rotation entry 2452 in the panel certificates modulo 47. -/
def e47_2452 : Entry := ⟨((-270,405,-510),(-645,-90,270),(90,570,405)),0,0,19⟩
/-- Rotation entry 2453 in the panel certificates modulo 47. -/
def e47_2453 : Entry := ⟨((-570,-270,-315),(-270,-165,630),(-315,630,30)),0,0,43⟩
/-- Rotation entry 2454 in the panel certificates modulo 47. -/
def e47_2454 : Entry := ⟨((-700,-80,25),(80,-575,400),(-25,400,580)),4,0,12⟩
/-- Rotation entry 2455 in the panel certificates modulo 47. -/
def e47_2455 : Entry := ⟨((-200,455,500),(545,-200,400),(400,500,-295)),4,0,34⟩
/-- Rotation entry 2456 in the panel certificates modulo 47. -/
def e47_2456 : Entry := ⟨((-440,545,80),(220,80,665),(505,440,-220)),4,0,44⟩
/-- Rotation entry 2457 in the panel certificates modulo 47. -/
def e47_2457 : Entry := ⟨((-570,-90,-405),(378,171,-570),(-171,678,90)),0,4,6⟩
/-- Rotation entry 2458 in the panel certificates modulo 47. -/
def e47_2458 : Entry := ⟨((-658,94,-235),(94,-517,-470),(-235,-470,470)),3,4,0⟩
/-- Rotation entry 2459 in the panel certificates modulo 47. -/
def e47_2459 : Entry := ⟨((-405,270,510),(90,645,-270),(-570,-90,-405)),0,0,6⟩
/-- Rotation entry 2460 in the panel certificates modulo 47. -/
def e47_2460 : Entry := ⟨((90,270,-645),(-405,-510,-270),(-570,405,90)),0,0,21⟩
/-- Rotation entry 2461 in the panel certificates modulo 47. -/
def e47_2461 : Entry := ⟨((-270,-165,-630),(570,270,-315),(-315,630,-30)),0,0,29⟩
/-- Rotation entry 2462 in the panel certificates modulo 47. -/
def e47_2462 : Entry := ⟨((-160,295,-620),(-95,-640,-280),(-680,20,185)),4,0,33⟩
/-- Rotation entry 2463 in the panel certificates modulo 47. -/
def e47_2463 : Entry := ⟨((-402,486,315),(405,510,-270),(414,-27,570)),0,4,2⟩
/-- Rotation entry 2464 in the panel certificates modulo 47. -/
def e47_2464 : Entry := ⟨((-30,315,630),(693,126,-30),(-126,618,-315)),0,4,40⟩
/-- Rotation entry 2465 in the panel certificates modulo 47. -/
def e47_2465 : Entry := ⟨((-270,-315,-570),(-246,-522,405),(-603,354,90)),0,4,46⟩
/-- Rotation entry 2466 in the panel certificates modulo 47. -/
def e47_2466 : Entry := ⟨((-476,143,500),(520,140,455),(7,-676,200)),4,4,1⟩
/-- Rotation entry 2467 in the panel certificates modulo 47. -/
def e47_2467 : Entry := ⟨((-470,235,-470),(-94,-658,-235),(-517,-94,470)),1,4,0⟩
/-- Rotation entry 2468 in the panel certificates modulo 47. -/
def e47_2468 : Entry := ⟨((220,665,80),(-440,80,545),(-505,220,-440)),4,0,31⟩
/-- Rotation entry 2469 in the panel certificates modulo 47. -/
def e47_2469 : Entry := ⟨((-80,440,545),(665,220,-80),(-220,505,-440)),4,0,32⟩
/-- Rotation entry 2470 in the panel certificates modulo 47. -/
def e47_2470 : Entry := ⟨((-171,378,-570),(678,171,-90),(90,-570,-405)),0,4,14⟩
/-- Rotation entry 2471 in the panel certificates modulo 47. -/
def e47_2471 : Entry := ⟨((-270,510,-405),(645,270,-90),(90,-405,-570)),0,0,20⟩
/-- Rotation entry 2472 in the panel certificates modulo 47. -/
def e47_2472 : Entry := ⟨((-405,-570,-90),(510,-405,270),(-270,90,645)),0,0,1⟩
/-- Rotation entry 2473 in the panel certificates modulo 47. -/
def e47_2473 : Entry := ⟨((-405,-510,270),(570,-405,90),(90,270,645)),0,0,2⟩
/-- Rotation entry 2474 in the panel certificates modulo 47. -/
def e47_2474 : Entry := ⟨((-645,-90,270),(-270,405,-510),(-90,-570,-405)),0,0,19⟩
/-- Rotation entry 2475 in the panel certificates modulo 47. -/
def e47_2475 : Entry := ⟨((-90,645,270),(-570,90,-405),(-405,-270,510)),0,0,22⟩
/-- Rotation entry 2476 in the panel certificates modulo 47. -/
def e47_2476 : Entry := ⟨((-165,630,270),(-630,-30,-315),(-270,-315,570)),0,0,28⟩
/-- Rotation entry 2477 in the panel certificates modulo 47. -/
def e47_2477 : Entry := ⟨((-270,-165,630),(-570,-270,-315),(315,-630,-30)),0,0,43⟩
/-- Rotation entry 2478 in the panel certificates modulo 47. -/
def e47_2478 : Entry := ⟨((-630,30,-315),(270,-315,-570),(-165,-630,270)),0,0,47⟩
/-- Rotation entry 2479 in the panel certificates modulo 47. -/
def e47_2479 : Entry := ⟨((-270,-570,315),(630,-315,-30),(165,270,630)),0,0,48⟩
/-- Rotation entry 2480 in the panel certificates modulo 47. -/
def e47_2480 : Entry := ⟨((-700,25,-80),(-80,-400,575),(-25,580,400)),4,0,5⟩
/-- Rotation entry 2481 in the panel certificates modulo 47. -/
def e47_2481 : Entry := ⟨((-200,500,455),(545,400,-200),(400,-295,500)),4,0,37⟩
/-- Rotation entry 2482 in the panel certificates modulo 47. -/
def e47_2482 : Entry := ⟨((-570,-405,-90),(378,-570,171),(-171,90,678)),0,3,24⟩
/-- Rotation entry 2483 in the panel certificates modulo 47. -/
def e47_2483 : Entry := ⟨((-126,-315,618),(30,-630,-315),(693,-30,126)),0,3,30⟩
/-- Rotation entry 2484 in the panel certificates modulo 47. -/
def e47_2484 : Entry := ⟨((-658,-235,94),(94,-470,-517),(-235,470,-470)),2,3,0⟩
/-- Rotation entry 2485 in the panel certificates modulo 47. -/
def e47_2485 : Entry := ⟨((-270,-510,405),(90,405,570),(-645,270,-90)),0,0,13⟩
/-- Rotation entry 2486 in the panel certificates modulo 47. -/
def e47_2486 : Entry := ⟨((-570,-315,-270),(315,-30,-630),(270,-630,165)),0,0,33⟩
/-- Rotation entry 2487 in the panel certificates modulo 47. -/
def e47_2487 : Entry := ⟨((-570,270,315),(270,-165,630),(315,630,30)),0,0,38⟩
/-- Rotation entry 2488 in the panel certificates modulo 47. -/
def e47_2488 : Entry := ⟨((-270,-630,-165),(570,-315,270),(-315,-30,630)),0,0,42⟩
/-- Rotation entry 2489 in the panel certificates modulo 47. -/
def e47_2489 : Entry := ⟨((165,-630,270),(270,315,570),(-630,-30,315)),0,0,46⟩
/-- Rotation entry 2490 in the panel certificates modulo 47. -/
def e47_2490 : Entry := ⟨((-500,-295,-400),(455,-500,-200),(-200,-400,545)),4,0,36⟩
/-- Rotation entry 2491 in the panel certificates modulo 47. -/
def e47_2491 : Entry := ⟨((-160,-620,295),(-95,-280,-640),(-680,185,20)),4,0,43⟩
/-- Rotation entry 2492 in the panel certificates modulo 47. -/
def e47_2492 : Entry := ⟨((-402,315,486),(405,-270,510),(414,570,-27)),0,3,23⟩
/-- Rotation entry 2493 in the panel certificates modulo 47. -/
def e47_2493 : Entry := ⟨((-270,-570,-315),(-246,405,-522),(-603,90,354)),0,3,26⟩
/-- Rotation entry 2494 in the panel certificates modulo 47. -/
def e47_2494 : Entry := ⟨((-315,270,570),(402,-405,414),(486,510,27)),0,3,44⟩
/-- Rotation entry 2495 in the panel certificates modulo 47. -/
def e47_2495 : Entry := ⟨((-476,500,143),(520,455,140),(7,200,-676)),4,3,10⟩
/-- Rotation entry 2496 in the panel certificates modulo 47. -/
def e47_2496 : Entry := ⟨((315,-270,570),(-30,630,315),(-630,-165,270)),0,0,30⟩
/-- Rotation entry 2497 in the panel certificates modulo 47. -/
def e47_2497 : Entry := ⟨((30,630,315),(-630,165,-270),(-315,-270,570)),0,0,35⟩
/-- Rotation entry 2498 in the panel certificates modulo 47. -/
def e47_2498 : Entry := ⟨((220,80,665),(-440,545,80),(-505,-440,220)),4,0,44⟩
/-- Rotation entry 2499 in the panel certificates modulo 47. -/
def e47_2499 : Entry := ⟨((-171,-570,378),(678,-90,171),(90,-405,-570)),0,3,20⟩
/-- Rotation entry 2500 in the panel certificates modulo 47. -/
def e47_2500 : Entry := ⟨((-520,-455,-140),(-476,500,143),(-7,-200,676)),4,3,10⟩
/-- Rotation entry 2501 in the panel certificates modulo 47. -/
def e47_2501 : Entry := ⟨((-517,-470,94),(470,-470,235),(-94,235,658)),4,2,0⟩
/-- Rotation entry 2502 in the panel certificates modulo 47. -/
def e47_2502 : Entry := ⟨((-405,-90,570),(-270,645,-90),(-510,-270,-405)),0,0,4⟩
/-- Rotation entry 2503 in the panel certificates modulo 47. -/
def e47_2503 : Entry := ⟨((-270,-645,90),(-510,270,405),(-405,90,-570)),0,0,5⟩
/-- Rotation entry 2504 in the panel certificates modulo 47. -/
def e47_2504 : Entry := ⟨((-645,90,-270),(-90,570,405),(270,405,-510)),0,0,14⟩
/-- Rotation entry 2505 in the panel certificates modulo 47. -/
def e47_2505 : Entry := ⟨((-630,165,-270),(30,630,315),(315,270,-570)),0,0,35⟩
/-- Rotation entry 2506 in the panel certificates modulo 47. -/
def e47_2506 : Entry := ⟨((-315,-270,-570),(630,-165,-270),(-30,-630,315)),0,0,37⟩
/-- Rotation entry 2507 in the panel certificates modulo 47. -/
def e47_2507 : Entry := ⟨((-520,140,455),(-280,455,-460),(-385,-520,-280)),1,0,8⟩
/-- Rotation entry 2508 in the panel certificates modulo 47. -/
def e47_2508 : Entry := ⟨((-280,-385,-520),(455,-520,140),(-460,-280,455)),1,0,18⟩
/-- Rotation entry 2509 in the panel certificates modulo 47. -/
def e47_2509 : Entry := ⟨((-160,-295,620),(95,-640,-280),(-680,-20,-185)),1,0,32⟩
/-- Rotation entry 2510 in the panel certificates modulo 47. -/
def e47_2510 : Entry := ⟨((-305,-140,-620),(260,-655,20),(-580,-220,335)),1,0,36⟩
/-- Rotation entry 2511 in the panel certificates modulo 47. -/
def e47_2511 : Entry := ⟨((-160,620,-295),(95,-280,-640),(-680,-185,-20)),1,0,38⟩
/-- Rotation entry 2512 in the panel certificates modulo 47. -/
def e47_2512 : Entry := ⟨((-200,-500,-455),(545,-400,200),(-400,-295,500)),1,0,44⟩
/-- Rotation entry 2513 in the panel certificates modulo 47. -/
def e47_2513 : Entry := ⟨((-220,335,-580),(-140,-620,-305),(-655,20,260)),1,0,47⟩
/-- Rotation entry 2514 in the panel certificates modulo 47. -/
def e47_2514 : Entry := ⟨((-400,200,545),(-295,500,-400),(-500,-455,-200)),1,0,48⟩
/-- Rotation entry 2515 in the panel certificates modulo 47. -/
def e47_2515 : Entry := ⟨((-234,-162,-645),(-213,666,-90),(-630,-165,270)),0,1,30⟩
/-- Rotation entry 2516 in the panel certificates modulo 47. -/
def e47_2516 : Entry := ⟨((-486,27,-510),(315,570,-270),(402,-414,-405)),0,1,40⟩
/-- Rotation entry 2517 in the panel certificates modulo 47. -/
def e47_2517 : Entry := ⟨((-165,-270,630),(-162,645,234),(-666,-90,-213)),0,2,26⟩
/-- Rotation entry 2518 in the panel certificates modulo 47. -/
def e47_2518 : Entry := ⟨((-486,-510,27),(315,-270,570),(402,-405,-414)),0,2,30⟩
/-- Rotation entry 2519 in the panel certificates modulo 47. -/
def e47_2519 : Entry := ⟨((-234,-645,-162),(-213,-90,666),(-630,270,-165)),0,2,40⟩
/-- Rotation entry 2520 in the panel certificates modulo 47. -/
def e47_2520 : Entry := ⟨((0,-705,0),(705,0,0),(0,0,705)),0,0,0⟩
/-- Rotation entry 2521 in the panel certificates modulo 47. -/
def e47_2521 : Entry := ⟨((0,0,-705),(-564,-423,0),(-423,564,0)),0,4,0⟩
/-- Rotation entry 2522 in the panel certificates modulo 47. -/
def e47_2522 : Entry := ⟨((0,564,423),(0,-423,564),(705,0,0)),0,6,0⟩
/-- Rotation entry 2523 in the panel certificates modulo 47. -/
def e47_2523 : Entry := ⟨((-235,470,470),(658,94,235),(94,517,-470)),1,1,0⟩
/-- Rotation entry 2524 in the panel certificates modulo 47. -/
def e47_2524 : Entry := ⟨((-160,680,95),(620,185,-280),(-295,20,-640)),1,0,1⟩
/-- Rotation entry 2525 in the panel certificates modulo 47. -/
def e47_2525 : Entry := ⟨((-220,140,-655),(335,620,20),(-580,305,260)),1,0,14⟩
/-- Rotation entry 2526 in the panel certificates modulo 47. -/
def e47_2526 : Entry := ⟨((-620,295,160),(280,640,-95),(185,20,680)),1,0,28⟩
/-- Rotation entry 2527 in the panel certificates modulo 47. -/
def e47_2527 : Entry := ⟨((-335,220,580),(620,140,305),(-20,655,-260)),1,0,30⟩
/-- Rotation entry 2528 in the panel certificates modulo 47. -/
def e47_2528 : Entry := ⟨((-220,665,80),(440,80,545),(-505,-220,440)),1,0,34⟩
/-- Rotation entry 2529 in the panel certificates modulo 47. -/
def e47_2529 : Entry := ⟨((-640,95,-280),(-20,-680,-185),(-295,-160,620)),1,0,41⟩
/-- Rotation entry 2530 in the panel certificates modulo 47. -/
def e47_2530 : Entry := ⟨((-500,400,295),(-200,-545,400),(-455,-200,-500)),1,0,42⟩
/-- Rotation entry 2531 in the panel certificates modulo 47. -/
def e47_2531 : Entry := ⟨((-80,220,-665),(-545,-440,-80),(-440,505,220)),1,0,46⟩
/-- Rotation entry 2532 in the panel certificates modulo 47. -/
def e47_2532 : Entry := ⟨((20,-185,-680),(-295,-620,160),(-640,280,-95)),4,0,30⟩
/-- Rotation entry 2533 in the panel certificates modulo 47. -/
def e47_2533 : Entry := ⟨((-620,305,140),(20,-260,655),(-335,-580,-220)),4,0,41⟩
/-- Rotation entry 2534 in the panel certificates modulo 47. -/
def e47_2534 : Entry := ⟨((-570,378,171),(90,-171,678),(-405,-570,-90)),0,6,1⟩
/-- Rotation entry 2535 in the panel certificates modulo 47. -/
def e47_2535 : Entry := ⟨((-570,405,-90),(-270,-246,603),(315,522,354)),0,6,2⟩
/-- Rotation entry 2536 in the panel certificates modulo 47. -/
def e47_2536 : Entry := ⟨((-165,666,162),(270,-90,645),(630,213,-234)),0,6,12⟩
/-- Rotation entry 2537 in the panel certificates modulo 47. -/
def e47_2537 : Entry := ⟨((-645,-234,162),(270,-630,165),(-90,-213,-666)),0,6,33⟩
/-- Rotation entry 2538 in the panel certificates modulo 47. -/
def e47_2538 : Entry := ⟨((-630,117,294),(-315,-294,-558),(30,-630,315)),0,6,44⟩
/-- Rotation entry 2539 in the panel certificates modulo 47. -/
def e47_2539 : Entry := ⟨((-630,315,30),(315,618,126),(-30,-126,693)),0,6,48⟩
/-- Rotation entry 2540 in the panel certificates modulo 47. -/
def e47_2540 : Entry := ⟨((-220,608,281),(580,25,400),(335,356,-508)),1,6,15⟩
/-- Rotation entry 2541 in the panel certificates modulo 47. -/
def e47_2541 : Entry := ⟨((-280,385,520),(95,-536,448),(-640,-248,-161)),4,6,15⟩
/-- Rotation entry 2542 in the panel certificates modulo 47. -/
def e47_2542 : Entry := ⟨((-620,-316,113),(160,-487,-484),(295,-400,500)),4,6,28⟩
/-- Rotation entry 2543 in the panel certificates modulo 47. -/
def e47_2543 : Entry := ⟨((-270,510,405),(645,270,90),(-90,405,-570)),0,0,18⟩
/-- Rotation entry 2544 in the panel certificates modulo 47. -/
def e47_2544 : Entry := ⟨((-455,280,460),(-140,520,-455),(-520,-385,-280)),1,0,2⟩
/-- Rotation entry 2545 in the panel certificates modulo 47. -/
def e47_2545 : Entry := ⟨((-440,505,220),(-80,220,-665),(545,440,80)),1,0,46⟩
/-- Rotation entry 2546 in the panel certificates modulo 47. -/
def e47_2546 : Entry := ⟨((-295,20,-640),(-160,680,95),(-620,-185,280)),1,0,1⟩
/-- Rotation entry 2547 in the panel certificates modulo 47. -/
def e47_2547 : Entry := ⟨((-455,-520,140),(460,-280,455),(-280,385,520)),4,0,15⟩
/-- Rotation entry 2548 in the panel certificates modulo 47. -/
def e47_2548 : Entry := ⟨((-630,-30,315),(30,693,126),(-315,126,-618)),0,6,46⟩
/-- Rotation entry 2549 in the panel certificates modulo 47. -/
def e47_2549 : Entry := ⟨((-545,-80,-440),(-80,-665,220),(440,-220,-505)),1,0,26⟩
/-- Rotation entry 2550 in the panel certificates modulo 47. -/
def e47_2550 : Entry := ⟨((-335,580,220),(620,305,140),(-20,-260,655)),1,0,40⟩
/-- Rotation entry 2551 in the panel certificates modulo 47. -/
def e47_2551 : Entry := ⟨((-459,-462,-270),(510,-270,-405),(162,-459,510)),0,1,5⟩
/-- Rotation entry 2552 in the panel certificates modulo 47. -/
def e47_2552 : Entry := ⟨((-270,90,-645),(-18,-699,-90),(-651,-18,270)),0,1,12⟩
/-- Rotation entry 2553 in the panel certificates modulo 47. -/
def e47_2553 : Entry := ⟨((18,-651,-270),(-90,-270,645),(-699,18,-90)),0,1,21⟩
/-- Rotation entry 2554 in the panel certificates modulo 47. -/
def e47_2554 : Entry := ⟨((-270,-645,90),(-18,-90,-699),(-651,270,-18)),0,2,5⟩
/-- Rotation entry 2555 in the panel certificates modulo 47. -/
def e47_2555 : Entry := ⟨((-459,-270,-462),(510,-405,-270),(162,510,-459)),0,2,12⟩
/-- Rotation entry 2556 in the panel certificates modulo 47. -/
def e47_2556 : Entry := ⟨((-378,-570,171),(-171,-90,-678),(-570,405,90)),0,2,21⟩
/-- Rotation entry 2557 in the panel certificates modulo 47. -/
def e47_2557 : Entry := ⟨((-30,630,-315),(-126,-315,-618),(-693,30,126)),0,2,44⟩
/-- Rotation entry 2558 in the panel certificates modulo 47. -/
def e47_2558 : Entry := ⟨((-405,90,-570),(570,171,-378),(-90,678,171)),0,6,5⟩
/-- Rotation entry 2559 in the panel certificates modulo 47. -/
def e47_2559 : Entry := ⟨((-165,666,162),(270,-90,645),(-630,-213,234)),0,6,12⟩
/-- Rotation entry 2560 in the panel certificates modulo 47. -/
def e47_2560 : Entry := ⟨((-270,459,-462),(405,510,270),(510,-162,-459)),0,6,21⟩
/-- Rotation entry 2561 in the panel certificates modulo 47. -/
def e47_2561 : Entry := ⟨((-235,470,470),(658,235,94),(94,-470,517)),1,2,0⟩
/-- Rotation entry 2562 in the panel certificates modulo 47. -/
def e47_2562 : Entry := ⟨((-315,-630,30),(270,-165,-630),(570,-270,315)),0,0,36⟩
/-- Rotation entry 2563 in the panel certificates modulo 47. -/
def e47_2563 : Entry := ⟨((-220,-655,140),(335,20,620),(-580,260,305)),1,0,20⟩
/-- Rotation entry 2564 in the panel certificates modulo 47. -/
def e47_2564 : Entry := ⟨((-80,-665,220),(-545,-80,-440),(-440,220,505)),1,0,26⟩
/-- Rotation entry 2565 in the panel certificates modulo 47. -/
def e47_2565 : Entry := ⟨((-500,295,400),(-200,400,-545),(-455,-500,-200)),1,0,29⟩
/-- Rotation entry 2566 in the panel certificates modulo 47. -/
def e47_2566 : Entry := ⟨((-640,-280,95),(-20,-185,-680),(-295,620,-160)),1,0,35⟩
/-- Rotation entry 2567 in the panel certificates modulo 47. -/
def e47_2567 : Entry := ⟨((-620,160,295),(280,-95,640),(185,680,20)),1,0,45⟩
/-- Rotation entry 2568 in the panel certificates modulo 47. -/
def e47_2568 : Entry := ⟨((-620,140,305),(20,655,-260),(-335,-220,-580)),4,0,35⟩
/-- Rotation entry 2569 in the panel certificates modulo 47. -/
def e47_2569 : Entry := ⟨((-165,162,666),(270,645,-90),(-630,234,-213)),0,5,5⟩
/-- Rotation entry 2570 in the panel certificates modulo 47. -/
def e47_2570 : Entry := ⟨((-570,171,378),(90,678,-171),(-405,-90,-570)),0,5,10⟩
/-- Rotation entry 2571 in the panel certificates modulo 47. -/
def e47_2571 : Entry := ⟨((-270,603,-246),(-315,-354,-522),(-570,-90,405)),0,5,23⟩
/-- Rotation entry 2572 in the panel certificates modulo 47. -/
def e47_2572 : Entry := ⟨((-630,30,315),(315,126,618),(-30,693,-126)),0,5,25⟩
/-- Rotation entry 2573 in the panel certificates modulo 47. -/
def e47_2573 : Entry := ⟨((-630,315,-30),(30,126,693),(-315,-618,126)),0,5,26⟩
/-- Rotation entry 2574 in the panel certificates modulo 47. -/
def e47_2574 : Entry := ⟨((-645,162,-234),(270,165,-630),(-90,-666,-213)),0,5,43⟩
/-- Rotation entry 2575 in the panel certificates modulo 47. -/
def e47_2575 : Entry := ⟨((-220,281,608),(580,400,25),(335,-508,356)),1,5,17⟩
/-- Rotation entry 2576 in the panel certificates modulo 47. -/
def e47_2576 : Entry := ⟨((-280,520,385),(95,448,-536),(-640,-161,-248)),4,5,17⟩
/-- Rotation entry 2577 in the panel certificates modulo 47. -/
def e47_2577 : Entry := ⟨((-620,113,-316),(160,-484,-487),(295,500,-400)),4,5,45⟩
/-- Rotation entry 2578 in the panel certificates modulo 47. -/
def e47_2578 : Entry := ⟨((-295,-640,20),(-160,95,680),(-620,280,-185)),1,0,10⟩
/-- Rotation entry 2579 in the panel certificates modulo 47. -/
def e47_2579 : Entry := ⟨((-455,140,-520),(460,455,-280),(-280,520,385)),4,0,17⟩
/-- Rotation entry 2580 in the panel certificates modulo 47. -/
def e47_2580 : Entry := ⟨((-280,-385,-520),(-455,520,-140),(-460,-280,455)),1,0,18⟩
/-- Rotation entry 2581 in the panel certificates modulo 47. -/
def e47_2581 : Entry := ⟨((-545,-440,-80),(-80,220,-665),(440,-505,-220)),1,0,46⟩
/-- Rotation entry 2582 in the panel certificates modulo 47. -/
def e47_2582 : Entry := ⟨((-378,171,-570),(-171,-678,-90),(-570,90,405)),0,1,3⟩
/-- Rotation entry 2583 in the panel certificates modulo 47. -/
def e47_2583 : Entry := ⟨((-30,-315,630),(-126,-618,-315),(-693,126,30)),0,1,31⟩
/-- Rotation entry 2584 in the panel certificates modulo 47. -/
def e47_2584 : Entry := ⟨((-510,459,162),(405,270,510),(270,462,-459)),0,5,3⟩
/-- Rotation entry 2585 in the panel certificates modulo 47. -/
def e47_2585 : Entry := ⟨((-405,-570,90),(570,-378,171),(-90,171,678)),0,5,12⟩
/-- Rotation entry 2586 in the panel certificates modulo 47. -/
def e47_2586 : Entry := ⟨((-470,470,-235),(-470,-235,470),(235,470,470)),4,0,0⟩
/-- Rotation entry 2587 in the panel certificates modulo 47. -/
def e47_2587 : Entry := ⟨((0,705,0),(564,0,-423),(-423,0,-564)),0,2,0⟩
/-- Rotation entry 2588 in the panel certificates modulo 47. -/
def e47_2588 : Entry := ⟨((-270,645,-90),(-405,-90,570),(510,270,405)),0,0,4⟩
/-- Rotation entry 2589 in the panel certificates modulo 47. -/
def e47_2589 : Entry := ⟨((90,645,-270),(-405,270,510),(570,90,405)),0,0,6⟩
/-- Rotation entry 2590 in the panel certificates modulo 47. -/
def e47_2590 : Entry := ⟨((510,405,-270),(405,-570,-90),(-270,-90,-645)),0,0,8⟩
/-- Rotation entry 2591 in the panel certificates modulo 47. -/
def e47_2591 : Entry := ⟨((405,570,-90),(510,-405,-270),(-270,90,-645)),0,0,12⟩
/-- Rotation entry 2592 in the panel certificates modulo 47. -/
def e47_2592 : Entry := ⟨((90,405,570),(-270,-510,405),(645,-270,90)),0,0,13⟩
/-- Rotation entry 2593 in the panel certificates modulo 47. -/
def e47_2593 : Entry := ⟨((570,405,90),(405,-510,-270),(-90,270,-645)),0,0,24⟩
/-- Rotation entry 2594 in the panel certificates modulo 47. -/
def e47_2594 : Entry := ⟨((630,270,165),(315,-570,-270),(30,315,-630)),0,0,31⟩
/-- Rotation entry 2595 in the panel certificates modulo 47. -/
def e47_2595 : Entry := ⟨((315,-30,630),(270,-630,-165),(570,315,-270)),0,0,39⟩
/-- Rotation entry 2596 in the panel certificates modulo 47. -/
def e47_2596 : Entry := ⟨((20,620,-335),(-655,140,220),(260,305,580)),2,0,1⟩
/-- Rotation entry 2597 in the panel certificates modulo 47. -/
def e47_2597 : Entry := ⟨((620,335,-20),(-140,220,-655),(-305,580,260)),2,0,3⟩
/-- Rotation entry 2598 in the panel certificates modulo 47. -/
def e47_2598 : Entry := ⟨((655,220,140),(260,-580,-305),(-20,-335,620)),2,0,11⟩
/-- Rotation entry 2599 in the panel certificates modulo 47. -/
def e47_2599 : Entry := ⟨((-220,140,655),(-335,-620,20),(580,-305,260)),2,0,17⟩
/-- Rotation entry 2600 in the panel certificates modulo 47. -/
def e47_2600 : Entry := ⟨((580,-260,305),(-335,-20,620),(220,655,140)),2,0,18⟩
/-- Rotation entry 2601 in the panel certificates modulo 47. -/
def e47_2601 : Entry := ⟨((400,-200,545),(-500,-455,200),(-295,500,400)),2,0,26⟩
/-- Rotation entry 2602 in the panel certificates modulo 47. -/
def e47_2602 : Entry := ⟨((665,80,220),(220,-440,-505),(80,545,-440)),2,0,29⟩
/-- Rotation entry 2603 in the panel certificates modulo 47. -/
def e47_2603 : Entry := ⟨((-95,640,-280),(-680,-20,185),(-160,-295,-620)),2,0,42⟩
/-- Rotation entry 2604 in the panel certificates modulo 47. -/
def e47_2604 : Entry := ⟨((455,500,-200),(500,-295,400),(200,-400,-545)),2,0,43⟩
/-- Rotation entry 2605 in the panel certificates modulo 47. -/
def e47_2605 : Entry := ⟨((295,400,500),(-500,-200,455),(400,-545,200)),2,0,47⟩
/-- Rotation entry 2606 in the panel certificates modulo 47. -/
def e47_2606 : Entry := ⟨((90,570,-405),(-678,171,90),(171,378,570)),0,1,16⟩
/-- Rotation entry 2607 in the panel certificates modulo 47. -/
def e47_2607 : Entry := ⟨((90,270,-645),(699,-18,90),(-18,651,270)),0,1,21⟩
/-- Rotation entry 2608 in the panel certificates modulo 47. -/
def e47_2608 : Entry := ⟨((-117,294,630),(294,-558,315),(-630,-315,30)),0,1,27⟩
/-- Rotation entry 2609 in the panel certificates modulo 47. -/
def e47_2609 : Entry := ⟨((315,270,570),(522,246,-405),(-354,603,-90)),0,1,37⟩
/-- Rotation entry 2610 in the panel certificates modulo 47. -/
def e47_2610 : Entry := ⟨((315,570,-270),(-486,27,-510),(-402,414,405)),0,1,40⟩
/-- Rotation entry 2611 in the panel certificates modulo 47. -/
def e47_2611 : Entry := ⟨((-27,570,-414),(-486,-315,-402),(-510,270,405)),0,3,5⟩
/-- Rotation entry 2612 in the panel certificates modulo 47. -/
def e47_2612 : Entry := ⟨((459,510,-162),(-462,270,-459),(270,-405,-510)),0,3,16⟩
/-- Rotation entry 2613 in the panel certificates modulo 47. -/
def e47_2613 : Entry := ⟨((666,165,162),(213,-630,-234),(90,270,-645)),0,3,21⟩
/-- Rotation entry 2614 in the panel certificates modulo 47. -/
def e47_2614 : Entry := ⟨((-165,270,-630),(666,-90,-213),(162,645,234)),0,3,27⟩
/-- Rotation entry 2615 in the panel certificates modulo 47. -/
def e47_2615 : Entry := ⟨((30,630,-315),(-693,-30,-126),(-126,315,618)),0,3,37⟩
/-- Rotation entry 2616 in the panel certificates modulo 47. -/
def e47_2616 : Entry := ⟨((405,-90,570),(246,-603,-270),(522,354,-315)),0,4,5⟩
/-- Rotation entry 2617 in the panel certificates modulo 47. -/
def e47_2617 : Entry := ⟨((-402,486,-315),(-414,27,570),(405,510,270)),0,4,21⟩
/-- Rotation entry 2618 in the panel certificates modulo 47. -/
def e47_2618 : Entry := ⟨((645,90,270),(90,-699,18),(270,18,-651)),0,5,16⟩
/-- Rotation entry 2619 in the panel certificates modulo 47. -/
def e47_2619 : Entry := ⟨((-570,405,90),(-315,-522,354),(270,246,603)),0,5,21⟩
/-- Rotation entry 2620 in the panel certificates modulo 47. -/
def e47_2620 : Entry := ⟨((630,315,-30),(315,-618,126),(-30,126,693)),0,5,27⟩
/-- Rotation entry 2621 in the panel certificates modulo 47. -/
def e47_2621 : Entry := ⟨((165,-342,594),(-630,165,270),(270,594,267)),0,5,37⟩
/-- Rotation entry 2622 in the panel certificates modulo 47. -/
def e47_2622 : Entry := ⟨((-167,556,-400),(640,-20,-295),(244,433,500)),2,4,16⟩
/-- Rotation entry 2623 in the panel certificates modulo 47. -/
def e47_2623 : Entry := ⟨((655,196,-172),(-140,-128,-679),(220,-665,80)),2,5,40⟩
/-- Rotation entry 2624 in the panel certificates modulo 47. -/
def e47_2624 : Entry := ⟨((570,270,-315),(315,-630,30),(-270,-165,-630)),0,0,29⟩
/-- Rotation entry 2625 in the panel certificates modulo 47. -/
def e47_2625 : Entry := ⟨((-171,378,570),(678,171,90),(-90,570,-405)),0,4,17⟩
/-- Rotation entry 2626 in the panel certificates modulo 47. -/
def e47_2626 : Entry := ⟨((-234,162,-645),(630,-165,-270),(213,666,90)),0,4,37⟩
/-- Rotation entry 2627 in the panel certificates modulo 47. -/
def e47_2627 : Entry := ⟨((90,699,-18),(270,-18,651),(-645,90,270)),0,5,17⟩
/-- Rotation entry 2628 in the panel certificates modulo 47. -/
def e47_2628 : Entry := ⟨((30,126,693),(630,-315,30),(315,618,-126)),0,5,26⟩
/-- Rotation entry 2629 in the panel certificates modulo 47. -/
def e47_2629 : Entry := ⟨((400,316,-487),(-500,-113,-484),(295,-620,-160)),2,5,37⟩
/-- Rotation entry 2630 in the panel certificates modulo 47. -/
def e47_2630 : Entry := ⟨((-220,140,655),(-335,-620,20),(-580,305,-260)),2,0,17⟩
/-- Rotation entry 2631 in the panel certificates modulo 47. -/
def e47_2631 : Entry := ⟨((520,280,-385),(455,-460,280),(140,455,520)),2,0,6⟩
/-- Rotation entry 2632 in the panel certificates modulo 47. -/
def e47_2632 : Entry := ⟨((185,680,-20),(620,-160,295),(-280,95,640)),2,0,27⟩
/-- Rotation entry 2633 in the panel certificates modulo 47. -/
def e47_2633 : Entry := ⟨((-678,171,90),(90,570,-405),(171,378,570)),0,1,16⟩
/-- Rotation entry 2634 in the panel certificates modulo 47. -/
def e47_2634 : Entry := ⟨((558,315,-294),(-315,-30,-630),(-294,630,117)),0,3,32⟩
/-- Rotation entry 2635 in the panel certificates modulo 47. -/
def e47_2635 : Entry := ⟨((-90,354,-603),(-570,315,270),(405,522,246)),0,5,32⟩
/-- Rotation entry 2636 in the panel certificates modulo 47. -/
def e47_2636 : Entry := ⟨((-270,-267,594),(-630,270,-165),(165,594,342)),0,5,40⟩
/-- Rotation entry 2637 in the panel certificates modulo 47. -/
def e47_2637 : Entry := ⟨((235,-470,470),(470,-235,-470),(470,470,235)),2,0,0⟩
/-- Rotation entry 2638 in the panel certificates modulo 47. -/
def e47_2638 : Entry := ⟨((270,-315,570),(630,-30,-315),(165,630,270)),0,0,25⟩
/-- Rotation entry 2639 in the panel certificates modulo 47. -/
def e47_2639 : Entry := ⟨((200,500,-455),(-400,-295,-500),(-545,400,200)),2,0,30⟩
/-- Rotation entry 2640 in the panel certificates modulo 47. -/
def e47_2640 : Entry := ⟨((200,545,400),(-500,400,-295),(455,200,-500)),2,0,32⟩
/-- Rotation entry 2641 in the panel certificates modulo 47. -/
def e47_2641 : Entry := ⟨((-95,640,-280),(-680,-20,185),(160,295,620)),2,0,42⟩
/-- Rotation entry 2642 in the panel certificates modulo 47. -/
def e47_2642 : Entry := ⟨((-315,630,30),(-294,-117,-630),(558,294,-315)),0,1,43⟩
/-- Rotation entry 2643 in the panel certificates modulo 47. -/
def e47_2643 : Entry := ⟨((666,-90,-213),(-165,270,-630),(162,645,234)),0,3,27⟩
/-- Rotation entry 2644 in the panel certificates modulo 47. -/
def e47_2644 : Entry := ⟨((354,90,603),(-315,-570,270),(522,-405,-246)),0,3,40⟩
/-- Rotation entry 2645 in the panel certificates modulo 47. -/
def e47_2645 : Entry := ⟨((267,594,270),(-594,342,-165),(-270,-165,630)),0,4,43⟩
/-- Rotation entry 2646 in the panel certificates modulo 47. -/
def e47_2646 : Entry := ⟨((-700,80,25),(-25,-400,580),(80,575,400)),2,0,8⟩
/-- Rotation entry 2647 in the panel certificates modulo 47. -/
def e47_2647 : Entry := ⟨((-270,405,510),(462,-270,459),(459,510,-162)),0,3,16⟩
/-- Rotation entry 2648 in the panel certificates modulo 47. -/
def e47_2648 : Entry := ⟨((-234,630,-213),(162,-165,-666),(-645,-270,-90)),0,3,18⟩
/-- Rotation entry 2649 in the panel certificates modulo 47. -/
def e47_2649 : Entry := ⟨((-270,-165,630),(-594,342,-165),(267,594,270)),0,4,43⟩
/-- Rotation entry 2650 in the panel certificates modulo 47. -/
def e47_2650 : Entry := ⟨((-270,-18,651),(-645,-90,-270),(-90,699,-18)),0,5,16⟩
/-- Rotation entry 2651 in the panel certificates modulo 47. -/
def e47_2651 : Entry := ⟨((570,-27,414),(270,-510,-405),(315,486,-402)),0,5,18⟩
/-- Rotation entry 2652 in the panel certificates modulo 47. -/
def e47_2652 : Entry := ⟨((-335,-20,620),(332,-601,160),(524,368,295)),2,4,18⟩
/-- Rotation entry 2653 in the panel certificates modulo 47. -/
def e47_2653 : Entry := ⟨((433,556,20),(500,-400,295),(-244,167,640)),2,4,32⟩
/-- Rotation entry 2654 in the panel certificates modulo 47. -/
def e47_2654 : Entry := ⟨((520,7,476),(-455,-200,500),(-140,676,143)),2,5,32⟩
/-- Rotation entry 2655 in the panel certificates modulo 47. -/
def e47_2655 : Entry := ⟨((517,94,470),(94,658,-235),(-470,235,470)),2,4,0⟩
/-- Rotation entry 2656 in the panel certificates modulo 47. -/
def e47_2656 : Entry := ⟨((-235,-94,658),(-470,-470,-235),(470,-517,94)),2,5,0⟩
/-- Rotation entry 2657 in the panel certificates modulo 47. -/
def e47_2657 : Entry := ⟨((500,-295,400),(455,500,-200),(-200,400,545)),2,0,43⟩
/-- Rotation entry 2658 in the panel certificates modulo 47. -/
def e47_2658 : Entry := ⟨((94,235,658),(-470,-470,235),(517,-470,94)),1,3,0⟩
/-- Rotation entry 2659 in the panel certificates modulo 47. -/
def e47_2659 : Entry := ⟨((520,385,280),(140,-520,455),(-455,280,460)),1,0,2⟩
/-- Rotation entry 2660 in the panel certificates modulo 47. -/
def e47_2660 : Entry := ⟨((-700,-25,80),(-25,-580,-400),(-80,400,-575)),1,0,4⟩
/-- Rotation entry 2661 in the panel certificates modulo 47. -/
def e47_2661 : Entry := ⟨((140,305,620),(655,-260,-20),(220,580,-335)),1,0,27⟩
/-- Rotation entry 2662 in the panel certificates modulo 47. -/
def e47_2662 : Entry := ⟨((-200,400,-545),(500,-295,-400),(455,500,200)),1,0,29⟩
/-- Rotation entry 2663 in the panel certificates modulo 47. -/
def e47_2663 : Entry := ⟨((-95,640,280),(680,20,185),(160,295,-620)),1,0,32⟩
/-- Rotation entry 2664 in the panel certificates modulo 47. -/
def e47_2664 : Entry := ⟨((270,405,-510),(462,270,459),(-459,510,162)),0,3,14⟩
/-- Rotation entry 2665 in the panel certificates modulo 47. -/
def e47_2665 : Entry := ⟨((522,405,-246),(354,-90,603),(-315,570,270)),0,3,31⟩
/-- Rotation entry 2666 in the panel certificates modulo 47. -/
def e47_2666 : Entry := ⟨((-558,315,294),(-294,-630,117),(-315,30,-630)),0,3,39⟩
/-- Rotation entry 2667 in the panel certificates modulo 47. -/
def e47_2667 : Entry := ⟨((-414,405,402),(-27,-510,486),(-570,-270,-315)),0,3,43⟩
/-- Rotation entry 2668 in the panel certificates modulo 47. -/
def e47_2668 : Entry := ⟨((-160,95,680),(-295,-640,20),(620,-280,185)),1,0,10⟩
/-- Rotation entry 2669 in the panel certificates modulo 47. -/
def e47_2669 : Entry := ⟨((-80,700,25),(400,25,580),(575,80,-400)),1,0,21⟩
/-- Rotation entry 2670 in the panel certificates modulo 47. -/
def e47_2670 : Entry := ⟨((-335,580,220),(-620,-305,-140),(-20,-260,655)),1,0,40⟩
/-- Rotation entry 2671 in the panel certificates modulo 47. -/
def e47_2671 : Entry := ⟨((-260,305,580),(655,140,220),(20,-620,335)),3,0,8⟩
/-- Rotation entry 2672 in the panel certificates modulo 47. -/
def e47_2672 : Entry := ⟨((-655,220,140),(20,-335,620),(-260,-580,-305)),3,0,10⟩
/-- Rotation entry 2673 in the panel certificates modulo 47. -/
def e47_2673 : Entry := ⟨((-280,520,-385),(-460,-455,-280),(455,-140,-520)),3,0,14⟩
/-- Rotation entry 2674 in the panel certificates modulo 47. -/
def e47_2674 : Entry := ⟨((95,160,680),(280,620,-185),(-640,295,20)),3,0,18⟩
/-- Rotation entry 2675 in the panel certificates modulo 47. -/
def e47_2675 : Entry := ⟨((295,500,400),(500,-455,200),(400,200,-545)),3,0,27⟩
/-- Rotation entry 2676 in the panel certificates modulo 47. -/
def e47_2676 : Entry := ⟨((-680,185,-20),(-95,-280,640),(160,620,295)),3,0,29⟩
/-- Rotation entry 2677 in the panel certificates modulo 47. -/
def e47_2677 : Entry := ⟨((-620,305,-140),(-335,-580,220),(-20,260,655)),3,0,31⟩
/-- Rotation entry 2678 in the panel certificates modulo 47. -/
def e47_2678 : Entry := ⟨((402,414,-405),(-486,-27,-510),(-315,570,270)),0,4,31⟩
/-- Rotation entry 2679 in the panel certificates modulo 47. -/
def e47_2679 : Entry := ⟨((-234,162,645),(-213,-666,90),(630,-165,270)),0,4,35⟩
/-- Rotation entry 2680 in the panel certificates modulo 47. -/
def e47_2680 : Entry := ⟨((-27,486,510),(-570,-315,270),(414,-402,405)),0,4,39⟩
/-- Rotation entry 2681 in the panel certificates modulo 47. -/
def e47_2681 : Entry := ⟨((-315,270,570),(522,-246,405),(-354,-603,90)),0,4,44⟩
/-- Rotation entry 2682 in the panel certificates modulo 47. -/
def e47_2682 : Entry := ⟨((335,620,20),(172,-71,-680),(-596,328,-185)),1,4,14⟩
/-- Rotation entry 2683 in the panel certificates modulo 47. -/
def e47_2683 : Entry := ⟨((71,172,680),(620,-335,20),(-328,-596,185)),3,4,6⟩
/-- Rotation entry 2684 in the panel certificates modulo 47. -/
def e47_2684 : Entry := ⟨((-80,440,-545),(-223,-536,-400),(-664,127,200)),3,4,42⟩
/-- Rotation entry 2685 in the panel certificates modulo 47. -/
def e47_2685 : Entry := ⟨((-246,270,603),(522,-315,354),(405,570,-90)),0,3,12⟩
/-- Rotation entry 2686 in the panel certificates modulo 47. -/
def e47_2686 : Entry := ⟨((113,500,-484),(620,-295,-160),(316,400,487)),1,3,28⟩
/-- Rotation entry 2687 in the panel certificates modulo 47. -/
def e47_2687 : Entry := ⟨((-171,-90,678),(378,570,171),(-570,405,-90)),0,3,2⟩
/-- Rotation entry 2688 in the panel certificates modulo 47. -/
def e47_2688 : Entry := ⟨((-171,570,378),(678,90,171),(-90,-405,570)),0,3,15⟩
/-- Rotation entry 2689 in the panel certificates modulo 47. -/
def e47_2689 : Entry := ⟨((-342,165,-594),(165,-630,-270),(-594,-270,267)),0,3,28⟩
/-- Rotation entry 2690 in the panel certificates modulo 47. -/
def e47_2690 : Entry := ⟨((94,470,-517),(-235,-470,-470),(-658,235,94)),4,3,0⟩
/-- Rotation entry 2691 in the panel certificates modulo 47. -/
def e47_2691 : Entry := ⟨((235,470,470),(94,-517,470),(658,-94,-235)),4,4,0⟩
/-- Rotation entry 2692 in the panel certificates modulo 47. -/
def e47_2692 : Entry := ⟨((185,20,680),(620,-295,-160),(280,640,-95)),1,0,28⟩
/-- Rotation entry 2693 in the panel certificates modulo 47. -/
def e47_2693 : Entry := ⟨((305,620,140),(-580,335,-220),(-260,-20,655)),1,0,39⟩
/-- Rotation entry 2694 in the panel certificates modulo 47. -/
def e47_2694 : Entry := ⟨((80,545,440),(-220,440,-505),(665,80,-220)),1,0,43⟩
/-- Rotation entry 2695 in the panel certificates modulo 47. -/
def e47_2695 : Entry := ⟨((462,270,459),(270,405,-510),(-459,510,162)),0,3,14⟩
/-- Rotation entry 2696 in the panel certificates modulo 47. -/
def e47_2696 : Entry := ⟨((655,140,220),(260,-305,-580),(-20,620,-335)),3,0,8⟩
/-- Rotation entry 2697 in the panel certificates modulo 47. -/
def e47_2697 : Entry := ⟨((200,400,545),(-500,-295,400),(455,-500,200)),3,0,38⟩
/-- Rotation entry 2698 in the panel certificates modulo 47. -/
def e47_2698 : Entry := ⟨((200,-455,500),(-400,-500,-295),(-545,200,400)),3,0,40⟩
/-- Rotation entry 2699 in the panel certificates modulo 47. -/
def e47_2699 : Entry := ⟨((665,220,80),(220,-505,-440),(80,-440,545)),3,0,42⟩
/-- Rotation entry 2700 in the panel certificates modulo 47. -/
def e47_2700 : Entry := ⟨((90,-405,570),(-678,90,171),(171,570,378)),0,2,18⟩
/-- Rotation entry 2701 in the panel certificates modulo 47. -/
def e47_2701 : Entry := ⟨((315,-270,570),(-486,-510,27),(-402,405,414)),0,2,30⟩
/-- Rotation entry 2702 in the panel certificates modulo 47. -/
def e47_2702 : Entry := ⟨((-315,30,630),(-294,-630,-117),(558,-315,294)),0,2,33⟩
/-- Rotation entry 2703 in the panel certificates modulo 47. -/
def e47_2703 : Entry := ⟨((315,570,270),(522,-405,246),(-354,-90,603)),0,2,34⟩
/-- Rotation entry 2704 in the panel certificates modulo 47. -/
def e47_2704 : Entry := ⟨((-117,630,294),(294,315,-558),(-630,30,-315)),0,2,47⟩
/-- Rotation entry 2705 in the panel certificates modulo 47. -/
def e47_2705 : Entry := ⟨((165,630,-270),(-594,270,267),(342,165,594)),0,3,47⟩
/-- Rotation entry 2706 in the panel certificates modulo 47. -/
def e47_2706 : Entry := ⟨((666,162,165),(213,-234,-630),(90,-645,270)),0,4,3⟩
/-- Rotation entry 2707 in the panel certificates modulo 47. -/
def e47_2707 : Entry := ⟨((459,-162,510),(-462,-459,270),(270,-510,-405)),0,4,18⟩
/-- Rotation entry 2708 in the panel certificates modulo 47. -/
def e47_2708 : Entry := ⟨((354,603,90),(-315,270,-570),(-522,246,405)),0,4,30⟩
/-- Rotation entry 2709 in the panel certificates modulo 47. -/
def e47_2709 : Entry := ⟨((30,-315,630),(-693,-126,-30),(-126,618,315)),0,4,34⟩
/-- Rotation entry 2710 in the panel certificates modulo 47. -/
def e47_2710 : Entry := ⟨((-570,90,405),(-315,354,-522),(270,603,246)),0,6,3⟩
/-- Rotation entry 2711 in the panel certificates modulo 47. -/
def e47_2711 : Entry := ⟨((645,270,90),(90,18,-699),(270,-651,18)),0,6,18⟩
/-- Rotation entry 2712 in the panel certificates modulo 47. -/
def e47_2712 : Entry := ⟨((-270,594,-267),(-630,-165,270),(165,342,594)),0,6,30⟩
/-- Rotation entry 2713 in the panel certificates modulo 47. -/
def e47_2713 : Entry := ⟨((165,594,-342),(-630,270,165),(270,267,594)),0,6,34⟩
/-- Rotation entry 2714 in the panel certificates modulo 47. -/
def e47_2714 : Entry := ⟨((-30,693,126),(-630,30,-315),(315,126,-618)),0,6,47⟩
/-- Rotation entry 2715 in the panel certificates modulo 47. -/
def e47_2715 : Entry := ⟨((-167,-400,556),(640,-295,-20),(244,500,433)),3,3,18⟩
/-- Rotation entry 2716 in the panel certificates modulo 47. -/
def e47_2716 : Entry := ⟨((500,400,-295),(455,-200,500),(-200,545,400)),3,0,33⟩
/-- Rotation entry 2717 in the panel certificates modulo 47. -/
def e47_2717 : Entry := ⟨((-234,-213,630),(162,-666,-165),(-645,-90,-270)),0,4,16⟩
/-- Rotation entry 2718 in the panel certificates modulo 47. -/
def e47_2718 : Entry := ⟨((-270,510,405),(462,459,-270),(459,-162,510)),0,4,18⟩
/-- Rotation entry 2719 in the panel certificates modulo 47. -/
def e47_2719 : Entry := ⟨((-270,630,-165),(-594,-165,342),(267,270,594)),0,3,33⟩
/-- Rotation entry 2720 in the panel certificates modulo 47. -/
def e47_2720 : Entry := ⟨((570,414,-27),(270,-405,-510),(315,-402,486)),0,6,16⟩
/-- Rotation entry 2721 in the panel certificates modulo 47. -/
def e47_2721 : Entry := ⟨((-270,651,-18),(-645,-270,-90),(-90,-18,699)),0,6,18⟩
/-- Rotation entry 2722 in the panel certificates modulo 47. -/
def e47_2722 : Entry := ⟨((-335,620,-20),(332,160,-601),(524,295,368)),3,3,16⟩
/-- Rotation entry 2723 in the panel certificates modulo 47. -/
def e47_2723 : Entry := ⟨((-193,640,224),(224,280,-607),(-640,-95,-280)),3,3,34⟩
/-- Rotation entry 2724 in the panel certificates modulo 47. -/
def e47_2724 : Entry := ⟨((455,-200,500),(460,-196,-497),(280,647,4)),3,6,33⟩
/-- Rotation entry 2725 in the panel certificates modulo 47. -/
def e47_2725 : Entry := ⟨((270,-165,630),(-570,270,315),(-315,-630,-30)),0,0,38⟩
/-- Rotation entry 2726 in the panel certificates modulo 47. -/
def e47_2726 : Entry := ⟨((630,-270,165),(30,-315,-630),(315,570,-270)),0,0,40⟩
/-- Rotation entry 2727 in the panel certificates modulo 47. -/
def e47_2727 : Entry := ⟨((-220,655,140),(-335,20,-620),(580,260,-305)),3,0,15⟩
/-- Rotation entry 2728 in the panel certificates modulo 47. -/
def e47_2728 : Entry := ⟨((400,545,-200),(-500,200,-455),(-295,400,500)),3,0,46⟩
/-- Rotation entry 2729 in the panel certificates modulo 47. -/
def e47_2729 : Entry := ⟨((90,-645,270),(699,90,-18),(-18,270,651)),0,2,3⟩
/-- Rotation entry 2730 in the panel certificates modulo 47. -/
def e47_2730 : Entry := ⟨((405,570,-90),(246,-270,-603),(522,-315,354)),0,3,12⟩
/-- Rotation entry 2731 in the panel certificates modulo 47. -/
def e47_2731 : Entry := ⟨((-27,-414,570),(-486,-402,-315),(-510,405,270)),0,4,12⟩
/-- Rotation entry 2732 in the panel certificates modulo 47. -/
def e47_2732 : Entry := ⟨((655,-172,196),(-140,-679,-128),(220,80,-665)),3,6,30⟩
/-- Rotation entry 2733 in the panel certificates modulo 47. -/
def e47_2733 : Entry := ⟨((405,-570,-90),(510,405,-270),(270,90,645)),0,0,8⟩
/-- Rotation entry 2734 in the panel certificates modulo 47. -/
def e47_2734 : Entry := ⟨((315,-630,30),(570,270,-315),(270,165,630)),0,0,29⟩
/-- Rotation entry 2735 in the panel certificates modulo 47. -/
def e47_2735 : Entry := ⟨((270,315,570),(165,-630,270),(630,30,-315)),0,0,46⟩
/-- Rotation entry 2736 in the panel certificates modulo 47. -/
def e47_2736 : Entry := ⟨((630,-30,315),(165,630,-270),(270,-315,-570)),0,0,47⟩
/-- Rotation entry 2737 in the panel certificates modulo 47. -/
def e47_2737 : Entry := ⟨((-220,655,140),(-335,20,-620),(-580,-260,305)),3,0,15⟩
/-- Rotation entry 2738 in the panel certificates modulo 47. -/
def e47_2738 : Entry := ⟨((-90,-570,405),(-645,-90,-270),(270,-405,-510)),0,0,16⟩
/-- Rotation entry 2739 in the panel certificates modulo 47. -/
def e47_2739 : Entry := ⟨((-234,-645,162),(630,-270,-165),(213,90,666)),0,3,34⟩
/-- Rotation entry 2740 in the panel certificates modulo 47. -/
def e47_2740 : Entry := ⟨((90,-18,699),(270,651,-18),(-645,270,90)),0,6,15⟩
/-- Rotation entry 2741 in the panel certificates modulo 47. -/
def e47_2741 : Entry := ⟨((30,693,126),(-630,-30,315),(315,-126,618)),0,6,46⟩
/-- Rotation entry 2742 in the panel certificates modulo 47. -/
def e47_2742 : Entry := ⟨((185,-20,680),(620,295,-160),(-280,640,95)),3,0,47⟩
/-- Rotation entry 2743 in the panel certificates modulo 47. -/
def e47_2743 : Entry := ⟨((618,-315,126),(315,630,30),(-126,30,693)),0,3,38⟩
/-- Rotation entry 2744 in the panel certificates modulo 47. -/
def e47_2744 : Entry := ⟨((-570,90,405),(-315,354,-522),(-270,-603,-246)),0,6,3⟩
/-- Rotation entry 2745 in the panel certificates modulo 47. -/
def e47_2745 : Entry := ⟨((558,-294,315),(-315,-630,-30),(-294,117,630)),0,4,38⟩
/-- Rotation entry 2746 in the panel certificates modulo 47. -/
def e47_2746 : Entry := ⟨((-90,-603,354),(-570,270,315),(405,246,522)),0,6,38⟩
/-- Rotation entry 2747 in the panel certificates modulo 47. -/
def e47_2747 : Entry := ⟨((520,-385,280),(455,280,-460),(140,520,455)),3,0,24⟩
/-- Rotation entry 2748 in the panel certificates modulo 47. -/
def e47_2748 : Entry := ⟨((-90,570,405),(-645,90,-270),(-270,-405,510)),0,0,14⟩
/-- Rotation entry 2749 in the panel certificates modulo 47. -/
def e47_2749 : Entry := ⟨((-80,25,700),(400,580,25),(575,-400,80)),1,0,3⟩
/-- Rotation entry 2750 in the panel certificates modulo 47. -/
def e47_2750 : Entry := ⟨((-700,80,-25),(-25,-400,-580),(-80,-575,400)),1,0,9⟩
/-- Rotation entry 2751 in the panel certificates modulo 47. -/
def e47_2751 : Entry := ⟨((385,280,520),(520,-455,-140),(280,460,-455)),1,0,11⟩
/-- Rotation entry 2752 in the panel certificates modulo 47. -/
def e47_2752 : Entry := ⟨((-455,-140,520),(-280,-520,-385),(460,-455,280)),1,0,16⟩
/-- Rotation entry 2753 in the panel certificates modulo 47. -/
def e47_2753 : Entry := ⟨((-680,160,-95),(-185,-620,280),(-20,295,640)),1,0,24⟩
/-- Rotation entry 2754 in the panel certificates modulo 47. -/
def e47_2754 : Entry := ⟨((-200,-545,400),(500,-400,-295),(455,200,500)),1,0,42⟩
/-- Rotation entry 2755 in the panel certificates modulo 47. -/
def e47_2755 : Entry := ⟨((140,620,305),(655,-20,-260),(220,-335,580)),1,0,47⟩
/-- Rotation entry 2756 in the panel certificates modulo 47. -/
def e47_2756 : Entry := ⟨((-655,140,220),(20,620,-335),(-260,-305,-580)),2,0,1⟩
/-- Rotation entry 2757 in the panel certificates modulo 47. -/
def e47_2757 : Entry := ⟨((-260,580,305),(655,220,140),(20,335,-620)),2,0,11⟩
/-- Rotation entry 2758 in the panel certificates modulo 47. -/
def e47_2758 : Entry := ⟨((95,680,160),(280,-185,620),(-640,20,295)),2,0,16⟩
/-- Rotation entry 2759 in the panel certificates modulo 47. -/
def e47_2759 : Entry := ⟨((-280,-385,520),(-460,-280,-455),(455,-520,-140)),2,0,20⟩
/-- Rotation entry 2760 in the panel certificates modulo 47. -/
def e47_2760 : Entry := ⟨((-580,335,220),(-260,-20,-655),(305,620,-140)),2,0,33⟩
/-- Rotation entry 2761 in the panel certificates modulo 47. -/
def e47_2761 : Entry := ⟨((545,200,400),(200,455,-500),(-400,500,295)),2,0,41⟩
/-- Rotation entry 2762 in the panel certificates modulo 47. -/
def e47_2762 : Entry := ⟨((-680,-20,185),(-95,640,-280),(160,295,620)),2,0,42⟩
/-- Rotation entry 2763 in the panel certificates modulo 47. -/
def e47_2763 : Entry := ⟨((-20,655,260),(-335,220,-580),(-620,-140,305)),2,0,44⟩
/-- Rotation entry 2764 in the panel certificates modulo 47. -/
def e47_2764 : Entry := ⟨((295,400,500),(500,200,-455),(400,-545,200)),2,0,47⟩
/-- Rotation entry 2765 in the panel certificates modulo 47. -/
def e47_2765 : Entry := ⟨((-459,270,462),(-510,-405,-270),(162,-510,459)),0,3,9⟩
/-- Rotation entry 2766 in the panel certificates modulo 47. -/
def e47_2766 : Entry := ⟨((-27,510,486),(-570,270,-315),(414,405,-402)),0,3,36⟩
/-- Rotation entry 2767 in the panel certificates modulo 47. -/
def e47_2767 : Entry := ⟨((-234,645,162),(-213,90,-666),(630,270,-165)),0,3,41⟩
/-- Rotation entry 2768 in the panel certificates modulo 47. -/
def e47_2768 : Entry := ⟨((402,-405,414),(-486,-510,-27),(-315,270,570)),0,3,44⟩
/-- Rotation entry 2769 in the panel certificates modulo 47. -/
def e47_2769 : Entry := ⟨((462,459,270),(270,-510,405),(-459,162,510)),0,4,20⟩
/-- Rotation entry 2770 in the panel certificates modulo 47. -/
def e47_2770 : Entry := ⟨((-414,402,405),(-27,486,-510),(-570,-315,-270)),0,4,33⟩
/-- Rotation entry 2771 in the panel certificates modulo 47. -/
def e47_2771 : Entry := ⟨((-558,294,315),(-294,117,-630),(-315,-630,30)),0,4,36⟩
/-- Rotation entry 2772 in the panel certificates modulo 47. -/
def e47_2772 : Entry := ⟨((522,-246,405),(354,603,-90),(-315,270,570)),0,4,44⟩
/-- Rotation entry 2773 in the panel certificates modulo 47. -/
def e47_2773 : Entry := ⟨((335,20,620),(172,-680,-71),(-596,-185,328)),1,3,20⟩
/-- Rotation entry 2774 in the panel certificates modulo 47. -/
def e47_2774 : Entry := ⟨((71,680,172),(-328,185,-596),(620,20,-335)),2,3,24⟩
/-- Rotation entry 2775 in the panel certificates modulo 47. -/
def e47_2775 : Entry := ⟨((-80,-545,440),(-223,-400,-536),(-664,200,127)),2,3,29⟩
/-- Rotation entry 2776 in the panel certificates modulo 47. -/
def e47_2776 : Entry := ⟨((520,280,385),(140,455,-520),(-455,460,280)),1,0,23⟩
/-- Rotation entry 2777 in the panel certificates modulo 47. -/
def e47_2777 : Entry := ⟨((80,440,545),(-220,-505,440),(665,-220,80)),1,0,33⟩
/-- Rotation entry 2778 in the panel certificates modulo 47. -/
def e47_2778 : Entry := ⟨((305,140,620),(-580,-220,335),(-260,655,-20)),1,0,36⟩
/-- Rotation entry 2779 in the panel certificates modulo 47. -/
def e47_2779 : Entry := ⟨((185,680,20),(620,-160,-295),(280,-95,640)),1,0,45⟩
/-- Rotation entry 2780 in the panel certificates modulo 47. -/
def e47_2780 : Entry := ⟨((-246,603,270),(522,354,-315),(405,-90,570)),0,4,5⟩
/-- Rotation entry 2781 in the panel certificates modulo 47. -/
def e47_2781 : Entry := ⟨((-484,-388,335),(505,-440,220),(88,391,580)),1,4,37⟩
/-- Rotation entry 2782 in the panel certificates modulo 47. -/
def e47_2782 : Entry := ⟨((-220,80,665),(440,545,80),(-505,440,-220)),1,0,37⟩
/-- Rotation entry 2783 in the panel certificates modulo 47. -/
def e47_2783 : Entry := ⟨((-171,678,-90),(378,171,570),(-570,-90,405)),0,4,23⟩
/-- Rotation entry 2784 in the panel certificates modulo 47. -/
def e47_2784 : Entry := ⟨((235,470,470),(94,470,-517),(658,-235,-94)),4,3,0⟩
/-- Rotation entry 2785 in the panel certificates modulo 47. -/
def e47_2785 : Entry := ⟨((94,-517,470),(-235,-470,-470),(-658,94,235)),4,4,0⟩
/-- Rotation entry 2786 in the panel certificates modulo 47. -/
def e47_2786 : Entry := ⟨((-470,-235,470),(-470,470,-235),(-235,-470,-470)),4,0,0⟩
/-- Rotation entry 2787 in the panel certificates modulo 47. -/
def e47_2787 : Entry := ⟨((545,200,-400),(-200,-455,-500),(400,-500,295)),1,0,31⟩
/-- Rotation entry 2788 in the panel certificates modulo 47. -/
def e47_2788 : Entry := ⟨((95,-640,-280),(-160,-295,620),(680,20,185)),1,0,32⟩
/-- Rotation entry 2789 in the panel certificates modulo 47. -/
def e47_2789 : Entry := ⟨((260,-655,20),(-305,-140,-620),(580,220,-335)),1,0,36⟩
/-- Rotation entry 2790 in the panel certificates modulo 47. -/
def e47_2790 : Entry := ⟨((95,-280,-640),(-160,620,-295),(680,185,20)),1,0,38⟩
/-- Rotation entry 2791 in the panel certificates modulo 47. -/
def e47_2791 : Entry := ⟨((260,20,-655),(-305,-620,-140),(580,-335,220)),1,0,39⟩
/-- Rotation entry 2792 in the panel certificates modulo 47. -/
def e47_2792 : Entry := ⟨((545,-400,200),(-200,-500,-455),(400,295,-500)),1,0,44⟩
/-- Rotation entry 2793 in the panel certificates modulo 47. -/
def e47_2793 : Entry := ⟨((405,-90,-570),(-90,678,-171),(570,171,378)),0,5,11⟩
/-- Rotation entry 2794 in the panel certificates modulo 47. -/
def e47_2794 : Entry := ⟨((-680,-160,95),(-185,620,-280),(20,295,640)),4,0,21⟩
/-- Rotation entry 2795 in the panel certificates modulo 47. -/
def e47_2795 : Entry := ⟨((-315,-570,270),(354,90,603),(-522,405,246)),0,3,40⟩
/-- Rotation entry 2796 in the panel certificates modulo 47. -/
def e47_2796 : Entry := ⟨((-220,-505,440),(80,440,545),(-665,220,-80)),1,0,33⟩
/-- Rotation entry 2797 in the panel certificates modulo 47. -/
def e47_2797 : Entry := ⟨((-580,335,-220),(305,620,140),(260,20,-655)),1,0,39⟩
/-- Rotation entry 2798 in the panel certificates modulo 47. -/
def e47_2798 : Entry := ⟨((-220,440,-505),(80,545,440),(-665,-80,220)),1,0,43⟩
/-- Rotation entry 2799 in the panel certificates modulo 47. -/
def e47_2799 : Entry := ⟨((-30,693,-126),(315,126,618),(-630,30,315)),0,5,25⟩
/-- Rotation entry 2800 in the panel certificates modulo 47. -/
def e47_2800 : Entry := ⟨((-30,-126,693),(315,618,126),(-630,315,30)),0,6,48⟩
/-- Rotation entry 2801 in the panel certificates modulo 47. -/
def e47_2801 : Entry := ⟨((-665,-128,196),(80,-679,-172),(220,-140,655)),1,5,14⟩
/-- Rotation entry 2802 in the panel certificates modulo 47. -/
def e47_2802 : Entry := ⟨((-140,-143,676),(455,500,200),(-520,476,-7)),1,5,29⟩
/-- Rotation entry 2803 in the panel certificates modulo 47. -/
def e47_2803 : Entry := ⟨((-545,400,-200),(440,536,-127),(-80,223,664)),1,5,44⟩
/-- Rotation entry 2804 in the panel certificates modulo 47. -/
def e47_2804 : Entry := ⟨((-25,668,224),(80,-220,665),(-700,-49,68)),1,5,46⟩
/-- Rotation entry 2805 in the panel certificates modulo 47. -/
def e47_2805 : Entry := ⟨((-665,196,-128),(80,-172,-679),(220,655,-140)),1,6,20⟩
/-- Rotation entry 2806 in the panel certificates modulo 47. -/
def e47_2806 : Entry := ⟨((-25,224,668),(80,665,-220),(-700,68,-49)),1,6,26⟩
/-- Rotation entry 2807 in the panel certificates modulo 47. -/
def e47_2807 : Entry := ⟨((-545,-200,400),(440,-127,536),(-80,664,223)),1,6,31⟩
/-- Rotation entry 2808 in the panel certificates modulo 47. -/
def e47_2808 : Entry := ⟨((235,-470,-470),(470,-235,470),(-470,-470,235)),1,0,0⟩
/-- Rotation entry 2809 in the panel certificates modulo 47. -/
def e47_2809 : Entry := ⟨((30,-315,-630),(630,-270,165),(-315,-570,270)),0,0,40⟩
/-- Rotation entry 2810 in the panel certificates modulo 47. -/
def e47_2810 : Entry := ⟨((-80,-665,220),(-440,220,505),(-545,-80,-440)),1,0,26⟩
/-- Rotation entry 2811 in the panel certificates modulo 47. -/
def e47_2811 : Entry := ⟨((-470,-94,517),(470,235,470),(-235,658,-94)),3,6,0⟩
/-- Rotation entry 2812 in the panel certificates modulo 47. -/
def e47_2812 : Entry := ⟨((-470,517,-94),(470,470,235),(-235,-94,658)),2,5,0⟩
/-- Rotation entry 2813 in the panel certificates modulo 47. -/
def e47_2813 : Entry := ⟨((-630,-270,-165),(234,-645,162),(-213,90,666)),0,2,31⟩
/-- Rotation entry 2814 in the panel certificates modulo 47. -/
def e47_2814 : Entry := ⟨((90,405,-570),(-645,270,90),(270,510,405)),0,0,15⟩
/-- Rotation entry 2815 in the panel certificates modulo 47. -/
def e47_2815 : Entry := ⟨((-80,700,-25),(400,25,-580),(-575,-80,-400)),2,0,2⟩
/-- Rotation entry 2816 in the panel certificates modulo 47. -/
def e47_2816 : Entry := ⟨((-20,640,-295),(185,-280,-620),(680,95,160)),2,0,23⟩
/-- Rotation entry 2817 in the panel certificates modulo 47. -/
def e47_2817 : Entry := ⟨((280,460,455),(385,280,-520),(-520,455,-140)),2,0,5⟩
/-- Rotation entry 2818 in the panel certificates modulo 47. -/
def e47_2818 : Entry := ⟨((-280,455,460),(520,-140,455),(385,520,-280)),2,0,9⟩
/-- Rotation entry 2819 in the panel certificates modulo 47. -/
def e47_2819 : Entry := ⟨((220,505,440),(-80,-440,545),(-665,220,80)),2,0,39⟩
/-- Rotation entry 2820 in the panel certificates modulo 47. -/
def e47_2820 : Entry := ⟨((-90,678,-171),(405,-90,-570),(-570,-171,-378)),0,5,11⟩
/-- Rotation entry 2821 in the panel certificates modulo 47. -/
def e47_2821 : Entry := ⟨((354,90,603),(-315,-570,270),(-522,405,246)),0,3,40⟩
/-- Rotation entry 2822 in the panel certificates modulo 47. -/
def e47_2822 : Entry := ⟨((270,165,-630),(-645,162,-234),(90,666,213)),0,5,43⟩
/-- Rotation entry 2823 in the panel certificates modulo 47. -/
def e47_2823 : Entry := ⟨((-470,235,470),(470,-94,517),(235,658,-94)),2,6,0⟩
/-- Rotation entry 2824 in the panel certificates modulo 47. -/
def e47_2824 : Entry := ⟨((-405,570,90),(246,270,-603),(522,315,354)),0,3,8⟩
/-- Rotation entry 2825 in the panel certificates modulo 47. -/
def e47_2825 : Entry := ⟨((234,645,-162),(-213,-90,-666),(630,-270,-165)),0,3,34⟩
/-- Rotation entry 2826 in the panel certificates modulo 47. -/
def e47_2826 : Entry := ⟨((270,90,645),(-651,18,270),(-18,699,-90)),0,4,8⟩
/-- Rotation entry 2827 in the panel certificates modulo 47. -/
def e47_2827 : Entry := ⟨((651,-18,270),(270,90,-645),(-18,699,90)),0,4,9⟩
/-- Rotation entry 2828 in the panel certificates modulo 47. -/
def e47_2828 : Entry := ⟨((90,171,678),(405,-570,90),(-570,-378,171)),0,5,9⟩
/-- Rotation entry 2829 in the panel certificates modulo 47. -/
def e47_2829 : Entry := ⟨((90,678,-171),(-570,171,378),(405,90,570)),0,5,10⟩
/-- Rotation entry 2830 in the panel certificates modulo 47. -/
def e47_2830 : Entry := ⟨((630,294,117),(-30,315,-630),(-315,558,294)),0,5,34⟩
/-- Rotation entry 2831 in the panel certificates modulo 47. -/
def e47_2831 : Entry := ⟨((-49,668,220),(-700,-25,-80),(68,224,-665)),2,1,10⟩
/-- Rotation entry 2832 in the panel certificates modulo 47. -/
def e47_2832 : Entry := ⟨((377,536,-260),(136,-377,-580),(-580,260,-305)),2,1,18⟩
/-- Rotation entry 2833 in the panel certificates modulo 47. -/
def e47_2833 : Entry := ⟨((-484,305,412),(-512,-260,-409),(25,580,-400)),2,3,10⟩
/-- Rotation entry 2834 in the panel certificates modulo 47. -/
def e47_2834 : Entry := ⟨((-616,140,313),(263,-220,616),(220,655,140)),2,3,18⟩
/-- Rotation entry 2835 in the panel certificates modulo 47. -/
def e47_2835 : Entry := ⟨((-160,620,295),(95,-280,640),(680,185,-20)),2,0,36⟩
/-- Rotation entry 2836 in the panel certificates modulo 47. -/
def e47_2836 : Entry := ⟨((405,510,-270),(402,-486,-315),(-414,27,-570)),0,4,2⟩
/-- Rotation entry 2837 in the panel certificates modulo 47. -/
def e47_2837 : Entry := ⟨((-90,570,-405),(-678,-171,-90),(171,-378,-570)),0,4,17⟩
/-- Rotation entry 2838 in the panel certificates modulo 47. -/
def e47_2838 : Entry := ⟨((354,603,-90),(522,-246,405),(315,-270,-570)),0,4,44⟩
/-- Rotation entry 2839 in the panel certificates modulo 47. -/
def e47_2839 : Entry := ⟨((-594,267,-270),(-165,270,630),(342,594,-165)),0,4,45⟩
/-- Rotation entry 2840 in the panel certificates modulo 47. -/
def e47_2840 : Entry := ⟨((-405,510,-270),(-270,-459,-462),(510,162,-459)),0,5,7⟩
/-- Rotation entry 2841 in the panel certificates modulo 47. -/
def e47_2841 : Entry := ⟨((-315,354,522),(570,-90,405),(270,603,-246)),0,5,22⟩
/-- Rotation entry 2842 in the panel certificates modulo 47. -/
def e47_2842 : Entry := ⟨((-510,486,-27),(-405,-402,414),(270,315,570)),0,5,46⟩
/-- Rotation entry 2843 in the panel certificates modulo 47. -/
def e47_2843 : Entry := ⟨((-405,402,-414),(270,-315,-570),(510,486,-27)),0,5,47⟩
/-- Rotation entry 2844 in the panel certificates modulo 47. -/
def e47_2844 : Entry := ⟨((545,440,-80),(304,-272,575),(-328,479,400)),2,4,28⟩
/-- Rotation entry 2845 in the panel certificates modulo 47. -/
def e47_2845 : Entry := ⟨((127,664,200),(536,-223,400),(440,80,-545)),2,4,40⟩
/-- Rotation entry 2846 in the panel certificates modulo 47. -/
def e47_2846 : Entry := ⟨((-505,440,220),(440,263,484),(220,484,-463)),2,5,35⟩
/-- Rotation entry 2847 in the panel certificates modulo 47. -/
def e47_2847 : Entry := ⟨((220,655,-140),(580,-260,-305),(335,20,620)),1,0,20⟩
/-- Rotation entry 2848 in the panel certificates modulo 47. -/
def e47_2848 : Entry := ⟨((-213,630,234),(666,165,162),(-90,-270,645)),0,3,21⟩
/-- Rotation entry 2849 in the panel certificates modulo 47. -/
def e47_2849 : Entry := ⟨((294,315,558),(-117,630,-294),(-630,30,315)),0,3,25⟩
/-- Rotation entry 2850 in the panel certificates modulo 47. -/
def e47_2850 : Entry := ⟨((165,270,630),(162,-645,234),(-666,-90,213)),0,3,48⟩
/-- Rotation entry 2851 in the panel certificates modulo 47. -/
def e47_2851 : Entry := ⟨((-162,666,-165),(645,90,-270),(-234,-213,-630)),0,4,19⟩
/-- Rotation entry 2852 in the panel certificates modulo 47. -/
def e47_2852 : Entry := ⟨((244,640,-167),(433,-20,556),(-500,295,400)),1,3,29⟩
/-- Rotation entry 2853 in the panel certificates modulo 47. -/
def e47_2853 : Entry := ⟨((-484,335,-388),(505,220,-440),(88,580,391)),1,3,34⟩
/-- Rotation entry 2854 in the panel certificates modulo 47. -/
def e47_2854 : Entry := ⟨((0,-564,423),(-705,0,0),(0,-423,-564)),0,5,0⟩
/-- Rotation entry 2855 in the panel certificates modulo 47. -/
def e47_2855 : Entry := ⟨((470,-470,235),(-517,-470,94),(94,-235,-658)),4,2,0⟩
/-- Rotation entry 2856 in the panel certificates modulo 47. -/
def e47_2856 : Entry := ⟨((-235,-470,-470),(94,470,-517),(658,-235,-94)),4,3,0⟩
/-- Rotation entry 2857 in the panel certificates modulo 47. -/
def e47_2857 : Entry := ⟨((-405,-90,-570),(510,270,-405),(270,-645,-90)),0,0,10⟩
/-- Rotation entry 2858 in the panel certificates modulo 47. -/
def e47_2858 : Entry := ⟨((90,-570,405),(-645,90,270),(-270,-405,-510)),0,0,17⟩
/-- Rotation entry 2859 in the panel certificates modulo 47. -/
def e47_2859 : Entry := ⟨((405,-510,-270),(570,405,90),(90,-270,645)),0,0,24⟩
/-- Rotation entry 2860 in the panel certificates modulo 47. -/
def e47_2860 : Entry := ⟨((315,-570,-270),(630,270,165),(-30,-315,630)),0,0,31⟩
/-- Rotation entry 2861 in the panel certificates modulo 47. -/
def e47_2861 : Entry := ⟨((-580,-260,-305),(-335,20,620),(220,-655,140)),4,0,13⟩
/-- Rotation entry 2862 in the panel certificates modulo 47. -/
def e47_2862 : Entry := ⟨((95,-680,160),(280,185,620),(640,20,-295)),4,0,14⟩
/-- Rotation entry 2863 in the panel certificates modulo 47. -/
def e47_2863 : Entry := ⟨((280,-385,-520),(460,-280,455),(455,520,-140)),4,0,15⟩
/-- Rotation entry 2864 in the panel certificates modulo 47. -/
def e47_2864 : Entry := ⟨((-580,-305,-260),(-335,620,20),(220,140,-655)),4,0,19⟩
/-- Rotation entry 2865 in the panel certificates modulo 47. -/
def e47_2865 : Entry := ⟨((95,160,-680),(280,620,185),(640,-295,20)),4,0,20⟩
/-- Rotation entry 2866 in the panel certificates modulo 47. -/
def e47_2866 : Entry := ⟨((305,-140,-620),(580,-220,335),(-260,-655,20)),4,0,29⟩
/-- Rotation entry 2867 in the panel certificates modulo 47. -/
def e47_2867 : Entry := ⟨((-160,295,-620),(-680,20,185),(-95,-640,-280)),4,0,33⟩
/-- Rotation entry 2868 in the panel certificates modulo 47. -/
def e47_2868 : Entry := ⟨((-160,-620,295),(-680,185,20),(-95,-280,-640)),4,0,43⟩
/-- Rotation entry 2869 in the panel certificates modulo 47. -/
def e47_2869 : Entry := ⟨((-510,-270,-405),(-459,462,270),(-162,-459,510)),0,4,4⟩
/-- Rotation entry 2870 in the panel certificates modulo 47. -/
def e47_2870 : Entry := ⟨((18,-699,-90),(-651,18,-270),(-270,-90,645)),0,4,9⟩
/-- Rotation entry 2871 in the panel certificates modulo 47. -/
def e47_2871 : Entry := ⟨((-117,-294,-630),(-630,315,-30),(294,558,-315)),0,4,26⟩
/-- Rotation entry 2872 in the panel certificates modulo 47. -/
def e47_2872 : Entry := ⟨((-213,-666,-90),(234,-162,645),(-630,165,270)),0,4,37⟩
/-- Rotation entry 2873 in the panel certificates modulo 47. -/
def e47_2873 : Entry := ⟨((-315,-630,-30),(-558,294,-315),(294,-117,-630)),0,4,38⟩
/-- Rotation entry 2874 in the panel certificates modulo 47. -/
def e47_2874 : Entry := ⟨((30,-315,-630),(-126,618,-315),(-693,-126,30)),0,4,40⟩
/-- Rotation entry 2875 in the panel certificates modulo 47. -/
def e47_2875 : Entry := ⟨((-270,-630,165),(-90,213,666),(-645,234,-162)),0,6,32⟩
/-- Rotation entry 2876 in the panel certificates modulo 47. -/
def e47_2876 : Entry := ⟨((-270,-267,-594),(-630,270,165),(-165,-594,342)),0,6,34⟩
/-- Rotation entry 2877 in the panel certificates modulo 47. -/
def e47_2877 : Entry := ⟨((-405,-522,246),(-570,315,-270),(90,-354,-603)),0,6,42⟩
/-- Rotation entry 2878 in the panel certificates modulo 47. -/
def e47_2878 : Entry := ⟨((25,-700,80),(-28,79,700),(-704,-28,-25)),4,4,18⟩
/-- Rotation entry 2879 in the panel certificates modulo 47. -/
def e47_2879 : Entry := ⟨((-580,220,335),(-260,-655,-20),(305,-140,620)),3,0,43⟩
/-- Rotation entry 2880 in the panel certificates modulo 47. -/
def e47_2880 : Entry := ⟨((27,-510,486),(570,-270,-315),(414,405,402)),0,2,38⟩
/-- Rotation entry 2881 in the panel certificates modulo 47. -/
def e47_2881 : Entry := ⟨((-213,-90,666),(-234,-645,-162),(630,-270,165)),0,2,40⟩
/-- Rotation entry 2882 in the panel certificates modulo 47. -/
def e47_2882 : Entry := ⟨((651,270,-18),(270,-645,90),(-18,90,699)),0,3,4⟩
/-- Rotation entry 2883 in the panel certificates modulo 47. -/
def e47_2883 : Entry := ⟨((270,645,90),(-651,270,18),(-18,-90,699)),0,3,11⟩
/-- Rotation entry 2884 in the panel certificates modulo 47. -/
def e47_2884 : Entry := ⟨((-405,90,570),(246,-603,270),(522,354,315)),0,4,11⟩
/-- Rotation entry 2885 in the panel certificates modulo 47. -/
def e47_2885 : Entry := ⟨((234,-162,645),(-213,-666,-90),(630,-165,-270)),0,4,37⟩
/-- Rotation entry 2886 in the panel certificates modulo 47. -/
def e47_2886 : Entry := ⟨((90,-171,678),(-570,378,171),(405,570,90)),0,6,1⟩
/-- Rotation entry 2887 in the panel certificates modulo 47. -/
def e47_2887 : Entry := ⟨((90,678,171),(405,90,-570),(-570,171,-378)),0,6,4⟩
/-- Rotation entry 2888 in the panel certificates modulo 47. -/
def e47_2888 : Entry := ⟨((630,117,294),(-30,-630,315),(-315,294,558)),0,6,37⟩
/-- Rotation entry 2889 in the panel certificates modulo 47. -/
def e47_2889 : Entry := ⟨((-49,220,668),(-700,-80,-25),(68,-665,224)),3,2,1⟩
/-- Rotation entry 2890 in the panel certificates modulo 47. -/
def e47_2890 : Entry := ⟨((377,-260,536),(136,-580,-377),(-580,-305,260)),3,2,16⟩
/-- Rotation entry 2891 in the panel certificates modulo 47. -/
def e47_2891 : Entry := ⟨((-113,500,484),(-316,400,-487),(-620,-295,160)),3,3,47⟩
/-- Rotation entry 2892 in the panel certificates modulo 47. -/
def e47_2892 : Entry := ⟨((-20,-295,640),(185,-620,-280),(680,160,95)),3,0,2⟩
/-- Rotation entry 2893 in the panel certificates modulo 47. -/
def e47_2893 : Entry := ⟨((-280,460,455),(520,455,-140),(385,-280,520)),3,0,4⟩
/-- Rotation entry 2894 in the panel certificates modulo 47. -/
def e47_2894 : Entry := ⟨((630,-30,315),(315,126,-618),(-30,693,126)),0,6,47⟩
/-- Rotation entry 2895 in the panel certificates modulo 47. -/
def e47_2895 : Entry := ⟨((280,455,460),(385,-520,280),(-520,-140,455)),3,0,12⟩
/-- Rotation entry 2896 in the panel certificates modulo 47. -/
def e47_2896 : Entry := ⟨((220,440,505),(-80,545,-440),(-665,80,220)),3,0,36⟩
/-- Rotation entry 2897 in the panel certificates modulo 47. -/
def e47_2897 : Entry := ⟨((-90,-171,678),(405,-570,-90),(-570,-378,-171)),0,6,8⟩
/-- Rotation entry 2898 in the panel certificates modulo 47. -/
def e47_2898 : Entry := ⟨((486,-315,402),(-27,-570,-414),(510,270,-405)),0,3,10⟩
/-- Rotation entry 2899 in the panel certificates modulo 47. -/
def e47_2899 : Entry := ⟨((-90,-405,570),(-678,-90,-171),(171,-570,-378)),0,3,15⟩
/-- Rotation entry 2900 in the panel certificates modulo 47. -/
def e47_2900 : Entry := ⟨((-90,405,570),(-678,90,-171),(-171,-570,378)),0,3,20⟩
/-- Rotation entry 2901 in the panel certificates modulo 47. -/
def e47_2901 : Entry := ⟨((405,-270,510),(402,-315,-486),(-414,-570,27)),0,3,23⟩
/-- Rotation entry 2902 in the panel certificates modulo 47. -/
def e47_2902 : Entry := ⟨((-594,-270,267),(-165,630,270),(342,-165,594)),0,3,28⟩
/-- Rotation entry 2903 in the panel certificates modulo 47. -/
def e47_2903 : Entry := ⟨((354,-90,603),(522,405,-246),(315,-570,-270)),0,3,31⟩
/-- Rotation entry 2904 in the panel certificates modulo 47. -/
def e47_2904 : Entry := ⟨((-315,-270,570),(-402,-405,-414),(486,-510,27)),0,3,35⟩
/-- Rotation entry 2905 in the panel certificates modulo 47. -/
def e47_2905 : Entry := ⟨((-510,-27,486),(-405,414,-402),(270,570,315)),0,6,26⟩
/-- Rotation entry 2906 in the panel certificates modulo 47. -/
def e47_2906 : Entry := ⟨((-405,-414,402),(270,-570,-315),(510,-27,486)),0,6,27⟩
/-- Rotation entry 2907 in the panel certificates modulo 47. -/
def e47_2907 : Entry := ⟨((127,200,664),(536,400,-223),(440,-545,80)),3,3,30⟩
/-- Rotation entry 2908 in the panel certificates modulo 47. -/
def e47_2908 : Entry := ⟨((545,-80,440),(304,575,-272),(-328,400,479)),3,3,45⟩
/-- Rotation entry 2909 in the panel certificates modulo 47. -/
def e47_2909 : Entry := ⟨((-505,220,440),(440,484,263),(220,-463,484)),3,6,41⟩
/-- Rotation entry 2910 in the panel certificates modulo 47. -/
def e47_2910 : Entry := ⟨((220,-140,655),(580,-305,-260),(335,620,20)),1,0,14⟩
/-- Rotation entry 2911 in the panel certificates modulo 47. -/
def e47_2911 : Entry := ⟨((-162,-165,666),(645,-270,90),(-234,-630,-213)),0,3,13⟩
/-- Rotation entry 2912 in the panel certificates modulo 47. -/
def e47_2912 : Entry := ⟨((-27,-510,486),(570,270,315),(-414,405,402)),0,3,43⟩
/-- Rotation entry 2913 in the panel certificates modulo 47. -/
def e47_2913 : Entry := ⟨((-213,234,630),(666,162,165),(-90,645,-270)),0,4,3⟩
/-- Rotation entry 2914 in the panel certificates modulo 47. -/
def e47_2914 : Entry := ⟨((-536,400,223),(-127,200,-664),(-440,-545,-80)),1,3,37⟩
/-- Rotation entry 2915 in the panel certificates modulo 47. -/
def e47_2915 : Entry := ⟨((244,-167,640),(433,556,-20),(-500,400,295)),1,4,42⟩
/-- Rotation entry 2916 in the panel certificates modulo 47. -/
def e47_2916 : Entry := ⟨((470,235,-470),(-517,94,-470),(94,-658,-235)),4,1,0⟩
/-- Rotation entry 2917 in the panel certificates modulo 47. -/
def e47_2917 : Entry := ⟨((270,-570,-315),(-630,-315,30),(165,-270,630)),0,0,27⟩
/-- Rotation entry 2918 in the panel certificates modulo 47. -/
def e47_2918 : Entry := ⟨((280,-520,-385),(460,455,-280),(455,-140,520)),4,0,17⟩
/-- Rotation entry 2919 in the panel certificates modulo 47. -/
def e47_2919 : Entry := ⟨((270,-645,90),(651,270,-18),(18,-90,-699)),0,3,4⟩
/-- Rotation entry 2920 in the panel certificates modulo 47. -/
def e47_2920 : Entry := ⟨((-510,-405,-270),(-459,270,462),(-162,510,-459)),0,3,9⟩
/-- Rotation entry 2921 in the panel certificates modulo 47. -/
def e47_2921 : Entry := ⟨((30,-630,-315),(-126,-315,618),(-693,30,-126)),0,3,30⟩
/-- Rotation entry 2922 in the panel certificates modulo 47. -/
def e47_2922 : Entry := ⟨((-315,-30,-630),(-558,-315,294),(294,-630,-117)),0,3,32⟩
/-- Rotation entry 2923 in the panel certificates modulo 47. -/
def e47_2923 : Entry := ⟨((-213,-90,-666),(234,645,-162),(-630,270,165)),0,3,34⟩
/-- Rotation entry 2924 in the panel certificates modulo 47. -/
def e47_2924 : Entry := ⟨((-117,-630,-294),(-630,-30,315),(294,-315,558)),0,3,46⟩
/-- Rotation entry 2925 in the panel certificates modulo 47. -/
def e47_2925 : Entry := ⟨((-405,246,-522),(-570,-270,315),(90,-603,-354)),0,5,29⟩
/-- Rotation entry 2926 in the panel certificates modulo 47. -/
def e47_2926 : Entry := ⟨((-270,-594,-267),(-630,165,270),(-165,342,-594)),0,5,37⟩
/-- Rotation entry 2927 in the panel certificates modulo 47. -/
def e47_2927 : Entry := ⟨((25,80,-700),(-28,700,79),(-704,-25,-28)),4,3,16⟩
/-- Rotation entry 2928 in the panel certificates modulo 47. -/
def e47_2928 : Entry := ⟨((705,0,0),(0,0,705),(0,705,0)),0,0,0⟩
/-- Rotation entry 2929 in the panel certificates modulo 47. -/
def e47_2929 : Entry := ⟨((470,235,470),(-470,470,235),(-235,-470,470)),3,0,0⟩
/-- Rotation entry 2930 in the panel certificates modulo 47. -/
def e47_2930 : Entry := ⟨((423,564,0),(-564,423,0),(0,0,-705)),0,1,0⟩
/-- Rotation entry 2931 in the panel certificates modulo 47. -/
def e47_2931 : Entry := ⟨((423,0,-564),(0,-705,0),(564,0,423)),0,3,0⟩
/-- Rotation entry 2932 in the panel certificates modulo 47. -/
def e47_2932 : Entry := ⟨((564,423,0),(0,0,-705),(423,-564,0)),0,4,0⟩
/-- Rotation entry 2933 in the panel certificates modulo 47. -/
def e47_2933 : Entry := ⟨((0,-423,564),(-705,0,0),(0,564,423)),0,6,0⟩
/-- Rotation entry 2934 in the panel certificates modulo 47. -/
def e47_2934 : Entry := ⟨((-94,235,658),(-470,470,-235),(517,470,-94)),4,2,0⟩
/-- Rotation entry 2935 in the panel certificates modulo 47. -/
def e47_2935 : Entry := ⟨((-270,90,645),(-510,405,-270),(405,570,90)),0,0,1⟩
/-- Rotation entry 2936 in the panel certificates modulo 47. -/
def e47_2936 : Entry := ⟨((510,-270,-405),(-270,-645,90),(405,-90,570)),0,0,5⟩
/-- Rotation entry 2937 in the panel certificates modulo 47. -/
def e47_2937 : Entry := ⟨((-405,270,510),(90,645,-270),(570,90,405)),0,0,6⟩
/-- Rotation entry 2938 in the panel certificates modulo 47. -/
def e47_2938 : Entry := ⟨((570,405,-90),(90,-270,-645),(405,-510,270)),0,0,7⟩
/-- Rotation entry 2939 in the panel certificates modulo 47. -/
def e47_2939 : Entry := ⟨((510,-270,405),(-405,90,570),(270,645,90)),0,0,11⟩
/-- Rotation entry 2940 in the panel certificates modulo 47. -/
def e47_2940 : Entry := ⟨((-90,-405,570),(-645,270,90),(270,510,405)),0,0,15⟩
/-- Rotation entry 2941 in the panel certificates modulo 47. -/
def e47_2941 : Entry := ⟨((645,-90,-270),(-270,-405,-510),(90,-570,405)),0,0,17⟩
/-- Rotation entry 2942 in the panel certificates modulo 47. -/
def e47_2942 : Entry := ⟨((90,-405,570),(-645,-270,-90),(-270,510,405)),0,0,18⟩
/-- Rotation entry 2943 in the panel certificates modulo 47. -/
def e47_2943 : Entry := ⟨((645,90,-270),(-270,405,-510),(-90,-570,-405)),0,0,19⟩
/-- Rotation entry 2944 in the panel certificates modulo 47. -/
def e47_2944 : Entry := ⟨((570,-90,405),(-405,-270,510),(-90,645,270)),0,0,22⟩
/-- Rotation entry 2945 in the panel certificates modulo 47. -/
def e47_2945 : Entry := ⟨((405,-270,510),(-570,-90,405),(90,645,270)),0,0,23⟩
/-- Rotation entry 2946 in the panel certificates modulo 47. -/
def e47_2946 : Entry := ⟨((570,405,90),(-90,270,-645),(405,-510,-270)),0,0,24⟩
/-- Rotation entry 2947 in the panel certificates modulo 47. -/
def e47_2947 : Entry := ⟨((165,630,270),(-270,315,-570),(630,-30,-315)),0,0,25⟩
/-- Rotation entry 2948 in the panel certificates modulo 47. -/
def e47_2948 : Entry := ⟨((270,570,315),(-630,315,-30),(165,270,-630)),0,0,26⟩
/-- Rotation entry 2949 in the panel certificates modulo 47. -/
def e47_2949 : Entry := ⟨((270,165,630),(315,-630,30),(-570,-270,315)),0,0,29⟩
/-- Rotation entry 2950 in the panel certificates modulo 47. -/
def e47_2950 : Entry := ⟨((630,270,165),(-315,570,270),(30,315,-630)),0,0,31⟩
/-- Rotation entry 2951 in the panel certificates modulo 47. -/
def e47_2951 : Entry := ⟨((165,630,-270),(270,-315,-570),(630,-30,315)),0,0,47⟩
/-- Rotation entry 2952 in the panel certificates modulo 47. -/
def e47_2952 : Entry := ⟨((80,-400,575),(-700,-25,80),(25,580,400)),1,0,4⟩
/-- Rotation entry 2953 in the panel certificates modulo 47. -/
def e47_2953 : Entry := ⟨((385,520,280),(-280,455,-460),(520,-140,-455)),1,0,8⟩
/-- Rotation entry 2954 in the panel certificates modulo 47. -/
def e47_2954 : Entry := ⟨((25,400,580),(-80,-575,400),(700,-80,25)),1,0,9⟩
/-- Rotation entry 2955 in the panel certificates modulo 47. -/
def e47_2955 : Entry := ⟨((640,295,-20),(-280,620,185),(95,-160,680)),1,0,13⟩
/-- Rotation entry 2956 in the panel certificates modulo 47. -/
def e47_2956 : Entry := ⟨((400,25,580),(-575,-80,400),(-80,700,25)),1,0,21⟩
/-- Rotation entry 2957 in the panel certificates modulo 47. -/
def e47_2957 : Entry := ⟨((655,-260,-20),(-220,-580,335),(140,305,620)),1,0,27⟩
/-- Rotation entry 2958 in the panel certificates modulo 47. -/
def e47_2958 : Entry := ⟨((280,640,-95),(-185,-20,-680),(620,-295,-160)),1,0,28⟩
/-- Rotation entry 2959 in the panel certificates modulo 47. -/
def e47_2959 : Entry := ⟨((580,220,-335),(-305,-140,-620),(260,-655,20)),1,0,36⟩
/-- Rotation entry 2960 in the panel certificates modulo 47. -/
def e47_2960 : Entry := ⟨((505,-440,220),(-440,-545,-80),(220,-80,-665)),1,0,37⟩
/-- Rotation entry 2961 in the panel certificates modulo 47. -/
def e47_2961 : Entry := ⟨((455,200,500),(-500,400,295),(200,545,-400)),1,0,42⟩
/-- Rotation entry 2962 in the panel certificates modulo 47. -/
def e47_2962 : Entry := ⟨((665,80,-220),(-80,-545,-440),(220,-440,505)),1,0,43⟩
/-- Rotation entry 2963 in the panel certificates modulo 47. -/
def e47_2963 : Entry := ⟨((18,-90,699),(-651,-270,-18),(270,-645,-90)),0,2,10⟩
/-- Rotation entry 2964 in the panel certificates modulo 47. -/
def e47_2964 : Entry := ⟨((645,270,-90),(-162,165,-666),(234,-630,-213)),0,2,20⟩
/-- Rotation entry 2965 in the panel certificates modulo 47. -/
def e47_2965 : Entry := ⟨((558,-315,294),(-294,-630,-117),(315,-30,-630)),0,2,33⟩
/-- Rotation entry 2966 in the panel certificates modulo 47. -/
def e47_2966 : Entry := ⟨((-267,-270,594),(-270,630,165),(594,165,342)),0,2,39⟩
/-- Rotation entry 2967 in the panel certificates modulo 47. -/
def e47_2967 : Entry := ⟨((162,645,-234),(165,-270,-630),(666,-90,213)),0,2,45⟩
/-- Rotation entry 2968 in the panel certificates modulo 47. -/
def e47_2968 : Entry := ⟨((508,-335,-356),(-400,-580,-25),(281,-220,608)),1,2,3⟩
/-- Rotation entry 2969 in the panel certificates modulo 47. -/
def e47_2969 : Entry := ⟨((440,80,545),(-272,-575,304),(479,-400,-328)),1,2,34⟩
/-- Rotation entry 2970 in the panel certificates modulo 47. -/
def e47_2970 : Entry := ⟨((356,-25,608),(-508,-400,281),(335,-580,-220)),1,2,40⟩
/-- Rotation entry 2971 in the panel certificates modulo 47. -/
def e47_2971 : Entry := ⟨((94,-658,-235),(-470,-235,470),(517,-94,470)),4,1,0⟩
/-- Rotation entry 2972 in the panel certificates modulo 47. -/
def e47_2972 : Entry := ⟨((405,270,510),(570,-90,-405),(90,-645,270)),0,0,3⟩
/-- Rotation entry 2973 in the panel certificates modulo 47. -/
def e47_2973 : Entry := ⟨((510,270,405),(405,90,-570),(270,-645,90)),0,0,4⟩
/-- Rotation entry 2974 in the panel certificates modulo 47. -/
def e47_2974 : Entry := ⟨((405,90,570),(510,270,-405),(270,-645,-90)),0,0,10⟩
/-- Rotation entry 2975 in the panel certificates modulo 47. -/
def e47_2975 : Entry := ⟨((30,-315,630),(315,570,270),(630,-270,-165)),0,0,34⟩
/-- Rotation entry 2976 in the panel certificates modulo 47. -/
def e47_2976 : Entry := ⟨((630,-165,270),(30,630,315),(315,270,-570)),0,0,35⟩
/-- Rotation entry 2977 in the panel certificates modulo 47. -/
def e47_2977 : Entry := ⟨((315,-570,270),(-30,-315,-630),(-630,-270,165)),0,0,41⟩
/-- Rotation entry 2978 in the panel certificates modulo 47. -/
def e47_2978 : Entry := ⟨((-315,-30,630),(270,630,165),(570,-315,270)),0,0,42⟩
/-- Rotation entry 2979 in the panel certificates modulo 47. -/
def e47_2979 : Entry := ⟨((315,-630,-30),(270,165,-630),(-570,-270,-315)),0,0,43⟩
/-- Rotation entry 2980 in the panel certificates modulo 47. -/
def e47_2980 : Entry := ⟨((460,-455,280),(-455,-140,520),(280,520,385)),1,0,16⟩
/-- Rotation entry 2981 in the panel certificates modulo 47. -/
def e47_2981 : Entry := ⟨((-160,-295,620),(-680,-20,-185),(-95,640,280)),1,0,32⟩
/-- Rotation entry 2982 in the panel certificates modulo 47. -/
def e47_2982 : Entry := ⟨((620,305,140),(-335,580,220),(-20,-260,655)),1,0,40⟩
/-- Rotation entry 2983 in the panel certificates modulo 47. -/
def e47_2983 : Entry := ⟨((655,-20,-260),(-220,335,-580),(-140,-620,-305)),1,0,47⟩
/-- Rotation entry 2984 in the panel certificates modulo 47. -/
def e47_2984 : Entry := ⟨((580,260,305),(-220,655,-140),(-335,20,620)),4,0,13⟩
/-- Rotation entry 2985 in the panel certificates modulo 47. -/
def e47_2985 : Entry := ⟨((280,-640,95),(-620,-295,-160),(-185,20,680)),4,0,25⟩
/-- Rotation entry 2986 in the panel certificates modulo 47. -/
def e47_2986 : Entry := ⟨((665,220,-80),(-220,505,-440),(80,-440,-545)),4,0,32⟩
/-- Rotation entry 2987 in the panel certificates modulo 47. -/
def e47_2987 : Entry := ⟨((455,-500,-200),(200,400,-545),(500,295,400)),4,0,36⟩
/-- Rotation entry 2988 in the panel certificates modulo 47. -/
def e47_2988 : Entry := ⟨((295,-160,620),(-20,680,185),(640,95,-280)),4,0,40⟩
/-- Rotation entry 2989 in the panel certificates modulo 47. -/
def e47_2989 : Entry := ⟨((-80,-220,665),(-440,-505,-220),(-545,440,80)),4,0,47⟩
/-- Rotation entry 2990 in the panel certificates modulo 47. -/
def e47_2990 : Entry := ⟨((-90,405,570),(354,522,-315),(603,-246,270)),0,1,20⟩
/-- Rotation entry 2991 in the panel certificates modulo 47. -/
def e47_2991 : Entry := ⟨((603,354,-90),(246,-522,-405),(270,-315,570)),0,1,25⟩
/-- Rotation entry 2992 in the panel certificates modulo 47. -/
def e47_2992 : Entry := ⟨((246,-270,603),(-405,-570,-90),(-522,315,354)),0,2,1⟩
/-- Rotation entry 2993 in the panel certificates modulo 47. -/
def e47_2993 : Entry := ⟨((354,315,522),(-603,270,246),(90,570,-405)),0,2,16⟩
/-- Rotation entry 2994 in the panel certificates modulo 47. -/
def e47_2994 : Entry := ⟨((-165,-270,630),(-666,-90,-213),(162,-645,-234)),0,2,26⟩
/-- Rotation entry 2995 in the panel certificates modulo 47. -/
def e47_2995 : Entry := ⟨((165,-666,162),(-630,-213,-234),(-270,90,645)),0,5,1⟩
/-- Rotation entry 2996 in the panel certificates modulo 47. -/
def e47_2996 : Entry := ⟨((405,-570,90),(570,378,-171),(90,171,678)),0,5,9⟩
/-- Rotation entry 2997 in the panel certificates modulo 47. -/
def e47_2997 : Entry := ⟨((405,570,-90),(90,-171,-678),(570,-378,171)),0,5,12⟩
/-- Rotation entry 2998 in the panel certificates modulo 47. -/
def e47_2998 : Entry := ⟨((645,270,-90),(-270,651,18),(90,18,699)),0,5,20⟩
/-- Rotation entry 2999 in the panel certificates modulo 47. -/
def e47_2999 : Entry := ⟨((630,-315,30),(315,618,-126),(-30,-126,-693)),0,5,26⟩
/-- Rotation entry 3000 in the panel certificates modulo 47. -/
def e47_3000 : Entry := ⟨((165,-342,594),(270,594,267),(-630,165,270)),0,5,37⟩
/-- Rotation entry 3001 in the panel certificates modulo 47. -/
def e47_3001 : Entry := ⟨((405,414,402),(-270,570,-315),(510,-27,-486)),0,5,45⟩
/-- Rotation entry 3002 in the panel certificates modulo 47. -/
def e47_3002 : Entry := ⟨((400,-545,-200),(-223,80,-664),(536,440,-127)),1,2,25⟩
/-- Rotation entry 3003 in the panel certificates modulo 47. -/
def e47_3003 : Entry := ⟨((536,-260,-377),(377,580,136),(260,-305,580)),4,2,9⟩
/-- Rotation entry 3004 in the panel certificates modulo 47. -/
def e47_3004 : Entry := ⟨((79,-700,-28),(28,-25,704),(700,80,-25)),4,2,12⟩
/-- Rotation entry 3005 in the panel certificates modulo 47. -/
def e47_3005 : Entry := ⟨((-235,470,470),(94,517,-470),(658,94,235)),1,1,0⟩
/-- Rotation entry 3006 in the panel certificates modulo 47. -/
def e47_3006 : Entry := ⟨((315,-270,-570),(30,-630,315),(630,165,270)),0,0,44⟩
/-- Rotation entry 3007 in the panel certificates modulo 47. -/
def e47_3007 : Entry := ⟨((680,-185,-20),(-95,-280,-640),(-160,-620,295)),4,0,43⟩
/-- Rotation entry 3008 in the panel certificates modulo 47. -/
def e47_3008 : Entry := ⟨((90,-645,270),(18,-270,-651),(699,90,-18)),0,2,3⟩
/-- Rotation entry 3009 in the panel certificates modulo 47. -/
def e47_3009 : Entry := ⟨((165,-342,594),(-270,-594,-267),(-630,165,270)),0,5,37⟩
/-- Rotation entry 3010 in the panel certificates modulo 47. -/
def e47_3010 : Entry := ⟨((484,-500,-113),(-487,-400,-316),(160,295,-620)),1,2,32⟩
/-- Rotation entry 3011 in the panel certificates modulo 47. -/
def e47_3011 : Entry := ⟨((580,-400,-25),(-220,-281,-608),(-335,-508,356)),4,5,16⟩
/-- Rotation entry 3012 in the panel certificates modulo 47. -/
def e47_3012 : Entry := ⟨((235,-470,-470),(94,-470,517),(658,235,94)),1,2,0⟩
/-- Rotation entry 3013 in the panel certificates modulo 47. -/
def e47_3013 : Entry := ⟨((470,470,-235),(-235,-94,-658),(470,-517,-94)),1,6,0⟩
/-- Rotation entry 3014 in the panel certificates modulo 47. -/
def e47_3014 : Entry := ⟨((270,-570,-315),(165,-270,630),(630,315,-30)),0,0,27⟩
/-- Rotation entry 3015 in the panel certificates modulo 47. -/
def e47_3015 : Entry := ⟨((305,-260,580),(140,655,220),(620,-20,-335)),4,0,2⟩
/-- Rotation entry 3016 in the panel certificates modulo 47. -/
def e47_3016 : Entry := ⟨((655,140,-220),(-20,620,335),(-260,305,-580)),4,0,9⟩
/-- Rotation entry 3017 in the panel certificates modulo 47. -/
def e47_3017 : Entry := ⟨((260,-20,655),(-305,620,140),(580,335,-220)),4,0,42⟩
/-- Rotation entry 3018 in the panel certificates modulo 47. -/
def e47_3018 : Entry := ⟨((522,-315,-354),(-405,-570,-90),(-246,270,-603)),0,2,1⟩
/-- Rotation entry 3019 in the panel certificates modulo 47. -/
def e47_3019 : Entry := ⟨((162,165,666),(234,630,-213),(645,-270,-90)),0,2,15⟩
/-- Rotation entry 3020 in the panel certificates modulo 47. -/
def e47_3020 : Entry := ⟨((510,-162,459),(-405,-510,270),(270,-459,-462)),0,5,2⟩
/-- Rotation entry 3021 in the panel certificates modulo 47. -/
def e47_3021 : Entry := ⟨((270,510,405),(-315,486,-402),(570,27,-414)),0,5,15⟩
/-- Rotation entry 3022 in the panel certificates modulo 47. -/
def e47_3022 : Entry := ⟨((270,18,-651),(90,-699,18),(645,90,270)),0,5,16⟩
/-- Rotation entry 3023 in the panel certificates modulo 47. -/
def e47_3023 : Entry := ⟨((405,570,90),(-90,171,-678),(570,-378,-171)),0,6,1⟩
/-- Rotation entry 3024 in the panel certificates modulo 47. -/
def e47_3024 : Entry := ⟨((315,-354,522),(-270,-603,-246),(-570,90,405)),0,6,3⟩
/-- Rotation entry 3025 in the panel certificates modulo 47. -/
def e47_3025 : Entry := ⟨((570,414,-27),(-270,405,510),(-315,402,-486)),0,6,16⟩
/-- Rotation entry 3026 in the panel certificates modulo 47. -/
def e47_3026 : Entry := ⟨((570,-27,-414),(-315,-486,-402),(-270,510,-405)),0,6,20⟩
/-- Rotation entry 3027 in the panel certificates modulo 47. -/
def e47_3027 : Entry := ⟨((315,-618,-126),(-630,-315,-30),(30,-126,693)),0,6,45⟩
/-- Rotation entry 3028 in the panel certificates modulo 47. -/
def e47_3028 : Entry := ⟨((400,-577,-64),(-200,-64,-673),(-545,-400,200)),4,6,37⟩
/-- Rotation entry 3029 in the panel certificates modulo 47. -/
def e47_3029 : Entry := ⟨((90,-570,-405),(-270,-405,510),(645,-90,270)),0,0,14⟩
/-- Rotation entry 3030 in the panel certificates modulo 47. -/
def e47_3030 : Entry := ⟨((570,-270,315),(-270,165,630),(315,630,-30)),0,0,36⟩
/-- Rotation entry 3031 in the panel certificates modulo 47. -/
def e47_3031 : Entry := ⟨((315,-30,630),(570,315,-270),(270,-630,-165)),0,0,39⟩
/-- Rotation entry 3032 in the panel certificates modulo 47. -/
def e47_3032 : Entry := ⟨((455,-280,-460),(520,385,280),(140,-520,455)),1,0,2⟩
/-- Rotation entry 3033 in the panel certificates modulo 47. -/
def e47_3033 : Entry := ⟨((-220,-335,580),(140,-620,-305),(655,20,260)),4,0,46⟩
/-- Rotation entry 3034 in the panel certificates modulo 47. -/
def e47_3034 : Entry := ⟨((378,-171,570),(-570,90,405),(171,678,90)),0,1,3⟩
/-- Rotation entry 3035 in the panel certificates modulo 47. -/
def e47_3035 : Entry := ⟨((414,402,405),(27,486,-510),(-570,315,270)),0,1,32⟩
/-- Rotation entry 3036 in the panel certificates modulo 47. -/
def e47_3036 : Entry := ⟨((270,-165,630),(-594,-342,165),(267,-594,-270)),0,1,38⟩
/-- Rotation entry 3037 in the panel certificates modulo 47. -/
def e47_3037 : Entry := ⟨((666,90,213),(-165,-270,630),(-162,645,234)),0,2,26⟩
/-- Rotation entry 3038 in the panel certificates modulo 47. -/
def e47_3038 : Entry := ⟨((315,618,-126),(30,126,693),(630,-315,30)),0,5,26⟩
/-- Rotation entry 3039 in the panel certificates modulo 47. -/
def e47_3039 : Entry := ⟨((510,486,-27),(-270,315,570),(405,-402,414)),0,5,47⟩
/-- Rotation entry 3040 in the panel certificates modulo 47. -/
def e47_3040 : Entry := ⟨((497,460,196),(-500,455,200),(4,-280,647)),4,2,45⟩
/-- Rotation entry 3041 in the panel certificates modulo 47. -/
def e47_3041 : Entry := ⟨((517,-470,94),(-94,-235,-658),(-470,-470,235)),1,3,0⟩
/-- Rotation entry 3042 in the panel certificates modulo 47. -/
def e47_3042 : Entry := ⟨((658,-235,-94),(-235,-470,-470),(-94,-470,517)),4,3,0⟩
/-- Rotation entry 3043 in the panel certificates modulo 47. -/
def e47_3043 : Entry := ⟨((-270,-645,90),(510,-270,-405),(405,-90,570)),0,0,5⟩
/-- Rotation entry 3044 in the panel certificates modulo 47. -/
def e47_3044 : Entry := ⟨((-270,-630,165),(-570,315,270),(315,30,630)),0,0,32⟩
/-- Rotation entry 3045 in the panel certificates modulo 47. -/
def e47_3045 : Entry := ⟨((315,270,570),(630,-165,-270),(-30,-630,315)),0,0,37⟩
/-- Rotation entry 3046 in the panel certificates modulo 47. -/
def e47_3046 : Entry := ⟨((-80,-575,400),(-700,80,-25),(25,400,580)),1,0,9⟩
/-- Rotation entry 3047 in the panel certificates modulo 47. -/
def e47_3047 : Entry := ⟨((545,-400,200),(400,295,-500),(200,500,455)),1,0,44⟩
/-- Rotation entry 3048 in the panel certificates modulo 47. -/
def e47_3048 : Entry := ⟨((80,-575,400),(-25,400,580),(-700,-80,25)),4,0,12⟩
/-- Rotation entry 3049 in the panel certificates modulo 47. -/
def e47_3049 : Entry := ⟨((640,-295,20),(280,620,185),(-95,-160,680)),4,0,20⟩
/-- Rotation entry 3050 in the panel certificates modulo 47. -/
def e47_3050 : Entry := ⟨((440,-545,-80),(505,440,-220),(220,80,665)),4,0,44⟩
/-- Rotation entry 3051 in the panel certificates modulo 47. -/
def e47_3051 : Entry := ⟨((-90,-570,405),(-678,171,90),(171,378,570)),0,1,16⟩
/-- Rotation entry 3052 in the panel certificates modulo 47. -/
def e47_3052 : Entry := ⟨((603,-270,-246),(354,315,522),(-90,-570,405)),0,2,16⟩
/-- Rotation entry 3053 in the panel certificates modulo 47. -/
def e47_3053 : Entry := ⟨((315,-270,570),(486,510,-27),(-402,405,414)),0,2,30⟩
/-- Rotation entry 3054 in the panel certificates modulo 47. -/
def e47_3054 : Entry := ⟨((570,-270,-315),(414,405,402),(27,-510,486)),0,2,38⟩
/-- Rotation entry 3055 in the panel certificates modulo 47. -/
def e47_3055 : Entry := ⟨((30,-630,-315),(-315,-294,558),(630,-117,294)),0,5,30⟩
/-- Rotation entry 3056 in the panel certificates modulo 47. -/
def e47_3056 : Entry := ⟨((136,-377,580),(-377,-536,-260),(-580,260,305)),1,1,20⟩
/-- Rotation entry 3057 in the panel certificates modulo 47. -/
def e47_3057 : Entry := ⟨((-356,-608,25),(-335,220,580),(508,-281,400)),1,1,30⟩
/-- Rotation entry 3058 in the panel certificates modulo 47. -/
def e47_3058 : Entry := ⟨((640,-161,-248),(-280,-520,-385),(95,-448,536)),1,5,16⟩
/-- Rotation entry 3059 in the panel certificates modulo 47. -/
def e47_3059 : Entry := ⟨((-185,-328,596),(-680,71,-172),(20,-620,-335)),4,5,9⟩
/-- Rotation entry 3060 in the panel certificates modulo 47. -/
def e47_3060 : Entry := ⟨((0,0,705),(705,0,0),(0,-705,0)),0,0,0⟩
/-- Rotation entry 3061 in the panel certificates modulo 47. -/
def e47_3061 : Entry := ⟨((-470,-235,-470),(235,470,-470),(-470,470,235)),3,0,0⟩
/-- Rotation entry 3062 in the panel certificates modulo 47. -/
def e47_3062 : Entry := ⟨((-705,0,0),(0,-423,564),(0,-564,-423)),0,6,0⟩
/-- Rotation entry 3063 in the panel certificates modulo 47. -/
def e47_3063 : Entry := ⟨((-235,470,470),(-94,-517,470),(658,94,235)),1,1,0⟩
/-- Rotation entry 3064 in the panel certificates modulo 47. -/
def e47_3064 : Entry := ⟨((-517,-94,470),(470,-235,470),(-94,-658,-235)),1,4,0⟩
/-- Rotation entry 3065 in the panel certificates modulo 47. -/
def e47_3065 : Entry := ⟨((-470,-235,470),(94,-658,-235),(-517,94,-470)),4,1,0⟩
/-- Rotation entry 3066 in the panel certificates modulo 47. -/
def e47_3066 : Entry := ⟨((-235,658,94),(470,235,-470),(470,94,517)),4,5,0⟩
/-- Rotation entry 3067 in the panel certificates modulo 47. -/
def e47_3067 : Entry := ⟨((-570,405,-90),(-90,-270,-645),(405,510,-270)),0,0,2⟩
/-- Rotation entry 3068 in the panel certificates modulo 47. -/
def e47_3068 : Entry := ⟨((-405,570,90),(510,405,-270),(270,90,645)),0,0,8⟩
/-- Rotation entry 3069 in the panel certificates modulo 47. -/
def e47_3069 : Entry := ⟨((-270,-90,645),(-510,-405,-270),(-405,570,-90)),0,0,9⟩
/-- Rotation entry 3070 in the panel certificates modulo 47. -/
def e47_3070 : Entry := ⟨((-405,90,570),(510,-270,405),(-270,-645,-90)),0,0,11⟩
/-- Rotation entry 3071 in the panel certificates modulo 47. -/
def e47_3071 : Entry := ⟨((-645,270,-90),(-90,-405,-570),(270,510,-405)),0,0,13⟩
/-- Rotation entry 3072 in the panel certificates modulo 47. -/
def e47_3072 : Entry := ⟨((-645,270,90),(-90,-405,570),(-270,-510,-405)),0,0,15⟩
/-- Rotation entry 3073 in the panel certificates modulo 47. -/
def e47_3073 : Entry := ⟨((-645,-90,-270),(90,570,-405),(-270,405,510)),0,0,16⟩
/-- Rotation entry 3074 in the panel certificates modulo 47. -/
def e47_3074 : Entry := ⟨((-270,405,-510),(645,90,-270),(90,570,405)),0,0,19⟩
/-- Rotation entry 3075 in the panel certificates modulo 47. -/
def e47_3075 : Entry := ⟨((-570,-90,405),(405,-270,510),(-90,-645,-270)),0,0,23⟩
/-- Rotation entry 3076 in the panel certificates modulo 47. -/
def e47_3076 : Entry := ⟨((-90,270,-645),(570,405,90),(-405,510,270)),0,0,24⟩
/-- Rotation entry 3077 in the panel certificates modulo 47. -/
def e47_3077 : Entry := ⟨((-270,315,-570),(165,630,270),(-630,30,315)),0,0,25⟩
/-- Rotation entry 3078 in the panel certificates modulo 47. -/
def e47_3078 : Entry := ⟨((-315,570,270),(630,270,165),(-30,-315,630)),0,0,31⟩
/-- Rotation entry 3079 in the panel certificates modulo 47. -/
def e47_3079 : Entry := ⟨((-570,315,270),(-270,-630,165),(-315,-30,-630)),0,0,32⟩
/-- Rotation entry 3080 in the panel certificates modulo 47. -/
def e47_3080 : Entry := ⟨((315,570,270),(30,-315,630),(-630,270,165)),0,0,34⟩
/-- Rotation entry 3081 in the panel certificates modulo 47. -/
def e47_3081 : Entry := ⟨((30,630,315),(630,-165,270),(-315,-270,570)),0,0,35⟩
/-- Rotation entry 3082 in the panel certificates modulo 47. -/
def e47_3082 : Entry := ⟨((-270,165,630),(570,-270,315),(-315,-630,30)),0,0,36⟩
/-- Rotation entry 3083 in the panel certificates modulo 47. -/
def e47_3083 : Entry := ⟨((-630,315,30),(-165,-270,-630),(270,570,-315)),0,0,48⟩
/-- Rotation entry 3084 in the panel certificates modulo 47. -/
def e47_3084 : Entry := ⟨((-620,-20,-335),(140,-655,-220),(-305,-260,580)),1,0,7⟩
/-- Rotation entry 3085 in the panel certificates modulo 47. -/
def e47_3085 : Entry := ⟨((-655,140,-220),(-20,-620,-335),(260,305,-580)),1,0,12⟩
/-- Rotation entry 3086 in the panel certificates modulo 47. -/
def e47_3086 : Entry := ⟨((-580,305,260),(220,-140,655),(335,620,20)),1,0,14⟩
/-- Rotation entry 3087 in the panel certificates modulo 47. -/
def e47_3087 : Entry := ⟨((-20,655,-260),(335,-220,-580),(-620,-140,-305)),1,0,30⟩
/-- Rotation entry 3088 in the panel certificates modulo 47. -/
def e47_3088 : Entry := ⟨((-455,-200,-500),(-200,-545,400),(-500,400,295)),1,0,42⟩
/-- Rotation entry 3089 in the panel certificates modulo 47. -/
def e47_3089 : Entry := ⟨((-440,505,220),(545,440,80),(-80,220,-665)),1,0,46⟩
/-- Rotation entry 3090 in the panel certificates modulo 47. -/
def e47_3090 : Entry := ⟨((-700,-80,25),(25,-400,-580),(-80,575,-400)),4,0,12⟩
/-- Rotation entry 3091 in the panel certificates modulo 47. -/
def e47_3091 : Entry := ⟨((-95,680,-160),(640,20,-295),(280,185,620)),4,0,14⟩
/-- Rotation entry 3092 in the panel certificates modulo 47. -/
def e47_3092 : Entry := ⟨((-280,520,385),(455,-140,520),(-460,-455,280)),4,0,17⟩
/-- Rotation entry 3093 in the panel certificates modulo 47. -/
def e47_3093 : Entry := ⟨((-580,220,-335),(305,-140,-620),(260,655,-20)),4,0,29⟩
/-- Rotation entry 3094 in the panel certificates modulo 47. -/
def e47_3094 : Entry := ⟨((-305,620,140),(260,-20,655),(-580,-335,220)),4,0,42⟩
/-- Rotation entry 3095 in the panel certificates modulo 47. -/
def e47_3095 : Entry := ⟨((-440,545,80),(505,440,-220),(220,80,665)),4,0,44⟩
/-- Rotation entry 3096 in the panel certificates modulo 47. -/
def e47_3096 : Entry := ⟨((-402,315,-486),(-414,-570,-27),(-405,270,510)),0,2,6⟩
/-- Rotation entry 3097 in the panel certificates modulo 47. -/
def e47_3097 : Entry := ⟨((-570,-405,90),(-171,90,-678),(-378,570,171)),0,2,7⟩
/-- Rotation entry 3098 in the panel certificates modulo 47. -/
def e47_3098 : Entry := ⟨((-234,630,213),(162,-165,666),(645,270,-90)),0,2,20⟩
/-- Rotation entry 3099 in the panel certificates modulo 47. -/
def e47_3099 : Entry := ⟨((-414,405,-402),(570,270,-315),(-27,-510,-486)),0,2,29⟩
/-- Rotation entry 3100 in the panel certificates modulo 47. -/
def e47_3100 : Entry := ⟨((-402,-405,414),(315,270,570),(-486,510,27)),0,2,37⟩
/-- Rotation entry 3101 in the panel certificates modulo 47. -/
def e47_3101 : Entry := ⟨((-165,270,630),(162,645,-234),(-666,90,-213)),0,2,45⟩
/-- Rotation entry 3102 in the panel certificates modulo 47. -/
def e47_3102 : Entry := ⟨((-342,165,594),(594,270,267),(165,-630,270)),0,2,46⟩
/-- Rotation entry 3103 in the panel certificates modulo 47. -/
def e47_3103 : Entry := ⟨((-570,-90,-405),(171,-678,-90),(-378,-171,570)),0,4,6⟩
/-- Rotation entry 3104 in the panel certificates modulo 47. -/
def e47_3104 : Entry := ⟨((-459,462,-270),(510,270,-405),(-162,-459,-510)),0,4,10⟩
/-- Rotation entry 3105 in the panel certificates modulo 47. -/
def e47_3105 : Entry := ⟨((-459,162,510),(462,459,270),(270,-510,405)),0,4,20⟩
/-- Rotation entry 3106 in the panel certificates modulo 47. -/
def e47_3106 : Entry := ⟨((-630,165,270),(234,-162,645),(-213,-666,-90)),0,4,37⟩
/-- Rotation entry 3107 in the panel certificates modulo 47. -/
def e47_3107 : Entry := ⟨((-294,117,630),(-315,-630,-30),(-558,294,-315)),0,4,38⟩
/-- Rotation entry 3108 in the panel certificates modulo 47. -/
def e47_3108 : Entry := ⟨((-594,342,-165),(-267,-594,-270),(270,165,-630)),0,4,43⟩
/-- Rotation entry 3109 in the panel certificates modulo 47. -/
def e47_3109 : Entry := ⟨((-165,270,630),(-342,-594,165),(-594,267,-270)),0,4,45⟩
/-- Rotation entry 3110 in the panel certificates modulo 47. -/
def e47_3110 : Entry := ⟨((-165,162,666),(630,-234,213),(-270,-645,90)),0,5,5⟩
/-- Rotation entry 3111 in the panel certificates modulo 47. -/
def e47_3111 : Entry := ⟨((-270,462,-459),(405,-270,-510),(510,459,162)),0,5,6⟩
/-- Rotation entry 3112 in the panel certificates modulo 47. -/
def e47_3112 : Entry := ⟨((-270,651,18),(645,270,-90),(-90,-18,-699)),0,5,20⟩
/-- Rotation entry 3113 in the panel certificates modulo 47. -/
def e47_3113 : Entry := ⟨((-90,603,354),(570,270,-315),(405,-246,522)),0,5,29⟩
/-- Rotation entry 3114 in the panel certificates modulo 47. -/
def e47_3114 : Entry := ⟨((-645,-234,-162),(-90,-213,666),(-270,630,165)),0,5,39⟩
/-- Rotation entry 3115 in the panel certificates modulo 47. -/
def e47_3115 : Entry := ⟨((-270,-165,630),(90,666,213),(-645,162,-234)),0,5,43⟩
/-- Rotation entry 3116 in the panel certificates modulo 47. -/
def e47_3116 : Entry := ⟨((-630,-165,-270),(165,342,-594),(-270,594,267)),0,5,44⟩
/-- Rotation entry 3117 in the panel certificates modulo 47. -/
def e47_3117 : Entry := ⟨((-270,570,-315),(405,414,402),(-510,27,486)),0,5,45⟩
/-- Rotation entry 3118 in the panel certificates modulo 47. -/
def e47_3118 : Entry := ⟨((-270,315,570),(510,486,-27),(405,-402,414)),0,5,47⟩
/-- Rotation entry 3119 in the panel certificates modulo 47. -/
def e47_3119 : Entry := ⟨((-536,385,-248),(95,-280,-640),(448,520,-161)),1,2,38⟩
/-- Rotation entry 3120 in the panel certificates modulo 47. -/
def e47_3120 : Entry := ⟨((-400,-295,500),(556,-20,433),(-167,640,244)),1,2,44⟩
/-- Rotation entry 3121 in the panel certificates modulo 47. -/
def e47_3121 : Entry := ⟨((-140,679,-128),(220,-80,-665),(655,172,196)),1,5,37⟩
/-- Rotation entry 3122 in the panel certificates modulo 47. -/
def e47_3122 : Entry := ⟨((-640,224,-193),(-280,-607,224),(95,-280,-640)),1,5,38⟩
/-- Rotation entry 3123 in the panel certificates modulo 47. -/
def e47_3123 : Entry := ⟨((-665,80,-220),(224,25,-668),(68,700,49)),4,2,38⟩
/-- Rotation entry 3124 in the panel certificates modulo 47. -/
def e47_3124 : Entry := ⟨((-140,620,305),(217,-256,620),(656,217,-140)),4,4,46⟩
/-- Rotation entry 3125 in the panel certificates modulo 47. -/
def e47_3125 : Entry := ⟨((-564,423,0),(423,564,0),(0,0,705)),0,1,0⟩
/-- Rotation entry 3126 in the panel certificates modulo 47. -/
def e47_3126 : Entry := ⟨((0,0,-705),(564,423,0),(-423,564,0)),0,4,0⟩
/-- Rotation entry 3127 in the panel certificates modulo 47. -/
def e47_3127 : Entry := ⟨((-510,405,-270),(-270,90,645),(-405,-570,-90)),0,0,1⟩
/-- Rotation entry 3128 in the panel certificates modulo 47. -/
def e47_3128 : Entry := ⟨((-90,-270,-645),(-570,405,-90),(-405,-510,270)),0,0,2⟩
/-- Rotation entry 3129 in the panel certificates modulo 47. -/
def e47_3129 : Entry := ⟨((-270,-645,90),(510,-270,-405),(-405,90,-570)),0,0,5⟩
/-- Rotation entry 3130 in the panel certificates modulo 47. -/
def e47_3130 : Entry := ⟨((90,-270,-645),(570,405,-90),(-405,510,-270)),0,0,7⟩
/-- Rotation entry 3131 in the panel certificates modulo 47. -/
def e47_3131 : Entry := ⟨((-510,-405,-270),(-270,-90,645),(405,-570,90)),0,0,9⟩
/-- Rotation entry 3132 in the panel certificates modulo 47. -/
def e47_3132 : Entry := ⟨((-270,-405,-510),(645,-90,-270),(-90,570,-405)),0,0,17⟩
/-- Rotation entry 3133 in the panel certificates modulo 47. -/
def e47_3133 : Entry := ⟨((-645,-270,-90),(90,-405,570),(270,-510,-405)),0,0,18⟩
/-- Rotation entry 3134 in the panel certificates modulo 47. -/
def e47_3134 : Entry := ⟨((-405,-270,510),(570,-90,405),(90,-645,-270)),0,0,22⟩
/-- Rotation entry 3135 in the panel certificates modulo 47. -/
def e47_3135 : Entry := ⟨((-570,-315,-270),(270,-630,165),(315,-30,-630)),0,0,33⟩
/-- Rotation entry 3136 in the panel certificates modulo 47. -/
def e47_3136 : Entry := ⟨((30,-630,315),(315,-270,-570),(-630,-165,-270)),0,0,44⟩
/-- Rotation entry 3137 in the panel certificates modulo 47. -/
def e47_3137 : Entry := ⟨((270,-315,-570),(165,630,-270),(-630,30,-315)),0,0,47⟩
/-- Rotation entry 3138 in the panel certificates modulo 47. -/
def e47_3138 : Entry := ⟨((-700,-25,80),(80,-400,575),(-25,-580,-400)),1,0,4⟩
/-- Rotation entry 3139 in the panel certificates modulo 47. -/
def e47_3139 : Entry := ⟨((-185,280,-620),(680,95,-160),(20,-640,-295)),1,0,6⟩
/-- Rotation entry 3140 in the panel certificates modulo 47. -/
def e47_3140 : Entry := ⟨((280,-185,-620),(95,680,-160),(-640,20,-295)),1,0,19⟩
/-- Rotation entry 3141 in the panel certificates modulo 47. -/
def e47_3141 : Entry := ⟨((-140,-305,-620),(220,580,-335),(655,-260,-20)),1,0,27⟩
/-- Rotation entry 3142 in the panel certificates modulo 47. -/
def e47_3142 : Entry := ⟨((-185,-20,-680),(280,640,-95),(-620,295,160)),1,0,28⟩
/-- Rotation entry 3143 in the panel certificates modulo 47. -/
def e47_3143 : Entry := ⟨((-440,-80,-545),(220,-665,-80),(505,220,-440)),1,0,34⟩
/-- Rotation entry 3144 in the panel certificates modulo 47. -/
def e47_3144 : Entry := ⟨((-500,400,295),(455,200,500),(-200,-545,400)),1,0,42⟩
/-- Rotation entry 3145 in the panel certificates modulo 47. -/
def e47_3145 : Entry := ⟨((-80,-545,-440),(665,80,-220),(-220,440,-505)),1,0,43⟩
/-- Rotation entry 3146 in the panel certificates modulo 47. -/
def e47_3146 : Entry := ⟨((-545,-440,-80),(-440,505,220),(80,-220,665)),1,0,46⟩
/-- Rotation entry 3147 in the panel certificates modulo 47. -/
def e47_3147 : Entry := ⟨((-455,460,-280),(140,455,520),(-520,-280,385)),2,0,6⟩
/-- Rotation entry 3148 in the panel certificates modulo 47. -/
def e47_3148 : Entry := ⟨((-460,455,280),(-280,-520,385),(-455,-140,-520)),2,0,19⟩
/-- Rotation entry 3149 in the panel certificates modulo 47. -/
def e47_3149 : Entry := ⟨((-185,-680,20),(620,-160,295),(280,-95,-640)),2,0,27⟩
/-- Rotation entry 3150 in the panel certificates modulo 47. -/
def e47_3150 : Entry := ⟨((-20,-260,-655),(-335,580,-220),(-620,-305,140)),2,0,34⟩
/-- Rotation entry 3151 in the panel certificates modulo 47. -/
def e47_3151 : Entry := ⟨((-455,-500,200),(-200,400,545),(500,-295,400)),2,0,43⟩
/-- Rotation entry 3152 in the panel certificates modulo 47. -/
def e47_3152 : Entry := ⟨((-620,295,-160),(280,640,95),(-185,-20,680)),2,0,46⟩
/-- Rotation entry 3153 in the panel certificates modulo 47. -/
def e47_3153 : Entry := ⟨((-162,165,-666),(645,270,-90),(-234,630,213)),0,2,20⟩
/-- Rotation entry 3154 in the panel certificates modulo 47. -/
def e47_3154 : Entry := ⟨((-213,-630,-234),(666,-165,-162),(-90,270,-645)),0,2,24⟩
/-- Rotation entry 3155 in the panel certificates modulo 47. -/
def e47_3155 : Entry := ⟨((-213,90,666),(234,-645,162),(-630,-270,-165)),0,2,31⟩
/-- Rotation entry 3156 in the panel certificates modulo 47. -/
def e47_3156 : Entry := ⟨((-630,270,-165),(213,90,-666),(-234,-645,-162)),0,2,40⟩
/-- Rotation entry 3157 in the panel certificates modulo 47. -/
def e47_3157 : Entry := ⟨((-315,-30,630),(-294,630,-117),(-558,-315,-294)),0,2,42⟩
/-- Rotation entry 3158 in the panel certificates modulo 47. -/
def e47_3158 : Entry := ⟨((165,-270,-630),(162,645,-234),(-666,90,-213)),0,2,45⟩
/-- Rotation entry 3159 in the panel certificates modulo 47. -/
def e47_3159 : Entry := ⟨((-645,270,-90),(90,-18,-699),(-270,-651,-18)),0,5,13⟩
/-- Rotation entry 3160 in the panel certificates modulo 47. -/
def e47_3160 : Entry := ⟨((-315,-558,-294),(630,-294,-117),(-30,-315,630)),0,5,31⟩
/-- Rotation entry 3161 in the panel certificates modulo 47. -/
def e47_3161 : Entry := ⟨((-165,-594,-342),(630,-270,165),(270,267,-594)),0,5,40⟩
/-- Rotation entry 3162 in the panel certificates modulo 47. -/
def e47_3162 : Entry := ⟨((-400,-409,-412),(580,-260,-305),(-25,512,-484)),1,5,20⟩
/-- Rotation entry 3163 in the panel certificates modulo 47. -/
def e47_3163 : Entry := ⟨((-570,270,315),(315,630,30),(270,-165,630)),0,0,38⟩
/-- Rotation entry 3164 in the panel certificates modulo 47. -/
def e47_3164 : Entry := ⟨((-220,-580,335),(655,-260,-20),(-140,-305,-620)),1,0,27⟩
/-- Rotation entry 3165 in the panel certificates modulo 47. -/
def e47_3165 : Entry := ⟨((-545,-200,400),(-200,-455,-500),(-400,500,-295)),1,0,31⟩
/-- Rotation entry 3166 in the panel certificates modulo 47. -/
def e47_3166 : Entry := ⟨((-200,-500,-455),(545,-400,200),(400,295,-500)),1,0,44⟩
/-- Rotation entry 3167 in the panel certificates modulo 47. -/
def e47_3167 : Entry := ⟨((-213,630,-234),(90,270,645),(-666,-165,162)),0,2,2⟩
/-- Rotation entry 3168 in the panel certificates modulo 47. -/
def e47_3168 : Entry := ⟨((-414,570,-27),(402,315,486),(405,270,-510)),0,2,22⟩
/-- Rotation entry 3169 in the panel certificates modulo 47. -/
def e47_3169 : Entry := ⟨((-455,-332,424),(460,49,532),(-280,620,185)),1,5,13⟩
/-- Rotation entry 3170 in the panel certificates modulo 47. -/
def e47_3170 : Entry := ⟨((0,-423,-564),(0,-564,423),(705,0,0)),0,5,0⟩
/-- Rotation entry 3171 in the panel certificates modulo 47. -/
def e47_3171 : Entry := ⟨((30,-315,-630),(-630,270,-165),(-315,-570,270)),0,0,40⟩
/-- Rotation entry 3172 in the panel certificates modulo 47. -/
def e47_3172 : Entry := ⟨((-30,-315,-630),(315,-570,270),(630,270,-165)),0,0,41⟩
/-- Rotation entry 3173 in the panel certificates modulo 47. -/
def e47_3173 : Entry := ⟨((165,-630,270),(630,30,-315),(-270,-315,-570)),0,0,46⟩
/-- Rotation entry 3174 in the panel certificates modulo 47. -/
def e47_3174 : Entry := ⟨((-165,-270,-630),(-630,315,30),(-270,-570,315)),0,0,48⟩
/-- Rotation entry 3175 in the panel certificates modulo 47. -/
def e47_3175 : Entry := ⟨((-305,-140,-620),(580,220,-335),(-260,655,-20)),1,0,36⟩
/-- Rotation entry 3176 in the panel certificates modulo 47. -/
def e47_3176 : Entry := ⟨((315,-558,-294),(30,-315,630),(-630,-294,-117)),0,5,34⟩
/-- Rotation entry 3177 in the panel certificates modulo 47. -/
def e47_3177 : Entry := ⟨((-270,165,-630),(645,162,-234),(90,-666,-213)),0,5,38⟩
/-- Rotation entry 3178 in the panel certificates modulo 47. -/
def e47_3178 : Entry := ⟨((-270,-630,-165),(90,-213,666),(645,-234,-162)),0,5,42⟩
/-- Rotation entry 3179 in the panel certificates modulo 47. -/
def e47_3179 : Entry := ⟨((-658,235,-94),(94,470,517),(-235,-470,470)),3,2,0⟩
/-- Rotation entry 3180 in the panel certificates modulo 47. -/
def e47_3180 : Entry := ⟨((-470,-517,94),(470,-470,-235),(-235,94,-658)),3,5,0⟩
/-- Rotation entry 3181 in the panel certificates modulo 47. -/
def e47_3181 : Entry := ⟨((90,645,-270),(-405,270,510),(-570,-90,-405)),0,0,6⟩
/-- Rotation entry 3182 in the panel certificates modulo 47. -/
def e47_3182 : Entry := ⟨((280,-95,-640),(-185,-680,20),(-620,160,-295)),2,0,27⟩
/-- Rotation entry 3183 in the panel certificates modulo 47. -/
def e47_3183 : Entry := ⟨((-160,-295,-620),(95,-640,280),(680,20,-185)),2,0,42⟩
/-- Rotation entry 3184 in the panel certificates modulo 47. -/
def e47_3184 : Entry := ⟨((-630,-270,-165),(-213,90,666),(-234,645,-162)),0,2,31⟩
/-- Rotation entry 3185 in the panel certificates modulo 47. -/
def e47_3185 : Entry := ⟨((18,-270,-651),(90,-645,270),(-699,-90,18)),0,2,3⟩
/-- Rotation entry 3186 in the panel certificates modulo 47. -/
def e47_3186 : Entry := ⟨((-30,-630,-315),(693,30,-126),(-126,315,-618)),0,2,35⟩
/-- Rotation entry 3187 in the panel certificates modulo 47. -/
def e47_3187 : Entry := ⟨((-234,-645,-162),(-213,-90,666),(630,-270,165)),0,2,40⟩
/-- Rotation entry 3188 in the panel certificates modulo 47. -/
def e47_3188 : Entry := ⟨((-564,0,423),(0,705,0),(423,0,564)),0,2,0⟩
/-- Rotation entry 3189 in the panel certificates modulo 47. -/
def e47_3189 : Entry := ⟨((0,-564,423),(0,-423,-564),(-705,0,0)),0,5,0⟩
/-- Rotation entry 3190 in the panel certificates modulo 47. -/
def e47_3190 : Entry := ⟨((-645,-270,90),(-270,510,-405),(-90,405,570)),0,0,20⟩
/-- Rotation entry 3191 in the panel certificates modulo 47. -/
def e47_3191 : Entry := ⟨((-270,-315,570),(630,30,315),(165,-630,-270)),0,0,28⟩
/-- Rotation entry 3192 in the panel certificates modulo 47. -/
def e47_3192 : Entry := ⟨((-630,-165,270),(-30,630,315),(315,-270,570)),0,0,30⟩
/-- Rotation entry 3193 in the panel certificates modulo 47. -/
def e47_3193 : Entry := ⟨((-680,-185,20),(-95,280,-640),(-160,620,295)),2,0,36⟩
/-- Rotation entry 3194 in the panel certificates modulo 47. -/
def e47_3194 : Entry := ⟨((-651,-18,270),(18,699,90),(270,-90,645)),0,1,12⟩
/-- Rotation entry 3195 in the panel certificates modulo 47. -/
def e47_3195 : Entry := ⟨((-27,-486,-510),(414,402,-405),(570,-315,270)),0,1,42⟩
/-- Rotation entry 3196 in the panel certificates modulo 47. -/
def e47_3196 : Entry := ⟨((-27,-414,570),(510,-405,-270),(-486,-402,-315)),0,4,12⟩
/-- Rotation entry 3197 in the panel certificates modulo 47. -/
def e47_3197 : Entry := ⟨((-90,-405,-570),(603,246,-270),(354,-522,315)),0,4,13⟩
/-- Rotation entry 3198 in the panel certificates modulo 47. -/
def e47_3198 : Entry := ⟨((-645,-90,270),(-162,666,-165),(234,213,630)),0,4,19⟩
/-- Rotation entry 3199 in the panel certificates modulo 47. -/
def e47_3199 : Entry := ⟨((-486,-27,-510),(402,414,-405),(-315,570,270)),0,4,31⟩
/-- Rotation entry 3200 in the panel certificates modulo 47. -/
def e47_3200 : Entry := ⟨((52,-689,140),(-536,52,455),(-455,-140,-520)),2,1,19⟩
/-- Rotation entry 3201 in the panel certificates modulo 47. -/
def e47_3201 : Entry := ⟨((-295,-160,-620),(-368,601,20),(-524,-332,335)),2,1,31⟩
/-- Rotation entry 3202 in the panel certificates modulo 47. -/
def e47_3202 : Entry := ⟨((-532,-49,460),(-424,332,-455),(-185,-620,-280)),2,4,7⟩
/-- Rotation entry 3203 in the panel certificates modulo 47. -/
def e47_3203 : Entry := ⟨((-470,235,-470),(-470,-470,235),(235,-470,-470)),1,0,0⟩
/-- Rotation entry 3204 in the panel certificates modulo 47. -/
def e47_3204 : Entry := ⟨((0,705,0),(-564,0,423),(-423,0,-564)),0,2,0⟩
/-- Rotation entry 3205 in the panel certificates modulo 47. -/
def e47_3205 : Entry := ⟨((-630,315,-30),(270,570,315),(-165,-270,630)),0,0,26⟩
/-- Rotation entry 3206 in the panel certificates modulo 47. -/
def e47_3206 : Entry := ⟨((270,630,165),(-315,-30,630),(-570,315,-270)),0,0,42⟩
/-- Rotation entry 3207 in the panel certificates modulo 47. -/
def e47_3207 : Entry := ⟨((140,655,220),(305,-260,580),(-620,20,335)),4,0,2⟩
/-- Rotation entry 3208 in the panel certificates modulo 47. -/
def e47_3208 : Entry := ⟨((-260,305,-580),(20,-620,-335),(-655,-140,220)),4,0,9⟩
/-- Rotation entry 3209 in the panel certificates modulo 47. -/
def e47_3209 : Entry := ⟨((-160,-95,-680),(620,280,-185),(-295,640,-20)),4,0,11⟩
/-- Rotation entry 3210 in the panel certificates modulo 47. -/
def e47_3210 : Entry := ⟨((-620,140,305),(-335,-220,-580),(20,655,-260)),4,0,35⟩
/-- Rotation entry 3211 in the panel certificates modulo 47. -/
def e47_3211 : Entry := ⟨((200,400,-545),(455,-500,-200),(-500,-295,-400)),4,0,36⟩
/-- Rotation entry 3212 in the panel certificates modulo 47. -/
def e47_3212 : Entry := ⟨((-459,-510,162),(270,-405,-510),(-462,270,-459)),0,3,16⟩
/-- Rotation entry 3213 in the panel certificates modulo 47. -/
def e47_3213 : Entry := ⟨((-414,405,402),(-27,-510,486),(570,270,315)),0,3,43⟩
/-- Rotation entry 3214 in the panel certificates modulo 47. -/
def e47_3214 : Entry := ⟨((-414,-405,402),(27,-510,-486),(-570,270,-315)),0,3,36⟩
/-- Rotation entry 3215 in the panel certificates modulo 47. -/
def e47_3215 : Entry := ⟨((-569,140,392),(308,-305,556),(280,620,185)),4,3,20⟩
/-- Rotation entry 3216 in the panel certificates modulo 47. -/
def e47_3216 : Entry := ⟨((80,220,-665),(172,-655,-196),(-679,-140,-128)),4,3,47⟩
/-- Rotation entry 3217 in the panel certificates modulo 47. -/
def e47_3217 : Entry := ⟨((-235,-470,-470),(658,-235,-94),(94,470,-517)),4,3,0⟩
/-- Rotation entry 3218 in the panel certificates modulo 47. -/
def e47_3218 : Entry := ⟨((270,90,-645),(-510,-405,-270),(-405,570,-90)),0,0,9⟩
/-- Rotation entry 3219 in the panel certificates modulo 47. -/
def e47_3219 : Entry := ⟨((-680,95,-160),(-185,-280,620),(-20,-640,-295)),4,0,3⟩
/-- Rotation entry 3220 in the panel certificates modulo 47. -/
def e47_3220 : Entry := ⟨((-220,655,-140),(580,260,305),(335,-20,-620)),4,0,13⟩
/-- Rotation entry 3221 in the panel certificates modulo 47. -/
def e47_3221 : Entry := ⟨((-20,680,185),(295,-160,620),(-640,-95,280)),4,0,40⟩
/-- Rotation entry 3222 in the panel certificates modulo 47. -/
def e47_3222 : Entry := ⟨((-95,-280,-640),(680,-185,-20),(160,620,-295)),4,0,43⟩
/-- Rotation entry 3223 in the panel certificates modulo 47. -/
def e47_3223 : Entry := ⟨((-270,459,462),(-405,-510,270),(-510,162,-459)),0,5,2⟩
/-- Rotation entry 3224 in the panel certificates modulo 47. -/
def e47_3224 : Entry := ⟨((-270,315,570),(510,486,-27),(-405,402,-414)),0,5,47⟩
/-- Rotation entry 3225 in the panel certificates modulo 47. -/
def e47_3225 : Entry := ⟨((25,80,-700),(400,575,80),(580,-400,-25)),4,0,16⟩
/-- Rotation entry 3226 in the panel certificates modulo 47. -/
def e47_3226 : Entry := ⟨((-505,220,-440),(440,-80,-545),(-220,-665,-80)),4,0,31⟩
/-- Rotation entry 3227 in the panel certificates modulo 47. -/
def e47_3227 : Entry := ⟨((-700,25,-80),(-25,580,400),(-80,-400,575)),4,0,5⟩
/-- Rotation entry 3228 in the panel certificates modulo 47. -/
def e47_3228 : Entry := ⟨((-140,-220,-655),(620,-335,-20),(-305,-580,260)),4,0,23⟩
/-- Rotation entry 3229 in the panel certificates modulo 47. -/
def e47_3229 : Entry := ⟨((-620,140,305),(335,220,580),(20,655,-260)),4,0,35⟩
/-- Rotation entry 3230 in the panel certificates modulo 47. -/
def e47_3230 : Entry := ⟨((-220,-281,-608),(580,-400,-25),(335,508,-356)),4,5,16⟩
/-- Rotation entry 3231 in the panel certificates modulo 47. -/
def e47_3231 : Entry := ⟨((470,235,-470),(-235,658,94),(-470,-94,-517)),4,5,0⟩
/-- Rotation entry 3232 in the panel certificates modulo 47. -/
def e47_3232 : Entry := ⟨((-270,-405,510),(90,-570,-405),(-645,90,-270)),0,0,14⟩
/-- Rotation entry 3233 in the panel certificates modulo 47. -/
def e47_3233 : Entry := ⟨((-165,-162,-666),(270,-645,90),(630,234,-213)),0,5,4⟩
/-- Rotation entry 3234 in the panel certificates modulo 47. -/
def e47_3234 : Entry := ⟨((-630,-294,-117),(-315,558,294),(30,-315,630)),0,5,34⟩
/-- Rotation entry 3235 in the panel certificates modulo 47. -/
def e47_3235 : Entry := ⟨((-470,470,-235),(-94,235,658),(-517,-470,94)),4,2,0⟩
/-- Rotation entry 3236 in the panel certificates modulo 47. -/
def e47_3236 : Entry := ⟨((-405,-570,90),(-270,90,-645),(-510,405,270)),0,0,12⟩
/-- Rotation entry 3237 in the panel certificates modulo 47. -/
def e47_3237 : Entry := ⟨((-620,-20,-335),(-305,-260,580),(140,-655,-220)),1,0,7⟩
/-- Rotation entry 3238 in the panel certificates modulo 47. -/
def e47_3238 : Entry := ⟨((-455,-140,520),(460,-455,280),(-280,-520,-385)),1,0,16⟩
/-- Rotation entry 3239 in the panel certificates modulo 47. -/
def e47_3239 : Entry := ⟨((-140,220,655),(305,-580,260),(-620,-335,-20)),1,0,22⟩
/-- Rotation entry 3240 in the panel certificates modulo 47. -/
def e47_3240 : Entry := ⟨((-440,-545,-80),(505,-440,220),(-220,80,665)),1,0,37⟩
/-- Rotation entry 3241 in the panel certificates modulo 47. -/
def e47_3241 : Entry := ⟨((-220,335,-580),(655,-20,-260),(140,620,305)),1,0,47⟩
/-- Rotation entry 3242 in the panel certificates modulo 47. -/
def e47_3242 : Entry := ⟨((-580,400,25),(25,80,-700),(400,575,80)),4,0,16⟩
/-- Rotation entry 3243 in the panel certificates modulo 47. -/
def e47_3243 : Entry := ⟨((-455,-460,-280),(-140,455,-520),(-520,280,385)),4,0,22⟩
/-- Rotation entry 3244 in the panel certificates modulo 47. -/
def e47_3244 : Entry := ⟨((-510,405,-270),(-162,-510,-459),(-459,-270,462)),0,3,1⟩
/-- Rotation entry 3245 in the panel certificates modulo 47. -/
def e47_3245 : Entry := ⟨((-486,-315,-402),(-27,570,-414),(-510,270,405)),0,3,5⟩
/-- Rotation entry 3246 in the panel certificates modulo 47. -/
def e47_3246 : Entry := ⟨((-213,-630,234),(-90,270,645),(-666,165,-162)),0,3,7⟩
/-- Rotation entry 3247 in the panel certificates modulo 47. -/
def e47_3247 : Entry := ⟨((-315,270,570),(486,510,27),(-402,405,-414)),0,3,44⟩
/-- Rotation entry 3248 in the panel certificates modulo 47. -/
def e47_3248 : Entry := ⟨((-603,-90,354),(246,405,522),(270,-570,315)),0,3,45⟩
/-- Rotation entry 3249 in the panel certificates modulo 47. -/
def e47_3249 : Entry := ⟨((270,645,-90),(165,-162,-666),(-630,234,-213)),0,5,5⟩
/-- Rotation entry 3250 in the panel certificates modulo 47. -/
def e47_3250 : Entry := ⟨((-260,580,-305),(-409,-400,-412),(-512,25,484)),1,2,5⟩
/-- Rotation entry 3251 in the panel certificates modulo 47. -/
def e47_3251 : Entry := ⟨((-280,620,185),(640,295,-20),(-95,160,-680)),1,0,13⟩
/-- Rotation entry 3252 in the panel certificates modulo 47. -/
def e47_3252 : Entry := ⟨((-335,580,220),(620,305,140),(20,260,-655)),1,0,40⟩
/-- Rotation entry 3253 in the panel certificates modulo 47. -/
def e47_3253 : Entry := ⟨((-270,570,315),(-246,-405,522),(-603,-90,-354)),0,2,27⟩
/-- Rotation entry 3254 in the panel certificates modulo 47. -/
def e47_3254 : Entry := ⟨((-405,-270,-510),(402,315,-486),(-414,570,27)),0,3,3⟩
/-- Rotation entry 3255 in the panel certificates modulo 47. -/
def e47_3255 : Entry := ⟨((-171,-570,378),(-90,405,570),(-678,90,-171)),0,3,20⟩
/-- Rotation entry 3256 in the panel certificates modulo 47. -/
def e47_3256 : Entry := ⟨((-699,-90,-18),(-90,645,270),(18,-270,651)),0,3,22⟩
/-- Rotation entry 3257 in the panel certificates modulo 47. -/
def e47_3257 : Entry := ⟨((-570,90,-405),(-270,-603,246),(315,-354,-522)),0,5,22⟩
/-- Rotation entry 3258 in the panel certificates modulo 47. -/
def e47_3258 : Entry := ⟨((-630,-315,30),(30,-126,-693),(-315,618,-126)),0,5,27⟩
/-- Rotation entry 3259 in the panel certificates modulo 47. -/
def e47_3259 : Entry := ⟨((-630,-30,-315),(30,693,-126),(315,-126,-618)),0,5,28⟩
/-- Rotation entry 3260 in the panel certificates modulo 47. -/
def e47_3260 : Entry := ⟨((-630,-165,-270),(270,-594,-267),(-165,-342,594)),0,5,44⟩
/-- Rotation entry 3261 in the panel certificates modulo 47. -/
def e47_3261 : Entry := ⟨((-689,-140,52),(140,-520,455),(52,-455,-536)),1,3,2⟩
/-- Rotation entry 3262 in the panel certificates modulo 47. -/
def e47_3262 : Entry := ⟨((260,-104,-647),(20,697,-104),(-655,-20,-260)),4,5,46⟩
/-- Rotation entry 3263 in the panel certificates modulo 47. -/
def e47_3263 : Entry := ⟨((-630,270,-165),(30,-315,-630),(315,570,-270)),0,0,40⟩
/-- Rotation entry 3264 in the panel certificates modulo 47. -/
def e47_3264 : Entry := ⟨((-700,80,-25),(-80,-575,400),(-25,-400,-580)),1,0,9⟩
/-- Rotation entry 3265 in the panel certificates modulo 47. -/
def e47_3265 : Entry := ⟨((220,580,-335),(-140,-305,-620),(-655,260,20)),1,0,27⟩
/-- Rotation entry 3266 in the panel certificates modulo 47. -/
def e47_3266 : Entry := ⟨((171,90,-678),(-378,-570,-171),(-570,405,-90)),0,3,2⟩
/-- Rotation entry 3267 in the panel certificates modulo 47. -/
def e47_3267 : Entry := ⟨((-18,270,-651),(90,-645,-270),(-699,-90,-18)),0,3,22⟩
/-- Rotation entry 3268 in the panel certificates modulo 47. -/
def e47_3268 : Entry := ⟨((-630,-213,-234),(165,-666,162),(270,-90,-645)),0,5,1⟩
/-- Rotation entry 3269 in the panel certificates modulo 47. -/
def e47_3269 : Entry := ⟨((-510,459,162),(270,462,-459),(405,270,510)),0,5,3⟩
/-- Rotation entry 3270 in the panel certificates modulo 47. -/
def e47_3270 : Entry := ⟨((-280,-520,-385),(640,-161,-248),(-95,448,-536)),1,5,16⟩
/-- Rotation entry 3271 in the panel certificates modulo 47. -/
def e47_3271 : Entry := ⟨((-584,-385,-88),(88,-280,641),(385,-520,-280)),4,3,1⟩
/-- Rotation entry 3272 in the panel certificates modulo 47. -/
def e47_3272 : Entry := ⟨((470,470,235),(235,-470,470),(-470,235,470)),2,0,0⟩
/-- Rotation entry 3273 in the panel certificates modulo 47. -/
def e47_3273 : Entry := ⟨((235,470,470),(470,-470,235),(-470,-235,470)),4,0,0⟩
/-- Rotation entry 3274 in the panel certificates modulo 47. -/
def e47_3274 : Entry := ⟨((630,30,315),(-270,-315,570),(-165,630,270)),0,0,28⟩
/-- Rotation entry 3275 in the panel certificates modulo 47. -/
def e47_3275 : Entry := ⟨((630,315,30),(270,-570,315),(-165,270,630)),0,0,45⟩
/-- Rotation entry 3276 in the panel certificates modulo 47. -/
def e47_3276 : Entry := ⟨((295,640,-20),(620,-280,185),(-160,95,680)),1,0,10⟩
/-- Rotation entry 3277 in the panel certificates modulo 47. -/
def e47_3277 : Entry := ⟨((-400,80,575),(-25,-700,80),(580,25,400)),1,0,15⟩
/-- Rotation entry 3278 in the panel certificates modulo 47. -/
def e47_3278 : Entry := ⟨((200,455,500),(400,-500,295),(545,200,-400)),1,0,31⟩
/-- Rotation entry 3279 in the panel certificates modulo 47. -/
def e47_3279 : Entry := ⟨((-440,505,220),(-545,-440,-80),(-80,220,-665)),1,0,46⟩
/-- Rotation entry 3280 in the panel certificates modulo 47. -/
def e47_3280 : Entry := ⟨((-90,18,699),(-270,-651,-18),(-645,270,-90)),0,5,13⟩
/-- Rotation entry 3281 in the panel certificates modulo 47. -/
def e47_3281 : Entry := ⟨((-315,558,294),(-630,-294,-117),(-30,315,-630)),0,5,34⟩
/-- Rotation entry 3282 in the panel certificates modulo 47. -/
def e47_3282 : Entry := ⟨((-335,508,-356),(-580,-400,-25),(-220,281,608)),1,5,17⟩
/-- Rotation entry 3283 in the panel certificates modulo 47. -/
def e47_3283 : Entry := ⟨((80,440,545),(-575,-272,304),(-400,479,-328)),1,5,33⟩
/-- Rotation entry 3284 in the panel certificates modulo 47. -/
def e47_3284 : Entry := ⟨((-25,356,608),(-400,-508,281),(-580,335,-220)),1,5,39⟩
/-- Rotation entry 3285 in the panel certificates modulo 47. -/
def e47_3285 : Entry := ⟨((570,315,-270),(315,-30,630),(-270,630,165)),0,0,39⟩
/-- Rotation entry 3286 in the panel certificates modulo 47. -/
def e47_3286 : Entry := ⟨((-305,-260,580),(-620,-20,-335),(-140,655,220)),1,0,7⟩
/-- Rotation entry 3287 in the panel certificates modulo 47. -/
def e47_3287 : Entry := ⟨((-575,-80,400),(80,-700,-25),(400,25,580)),1,0,21⟩
/-- Rotation entry 3288 in the panel certificates modulo 47. -/
def e47_3288 : Entry := ⟨((400,-25,580),(-575,80,400),(80,700,-25)),3,0,7⟩
/-- Rotation entry 3289 in the panel certificates modulo 47. -/
def e47_3289 : Entry := ⟨((260,580,305),(655,-220,-140),(20,-335,620)),3,0,10⟩
/-- Rotation entry 3290 in the panel certificates modulo 47. -/
def e47_3290 : Entry := ⟨((270,645,-90),(651,-270,18),(18,90,699)),0,2,5⟩
/-- Rotation entry 3291 in the panel certificates modulo 47. -/
def e47_3291 : Entry := ⟨((-570,405,90),(378,570,-171),(171,90,678)),0,2,21⟩
/-- Rotation entry 3292 in the panel certificates modulo 47. -/
def e47_3292 : Entry := ⟨((414,405,402),(570,-270,-315),(-27,510,-486)),0,2,38⟩
/-- Rotation entry 3293 in the panel certificates modulo 47. -/
def e47_3293 : Entry := ⟨((-315,570,-270),(354,-90,-603),(522,405,246)),0,2,41⟩
/-- Rotation entry 3294 in the panel certificates modulo 47. -/
def e47_3294 : Entry := ⟨((-645,90,270),(-270,18,-651),(90,699,-18)),0,5,17⟩
/-- Rotation entry 3295 in the panel certificates modulo 47. -/
def e47_3295 : Entry := ⟨((-270,246,603),(-570,-405,-90),(315,-522,354)),0,5,24⟩
/-- Rotation entry 3296 in the panel certificates modulo 47. -/
def e47_3296 : Entry := ⟨((280,607,-224),(95,-280,-640),(-640,224,-193)),1,5,38⟩
/-- Rotation entry 3297 in the panel certificates modulo 47. -/
def e47_3297 : Entry := ⟨((-400,580,-25),(-281,-220,-608),(-508,-335,356)),3,2,23⟩
/-- Rotation entry 3298 in the panel certificates modulo 47. -/
def e47_3298 : Entry := ⟨((305,620,140),(580,-335,220),(-260,-20,655)),1,0,39⟩
/-- Rotation entry 3299 in the panel certificates modulo 47. -/
def e47_3299 : Entry := ⟨((-500,455,-200),(400,200,-545),(295,500,400)),3,0,27⟩
/-- Rotation entry 3300 in the panel certificates modulo 47. -/
def e47_3300 : Entry := ⟨((-640,280,95),(-295,-620,-160),(20,-185,680)),3,0,44⟩
/-- Rotation entry 3301 in the panel certificates modulo 47. -/
def e47_3301 : Entry := ⟨((405,-90,570),(522,354,-315),(-246,603,270)),0,4,5⟩
/-- Rotation entry 3302 in the panel certificates modulo 47. -/
def e47_3302 : Entry := ⟨((-315,270,570),(-354,-603,90),(-522,246,-405)),0,4,44⟩
/-- Rotation entry 3303 in the panel certificates modulo 47. -/
def e47_3303 : Entry := ⟨((-270,-165,630),(-90,-666,-213),(-645,162,-234)),0,5,43⟩
/-- Rotation entry 3304 in the panel certificates modulo 47. -/
def e47_3304 : Entry := ⟨((270,315,570),(-405,-402,414),(-510,486,-27)),0,5,46⟩
/-- Rotation entry 3305 in the panel certificates modulo 47. -/
def e47_3305 : Entry := ⟨((-700,79,-28),(-25,28,704),(80,700,-25)),3,5,7⟩
/-- Rotation entry 3306 in the panel certificates modulo 47. -/
def e47_3306 : Entry := ⟨((-260,536,-377),(580,377,136),(-305,260,580)),3,5,21⟩
/-- Rotation entry 3307 in the panel certificates modulo 47. -/
def e47_3307 : Entry := ⟨((470,470,-235),(-94,-235,-658),(-517,470,-94)),1,3,0⟩
/-- Rotation entry 3308 in the panel certificates modulo 47. -/
def e47_3308 : Entry := ⟨((510,270,-405),(405,90,570),(-270,645,90)),0,0,10⟩
/-- Rotation entry 3309 in the panel certificates modulo 47. -/
def e47_3309 : Entry := ⟨((-260,305,580),(655,140,220),(-20,620,-335)),3,0,8⟩
/-- Rotation entry 3310 in the panel certificates modulo 47. -/
def e47_3310 : Entry := ⟨((510,270,405),(486,-315,-402),(27,570,-414)),0,2,4⟩
/-- Rotation entry 3311 in the panel certificates modulo 47. -/
def e47_3311 : Entry := ⟨((-162,510,459),(-510,-405,270),(-459,270,-462)),0,2,8⟩
/-- Rotation entry 3312 in the panel certificates modulo 47. -/
def e47_3312 : Entry := ⟨((18,270,-651),(-699,90,18),(90,645,270)),0,2,23⟩
/-- Rotation entry 3313 in the panel certificates modulo 47. -/
def e47_3313 : Entry := ⟨((-27,510,-486),(-414,-405,-402),(570,-270,-315)),0,2,38⟩
/-- Rotation entry 3314 in the panel certificates modulo 47. -/
def e47_3314 : Entry := ⟨((-27,570,-414),(-486,-315,-402),(510,-270,-405)),0,3,5⟩
/-- Rotation entry 3315 in the panel certificates modulo 47. -/
def e47_3315 : Entry := ⟨((-354,315,522),(-603,-270,-246),(90,-570,405)),0,3,17⟩
/-- Rotation entry 3316 in the panel certificates modulo 47. -/
def e47_3316 : Entry := ⟨((-618,315,-126),(-315,-630,-30),(-126,30,693)),0,3,38⟩
/-- Rotation entry 3317 in the panel certificates modulo 47. -/
def e47_3317 : Entry := ⟨((-315,522,-354),(-570,-405,-90),(270,-246,-603)),0,5,24⟩
/-- Rotation entry 3318 in the panel certificates modulo 47. -/
def e47_3318 : Entry := ⟨((-577,400,-64),(-64,-200,-673),(-400,-545,200)),3,3,46⟩
/-- Rotation entry 3319 in the panel certificates modulo 47. -/
def e47_3319 : Entry := ⟨((-280,455,-460),(385,520,280),(-520,140,455)),1,0,8⟩
/-- Rotation entry 3320 in the panel certificates modulo 47. -/
def e47_3320 : Entry := ⟨((440,545,80),(505,-440,220),(-220,80,665)),1,0,37⟩
/-- Rotation entry 3321 in the panel certificates modulo 47. -/
def e47_3321 : Entry := ⟨((-335,-220,580),(-620,140,-305),(20,655,260)),3,0,37⟩
/-- Rotation entry 3322 in the panel certificates modulo 47. -/
def e47_3322 : Entry := ⟨((486,510,-27),(315,-270,570),(-402,405,414)),0,2,30⟩
/-- Rotation entry 3323 in the panel certificates modulo 47. -/
def e47_3323 : Entry := ⟨((126,315,618),(693,-30,-126),(30,-630,315)),0,2,44⟩
/-- Rotation entry 3324 in the panel certificates modulo 47. -/
def e47_3324 : Entry := ⟨((-171,378,570),(90,-570,405),(678,171,90)),0,4,17⟩
/-- Rotation entry 3325 in the panel certificates modulo 47. -/
def e47_3325 : Entry := ⟨((402,414,405),(486,27,-510),(315,-570,270)),0,4,41⟩
/-- Rotation entry 3326 in the panel certificates modulo 47. -/
def e47_3326 : Entry := ⟨((90,666,213),(-270,-165,630),(645,-162,234)),0,5,43⟩
/-- Rotation entry 3327 in the panel certificates modulo 47. -/
def e47_3327 : Entry := ⟨((460,497,196),(455,-500,200),(-280,4,647)),3,5,38⟩
/-- Rotation entry 3328 in the panel certificates modulo 47. -/
def e47_3328 : Entry := ⟨((-400,545,200),(295,400,-500),(500,200,455)),1,0,25⟩
/-- Rotation entry 3329 in the panel certificates modulo 47. -/
def e47_3329 : Entry := ⟨((-295,640,20),(620,280,185),(-160,-95,680)),3,0,5⟩
/-- Rotation entry 3330 in the panel certificates modulo 47. -/
def e47_3330 : Entry := ⟨((-575,80,400),(400,-25,580),(-80,-700,25)),3,0,7⟩
/-- Rotation entry 3331 in the panel certificates modulo 47. -/
def e47_3331 : Entry := ⟨((-545,440,-80),(440,505,-220),(80,220,665)),3,0,25⟩
/-- Rotation entry 3332 in the panel certificates modulo 47. -/
def e47_3332 : Entry := ⟨((-80,665,220),(-545,80,-440),(440,220,-505)),3,0,45⟩
/-- Rotation entry 3333 in the panel certificates modulo 47. -/
def e47_3333 : Entry := ⟨((-270,603,-246),(315,354,522),(-570,-90,405)),0,5,23⟩
/-- Rotation entry 3334 in the panel certificates modulo 47. -/
def e47_3334 : Entry := ⟨((-315,-294,558),(30,-630,-315),(-630,117,-294)),0,5,30⟩
/-- Rotation entry 3335 in the panel certificates modulo 47. -/
def e47_3335 : Entry := ⟨((-161,640,-248),(-520,-280,-385),(-448,95,536)),1,2,23⟩
/-- Rotation entry 3336 in the panel certificates modulo 47. -/
def e47_3336 : Entry := ⟨((-377,136,580),(-536,-377,-260),(260,-580,305)),1,4,5⟩
/-- Rotation entry 3337 in the panel certificates modulo 47. -/
def e47_3337 : Entry := ⟨((-608,-356,25),(220,-335,580),(-281,508,400)),1,4,47⟩
/-- Rotation entry 3338 in the panel certificates modulo 47. -/
def e47_3338 : Entry := ⟨((-328,-185,596),(71,-680,-172),(-620,20,-335)),3,2,21⟩
/-- Rotation entry 3339 in the panel certificates modulo 47. -/
def e47_3339 : Entry := ⟨((235,-470,470),(470,470,235),(470,-235,-470)),2,0,0⟩
/-- Rotation entry 3340 in the panel certificates modulo 47. -/
def e47_3340 : Entry := ⟨((470,-235,470),(-517,-94,470),(94,658,235)),1,4,0⟩
/-- Rotation entry 3341 in the panel certificates modulo 47. -/
def e47_3341 : Entry := ⟨((575,-400,80),(400,580,25),(80,-25,-700)),1,0,3⟩
/-- Rotation entry 3342 in the panel certificates modulo 47. -/
def e47_3342 : Entry := ⟨((140,-655,-220),(-620,-20,-335),(305,260,-580)),1,0,7⟩
/-- Rotation entry 3343 in the panel certificates modulo 47. -/
def e47_3343 : Entry := ⟨((-20,-620,-335),(-655,140,-220),(-260,-305,580)),1,0,12⟩
/-- Rotation entry 3344 in the panel certificates modulo 47. -/
def e47_3344 : Entry := ⟨((305,-580,260),(-140,220,655),(620,335,20)),1,0,22⟩
/-- Rotation entry 3345 in the panel certificates modulo 47. -/
def e47_3345 : Entry := ⟨((-185,-620,280),(-680,160,-95),(-20,295,640)),1,0,24⟩
/-- Rotation entry 3346 in the panel certificates modulo 47. -/
def e47_3346 : Entry := ⟨((-200,-455,-500),(-545,-200,400),(400,-500,295)),1,0,31⟩
/-- Rotation entry 3347 in the panel certificates modulo 47. -/
def e47_3347 : Entry := ⟨((505,-440,220),(440,545,80),(220,-80,-665)),1,0,37⟩
/-- Rotation entry 3348 in the panel certificates modulo 47. -/
def e47_3348 : Entry := ⟨((520,-280,385),(455,460,-280),(140,-455,-520)),3,0,3⟩
/-- Rotation entry 3349 in the panel certificates modulo 47. -/
def e47_3349 : Entry := ⟨((580,-25,400),(400,80,-575),(25,-700,-80)),3,0,20⟩
/-- Rotation entry 3350 in the panel certificates modulo 47. -/
def e47_3350 : Entry := ⟨((520,-385,280),(-455,-280,460),(140,520,455)),3,0,24⟩
/-- Rotation entry 3351 in the panel certificates modulo 47. -/
def e47_3351 : Entry := ⟨((620,-305,140),(-20,260,655),(-335,-580,220)),3,0,31⟩
/-- Rotation entry 3352 in the panel certificates modulo 47. -/
def e47_3352 : Entry := ⟨((620,295,-160),(-185,20,-680),(280,-640,-95)),3,0,47⟩
/-- Rotation entry 3353 in the panel certificates modulo 47. -/
def e47_3353 : Entry := ⟨((162,-459,510),(459,462,270),(-510,270,405)),0,1,5⟩
/-- Rotation entry 3354 in the panel certificates modulo 47. -/
def e47_3354 : Entry := ⟨((462,-459,-270),(270,510,-405),(-459,-162,-510)),0,1,13⟩
/-- Rotation entry 3355 in the panel certificates modulo 47. -/
def e47_3355 : Entry := ⟨((-90,-570,-405),(-678,171,-90),(-171,-378,570)),0,1,19⟩
/-- Rotation entry 3356 in the panel certificates modulo 47. -/
def e47_3356 : Entry := ⟨((-315,-570,270),(-402,414,405),(486,-27,510)),0,1,40⟩
/-- Rotation entry 3357 in the panel certificates modulo 47. -/
def e47_3357 : Entry := ⟨((165,-630,270),(-162,234,645),(-666,-213,-90)),0,1,46⟩
/-- Rotation entry 3358 in the panel certificates modulo 47. -/
def e47_3358 : Entry := ⟨((651,-270,18),(270,645,-90),(-18,-90,-699)),0,2,5⟩
/-- Rotation entry 3359 in the panel certificates modulo 47. -/
def e47_3359 : Entry := ⟨((462,-270,-459),(-270,405,-510),(459,510,162)),0,2,19⟩
/-- Rotation entry 3360 in the panel certificates modulo 47. -/
def e47_3360 : Entry := ⟨((603,-90,354),(270,570,-315),(-246,405,522)),0,2,48⟩
/-- Rotation entry 3361 in the panel certificates modulo 47. -/
def e47_3361 : Entry := ⟨((630,-234,213),(-165,162,666),(270,645,-90)),0,5,5⟩
/-- Rotation entry 3362 in the panel certificates modulo 47. -/
def e47_3362 : Entry := ⟨((-405,-570,90),(90,-171,-678),(570,-378,171)),0,5,12⟩
/-- Rotation entry 3363 in the panel certificates modulo 47. -/
def e47_3363 : Entry := ⟨((-270,-651,-18),(-90,18,699),(645,-270,90)),0,5,13⟩
/-- Rotation entry 3364 in the panel certificates modulo 47. -/
def e47_3364 : Entry := ⟨((315,-402,-486),(-570,-414,-27),(270,-405,510)),0,5,19⟩
/-- Rotation entry 3365 in the panel certificates modulo 47. -/
def e47_3365 : Entry := ⟨((270,-651,-18),(-90,-18,-699),(-645,-270,90)),0,5,20⟩
/-- Rotation entry 3366 in the panel certificates modulo 47. -/
def e47_3366 : Entry := ⟨((270,-165,630),(645,162,-234),(90,-666,-213)),0,5,38⟩
/-- Rotation entry 3367 in the panel certificates modulo 47. -/
def e47_3367 : Entry := ⟨((-405,-402,414),(270,315,570),(510,-486,27)),0,5,46⟩
/-- Rotation entry 3368 in the panel certificates modulo 47. -/
def e47_3368 : Entry := ⟨((405,-414,-402),(270,570,-315),(-510,-27,-486)),0,5,48⟩
/-- Rotation entry 3369 in the panel certificates modulo 47. -/
def e47_3369 : Entry := ⟨((224,-640,-193),(-607,-280,224),(-280,95,-640)),1,2,45⟩
/-- Rotation entry 3370 in the panel certificates modulo 47. -/
def e47_3370 : Entry := ⟨((679,-140,-128),(-80,220,-665),(172,655,196)),1,2,46⟩
/-- Rotation entry 3371 in the panel certificates modulo 47. -/
def e47_3371 : Entry := ⟨((-295,-400,500),(20,-556,-433),(640,-167,244)),1,5,25⟩
/-- Rotation entry 3372 in the panel certificates modulo 47. -/
def e47_3372 : Entry := ⟨((385,-536,-248),(-280,95,-640),(520,448,-161)),1,5,45⟩
/-- Rotation entry 3373 in the panel certificates modulo 47. -/
def e47_3373 : Entry := ⟨((620,-140,305),(-256,217,620),(217,656,-140)),3,1,37⟩
/-- Rotation entry 3374 in the panel certificates modulo 47. -/
def e47_3374 : Entry := ⟨((80,-665,-220),(25,224,-668),(700,68,49)),3,5,45⟩
/-- Rotation entry 3375 in the panel certificates modulo 47. -/
def e47_3375 : Entry := ⟨((-90,-405,-570),(-645,270,-90),(-270,-510,405)),0,0,13⟩
/-- Rotation entry 3376 in the panel certificates modulo 47. -/
def e47_3376 : Entry := ⟨((315,-630,30),(270,165,630),(570,270,-315)),0,0,29⟩
/-- Rotation entry 3377 in the panel certificates modulo 47. -/
def e47_3377 : Entry := ⟨((270,-630,165),(-570,-315,-270),(-315,30,630)),0,0,33⟩
/-- Rotation entry 3378 in the panel certificates modulo 47. -/
def e47_3378 : Entry := ⟨((630,-165,-270),(315,270,570),(30,630,-315)),0,0,37⟩
/-- Rotation entry 3379 in the panel certificates modulo 47. -/
def e47_3379 : Entry := ⟨((655,140,220),(-260,305,580),(20,-620,335)),3,0,8⟩
/-- Rotation entry 3380 in the panel certificates modulo 47. -/
def e47_3380 : Entry := ⟨((580,260,-305),(-335,20,-620),(220,-655,-140)),3,0,15⟩
/-- Rotation entry 3381 in the panel certificates modulo 47. -/
def e47_3381 : Entry := ⟨((25,-700,-80),(580,-25,400),(-400,-80,575)),3,0,20⟩
/-- Rotation entry 3382 in the panel certificates modulo 47. -/
def e47_3382 : Entry := ⟨((305,-260,-580),(-620,20,-335),(-140,-655,220)),3,0,21⟩
/-- Rotation entry 3383 in the panel certificates modulo 47. -/
def e47_3383 : Entry := ⟨((400,200,-545),(-500,455,-200),(-295,-500,-400)),3,0,27⟩
/-- Rotation entry 3384 in the panel certificates modulo 47. -/
def e47_3384 : Entry := ⟨((140,-620,305),(-220,-335,-580),(655,20,-260)),3,0,28⟩
/-- Rotation entry 3385 in the panel certificates modulo 47. -/
def e47_3385 : Entry := ⟨((-510,-459,162),(-405,270,-510),(270,-462,-459)),0,6,23⟩
/-- Rotation entry 3386 in the panel certificates modulo 47. -/
def e47_3386 : Entry := ⟨((405,-414,402),(-510,-27,486),(270,570,315)),0,6,26⟩
/-- Rotation entry 3387 in the panel certificates modulo 47. -/
def e47_3387 : Entry := ⟨((-165,-342,-594),(-270,594,-267),(-630,-165,270)),0,6,30⟩
/-- Rotation entry 3388 in the panel certificates modulo 47. -/
def e47_3388 : Entry := ⟨((570,-270,-315),(90,603,-354),(-405,-246,-522)),0,6,38⟩
/-- Rotation entry 3389 in the panel certificates modulo 47. -/
def e47_3389 : Entry := ⟨((-30,-693,-126),(-630,-30,315),(315,-126,618)),0,6,46⟩
/-- Rotation entry 3390 in the panel certificates modulo 47. -/
def e47_3390 : Entry := ⟨((140,-569,392),(-305,308,556),(620,280,185)),3,6,5⟩
/-- Rotation entry 3391 in the panel certificates modulo 47. -/
def e47_3391 : Entry := ⟨((220,80,-665),(-655,172,-196),(-140,-679,-128)),3,6,30⟩
/-- Rotation entry 3392 in the panel certificates modulo 47. -/
def e47_3392 : Entry := ⟨((90,270,-645),(-405,-510,-270),(570,-405,-90)),0,0,21⟩
/-- Rotation entry 3393 in the panel certificates modulo 47. -/
def e47_3393 : Entry := ⟨((655,-220,-140),(260,580,305),(-20,335,-620)),3,0,10⟩
/-- Rotation entry 3394 in the panel certificates modulo 47. -/
def e47_3394 : Entry := ⟨((-280,-95,-640),(-185,680,-20),(620,160,-295)),3,0,26⟩
/-- Rotation entry 3395 in the panel certificates modulo 47. -/
def e47_3395 : Entry := ⟨((665,-80,-220),(80,-545,440),(-220,-440,-505)),3,0,36⟩
/-- Rotation entry 3396 in the panel certificates modulo 47. -/
def e47_3396 : Entry := ⟨((680,-20,185),(-160,295,620),(-95,-640,280)),3,0,39⟩
/-- Rotation entry 3397 in the panel certificates modulo 47. -/
def e47_3397 : Entry := ⟨((459,-270,462),(-510,-405,270),(162,-510,-459)),0,2,8⟩
/-- Rotation entry 3398 in the panel certificates modulo 47. -/
def e47_3398 : Entry := ⟨((315,-270,570),(486,510,-27),(402,-405,-414)),0,2,30⟩
/-- Rotation entry 3399 in the panel certificates modulo 47. -/
def e47_3399 : Entry := ⟨((-414,-405,-402),(-27,510,-486),(-570,270,315)),0,2,38⟩
/-- Rotation entry 3400 in the panel certificates modulo 47. -/
def e47_3400 : Entry := ⟨((405,90,-570),(510,270,405),(-270,645,-90)),0,0,4⟩
/-- Rotation entry 3401 in the panel certificates modulo 47. -/
def e47_3401 : Entry := ⟨((270,-570,315),(630,315,30),(165,-270,-630)),0,0,45⟩
/-- Rotation entry 3402 in the panel certificates modulo 47. -/
def e47_3402 : Entry := ⟨((-220,-140,-655),(-335,620,-20),(-580,-305,260)),3,0,16⟩
/-- Rotation entry 3403 in the panel certificates modulo 47. -/
def e47_3403 : Entry := ⟨((80,25,-700),(575,400,80),(-400,580,-25)),3,0,23⟩
/-- Rotation entry 3404 in the panel certificates modulo 47. -/
def e47_3404 : Entry := ⟨((140,-620,305),(220,335,580),(655,20,-260)),3,0,28⟩
/-- Rotation entry 3405 in the panel certificates modulo 47. -/
def e47_3405 : Entry := ⟨((185,-680,20),(620,160,-295),(-280,-95,-640)),3,0,26⟩
/-- Rotation entry 3406 in the panel certificates modulo 47. -/
def e47_3406 : Entry := ⟨((-665,-220,-80),(-80,440,-545),(220,-505,-440)),3,0,42⟩
/-- Rotation entry 3407 in the panel certificates modulo 47. -/
def e47_3407 : Entry := ⟨((-594,-165,-342),(-270,630,165),(267,270,-594)),0,2,39⟩
/-- Rotation entry 3408 in the panel certificates modulo 47. -/
def e47_3408 : Entry := ⟨((-281,-220,-608),(-400,580,-25),(508,335,-356)),3,2,23⟩
/-- Rotation entry 3409 in the panel certificates modulo 47. -/
def e47_3409 : Entry := ⟨((235,470,-470),(-470,-235,-470),(470,-470,-235)),3,0,0⟩
/-- Rotation entry 3410 in the panel certificates modulo 47. -/
def e47_3410 : Entry := ⟨((470,-470,235),(235,470,470),(470,235,-470)),4,0,0⟩
/-- Rotation entry 3411 in the panel certificates modulo 47. -/
def e47_3411 : Entry := ⟨((-162,-165,-666),(-645,270,90),(234,630,-213)),0,2,15⟩
/-- Rotation entry 3412 in the panel certificates modulo 47. -/
def e47_3412 : Entry := ⟨((220,-140,655),(-580,305,260),(-335,-620,-20)),1,0,14⟩
/-- Rotation entry 3413 in the panel certificates modulo 47. -/
def e47_3413 : Entry := ⟨((-25,-700,80),(-400,80,575),(-580,-25,-400)),1,0,15⟩
/-- Rotation entry 3414 in the panel certificates modulo 47. -/
def e47_3414 : Entry := ⟨((-140,-455,520),(-455,460,280),(-520,-280,-385)),1,0,23⟩
/-- Rotation entry 3415 in the panel certificates modulo 47. -/
def e47_3415 : Entry := ⟨((335,-220,-580),(-20,655,-260),(620,140,305)),1,0,30⟩
/-- Rotation entry 3416 in the panel certificates modulo 47. -/
def e47_3416 : Entry := ⟨((-460,-455,-280),(455,-140,-520),(280,-520,385)),3,0,14⟩
/-- Rotation entry 3417 in the panel certificates modulo 47. -/
def e47_3417 : Entry := ⟨((400,-580,25),(80,25,-700),(575,400,80)),3,0,23⟩
/-- Rotation entry 3418 in the panel certificates modulo 47. -/
def e47_3418 : Entry := ⟨((165,-162,-666),(270,645,-90),(630,-234,213)),0,5,5⟩
/-- Rotation entry 3419 in the panel certificates modulo 47. -/
def e47_3419 : Entry := ⟨((-630,-213,234),(270,-90,645),(165,-666,-162)),0,6,12⟩
/-- Rotation entry 3420 in the panel certificates modulo 47. -/
def e47_3420 : Entry := ⟨((-315,-486,-402),(570,-27,-414),(270,-510,405)),0,6,20⟩
/-- Rotation entry 3421 in the panel certificates modulo 47. -/
def e47_3421 : Entry := ⟨((405,-510,-270),(-510,-162,-459),(-270,-459,462)),0,6,24⟩
/-- Rotation entry 3422 in the panel certificates modulo 47. -/
def e47_3422 : Entry := ⟨((270,-315,570),(510,486,27),(405,-402,-414)),0,6,25⟩
/-- Rotation entry 3423 in the panel certificates modulo 47. -/
def e47_3423 : Entry := ⟨((-90,-603,354),(405,246,522),(-570,270,315)),0,6,38⟩
/-- Rotation entry 3424 in the panel certificates modulo 47. -/
def e47_3424 : Entry := ⟨((580,-260,-305),(-400,-409,-412),(25,-512,484)),1,5,20⟩
/-- Rotation entry 3425 in the panel certificates modulo 47. -/
def e47_3425 : Entry := ⟨((620,-280,185),(295,640,-20),(160,-95,-680)),1,0,10⟩
/-- Rotation entry 3426 in the panel certificates modulo 47. -/
def e47_3426 : Entry := ⟨((80,-700,-25),(-575,-80,400),(-400,-25,-580)),1,0,21⟩
/-- Rotation entry 3427 in the panel certificates modulo 47. -/
def e47_3427 : Entry := ⟨((90,-570,-405),(-603,-270,246),(-354,315,-522)),0,2,14⟩
/-- Rotation entry 3428 in the panel certificates modulo 47. -/
def e47_3428 : Entry := ⟨((459,-510,162),(462,270,-459),(270,405,510)),0,2,17⟩
/-- Rotation entry 3429 in the panel certificates modulo 47. -/
def e47_3429 : Entry := ⟨((-165,-630,-270),(-594,270,-267),(-342,-165,594)),0,2,25⟩
/-- Rotation entry 3430 in the panel certificates modulo 47. -/
def e47_3430 : Entry := ⟨((90,171,-678),(-570,-378,-171),(405,-570,-90)),0,6,8⟩
/-- Rotation entry 3431 in the panel certificates modulo 47. -/
def e47_3431 : Entry := ⟨((270,-18,-651),(-645,90,-270),(-90,-699,-18)),0,6,14⟩
/-- Rotation entry 3432 in the panel certificates modulo 47. -/
def e47_3432 : Entry := ⟨((-270,-405,-510),(315,402,-486),(570,-414,27)),0,6,17⟩
/-- Rotation entry 3433 in the panel certificates modulo 47. -/
def e47_3433 : Entry := ⟨((-520,-280,-385),(-161,640,-248),(448,-95,-536)),1,2,23⟩
/-- Rotation entry 3434 in the panel certificates modulo 47. -/
def e47_3434 : Entry := ⟨((-545,-80,-440),(80,665,-220),(440,-220,-505)),1,0,26⟩
/-- Rotation entry 3435 in the panel certificates modulo 47. -/
def e47_3435 : Entry := ⟨((-80,-440,-545),(-665,220,-80),(220,505,-440)),1,0,33⟩
/-- Rotation entry 3436 in the panel certificates modulo 47. -/
def e47_3436 : Entry := ⟨((-20,-185,-680),(640,280,-95),(295,-620,160)),1,0,35⟩
/-- Rotation entry 3437 in the panel certificates modulo 47. -/
def e47_3437 : Entry := ⟨((580,-335,220),(305,620,140),(260,20,-655)),1,0,39⟩
/-- Rotation entry 3438 in the panel certificates modulo 47. -/
def e47_3438 : Entry := ⟨((-200,-545,400),(-455,-200,-500),(500,-400,-295)),1,0,42⟩
/-- Rotation entry 3439 in the panel certificates modulo 47. -/
def e47_3439 : Entry := ⟨((-95,-640,280),(-680,20,-185),(-160,295,620)),3,0,39⟩
/-- Rotation entry 3440 in the panel certificates modulo 47. -/
def e47_3440 : Entry := ⟨((630,-213,-234),(270,90,645),(-165,-666,162)),0,5,8⟩
/-- Rotation entry 3441 in the panel certificates modulo 47. -/
def e47_3441 : Entry := ⟨((570,-414,-27),(315,402,486),(270,405,-510)),0,5,14⟩
/-- Rotation entry 3442 in the panel certificates modulo 47. -/
def e47_3442 : Entry := ⟨((-270,18,-651),(-645,90,270),(-90,-699,18)),0,5,17⟩
/-- Rotation entry 3443 in the panel certificates modulo 47. -/
def e47_3443 : Entry := ⟨((570,-270,315),(-405,-246,522),(-90,-603,-354)),0,5,36⟩
/-- Rotation entry 3444 in the panel certificates modulo 47. -/
def e47_3444 : Entry := ⟨((-90,-699,-18),(645,-90,270),(-270,18,651)),0,6,14⟩
/-- Rotation entry 3445 in the panel certificates modulo 47. -/
def e47_3445 : Entry := ⟨((-140,-689,52),(-520,140,455),(-455,52,-536)),1,6,8⟩
/-- Rotation entry 3446 in the panel certificates modulo 47. -/
def e47_3446 : Entry := ⟨((-104,260,-647),(697,20,-104),(-20,-655,-260)),3,2,37⟩
/-- Rotation entry 3447 in the panel certificates modulo 47. -/
def e47_3447 : Entry := ⟨((-405,-510,-270),(90,270,-645),(-570,405,90)),0,0,21⟩
/-- Rotation entry 3448 in the panel certificates modulo 47. -/
def e47_3448 : Entry := ⟨((-470,-470,235),(-470,235,-470),(-235,470,470)),1,0,0⟩
/-- Rotation entry 3449 in the panel certificates modulo 47. -/
def e47_3449 : Entry := ⟨((-500,-200,-455),(-400,545,200),(295,400,-500)),1,0,25⟩
/-- Rotation entry 3450 in the panel certificates modulo 47. -/
def e47_3450 : Entry := ⟨((400,-500,295),(200,455,500),(-545,-200,400)),1,0,31⟩
/-- Rotation entry 3451 in the panel certificates modulo 47. -/
def e47_3451 : Entry := ⟨((-580,-220,335),(-260,655,-20),(-305,-140,-620)),1,0,36⟩
/-- Rotation entry 3452 in the panel certificates modulo 47. -/
def e47_3452 : Entry := ⟨((-510,-405,270),(-162,510,459),(459,-270,462)),0,2,8⟩
/-- Rotation entry 3453 in the panel certificates modulo 47. -/
def e47_3453 : Entry := ⟨((270,-630,-165),(90,213,-666),(-645,-234,-162)),0,5,39⟩
/-- Rotation entry 3454 in the panel certificates modulo 47. -/
def e47_3454 : Entry := ⟨((-409,-400,-412),(-260,580,-305),(512,-25,-484)),1,2,5⟩
/-- Rotation entry 3455 in the panel certificates modulo 47. -/
def e47_3455 : Entry := ⟨((-332,-455,424),(49,460,532),(620,-280,185)),1,2,10⟩
/-- Rotation entry 3456 in the panel certificates modulo 47. -/
def e47_3456 : Entry := ⟨((517,-470,-94),(94,235,-658),(-470,-470,-235)),2,2,0⟩
/-- Rotation entry 3457 in the panel certificates modulo 47. -/
def e47_3457 : Entry := ⟨((-260,-305,-580),(655,-140,-220),(20,620,-335)),2,0,1⟩
/-- Rotation entry 3458 in the panel certificates modulo 47. -/
def e47_3458 : Entry := ⟨((-700,-25,-80),(-25,-580,400),(80,-400,-575)),2,0,10⟩
/-- Rotation entry 3459 in the panel certificates modulo 47. -/
def e47_3459 : Entry := ⟨((-640,-295,-20),(-95,160,680),(280,-620,185)),2,0,15⟩
/-- Rotation entry 3460 in the panel certificates modulo 47. -/
def e47_3460 : Entry := ⟨((460,-455,-280),(455,140,520),(-280,-520,385)),2,0,19⟩
/-- Rotation entry 3461 in the panel certificates modulo 47. -/
def e47_3461 : Entry := ⟨((-680,-185,20),(-160,620,295),(-95,280,-640)),2,0,36⟩
/-- Rotation entry 3462 in the panel certificates modulo 47. -/
def e47_3462 : Entry := ⟨((295,-620,-160),(640,280,95),(-20,-185,680)),2,0,37⟩
/-- Rotation entry 3463 in the panel certificates modulo 47. -/
def e47_3463 : Entry := ⟨((260,-655,-20),(305,140,-620),(-580,-220,-335)),2,0,38⟩
/-- Rotation entry 3464 in the panel certificates modulo 47. -/
def e47_3464 : Entry := ⟨((-558,-315,-294),(-294,630,-117),(-315,-30,630)),0,2,42⟩
/-- Rotation entry 3465 in the panel certificates modulo 47. -/
def e47_3465 : Entry := ⟨((-630,-213,-234),(-165,666,-162),(270,-90,-645)),0,5,1⟩
/-- Rotation entry 3466 in the panel certificates modulo 47. -/
def e47_3466 : Entry := ⟨((-30,-315,630),(630,-294,-117),(-315,-558,-294)),0,5,31⟩
/-- Rotation entry 3467 in the panel certificates modulo 47. -/
def e47_3467 : Entry := ⟨((90,-213,666),(-645,234,162),(-270,-630,-165)),0,5,42⟩
/-- Rotation entry 3468 in the panel certificates modulo 47. -/
def e47_3468 : Entry := ⟨((160,-680,-95),(-319,-160,608),(608,95,344)),1,2,1⟩
/-- Rotation entry 3469 in the panel certificates modulo 47. -/
def e47_3469 : Entry := ⟨((-517,-470,94),(-470,470,-235),(94,-235,-658)),4,2,0⟩
/-- Rotation entry 3470 in the panel certificates modulo 47. -/
def e47_3470 : Entry := ⟨((235,-658,-94),(470,94,517),(-470,-235,470)),4,5,0⟩
/-- Rotation entry 3471 in the panel certificates modulo 47. -/
def e47_3471 : Entry := ⟨((-140,-620,305),(655,-20,260),(220,-335,-580)),2,0,25⟩
/-- Rotation entry 3472 in the panel certificates modulo 47. -/
def e47_3472 : Entry := ⟨((-295,-160,-620),(-640,95,280),(20,680,-185)),2,0,31⟩
/-- Rotation entry 3473 in the panel certificates modulo 47. -/
def e47_3473 : Entry := ⟨((-95,280,-640),(-680,-185,20),(160,-620,-295)),2,0,36⟩
/-- Rotation entry 3474 in the panel certificates modulo 47. -/
def e47_3474 : Entry := ⟨((630,117,-294),(-315,294,-558),(-30,-630,-315)),0,5,35⟩
/-- Rotation entry 3475 in the panel certificates modulo 47. -/
def e47_3475 : Entry := ⟨((-80,25,-700),(400,580,-25),(-575,400,80)),2,0,22⟩
/-- Rotation entry 3476 in the panel certificates modulo 47. -/
def e47_3476 : Entry := ⟨((-558,315,-294),(-315,30,630),(-294,-630,-117)),0,2,33⟩
/-- Rotation entry 3477 in the panel certificates modulo 47. -/
def e47_3477 : Entry := ⟨((280,-455,-460),(385,520,-280),(-520,140,-455)),2,0,9⟩
/-- Rotation entry 3478 in the panel certificates modulo 47. -/
def e47_3478 : Entry := ⟨((-655,-220,-140),(20,335,-620),(-260,580,305)),2,0,11⟩
/-- Rotation entry 3479 in the panel certificates modulo 47. -/
def e47_3479 : Entry := ⟨((-405,-90,-570),(246,603,-270),(-522,354,315)),0,1,10⟩
/-- Rotation entry 3480 in the panel certificates modulo 47. -/
def e47_3480 : Entry := ⟨((-18,-651,270),(699,18,90),(-90,270,645)),0,4,7⟩
/-- Rotation entry 3481 in the panel certificates modulo 47. -/
def e47_3481 : Entry := ⟨((-49,-532,460),(332,-424,-455),(-620,-185,-280)),2,1,12⟩
/-- Rotation entry 3482 in the panel certificates modulo 47. -/
def e47_3482 : Entry := ⟨((-689,52,140),(52,-536,455),(-140,-455,-520)),2,4,6⟩
/-- Rotation entry 3483 in the panel certificates modulo 47. -/
def e47_3483 : Entry := ⟨((-160,-295,-620),(601,-368,20),(-332,-524,335)),2,4,42⟩
/-- Rotation entry 3484 in the panel certificates modulo 47. -/
def e47_3484 : Entry := ⟨((165,-270,630),(270,-570,-315),(-630,-315,30)),0,0,27⟩
/-- Rotation entry 3485 in the panel certificates modulo 47. -/
def e47_3485 : Entry := ⟨((630,30,-315),(165,-630,270),(270,315,570)),0,0,46⟩
/-- Rotation entry 3486 in the panel certificates modulo 47. -/
def e47_3486 : Entry := ⟨((505,220,440),(220,-665,80),(-440,-80,545)),2,0,40⟩
/-- Rotation entry 3487 in the panel certificates modulo 47. -/
def e47_3487 : Entry := ⟨((-400,500,295),(200,455,-500),(545,200,400)),2,0,41⟩
/-- Rotation entry 3488 in the panel certificates modulo 47. -/
def e47_3488 : Entry := ⟨((-213,90,666),(-630,-270,-165),(234,-645,162)),0,2,31⟩
/-- Rotation entry 3489 in the panel certificates modulo 47. -/
def e47_3489 : Entry := ⟨((-315,30,630),(-558,315,-294),(294,630,117)),0,2,33⟩
/-- Rotation entry 3490 in the panel certificates modulo 47. -/
def e47_3490 : Entry := ⟨((-90,-354,603),(-405,522,246),(570,315,270)),0,5,33⟩
/-- Rotation entry 3491 in the panel certificates modulo 47. -/
def e47_3491 : Entry := ⟨((30,-315,630),(315,-558,-294),(630,294,117)),0,5,34⟩
/-- Rotation entry 3492 in the panel certificates modulo 47. -/
def e47_3492 : Entry := ⟨((90,-213,666),(-270,-630,-165),(-645,234,162)),0,5,42⟩
/-- Rotation entry 3493 in the panel certificates modulo 47. -/
def e47_3493 : Entry := ⟨((-335,580,220),(508,400,-281),(356,-25,608)),1,2,40⟩
/-- Rotation entry 3494 in the panel certificates modulo 47. -/
def e47_3494 : Entry := ⟨((-200,673,64),(-545,-200,400),(400,64,577)),1,5,31⟩
/-- Rotation entry 3495 in the panel certificates modulo 47. -/
def e47_3495 : Entry := ⟨((510,405,-270),(-405,570,90),(-270,-90,-645)),0,0,8⟩
/-- Rotation entry 3496 in the panel certificates modulo 47. -/
def e47_3496 : Entry := ⟨((90,570,-405),(-645,-90,-270),(270,-405,-510)),0,0,16⟩
/-- Rotation entry 3497 in the panel certificates modulo 47. -/
def e47_3497 : Entry := ⟨((-270,510,-405),(-645,-270,90),(90,-405,-570)),0,0,20⟩
/-- Rotation entry 3498 in the panel certificates modulo 47. -/
def e47_3498 : Entry := ⟨((20,335,-620),(-655,-220,-140),(260,-580,-305)),2,0,11⟩
/-- Rotation entry 3499 in the panel certificates modulo 47. -/
def e47_3499 : Entry := ⟨((-220,-655,-140),(-335,-20,620),(580,-260,305)),2,0,18⟩
/-- Rotation entry 3500 in the panel certificates modulo 47. -/
def e47_3500 : Entry := ⟨((665,-220,-80),(220,505,440),(80,440,-545)),2,0,39⟩
/-- Rotation entry 3501 in the panel certificates modulo 47. -/
def e47_3501 : Entry := ⟨((-165,-666,-162),(-270,-90,645),(-630,213,-234)),0,6,9⟩
/-- Rotation entry 3502 in the panel certificates modulo 47. -/
def e47_3502 : Entry := ⟨((-405,270,-510),(-510,-459,162),(270,-462,-459)),0,6,23⟩
/-- Rotation entry 3503 in the panel certificates modulo 47. -/
def e47_3503 : Entry := ⟨((270,315,-570),(405,402,414),(-510,486,27)),0,6,28⟩
/-- Rotation entry 3504 in the panel certificates modulo 47. -/
def e47_3504 : Entry := ⟨((-630,165,-270),(270,594,-267),(165,-342,-594)),0,6,35⟩
/-- Rotation entry 3505 in the panel certificates modulo 47. -/
def e47_3505 : Entry := ⟨((-90,603,-354),(-570,-270,-315),(405,-246,-522)),0,6,43⟩
/-- Rotation entry 3506 in the panel certificates modulo 47. -/
def e47_3506 : Entry := ⟨((-455,-460,-280),(-520,280,385),(-140,455,-520)),4,0,22⟩
/-- Rotation entry 3507 in the panel certificates modulo 47. -/
def e47_3507 : Entry := ⟨((-295,400,-500),(-400,-545,-200),(500,-200,-455)),4,0,28⟩
/-- Rotation entry 3508 in the panel certificates modulo 47. -/
def e47_3508 : Entry := ⟨((-335,-220,-580),(-620,140,305),(-20,-655,260)),4,0,35⟩
/-- Rotation entry 3509 in the panel certificates modulo 47. -/
def e47_3509 : Entry := ⟨((80,-545,-440),(665,-80,220),(-220,-440,505)),4,0,38⟩
/-- Rotation entry 3510 in the panel certificates modulo 47. -/
def e47_3510 : Entry := ⟨((-200,545,-400),(-500,-400,-295),(455,-200,-500)),4,0,39⟩
/-- Rotation entry 3511 in the panel certificates modulo 47. -/
def e47_3511 : Entry := ⟨((580,335,-220),(260,-20,655),(305,-620,-140)),4,0,42⟩
/-- Rotation entry 3512 in the panel certificates modulo 47. -/
def e47_3512 : Entry := ⟨((500,-455,-200),(400,200,545),(295,500,-400)),4,0,45⟩
/-- Rotation entry 3513 in the panel certificates modulo 47. -/
def e47_3513 : Entry := ⟨((140,-620,-305),(655,20,260),(220,335,-580)),4,0,46⟩
/-- Rotation entry 3514 in the panel certificates modulo 47. -/
def e47_3514 : Entry := ⟨((545,-440,-80),(-80,-220,665),(-440,-505,-220)),4,0,47⟩
/-- Rotation entry 3515 in the panel certificates modulo 47. -/
def e47_3515 : Entry := ⟨((-570,315,-270),(405,522,-246),(90,-354,-603)),0,6,42⟩
/-- Rotation entry 3516 in the panel certificates modulo 47. -/
def e47_3516 : Entry := ⟨((-315,126,-618),(-630,-30,315),(30,693,126)),0,6,46⟩
/-- Rotation entry 3517 in the panel certificates modulo 47. -/
def e47_3517 : Entry := ⟨((570,-414,27),(270,405,510),(315,402,-486)),0,6,17⟩
/-- Rotation entry 3518 in the panel certificates modulo 47. -/
def e47_3518 : Entry := ⟨((-470,-517,-94),(-235,94,658),(470,-470,235)),4,6,0⟩
/-- Rotation entry 3519 in the panel certificates modulo 47. -/
def e47_3519 : Entry := ⟨((-235,-658,94),(-470,235,470),(470,-94,517)),2,6,0⟩
/-- Rotation entry 3520 in the panel certificates modulo 47. -/
def e47_3520 : Entry := ⟨((570,-90,-405),(405,270,510),(-90,645,-270)),0,0,3⟩
/-- Rotation entry 3521 in the panel certificates modulo 47. -/
def e47_3521 : Entry := ⟨((-270,90,-645),(-405,-570,90),(510,-405,-270)),0,0,12⟩
/-- Rotation entry 3522 in the panel certificates modulo 47. -/
def e47_3522 : Entry := ⟨((315,630,30),(-570,270,315),(-270,165,-630)),0,0,38⟩
/-- Rotation entry 3523 in the panel certificates modulo 47. -/
def e47_3523 : Entry := ⟨((270,165,-630),(315,-630,-30),(570,270,315)),0,0,43⟩
/-- Rotation entry 3524 in the panel certificates modulo 47. -/
def e47_3524 : Entry := ⟨((-655,-220,-140),(-20,-335,620),(-260,580,305)),2,0,11⟩
/-- Rotation entry 3525 in the panel certificates modulo 47. -/
def e47_3525 : Entry := ⟨((200,500,-455),(545,-400,-200),(400,295,500)),2,0,30⟩
/-- Rotation entry 3526 in the panel certificates modulo 47. -/
def e47_3526 : Entry := ⟨((-20,655,260),(-620,-140,305),(-335,220,-580)),2,0,44⟩
/-- Rotation entry 3527 in the panel certificates modulo 47. -/
def e47_3527 : Entry := ⟨((-655,260,-20),(-220,-580,-335),(140,305,-620)),2,0,45⟩
/-- Rotation entry 3528 in the panel certificates modulo 47. -/
def e47_3528 : Entry := ⟨((-666,-165,-162),(-90,-270,645),(213,-630,-234)),0,3,21⟩
/-- Rotation entry 3529 in the panel certificates modulo 47. -/
def e47_3529 : Entry := ⟨((165,-630,-270),(594,270,-267),(-342,165,-594)),0,3,28⟩
/-- Rotation entry 3530 in the panel certificates modulo 47. -/
def e47_3530 : Entry := ⟨((315,270,-570),(402,405,414),(486,-510,27)),0,3,35⟩
/-- Rotation entry 3531 in the panel certificates modulo 47. -/
def e47_3531 : Entry := ⟨((305,140,-620),(260,-655,-20),(580,220,335)),2,0,38⟩
/-- Rotation entry 3532 in the panel certificates modulo 47. -/
def e47_3532 : Entry := ⟨((-505,-440,-220),(-220,-80,665),(-440,545,-80)),3,0,30⟩
/-- Rotation entry 3533 in the panel certificates modulo 47. -/
def e47_3533 : Entry := ⟨((335,580,-220),(-20,260,655),(-620,305,-140)),3,0,31⟩
/-- Rotation entry 3534 in the panel certificates modulo 47. -/
def e47_3534 : Entry := ⟨((-545,-400,-200),(400,-295,-500),(-200,500,-455)),3,0,35⟩
/-- Rotation entry 3535 in the panel certificates modulo 47. -/
def e47_3535 : Entry := ⟨((-620,140,-305),(-335,-220,580),(-20,-655,-260)),3,0,37⟩
/-- Rotation entry 3536 in the panel certificates modulo 47. -/
def e47_3536 : Entry := ⟨((545,-200,-400),(-400,-500,-295),(-200,455,-500)),3,0,40⟩
/-- Rotation entry 3537 in the panel certificates modulo 47. -/
def e47_3537 : Entry := ⟨((-545,80,-440),(-80,665,220),(-440,-220,505)),3,0,45⟩
/-- Rotation entry 3538 in the panel certificates modulo 47. -/
def e47_3538 : Entry := ⟨((-693,30,-126),(-30,630,315),(126,315,-618)),0,3,30⟩
/-- Rotation entry 3539 in the panel certificates modulo 47. -/
def e47_3539 : Entry := ⟨((315,-570,-270),(522,405,-246),(-354,90,-603)),0,3,31⟩
/-- Rotation entry 3540 in the panel certificates modulo 47. -/
def e47_3540 : Entry := ⟨((-20,295,-640),(680,-160,-95),(185,620,280)),2,0,7⟩
/-- Rotation entry 3541 in the panel certificates modulo 47. -/
def e47_3541 : Entry := ⟨((-400,25,-580),(-80,-700,25),(-575,80,400)),3,0,7⟩
/-- Rotation entry 3542 in the panel certificates modulo 47. -/
def e47_3542 : Entry := ⟨((-385,520,-280),(520,140,-455),(-280,-455,-460)),3,0,12⟩
/-- Rotation entry 3543 in the panel certificates modulo 47. -/
def e47_3543 : Entry := ⟨((-680,20,-185),(-95,-640,280),(160,-295,-620)),3,0,39⟩
/-- Rotation entry 3544 in the panel certificates modulo 47. -/
def e47_3544 : Entry := ⟨((520,-385,-280),(140,520,-455),(-455,-280,-460)),4,0,7⟩
/-- Rotation entry 3545 in the panel certificates modulo 47. -/
def e47_3545 : Entry := ⟨((25,-400,-580),(-700,-80,25),(80,-575,400)),4,0,12⟩
/-- Rotation entry 3546 in the panel certificates modulo 47. -/
def e47_3546 : Entry := ⟨((20,-680,-185),(-640,-95,280),(-295,160,-620)),4,0,40⟩
/-- Rotation entry 3547 in the panel certificates modulo 47. -/
def e47_3547 : Entry := ⟨((165,-630,-270),(342,-165,594),(-594,-270,267)),0,3,28⟩
/-- Rotation entry 3548 in the panel certificates modulo 47. -/
def e47_3548 : Entry := ⟨((-315,-630,-30),(-618,315,-126),(126,-30,-693)),0,3,38⟩
/-- Rotation entry 3549 in the panel certificates modulo 47. -/
def e47_3549 : Entry := ⟨((-315,30,-630),(294,630,-117),(-558,315,294)),0,3,39⟩
/-- Rotation entry 3550 in the panel certificates modulo 47. -/
def e47_3550 : Entry := ⟨((-630,165,-270),(-165,342,594),(-270,-594,267)),0,6,35⟩
/-- Rotation entry 3551 in the panel certificates modulo 47. -/
def e47_3551 : Entry := ⟨((-405,522,-246),(570,315,-270),(-90,-354,-603)),0,6,39⟩
/-- Rotation entry 3552 in the panel certificates modulo 47. -/
def e47_3552 : Entry := ⟨((-630,-315,-30),(315,-618,-126),(-30,126,-693)),0,6,45⟩
/-- Rotation entry 3553 in the panel certificates modulo 47. -/
def e47_3553 : Entry := ⟨((680,95,-160),(-185,280,-620),(-20,640,295)),1,0,6⟩
/-- Rotation entry 3554 in the panel certificates modulo 47. -/
def e47_3554 : Entry := ⟨((630,-270,165),(-165,-594,-342),(-270,-267,594)),0,5,40⟩
/-- Rotation entry 3555 in the panel certificates modulo 47. -/
def e47_3555 : Entry := ⟨((620,280,-185),(-160,-95,-680),(295,-640,20)),4,0,11⟩
/-- Rotation entry 3556 in the panel certificates modulo 47. -/
def e47_3556 : Entry := ⟨((280,185,620),(-640,-20,295),(95,-680,160)),4,0,14⟩
/-- Rotation entry 3557 in the panel certificates modulo 47. -/
def e47_3557 : Entry := ⟨((440,220,505),(-545,80,440),(80,-665,220)),4,0,27⟩
/-- Rotation entry 3558 in the panel certificates modulo 47. -/
def e47_3558 : Entry := ⟨((335,220,580),(-620,140,305),(-20,-655,260)),4,0,35⟩
/-- Rotation entry 3559 in the panel certificates modulo 47. -/
def e47_3559 : Entry := ⟨((510,-270,405),(162,-459,-510),(459,462,-270)),0,1,11⟩
/-- Rotation entry 3560 in the panel certificates modulo 47. -/
def e47_3560 : Entry := ⟨((162,-234,645),(-666,-213,90),(165,-630,-270)),0,1,28⟩
/-- Rotation entry 3561 in the panel certificates modulo 47. -/
def e47_3561 : Entry := ⟨((570,-315,-270),(-27,-486,510),(414,402,405)),0,1,32⟩
/-- Rotation entry 3562 in the panel certificates modulo 47. -/
def e47_3562 : Entry := ⟨((354,-603,-90),(-315,-270,570),(522,246,405)),0,1,35⟩
/-- Rotation entry 3563 in the panel certificates modulo 47. -/
def e47_3563 : Entry := ⟨((618,-126,-315),(126,693,-30),(315,-30,630)),0,1,39⟩
/-- Rotation entry 3564 in the panel certificates modulo 47. -/
def e47_3564 : Entry := ⟨((-246,-405,522),(270,-570,-315),(603,90,354)),0,2,27⟩
/-- Rotation entry 3565 in the panel certificates modulo 47. -/
def e47_3565 : Entry := ⟨((693,30,-126),(-30,-630,-315),(126,-315,618)),0,2,35⟩
/-- Rotation entry 3566 in the panel certificates modulo 47. -/
def e47_3566 : Entry := ⟨((570,-171,-378),(90,678,-171),(405,90,570)),0,5,10⟩
/-- Rotation entry 3567 in the panel certificates modulo 47. -/
def e47_3567 : Entry := ⟨((-80,-665,220),(-172,-196,-655),(679,-128,-140)),1,1,26⟩
/-- Rotation entry 3568 in the panel certificates modulo 47. -/
def e47_3568 : Entry := ⟨((545,80,440),(-200,664,127),(-400,-223,536)),1,5,26⟩
/-- Rotation entry 3569 in the panel certificates modulo 47. -/
def e47_3569 : Entry := ⟨((620,-295,-160),(-335,-524,-332),(-20,-368,601)),1,5,28⟩
/-- Rotation entry 3570 in the panel certificates modulo 47. -/
def e47_3570 : Entry := ⟨((608,25,-356),(-220,580,-335),(281,400,508)),4,2,26⟩
/-- Rotation entry 3571 in the panel certificates modulo 47. -/
def e47_3571 : Entry := ⟨((90,270,645),(-213,630,-234),(666,165,-162)),0,2,2⟩
/-- Rotation entry 3572 in the panel certificates modulo 47. -/
def e47_3572 : Entry := ⟨((270,594,267),(165,-342,594),(630,-165,-270)),0,5,37⟩
/-- Rotation entry 3573 in the panel certificates modulo 47. -/
def e47_3573 : Entry := ⟨((270,90,-645),(-165,-666,-162),(630,-213,234)),0,6,9⟩
/-- Rotation entry 3574 in the panel certificates modulo 47. -/
def e47_3574 : Entry := ⟨((-680,-20,-185),(-160,-295,620),(95,-640,-280)),1,0,32⟩
/-- Rotation entry 3575 in the panel certificates modulo 47. -/
def e47_3575 : Entry := ⟨((-220,505,-440),(665,220,-80),(-80,440,545)),4,0,32⟩
/-- Rotation entry 3576 in the panel certificates modulo 47. -/
def e47_3576 : Entry := ⟨((-680,185,20),(160,620,-295),(-95,-280,-640)),4,0,43⟩
/-- Rotation entry 3577 in the panel certificates modulo 47. -/
def e47_3577 : Entry := ⟨((27,414,570),(510,-405,270),(-486,-402,315)),0,4,1⟩
/-- Rotation entry 3578 in the panel certificates modulo 47. -/
def e47_3578 : Entry := ⟨((-575,-80,400),(400,25,580),(80,-700,-25)),1,0,21⟩
/-- Rotation entry 3579 in the panel certificates modulo 47. -/
def e47_3579 : Entry := ⟨((-680,-160,95),(185,-620,280),(20,295,640)),4,0,21⟩
/-- Rotation entry 3580 in the panel certificates modulo 47. -/
def e47_3580 : Entry := ⟨((-294,-117,630),(-558,-294,-315),(-315,630,-30)),0,1,29⟩
/-- Rotation entry 3581 in the panel certificates modulo 47. -/
def e47_3581 : Entry := ⟨((-594,-342,165),(270,-165,630),(-267,594,270)),0,1,38⟩
/-- Rotation entry 3582 in the panel certificates modulo 47. -/
def e47_3582 : Entry := ⟨((-315,630,30),(558,294,-315),(294,117,630)),0,1,43⟩
/-- Rotation entry 3583 in the panel certificates modulo 47. -/
def e47_3583 : Entry := ⟨((200,500,455),(196,-497,460),(-647,4,280)),1,1,44⟩
/-- Rotation entry 3584 in the panel certificates modulo 47. -/
def e47_3584 : Entry := ⟨((0,-705,0),(423,0,-564),(-564,0,-423)),0,3,0⟩
/-- Rotation entry 3585 in the panel certificates modulo 47. -/
def e47_3585 : Entry := ⟨((-520,-385,-280),(-140,520,-455),(-455,280,460)),1,0,2⟩
/-- Rotation entry 3586 in the panel certificates modulo 47. -/
def e47_3586 : Entry := ⟨((-575,400,-80),(80,-25,-700),(-400,-580,-25)),1,0,3⟩
/-- Rotation entry 3587 in the panel certificates modulo 47. -/
def e47_3587 : Entry := ⟨((-270,405,-510),(462,-270,-459),(-459,-510,-162)),0,2,19⟩
/-- Rotation entry 3588 in the panel certificates modulo 47. -/
def e47_3588 : Entry := ⟨((-594,165,-342),(267,-270,-594),(270,630,-165)),0,2,32⟩
/-- Rotation entry 3589 in the panel certificates modulo 47. -/
def e47_3589 : Entry := ⟨((-655,20,260),(-92,640,-281),(244,295,592)),1,2,47⟩
/-- Rotation entry 3590 in the panel certificates modulo 47. -/
def e47_3590 : Entry := ⟨((-20,-680,-185),(-295,-160,620),(-640,95,-280)),1,0,41⟩
/-- Rotation entry 3591 in the panel certificates modulo 47. -/
def e47_3591 : Entry := ⟨((400,-200,-545),(295,-500,400),(-500,-455,-200)),1,0,48⟩
/-- Rotation entry 3592 in the panel certificates modulo 47. -/
def e47_3592 : Entry := ⟨((-20,-620,-335),(-260,-305,580),(-655,140,-220)),1,0,12⟩
/-- Rotation entry 3593 in the panel certificates modulo 47. -/
def e47_3593 : Entry := ⟨((-460,-280,455),(280,385,520),(-455,520,-140)),1,0,18⟩
/-- Rotation entry 3594 in the panel certificates modulo 47. -/
def e47_3594 : Entry := ⟨((-185,-620,280),(680,-160,95),(-20,295,640)),1,0,24⟩
/-- Rotation entry 3595 in the panel certificates modulo 47. -/
def e47_3595 : Entry := ⟨((-620,-305,-140),(20,260,-655),(-335,580,220)),1,0,40⟩
/-- Rotation entry 3596 in the panel certificates modulo 47. -/
def e47_3596 : Entry := ⟨((-27,-486,510),(570,-315,-270),(-414,-402,-405)),0,1,32⟩
/-- Rotation entry 3597 in the panel certificates modulo 47. -/
def e47_3597 : Entry := ⟨((-315,-570,270),(-402,414,405),(-486,27,-510)),0,1,40⟩
/-- Rotation entry 3598 in the panel certificates modulo 47. -/
def e47_3598 : Entry := ⟨((-618,-126,315),(315,30,630),(-126,693,30)),0,4,32⟩
/-- Rotation entry 3599 in the panel certificates modulo 47. -/
def e47_3599 : Entry := ⟨((-487,-400,-316),(160,295,-620),(-484,500,113)),1,2,32⟩
/-- Rotation entry 3600 in the panel certificates modulo 47. -/
def e47_3600 : Entry := ⟨((-640,-295,20),(-95,160,-680),(-280,620,185)),1,0,13⟩
/-- Rotation entry 3601 in the panel certificates modulo 47. -/
def e47_3601 : Entry := ⟨((-580,305,260),(335,620,20),(220,-140,655)),1,0,14⟩
/-- Rotation entry 3602 in the panel certificates modulo 47. -/
def e47_3602 : Entry := ⟨((-603,270,246),(354,315,522),(-90,-570,405)),0,2,16⟩
/-- Rotation entry 3603 in the panel certificates modulo 47. -/
def e47_3603 : Entry := ⟨((-666,-90,-213),(-165,-270,630),(-162,645,234)),0,2,26⟩
/-- Rotation entry 3604 in the panel certificates modulo 47. -/
def e47_3604 : Entry := ⟨((-126,30,-693),(-315,-630,30),(-618,315,126)),0,2,36⟩
/-- Rotation entry 3605 in the panel certificates modulo 47. -/
def e47_3605 : Entry := ⟨((-486,510,27),(402,405,-414),(315,270,570)),0,2,37⟩
/-- Rotation entry 3606 in the panel certificates modulo 47. -/
def e47_3606 : Entry := ⟨((-594,-270,-267),(-342,165,594),(-165,630,-270)),0,2,46⟩
/-- Rotation entry 3607 in the panel certificates modulo 47. -/
def e47_3607 : Entry := ⟨((-246,405,522),(-270,-570,315),(-603,90,-354)),0,2,48⟩
/-- Rotation entry 3608 in the panel certificates modulo 47. -/
def e47_3608 : Entry := ⟨((-603,90,354),(-270,-570,-315),(-246,405,-522)),0,3,26⟩
/-- Rotation entry 3609 in the panel certificates modulo 47. -/
def e47_3609 : Entry := ⟨((-315,630,-30),(-126,-30,693),(-618,-315,-126)),0,3,29⟩
/-- Rotation entry 3610 in the panel certificates modulo 47. -/
def e47_3610 : Entry := ⟨((-486,510,-27),(315,270,-570),(402,405,414)),0,3,35⟩
/-- Rotation entry 3611 in the panel certificates modulo 47. -/
def e47_3611 : Entry := ⟨((-162,645,-234),(666,90,-213),(165,270,630)),0,3,48⟩
/-- Rotation entry 3612 in the panel certificates modulo 47. -/
def e47_3612 : Entry := ⟨((-315,294,-558),(630,117,-294),(30,630,315)),0,5,35⟩
/-- Rotation entry 3613 in the panel certificates modulo 47. -/
def e47_3613 : Entry := ⟨((-570,270,-315),(-405,-246,522),(-90,-603,-354)),0,5,36⟩
/-- Rotation entry 3614 in the panel certificates modulo 47. -/
def e47_3614 : Entry := ⟨((-641,280,88),(280,520,385),(-88,-385,584)),1,3,16⟩
/-- Rotation entry 3615 in the panel certificates modulo 47. -/
def e47_3615 : Entry := ⟨((-689,140,-52),(-52,-455,-536),(140,520,-455)),4,2,7⟩
/-- Rotation entry 3616 in the panel certificates modulo 47. -/
def e47_3616 : Entry := ⟨((-28,700,79),(704,25,28),(-25,-80,700)),4,3,16⟩
/-- Rotation entry 3617 in the panel certificates modulo 47. -/
def e47_3617 : Entry := ⟨((-655,-20,-260),(244,-295,-592),(92,640,-281)),4,3,46⟩
/-- Rotation entry 3618 in the panel certificates modulo 47. -/
def e47_3618 : Entry := ⟨((-94,-235,-658),(517,-470,94),(470,470,-235)),1,3,0⟩
/-- Rotation entry 3619 in the panel certificates modulo 47. -/
def e47_3619 : Entry := ⟨((-20,-335,-620),(260,-580,305),(-655,-220,140)),1,0,5⟩
/-- Rotation entry 3620 in the panel certificates modulo 47. -/
def e47_3620 : Entry := ⟨((-270,267,-594),(165,-594,-342),(-630,-270,165)),0,5,41⟩
/-- Rotation entry 3621 in the panel certificates modulo 47. -/
def e47_3621 : Entry := ⟨((-620,-295,-160),(280,-640,95),(185,-20,-680)),4,0,25⟩
/-- Rotation entry 3622 in the panel certificates modulo 47. -/
def e47_3622 : Entry := ⟨((-545,200,-400),(-400,-500,295),(-200,455,500)),4,0,34⟩
/-- Rotation entry 3623 in the panel certificates modulo 47. -/
def e47_3623 : Entry := ⟨((-651,270,18),(270,645,90),(-18,-90,699)),0,3,11⟩
/-- Rotation entry 3624 in the panel certificates modulo 47. -/
def e47_3624 : Entry := ⟨((-680,95,-160),(185,280,-620),(-20,-640,-295)),4,0,3⟩
/-- Rotation entry 3625 in the panel certificates modulo 47. -/
def e47_3625 : Entry := ⟨((-280,385,520),(-455,-520,140),(-460,280,-455)),4,0,15⟩
/-- Rotation entry 3626 in the panel certificates modulo 47. -/
def e47_3626 : Entry := ⟨((-295,400,-500),(-400,-545,-200),(-500,200,455)),4,0,28⟩
/-- Rotation entry 3627 in the panel certificates modulo 47. -/
def e47_3627 : Entry := ⟨((-270,645,-90),(-18,90,699),(-651,-270,18)),0,3,4⟩
/-- Rotation entry 3628 in the panel certificates modulo 47. -/
def e47_3628 : Entry := ⟨((-510,-270,-405),(162,459,-510),(-459,462,270)),0,4,4⟩
/-- Rotation entry 3629 in the panel certificates modulo 47. -/
def e47_3629 : Entry := ⟨((-30,315,-630),(-126,618,315),(-693,-126,-30)),0,4,34⟩
/-- Rotation entry 3630 in the panel certificates modulo 47. -/
def e47_3630 : Entry := ⟨((-270,-315,-570),(246,522,-405),(-603,354,90)),0,4,46⟩
/-- Rotation entry 3631 in the panel certificates modulo 47. -/
def e47_3631 : Entry := ⟨((-405,510,-270),(270,459,462),(-510,-162,459)),0,5,7⟩
/-- Rotation entry 3632 in the panel certificates modulo 47. -/
def e47_3632 : Entry := ⟨((-315,486,-402),(270,510,405),(-570,-27,414)),0,5,15⟩
/-- Rotation entry 3633 in the panel certificates modulo 47. -/
def e47_3633 : Entry := ⟨((-196,460,-497),(647,280,4),(-200,455,500)),4,3,34⟩
/-- Rotation entry 3634 in the panel certificates modulo 47. -/
def e47_3634 : Entry := ⟨((95,680,-160),(280,-185,-620),(640,-20,295)),1,0,19⟩
/-- Rotation entry 3635 in the panel certificates modulo 47. -/
def e47_3635 : Entry := ⟨((-171,570,-378),(678,90,-171),(90,405,570)),0,2,13⟩
/-- Rotation entry 3636 in the panel certificates modulo 47. -/
def e47_3636 : Entry := ⟨((-270,630,165),(-594,-165,-342),(-267,-270,594)),0,2,39⟩
/-- Rotation entry 3637 in the panel certificates modulo 47. -/
def e47_3637 : Entry := ⟨((25,-80,700),(-28,-700,-79),(-704,25,28)),1,2,17⟩
/-- Rotation entry 3638 in the panel certificates modulo 47. -/
def e47_3638 : Entry := ⟨((280,620,-185),(-95,-160,-680),(-640,295,20)),3,0,18⟩
/-- Rotation entry 3639 in the panel certificates modulo 47. -/
def e47_3639 : Entry := ⟨((185,280,620),(-20,-640,295),(-680,95,160)),3,0,22⟩
/-- Rotation entry 3640 in the panel certificates modulo 47. -/
def e47_3640 : Entry := ⟨((220,335,580),(140,-620,305),(-655,-20,260)),3,0,28⟩
/-- Rotation entry 3641 in the panel certificates modulo 47. -/
def e47_3641 : Entry := ⟨((220,440,505),(80,-545,440),(-665,80,220)),3,0,36⟩
/-- Rotation entry 3642 in the panel certificates modulo 47. -/
def e47_3642 : Entry := ⟨((-213,-90,666),(-234,-645,-162),(-630,270,-165)),0,2,40⟩
/-- Rotation entry 3643 in the panel certificates modulo 47. -/
def e47_3643 : Entry := ⟨((-270,510,405),(-459,162,-510),(462,459,-270)),0,4,18⟩
/-- Rotation entry 3644 in the panel certificates modulo 47. -/
def e47_3644 : Entry := ⟨((-603,354,-90),(-270,-315,570),(246,522,405)),0,4,28⟩
/-- Rotation entry 3645 in the panel certificates modulo 47. -/
def e47_3645 : Entry := ⟨((-234,162,645),(-213,-666,90),(-630,165,-270)),0,4,35⟩
/-- Rotation entry 3646 in the panel certificates modulo 47. -/
def e47_3646 : Entry := ⟨((-126,618,-315),(693,126,-30),(-30,315,630)),0,4,40⟩
/-- Rotation entry 3647 in the panel certificates modulo 47. -/
def e47_3647 : Entry := ⟨((-315,570,-270),(-486,-27,510),(402,414,405)),0,4,41⟩
/-- Rotation entry 3648 in the panel certificates modulo 47. -/
def e47_3648 : Entry := ⟨((-295,620,-160),(-524,-335,-332),(-368,-20,601)),1,2,35⟩
/-- Rotation entry 3649 in the panel certificates modulo 47. -/
def e47_3649 : Entry := ⟨((88,505,484),(391,-440,388),(580,220,-335)),1,2,36⟩
/-- Rotation entry 3650 in the panel certificates modulo 47. -/
def e47_3650 : Entry := ⟨((80,545,440),(664,-200,127),(-223,-400,536)),1,2,43⟩
/-- Rotation entry 3651 in the panel certificates modulo 47. -/
def e47_3651 : Entry := ⟨((-400,295,500),(-556,-20,-433),(167,640,-244)),3,2,35⟩
/-- Rotation entry 3652 in the panel certificates modulo 47. -/
def e47_3652 : Entry := ⟨((-30,630,315),(-630,-165,270),(-315,270,-570)),0,0,30⟩
/-- Rotation entry 3653 in the panel certificates modulo 47. -/
def e47_3653 : Entry := ⟨((594,270,267),(-342,165,594),(-165,630,-270)),0,2,46⟩
/-- Rotation entry 3654 in the panel certificates modulo 47. -/
def e47_3654 : Entry := ⟨((-90,270,645),(-213,-630,234),(666,-165,162)),0,3,7⟩
/-- Rotation entry 3655 in the panel certificates modulo 47. -/
def e47_3655 : Entry := ⟨((405,510,270),(414,-27,-570),(402,-486,315)),0,4,21⟩
/-- Rotation entry 3656 in the panel certificates modulo 47. -/
def e47_3656 : Entry := ⟨((-80,-575,400),(25,400,580),(-700,80,-25)),1,0,9⟩
/-- Rotation entry 3657 in the panel certificates modulo 47. -/
def e47_3657 : Entry := ⟨((-160,-680,95),(-620,185,280),(295,20,640)),3,0,9⟩
/-- Rotation entry 3658 in the panel certificates modulo 47. -/
def e47_3658 : Entry := ⟨((-315,-630,-30),(-294,117,630),(558,-294,315)),0,4,38⟩
/-- Rotation entry 3659 in the panel certificates modulo 47. -/
def e47_3659 : Entry := ⟨((-117,-294,630),(-294,-558,-315),(630,-315,-30)),0,4,48⟩
/-- Rotation entry 3660 in the panel certificates modulo 47. -/
def e47_3660 : Entry := ⟨((500,200,455),(-497,196,460),(4,-647,280)),1,4,25⟩
/-- Rotation entry 3661 in the panel certificates modulo 47. -/
def e47_3661 : Entry := ⟨((505,-220,-440),(220,665,-80),(440,-80,545)),3,0,41⟩
/-- Rotation entry 3662 in the panel certificates modulo 47. -/
def e47_3662 : Entry := ⟨((-459,-462,-270),(-510,270,405),(162,-459,510)),0,1,5⟩
/-- Rotation entry 3663 in the panel certificates modulo 47. -/
def e47_3663 : Entry := ⟨((-630,-165,270),(-234,-162,-645),(213,-666,90)),0,1,30⟩
/-- Rotation entry 3664 in the panel certificates modulo 47. -/
def e47_3664 : Entry := ⟨((-315,-270,-570),(522,246,-405),(354,-603,90)),0,1,37⟩
/-- Rotation entry 3665 in the panel certificates modulo 47. -/
def e47_3665 : Entry := ⟨((162,-165,666),(-234,630,213),(-645,-270,90)),0,2,20⟩
/-- Rotation entry 3666 in the panel certificates modulo 47. -/
def e47_3666 : Entry := ⟨((-295,-640,20),(160,-95,-680),(620,-280,185)),1,0,10⟩
/-- Rotation entry 3667 in the panel certificates modulo 47. -/
def e47_3667 : Entry := ⟨((270,-570,-315),(-246,-405,522),(-603,-90,-354)),0,2,27⟩
/-- Rotation entry 3668 in the panel certificates modulo 47. -/
def e47_3668 : Entry := ⟨((294,-315,-558),(117,630,-294),(630,30,315)),0,2,28⟩
/-- Rotation entry 3669 in the panel certificates modulo 47. -/
def e47_3669 : Entry := ⟨((-27,-510,-486),(-570,-270,315),(414,-405,402)),0,2,29⟩
/-- Rotation entry 3670 in the panel certificates modulo 47. -/
def e47_3670 : Entry := ⟨((-270,-570,315),(-246,405,522),(603,-90,354)),0,2,48⟩
/-- Rotation entry 3671 in the panel certificates modulo 47. -/
def e47_3671 : Entry := ⟨((270,-603,246),(315,354,522),(-570,-90,405)),0,5,23⟩
/-- Rotation entry 3672 in the panel certificates modulo 47. -/
def e47_3672 : Entry := ⟨((30,-126,-693),(-630,-315,30),(315,-618,126)),0,5,27⟩
/-- Rotation entry 3673 in the panel certificates modulo 47. -/
def e47_3673 : Entry := ⟨((405,-246,522),(-570,-270,315),(90,-603,-354)),0,5,29⟩
/-- Rotation entry 3674 in the panel certificates modulo 47. -/
def e47_3674 : Entry := ⟨((-270,-594,-267),(165,-342,594),(630,-165,-270)),0,5,37⟩
/-- Rotation entry 3675 in the panel certificates modulo 47. -/
def e47_3675 : Entry := ⟨((-90,-666,-213),(-270,-165,630),(645,-162,234)),0,5,43⟩
/-- Rotation entry 3676 in the panel certificates modulo 47. -/
def e47_3676 : Entry := ⟨((510,-486,27),(405,402,-414),(270,315,570)),0,5,46⟩
/-- Rotation entry 3677 in the panel certificates modulo 47. -/
def e47_3677 : Entry := ⟨((270,-510,405),(-570,27,414),(315,486,402)),0,6,20⟩
/-- Rotation entry 3678 in the panel certificates modulo 47. -/
def e47_3678 : Entry := ⟨((510,-486,-27),(270,315,-570),(405,402,414)),0,6,28⟩
/-- Rotation entry 3679 in the panel certificates modulo 47. -/
def e47_3679 : Entry := ⟨((90,-603,354),(-570,-270,-315),(405,-246,-522)),0,6,43⟩
/-- Rotation entry 3680 in the panel certificates modulo 47. -/
def e47_3680 : Entry := ⟨((280,-641,88),(520,280,385),(-385,-88,584)),1,6,23⟩
/-- Rotation entry 3681 in the panel certificates modulo 47. -/
def e47_3681 : Entry := ⟨((385,-520,280),(584,385,-88),(-88,280,641)),3,2,12⟩
/-- Rotation entry 3682 in the panel certificates modulo 47. -/
def e47_3682 : Entry := ⟨((140,-689,-52),(-455,-52,-536),(520,140,-455)),3,5,12⟩
/-- Rotation entry 3683 in the panel certificates modulo 47. -/
def e47_3683 : Entry := ⟨((700,-28,79),(25,704,28),(-80,-25,700)),3,6,23⟩
/-- Rotation entry 3684 in the panel certificates modulo 47. -/
def e47_3684 : Entry := ⟨((200,-545,-400),(-500,-400,295),(455,-200,500)),3,0,33⟩
/-- Rotation entry 3685 in the panel certificates modulo 47. -/
def e47_3685 : Entry := ⟨((220,-505,-440),(-80,440,-545),(-665,-220,-80)),3,0,42⟩
/-- Rotation entry 3686 in the panel certificates modulo 47. -/
def e47_3686 : Entry := ⟨((267,-270,-594),(-594,165,-342),(-270,-630,165)),0,2,32⟩
/-- Rotation entry 3687 in the panel certificates modulo 47. -/
def e47_3687 : Entry := ⟨((-235,-94,-658),(-470,517,94),(470,470,-235)),1,6,0⟩
/-- Rotation entry 3688 in the panel certificates modulo 47. -/
def e47_3688 : Entry := ⟨((-335,-20,-620),(-580,260,305),(-220,-655,140)),1,0,20⟩
/-- Rotation entry 3689 in the panel certificates modulo 47. -/
def e47_3689 : Entry := ⟨((459,-510,162),(-462,-270,459),(270,405,510)),0,2,17⟩
/-- Rotation entry 3690 in the panel certificates modulo 47. -/
def e47_3690 : Entry := ⟨((270,-651,18),(645,270,90),(-90,-18,699)),0,6,18⟩
/-- Rotation entry 3691 in the panel certificates modulo 47. -/
def e47_3691 : Entry := ⟨((400,-575,-80),(-25,80,-700),(-580,-400,-25)),1,0,17⟩
/-- Rotation entry 3692 in the panel certificates modulo 47. -/
def e47_3692 : Entry := ⟨((385,-280,520),(-520,-455,140),(280,-460,-455)),3,0,4⟩
/-- Rotation entry 3693 in the panel certificates modulo 47. -/
def e47_3693 : Entry := ⟨((95,-680,-160),(280,185,-620),(-640,-20,-295)),3,0,17⟩
/-- Rotation entry 3694 in the panel certificates modulo 47. -/
def e47_3694 : Entry := ⟨((-545,-400,-200),(400,-295,-500),(200,-500,455)),3,0,35⟩
/-- Rotation entry 3695 in the panel certificates modulo 47. -/
def e47_3695 : Entry := ⟨((80,-545,440),(220,440,505),(665,-80,-220)),3,0,36⟩
/-- Rotation entry 3696 in the panel certificates modulo 47. -/
def e47_3696 : Entry := ⟨((315,-30,-630),(618,-126,315),(-126,-693,-30)),0,1,33⟩
/-- Rotation entry 3697 in the panel certificates modulo 47. -/
def e47_3697 : Entry := ⟨((486,-315,-402),(510,270,405),(-27,-570,414)),0,2,4⟩
/-- Rotation entry 3698 in the panel certificates modulo 47. -/
def e47_3698 : Entry := ⟨((510,-405,-270),(459,270,462),(-162,-510,459)),0,2,12⟩
/-- Rotation entry 3699 in the panel certificates modulo 47. -/
def e47_3699 : Entry := ⟨((270,-405,510),(462,-270,-459),(-459,-510,-162)),0,2,19⟩
/-- Rotation entry 3700 in the panel certificates modulo 47. -/
def e47_3700 : Entry := ⟨((645,-270,-90),(90,-18,699),(-270,-651,18)),0,6,15⟩
/-- Rotation entry 3701 in the panel certificates modulo 47. -/
def e47_3701 : Entry := ⟨((460,-196,-497),(280,647,4),(455,-200,500)),3,6,33⟩
/-- Rotation entry 3702 in the panel certificates modulo 47. -/
def e47_3702 : Entry := ⟨((-385,-520,-280),(520,-140,-455),(280,-455,460)),1,0,8⟩
/-- Rotation entry 3703 in the panel certificates modulo 47. -/
def e47_3703 : Entry := ⟨((-414,-570,-27),(-402,315,-486),(405,-270,-510)),0,2,6⟩
/-- Rotation entry 3704 in the panel certificates modulo 47. -/
def e47_3704 : Entry := ⟨((270,-645,-90),(-18,90,-699),(-651,-270,-18)),0,2,10⟩
/-- Rotation entry 3705 in the panel certificates modulo 47. -/
def e47_3705 : Entry := ⟨((354,-90,-603),(-315,570,-270),(-522,-405,-246)),0,2,41⟩
/-- Rotation entry 3706 in the panel certificates modulo 47. -/
def e47_3706 : Entry := ⟨((234,-645,162),(-213,90,666),(630,270,165)),0,2,31⟩
/-- Rotation entry 3707 in the panel certificates modulo 47. -/
def e47_3707 : Entry := ⟨((-200,400,-545),(-500,295,400),(-455,-500,-200)),1,0,29⟩
/-- Rotation entry 3708 in the panel certificates modulo 47. -/
def e47_3708 : Entry := ⟨((-620,-185,280),(-160,680,95),(295,-20,640)),1,0,1⟩
/-- Rotation entry 3709 in the panel certificates modulo 47. -/
def e47_3709 : Entry := ⟨((-280,-460,455),(385,280,520),(520,-455,-140)),1,0,11⟩
/-- Rotation entry 3710 in the panel certificates modulo 47. -/
def e47_3710 : Entry := ⟨((-305,-620,-140),(260,20,-655),(580,-335,220)),1,0,39⟩
/-- Rotation entry 3711 in the panel certificates modulo 47. -/
def e47_3711 : Entry := ⟨((-126,-618,315),(30,315,630),(693,-126,30)),0,1,41⟩
/-- Rotation entry 3712 in the panel certificates modulo 47. -/
def e47_3712 : Entry := ⟨((-570,-315,270),(414,-402,405),(27,-486,-510)),0,4,39⟩
/-- Rotation entry 3713 in the panel certificates modulo 47. -/
def e47_3713 : Entry := ⟨((-486,-27,510),(-315,570,-270),(-402,-414,-405)),0,4,41⟩
/-- Rotation entry 3714 in the panel certificates modulo 47. -/
def e47_3714 : Entry := ⟨((405,-270,-510),(-270,462,-459),(-510,-459,-162)),0,5,6⟩
/-- Rotation entry 3715 in the panel certificates modulo 47. -/
def e47_3715 : Entry := ⟨((-20,-680,-185),(148,-185,664),(689,20,-148)),1,2,41⟩
/-- Rotation entry 3716 in the panel certificates modulo 47. -/
def e47_3716 : Entry := ⟨((80,575,400),(25,400,-580),(700,-80,-25)),2,0,8⟩
/-- Rotation entry 3717 in the panel certificates modulo 47. -/
def e47_3717 : Entry := ⟨((260,-580,305),(-20,-335,-620),(655,220,-140)),1,0,5⟩
/-- Rotation entry 3718 in the panel certificates modulo 47. -/
def e47_3718 : Entry := ⟨((-580,260,305),(-335,-20,-620),(220,655,-140)),1,0,20⟩
/-- Rotation entry 3719 in the panel certificates modulo 47. -/
def e47_3719 : Entry := ⟨((94,517,470),(-235,470,-470),(658,94,-235)),2,1,0⟩
/-- Rotation entry 3720 in the panel certificates modulo 47. -/
def e47_3720 : Entry := ⟨((-235,-470,470),(-658,94,-235),(-94,517,470)),3,4,0⟩
/-- Rotation entry 3721 in the panel certificates modulo 47. -/
def e47_3721 : Entry := ⟨((-470,-235,470),(94,-658,-235),(517,-94,470)),4,1,0⟩
/-- Rotation entry 3722 in the panel certificates modulo 47. -/
def e47_3722 : Entry := ⟨((522,-405,-246),(315,570,-270),(-354,-90,-603)),0,3,40⟩
end Sun273568.Panels
