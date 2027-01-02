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
noncomputable def e47x0 : Entry := ⟨((705,0,0),(0,0,-705),(0,705,0)),0,0,0⟩
/-- Rotation entry 1 in the panel certificates modulo 47. -/
noncomputable def e47x1 : Entry := ⟨((0,0,-705),(-705,0,0),(0,-705,0)),0,0,0⟩
/-- Rotation entry 2 in the panel certificates modulo 47. -/
noncomputable def e47x2 : Entry := ⟨((470,-235,470),(-235,470,470),(470,470,-235)),1,0,0⟩
/-- Rotation entry 3 in the panel certificates modulo 47. -/
noncomputable def e47x3 : Entry := ⟨((470,-470,-235),(235,470,-470),(470,235,470)),3,0,0⟩
/-- Rotation entry 4 in the panel certificates modulo 47. -/
noncomputable def e47x4 : Entry := ⟨((235,470,470),(-470,-235,470),(470,-470,235)),4,0,0⟩
/-- Rotation entry 5 in the panel certificates modulo 47. -/
noncomputable def e47x5 : Entry := ⟨((423,564,0),(-564,423,0),(0,0,705)),0,1,0⟩
/-- Rotation entry 6 in the panel certificates modulo 47. -/
noncomputable def e47x6 : Entry := ⟨((423,0,564),(0,-705,0),(564,0,-423)),0,2,0⟩
/-- Rotation entry 7 in the panel certificates modulo 47. -/
noncomputable def e47x7 : Entry := ⟨((564,423,0),(-423,564,0),(0,0,-705)),0,4,0⟩
/-- Rotation entry 8 in the panel certificates modulo 47. -/
noncomputable def e47x8 : Entry := ⟨((705,0,0),(0,-423,-564),(0,-564,423)),0,5,0⟩
/-- Rotation entry 9 in the panel certificates modulo 47. -/
noncomputable def e47x9 : Entry := ⟨((235,-470,470),(94,-470,-517),(658,235,-94)),2,3,0⟩
/-- Rotation entry 10 in the panel certificates modulo 47. -/
noncomputable def e47x10 : Entry := ⟨((235,658,-94),(-470,235,470),(-470,94,-517)),2,6,0⟩
/-- Rotation entry 11 in the panel certificates modulo 47. -/
noncomputable def e47x11 : Entry := ⟨((470,-470,-235),(470,235,470),(235,470,-470)),3,0,0⟩
/-- Rotation entry 12 in the panel certificates modulo 47. -/
noncomputable def e47x12 : Entry := ⟨((0,-564,-423),(0,-423,564),(705,0,0)),0,6,0⟩
/-- Rotation entry 13 in the panel certificates modulo 47. -/
noncomputable def e47x13 : Entry := ⟨((94,470,-517),(-658,235,94),(235,470,470)),4,3,0⟩
/-- Rotation entry 14 in the panel certificates modulo 47. -/
noncomputable def e47x14 : Entry := ⟨((-235,470,-470),(-470,-470,-235),(470,-235,-470)),2,0,0⟩
/-- Rotation entry 15 in the panel certificates modulo 47. -/
noncomputable def e47x15 : Entry := ⟨((470,-470,235),(-470,-517,-94),(235,-94,-658)),4,6,0⟩
/-- Rotation entry 16 in the panel certificates modulo 47. -/
noncomputable def e47x16 : Entry := ⟨((-705,0,0),(0,0,-705),(0,705,0)),0,0,0⟩
/-- Rotation entry 17 in the panel certificates modulo 47. -/
noncomputable def e47x17 : Entry := ⟨((0,0,-705),(705,0,0),(0,-705,0)),0,0,0⟩
/-- Rotation entry 18 in the panel certificates modulo 47. -/
noncomputable def e47x18 : Entry := ⟨((-235,470,470),(470,-235,470),(-470,-470,235)),1,0,0⟩
/-- Rotation entry 19 in the panel certificates modulo 47. -/
noncomputable def e47x19 : Entry := ⟨((-470,-470,-235),(-235,470,-470),(-470,235,470)),2,0,0⟩
/-- Rotation entry 20 in the panel certificates modulo 47. -/
noncomputable def e47x20 : Entry := ⟨((-470,-235,470),(235,470,470),(-470,470,-235)),4,0,0⟩
/-- Rotation entry 21 in the panel certificates modulo 47. -/
noncomputable def e47x21 : Entry := ⟨((-564,423,0),(423,564,0),(0,0,-705)),0,1,0⟩
/-- Rotation entry 22 in the panel certificates modulo 47. -/
noncomputable def e47x22 : Entry := ⟨((-423,0,564),(0,-705,0),(-564,0,-423)),0,3,0⟩
/-- Rotation entry 23 in the panel certificates modulo 47. -/
noncomputable def e47x23 : Entry := ⟨((-423,564,0),(564,423,0),(0,0,705)),0,4,0⟩
/-- Rotation entry 24 in the panel certificates modulo 47. -/
noncomputable def e47x24 : Entry := ⟨((-705,0,0),(0,-423,-564),(0,-564,423)),0,5,0⟩
/-- Rotation entry 25 in the panel certificates modulo 47. -/
noncomputable def e47x25 : Entry := ⟨((-235,-470,470),(-94,-470,-517),(-658,235,-94)),3,2,0⟩
/-- Rotation entry 26 in the panel certificates modulo 47. -/
noncomputable def e47x26 : Entry := ⟨((-235,658,-94),(470,235,470),(470,94,-517)),3,6,0⟩
/-- Rotation entry 27 in the panel certificates modulo 47. -/
noncomputable def e47x27 : Entry := ⟨((-470,-470,-235),(-470,235,470),(-235,470,-470)),2,0,0⟩
/-- Rotation entry 28 in the panel certificates modulo 47. -/
noncomputable def e47x28 : Entry := ⟨((0,-564,-423),(0,-423,564),(-705,0,0)),0,6,0⟩
/-- Rotation entry 29 in the panel certificates modulo 47. -/
noncomputable def e47x29 : Entry := ⟨((-94,470,-517),(658,235,94),(-235,470,470)),1,2,0⟩
/-- Rotation entry 30 in the panel certificates modulo 47. -/
noncomputable def e47x30 : Entry := ⟨((235,470,-470),(470,-470,-235),(-470,-235,-470)),3,0,0⟩
/-- Rotation entry 31 in the panel certificates modulo 47. -/
noncomputable def e47x31 : Entry := ⟨((-470,-470,235),(470,-517,-94),(-235,-94,-658)),1,6,0⟩
/-- Rotation entry 32 in the panel certificates modulo 47. -/
noncomputable def e47x32 : Entry := ⟨((470,470,-235),(235,-470,-470),(-470,235,-470)),1,0,0⟩
/-- Rotation entry 33 in the panel certificates modulo 47. -/
noncomputable def e47x33 : Entry := ⟨((-470,470,-235),(-235,-470,-470),(470,235,-470)),4,0,0⟩
/-- Rotation entry 34 in the panel certificates modulo 47. -/
noncomputable def e47x34 : Entry := ⟨((235,-470,-470),(470,470,-235),(470,-235,470)),1,0,0⟩
/-- Rotation entry 35 in the panel certificates modulo 47. -/
noncomputable def e47x35 : Entry := ⟨((0,-705,0),(-423,0,564),(564,0,423)),0,3,0⟩
/-- Rotation entry 36 in the panel certificates modulo 47. -/
noncomputable def e47x36 : Entry := ⟨((564,423,0),(0,0,705),(423,-564,0)),0,4,0⟩
/-- Rotation entry 37 in the panel certificates modulo 47. -/
noncomputable def e47x37 : Entry := ⟨((-517,-470,94),(-94,235,658),(470,-470,235)),4,2,0⟩
/-- Rotation entry 38 in the panel certificates modulo 47. -/
noncomputable def e47x38 : Entry := ⟨((570,-90,-405),(-405,-270,-510),(90,-645,270)),0,0,3⟩
/-- Rotation entry 39 in the panel certificates modulo 47. -/
noncomputable def e47x39 : Entry := ⟨((405,90,-570),(510,270,405),(270,-645,90)),0,0,4⟩
/-- Rotation entry 40 in the panel certificates modulo 47. -/
noncomputable def e47x40 : Entry := ⟨((510,-270,-405),(-405,90,-570),(270,645,-90)),0,0,5⟩
/-- Rotation entry 41 in the panel certificates modulo 47. -/
noncomputable def e47x41 : Entry := ⟨((405,-270,-510),(-570,-90,-405),(90,645,-270)),0,0,6⟩
/-- Rotation entry 42 in the panel certificates modulo 47. -/
noncomputable def e47x42 : Entry := ⟨((405,-510,270),(-90,270,645),(570,405,-90)),0,0,7⟩
/-- Rotation entry 43 in the panel certificates modulo 47. -/
noncomputable def e47x43 : Entry := ⟨((-510,-405,270),(-270,-90,-645),(405,-570,-90)),0,0,8⟩
/-- Rotation entry 44 in the panel certificates modulo 47. -/
noncomputable def e47x44 : Entry := ⟨((510,405,270),(270,90,-645),(405,-570,90)),0,0,9⟩
/-- Rotation entry 45 in the panel certificates modulo 47. -/
noncomputable def e47x45 : Entry := ⟨((645,-90,270),(-270,-405,510),(90,-570,-405)),0,0,14⟩
/-- Rotation entry 46 in the panel certificates modulo 47. -/
noncomputable def e47x46 : Entry := ⟨((645,-270,-90),(270,510,405),(90,405,-570)),0,0,15⟩
/-- Rotation entry 47 in the panel certificates modulo 47. -/
noncomputable def e47x47 : Entry := ⟨((645,90,270),(-270,405,510),(-90,-570,405)),0,0,16⟩
/-- Rotation entry 48 in the panel certificates modulo 47. -/
noncomputable def e47x48 : Entry := ⟨((90,-570,405),(-270,-405,-510),(645,-90,-270)),0,0,17⟩
/-- Rotation entry 49 in the panel certificates modulo 47. -/
noncomputable def e47x49 : Entry := ⟨((90,-405,570),(645,270,90),(270,-510,-405)),0,0,18⟩
/-- Rotation entry 50 in the panel certificates modulo 47. -/
noncomputable def e47x50 : Entry := ⟨((270,-405,510),(-645,-90,270),(90,570,405)),0,0,19⟩
/-- Rotation entry 51 in the panel certificates modulo 47. -/
noncomputable def e47x51 : Entry := ⟨((645,270,-90),(90,-405,-570),(270,-510,405)),0,0,20⟩
/-- Rotation entry 52 in the panel certificates modulo 47. -/
noncomputable def e47x52 : Entry := ⟨((-90,-270,645),(-570,405,90),(-405,-510,-270)),0,0,21⟩
/-- Rotation entry 53 in the panel certificates modulo 47. -/
noncomputable def e47x53 : Entry := ⟨((90,-270,645),(570,405,90),(405,-510,-270)),0,0,24⟩
/-- Rotation entry 54 in the panel certificates modulo 47. -/
noncomputable def e47x54 : Entry := ⟨((-165,-630,-270),(-630,30,315),(270,-315,570)),0,0,25⟩
/-- Rotation entry 55 in the panel certificates modulo 47. -/
noncomputable def e47x55 : Entry := ⟨((-165,-270,630),(-630,315,-30),(-270,-570,-315)),0,0,26⟩
/-- Rotation entry 56 in the panel certificates modulo 47. -/
noncomputable def e47x56 : Entry := ⟨((165,-270,630),(630,315,-30),(270,-570,-315)),0,0,27⟩
/-- Rotation entry 57 in the panel certificates modulo 47. -/
noncomputable def e47x57 : Entry := ⟨((-270,-315,570),(-165,630,270),(630,30,315)),0,0,28⟩
/-- Rotation entry 58 in the panel certificates modulo 47. -/
noncomputable def e47x58 : Entry := ⟨((315,-630,30),(270,165,630),(-570,-270,315)),0,0,29⟩
/-- Rotation entry 59 in the panel certificates modulo 47. -/
noncomputable def e47x59 : Entry := ⟨((-30,-315,630),(630,270,165),(315,-570,-270)),0,0,31⟩
/-- Rotation entry 60 in the panel certificates modulo 47. -/
noncomputable def e47x60 : Entry := ⟨((315,-30,-630),(570,315,270),(270,-630,165)),0,0,33⟩
/-- Rotation entry 61 in the panel certificates modulo 47. -/
noncomputable def e47x61 : Entry := ⟨((-315,-570,-270),(30,-315,630),(630,-270,-165)),0,0,34⟩
/-- Rotation entry 62 in the panel certificates modulo 47. -/
noncomputable def e47x62 : Entry := ⟨((630,-165,270),(315,270,-570),(30,630,315)),0,0,35⟩
/-- Rotation entry 63 in the panel certificates modulo 47. -/
noncomputable def e47x63 : Entry := ⟨((-315,-630,30),(-270,165,630),(570,-270,315)),0,0,36⟩
/-- Rotation entry 64 in the panel certificates modulo 47. -/
noncomputable def e47x64 : Entry := ⟨((630,-165,-270),(30,630,-315),(315,270,570)),0,0,37⟩
/-- Rotation entry 65 in the panel certificates modulo 47. -/
noncomputable def e47x65 : Entry := ⟨((-315,-630,-30),(-270,165,-630),(-570,270,315)),0,0,38⟩
/-- Rotation entry 66 in the panel certificates modulo 47. -/
noncomputable def e47x66 : Entry := ⟨((270,-630,-165),(570,315,-270),(-315,30,-630)),0,0,39⟩
/-- Rotation entry 67 in the panel certificates modulo 47. -/
noncomputable def e47x67 : Entry := ⟨((30,-315,-630),(315,570,-270),(630,-270,165)),0,0,40⟩
/-- Rotation entry 68 in the panel certificates modulo 47. -/
noncomputable def e47x68 : Entry := ⟨((-270,-630,-165),(-570,315,-270),(315,30,-630)),0,0,42⟩
/-- Rotation entry 69 in the panel certificates modulo 47. -/
noncomputable def e47x69 : Entry := ⟨((315,-630,-30),(270,165,-630),(570,270,315)),0,0,43⟩
/-- Rotation entry 70 in the panel certificates modulo 47. -/
noncomputable def e47x70 : Entry := ⟨((-270,-315,-570),(630,30,-315),(165,-630,270)),0,0,46⟩
/-- Rotation entry 71 in the panel certificates modulo 47. -/
noncomputable def e47x71 : Entry := ⟨((270,-315,-570),(-630,30,-315),(-165,-630,270)),0,0,47⟩
/-- Rotation entry 72 in the panel certificates modulo 47. -/
noncomputable def e47x72 : Entry := ⟨((-20,-620,335),(-655,140,220),(-260,-305,-580)),2,0,1⟩
/-- Rotation entry 73 in the panel certificates modulo 47. -/
noncomputable def e47x73 : Entry := ⟨((700,25,80),(25,580,-400),(80,-400,-575)),2,0,10⟩
/-- Rotation entry 74 in the panel certificates modulo 47. -/
noncomputable def e47x74 : Entry := ⟨((160,-680,95),(295,-20,-640),(-620,-185,-280)),2,0,12⟩
/-- Rotation entry 75 in the panel certificates modulo 47. -/
noncomputable def e47x75 : Entry := ⟨((580,25,-400),(400,-80,575),(-25,-700,-80)),2,0,13⟩
/-- Rotation entry 76 in the panel certificates modulo 47. -/
noncomputable def e47x76 : Entry := ⟨((575,-400,-80),(400,580,-25),(80,-25,700)),2,0,22⟩
/-- Rotation entry 77 in the panel certificates modulo 47. -/
noncomputable def e47x77 : Entry := ⟨((680,95,160),(185,-280,-620),(20,-640,295)),2,0,23⟩
/-- Rotation entry 78 in the panel certificates modulo 47. -/
noncomputable def e47x78 : Entry := ⟨((500,-400,295),(200,545,400),(455,200,-500)),2,0,32⟩
/-- Rotation entry 79 in the panel certificates modulo 47. -/
noncomputable def e47x79 : Entry := ⟨((-200,-455,500),(-545,-200,-400),(400,-500,-295)),2,0,41⟩
/-- Rotation entry 80 in the panel certificates modulo 47. -/
noncomputable def e47x80 : Entry := ⟨((335,-220,580),(620,140,-305),(20,-655,-260)),2,0,44⟩
/-- Rotation entry 81 in the panel certificates modulo 47. -/
noncomputable def e47x81 : Entry := ⟨((-280,-455,460),(-385,520,280),(520,140,455)),4,0,1⟩
/-- Rotation entry 82 in the panel certificates modulo 47. -/
noncomputable def e47x82 : Entry := ⟨((305,-260,580),(-620,20,335),(-140,-655,-220)),4,0,2⟩
/-- Rotation entry 83 in the panel certificates modulo 47. -/
noncomputable def e47x83 : Entry := ⟨((280,-460,455),(-520,-455,-140),(-385,280,520)),4,0,10⟩
/-- Rotation entry 84 in the panel certificates modulo 47. -/
noncomputable def e47x84 : Entry := ⟨((220,-655,140),(335,-20,-620),(-580,-260,-305)),4,0,13⟩
/-- Rotation entry 85 in the panel certificates modulo 47. -/
noncomputable def e47x85 : Entry := ⟨((520,-280,-385),(455,460,280),(140,-455,520)),4,0,22⟩
/-- Rotation entry 86 in the panel certificates modulo 47. -/
noncomputable def e47x86 : Entry := ⟨((620,-335,-20),(140,220,655),(305,580,-260)),4,0,23⟩
/-- Rotation entry 87 in the panel certificates modulo 47. -/
noncomputable def e47x87 : Entry := ⟨((640,-280,95),(-20,185,680),(295,620,-160)),4,0,30⟩
/-- Rotation entry 88 in the panel certificates modulo 47. -/
noncomputable def e47x88 : Entry := ⟨((220,-505,440),(-80,440,545),(-665,-220,80)),4,0,32⟩
/-- Rotation entry 89 in the panel certificates modulo 47. -/
noncomputable def e47x89 : Entry := ⟨((20,-260,655),(335,580,220),(620,-305,-140)),4,0,41⟩
/-- Rotation entry 90 in the panel certificates modulo 47. -/
noncomputable def e47x90 : Entry := ⟨((185,-680,-20),(-620,-160,-295),(-280,-95,640)),4,0,48⟩
/-- Rotation entry 91 in the panel certificates modulo 47. -/
noncomputable def e47x91 : Entry := ⟨((-90,-270,-645),(-699,18,90),(18,-651,270)),0,1,2⟩
/-- Rotation entry 92 in the panel certificates modulo 47. -/
noncomputable def e47x92 : Entry := ⟨((-459,-462,270),(-510,270,-405),(162,-459,-510)),0,1,11⟩
/-- Rotation entry 93 in the panel certificates modulo 47. -/
noncomputable def e47x93 : Entry := ⟨((270,-90,645),(651,18,-270),(-18,-699,-90)),0,1,12⟩
/-- Rotation entry 94 in the panel certificates modulo 47. -/
noncomputable def e47x94 : Entry := ⟨((630,165,-270),(-234,-162,-645),(213,-666,90)),0,1,30⟩
/-- Rotation entry 95 in the panel certificates modulo 47. -/
noncomputable def e47x95 : Entry := ⟨((213,-666,-90),(234,162,-645),(-630,-165,-270)),0,1,44⟩
/-- Rotation entry 96 in the panel certificates modulo 47. -/
noncomputable def e47x96 : Entry := ⟨((117,-294,630),(-294,558,315),(630,315,30)),0,1,45⟩
/-- Rotation entry 97 in the panel certificates modulo 47. -/
noncomputable def e47x97 : Entry := ⟨((213,-630,234),(-666,-165,162),(90,270,645)),0,2,2⟩
/-- Rotation entry 98 in the panel certificates modulo 47. -/
noncomputable def e47x98 : Entry := ⟨((165,-270,-630),(-666,90,-213),(-162,-645,234)),0,2,45⟩
/-- Rotation entry 99 in the panel certificates modulo 47. -/
noncomputable def e47x99 : Entry := ⟨((246,-405,-522),(270,570,-315),(-603,90,-354)),0,2,48⟩
/-- Rotation entry 100 in the panel certificates modulo 47. -/
noncomputable def e47x100 : Entry := ⟨((570,-405,90),(315,522,354),(270,246,-603)),0,6,2⟩
/-- Rotation entry 101 in the panel certificates modulo 47. -/
noncomputable def e47x101 : Entry := ⟨((-270,-645,-90),(165,-162,666),(630,-234,-213)),0,6,11⟩
/-- Rotation entry 102 in the panel certificates modulo 47. -/
noncomputable def e47x102 : Entry := ⟨((165,-666,-162),(-630,-213,234),(-270,90,-645)),0,6,12⟩
/-- Rotation entry 103 in the panel certificates modulo 47. -/
noncomputable def e47x103 : Entry := ⟨((30,-630,315),(-315,-294,-558),(630,-117,-294)),0,6,44⟩
/-- Rotation entry 104 in the panel certificates modulo 47. -/
noncomputable def e47x104 : Entry := ⟨((30,-126,693),(-630,-315,-30),(315,-618,-126)),0,6,45⟩
/-- Rotation entry 105 in the panel certificates modulo 47. -/
noncomputable def e47x105 : Entry := ⟨((630,-315,-30),(315,618,126),(-30,-126,693)),0,6,48⟩
/-- Rotation entry 106 in the panel certificates modulo 47. -/
noncomputable def e47x106 : Entry := ⟨((172,-80,-679),(655,220,140),(196,-665,128)),2,2,11⟩
/-- Rotation entry 107 in the panel certificates modulo 47. -/
noncomputable def e47x107 : Entry := ⟨((405,-270,-510),(-570,-90,-405),(-90,-645,270)),0,0,6⟩
/-- Rotation entry 108 in the panel certificates modulo 47. -/
noncomputable def e47x108 : Entry := ⟨((270,-645,-90),(-510,-270,405),(405,90,570)),0,0,10⟩
/-- Rotation entry 109 in the panel certificates modulo 47. -/
noncomputable def e47x109 : Entry := ⟨((645,-270,90),(-90,-405,-570),(-270,-510,405)),0,0,13⟩
/-- Rotation entry 110 in the panel certificates modulo 47. -/
noncomputable def e47x110 : Entry := ⟨((-90,-270,645),(-570,405,90),(405,510,270)),0,0,21⟩
/-- Rotation entry 111 in the panel certificates modulo 47. -/
noncomputable def e47x111 : Entry := ⟨((570,-90,405),(405,270,-510),(-90,645,270)),0,0,22⟩
/-- Rotation entry 112 in the panel certificates modulo 47. -/
noncomputable def e47x112 : Entry := ⟨((-260,-655,20),(-305,140,620),(580,-220,335)),4,0,29⟩
/-- Rotation entry 113 in the panel certificates modulo 47. -/
noncomputable def e47x113 : Entry := ⟨((400,200,545),(-500,455,200),(-295,-500,400)),4,0,45⟩
/-- Rotation entry 114 in the panel certificates modulo 47. -/
noncomputable def e47x114 : Entry := ⟨((140,-620,-305),(-655,-20,-260),(-220,-335,580)),4,0,46⟩
/-- Rotation entry 115 in the panel certificates modulo 47. -/
noncomputable def e47x115 : Entry := ⟨((315,-630,30),(294,117,-630),(-558,-294,-315)),0,1,29⟩
/-- Rotation entry 116 in the panel certificates modulo 47. -/
noncomputable def e47x116 : Entry := ⟨((666,213,90),(162,-234,-645),(165,-630,270)),0,1,46⟩
/-- Rotation entry 117 in the panel certificates modulo 47. -/
noncomputable def e47x117 : Entry := ⟨((165,270,630),(-594,-267,270),(342,-594,165)),0,1,48⟩
/-- Rotation entry 118 in the panel certificates modulo 47. -/
noncomputable def e47x118 : Entry := ⟨((-27,-510,-486),(570,270,-315),(414,-405,402)),0,2,29⟩
/-- Rotation entry 119 in the panel certificates modulo 47. -/
noncomputable def e47x119 : Entry := ⟨((-270,-570,315),(-603,90,-354),(246,-405,-522)),0,2,48⟩
/-- Rotation entry 120 in the panel certificates modulo 47. -/
noncomputable def e47x120 : Entry := ⟨((414,-27,570),(405,510,-270),(-402,486,315)),0,4,2⟩
/-- Rotation entry 121 in the panel certificates modulo 47. -/
noncomputable def e47x121 : Entry := ⟨((246,-603,270),(-522,-354,-315),(-405,90,570)),0,4,11⟩
/-- Rotation entry 122 in the panel certificates modulo 47. -/
noncomputable def e47x122 : Entry := ⟨((510,-405,-270),(27,414,-570),(486,402,315)),0,4,12⟩
/-- Rotation entry 123 in the panel certificates modulo 47. -/
noncomputable def e47x123 : Entry := ⟨((-267,-594,270),(-594,342,165),(-270,-165,-630)),0,4,29⟩
/-- Rotation entry 124 in the panel certificates modulo 47. -/
noncomputable def e47x124 : Entry := ⟨((315,-270,570),(-522,246,405),(354,603,90)),0,4,30⟩
/-- Rotation entry 125 in the panel certificates modulo 47. -/
noncomputable def e47x125 : Entry := ⟨((594,-267,270),(-165,270,630),(-342,-594,165)),0,4,45⟩
/-- Rotation entry 126 in the panel certificates modulo 47. -/
noncomputable def e47x126 : Entry := ⟨((-246,-522,405),(-603,354,90),(270,315,570)),0,4,46⟩
/-- Rotation entry 127 in the panel certificates modulo 47. -/
noncomputable def e47x127 : Entry := ⟨((570,-405,90),(-315,-522,-354),(270,246,-603)),0,6,2⟩
/-- Rotation entry 128 in the panel certificates modulo 47. -/
noncomputable def e47x128 : Entry := ⟨((-90,-666,213),(-270,-165,-630),(645,-162,-234)),0,6,29⟩
/-- Rotation entry 129 in the panel certificates modulo 47. -/
noncomputable def e47x129 : Entry := ⟨((165,342,594),(-630,-165,270),(270,-594,267)),0,6,30⟩
/-- Rotation entry 130 in the panel certificates modulo 47. -/
noncomputable def e47x130 : Entry := ⟨((630,30,-315),(-315,126,-618),(-30,-693,-126)),0,6,46⟩
/-- Rotation entry 131 in the panel certificates modulo 47. -/
noncomputable def e47x131 : Entry := ⟨((487,160,-484),(400,295,500),(316,-620,113)),2,2,30⟩
/-- Rotation entry 132 in the panel certificates modulo 47. -/
noncomputable def e47x132 : Entry := ⟨((-113,-500,-484),(-620,295,-160),(-316,-400,487)),2,2,46⟩
/-- Rotation entry 133 in the panel certificates modulo 47. -/
noncomputable def e47x133 : Entry := ⟨((0,0,705),(-564,423,0),(423,564,0)),0,1,0⟩
/-- Rotation entry 134 in the panel certificates modulo 47. -/
noncomputable def e47x134 : Entry := ⟨((-94,-658,235),(470,-235,-470),(-517,-94,-470)),2,4,0⟩
/-- Rotation entry 135 in the panel certificates modulo 47. -/
noncomputable def e47x135 : Entry := ⟨((510,-405,270),(270,-90,-645),(-405,-570,-90)),0,0,1⟩
/-- Rotation entry 136 in the panel certificates modulo 47. -/
noncomputable def e47x136 : Entry := ⟨((-405,-270,-510),(570,-90,-405),(90,-645,270)),0,0,3⟩
/-- Rotation entry 137 in the panel certificates modulo 47. -/
noncomputable def e47x137 : Entry := ⟨((165,-630,-270),(630,30,315),(-270,-315,570)),0,0,28⟩
/-- Rotation entry 138 in the panel certificates modulo 47. -/
noncomputable def e47x138 : Entry := ⟨((270,-570,315),(165,-270,-630),(630,315,30)),0,0,45⟩
/-- Rotation entry 139 in the panel certificates modulo 47. -/
noncomputable def e47x139 : Entry := ⟨((-270,-570,315),(-165,-270,-630),(-630,315,30)),0,0,48⟩
/-- Rotation entry 140 in the panel certificates modulo 47. -/
noncomputable def e47x140 : Entry := ⟨((160,-95,680),(-620,280,185),(295,640,20)),2,0,4⟩
/-- Rotation entry 141 in the panel certificates modulo 47. -/
noncomputable def e47x141 : Entry := ⟨((520,-455,140),(280,460,455),(385,280,-520)),2,0,5⟩
/-- Rotation entry 142 in the panel certificates modulo 47. -/
noncomputable def e47x142 : Entry := ⟨((655,-220,140),(-20,335,620),(260,580,-305)),4,0,4⟩
/-- Rotation entry 143 in the panel certificates modulo 47. -/
noncomputable def e47x143 : Entry := ⟨((25,-580,-400),(80,400,-575),(700,-25,80)),4,0,5⟩
/-- Rotation entry 144 in the panel certificates modulo 47. -/
noncomputable def e47x144 : Entry := ⟨((-460,-455,280),(280,-520,-385),(455,-140,520)),4,0,17⟩
/-- Rotation entry 145 in the panel certificates modulo 47. -/
noncomputable def e47x145 : Entry := ⟨((459,-510,162),(270,405,510),(-462,-270,459)),0,2,17⟩
/-- Rotation entry 146 in the panel certificates modulo 47. -/
noncomputable def e47x146 : Entry := ⟨((630,-234,-213),(-165,162,-666),(270,645,90)),0,6,11⟩
/-- Rotation entry 147 in the panel certificates modulo 47. -/
noncomputable def e47x147 : Entry := ⟨((570,-414,27),(315,402,-486),(270,405,510)),0,6,17⟩
/-- Rotation entry 148 in the panel certificates modulo 47. -/
noncomputable def e47x148 : Entry := ⟨((-235,-470,-470),(-470,470,-235),(-470,-235,470)),4,0,0⟩
/-- Rotation entry 149 in the panel certificates modulo 47. -/
noncomputable def e47x149 : Entry := ⟨((405,-570,-90),(270,90,645),(510,405,-270)),0,0,8⟩
/-- Rotation entry 150 in the panel certificates modulo 47. -/
noncomputable def e47x150 : Entry := ⟨((-80,-545,440),(665,80,220),(-220,440,505)),2,0,29⟩
/-- Rotation entry 151 in the panel certificates modulo 47. -/
noncomputable def e47x151 : Entry := ⟨((-486,-510,27),(-402,405,414),(-315,270,-570)),0,2,30⟩
/-- Rotation entry 152 in the panel certificates modulo 47. -/
noncomputable def e47x152 : Entry := ⟨((-405,-510,270),(90,270,645),(-570,405,-90)),0,0,2⟩
/-- Rotation entry 153 in the panel certificates modulo 47. -/
noncomputable def e47x153 : Entry := ⟨((-645,-270,90),(90,-405,-570),(270,-510,405)),0,0,20⟩
/-- Rotation entry 154 in the panel certificates modulo 47. -/
noncomputable def e47x154 : Entry := ⟨((30,-315,630),(-630,270,165),(-315,-570,-270)),0,0,34⟩
/-- Rotation entry 155 in the panel certificates modulo 47. -/
noncomputable def e47x155 : Entry := ⟨((-385,-520,280),(-520,140,-455),(-280,455,460)),2,0,9⟩
/-- Rotation entry 156 in the panel certificates modulo 47. -/
noncomputable def e47x156 : Entry := ⟨((-335,-620,20),(220,-140,-655),(-580,305,-260)),2,0,17⟩
/-- Rotation entry 157 in the panel certificates modulo 47. -/
noncomputable def e47x157 : Entry := ⟨((645,-90,270),(-90,570,405),(270,405,-510)),0,0,14⟩
/-- Rotation entry 158 in the panel certificates modulo 47. -/
noncomputable def e47x158 : Entry := ⟨((580,-335,-220),(305,620,-140),(260,20,655)),2,0,33⟩
/-- Rotation entry 159 in the panel certificates modulo 47. -/
noncomputable def e47x159 : Entry := ⟨((220,-665,80),(-440,-80,545),(-505,-220,-440)),2,0,40⟩
/-- Rotation entry 160 in the panel certificates modulo 47. -/
noncomputable def e47x160 : Entry := ⟨((-486,-315,402),(-27,570,414),(-510,270,-405)),0,2,11⟩
/-- Rotation entry 161 in the panel certificates modulo 47. -/
noncomputable def e47x161 : Entry := ⟨((-30,-630,-315),(-315,-270,570),(630,-165,270)),0,0,35⟩
/-- Rotation entry 162 in the panel certificates modulo 47. -/
noncomputable def e47x162 : Entry := ⟨((455,-520,-140),(280,385,-520),(-460,-280,-455)),2,0,20⟩
/-- Rotation entry 163 in the panel certificates modulo 47. -/
noncomputable def e47x163 : Entry := ⟨((-594,-267,270),(165,270,630),(342,-594,165)),0,1,48⟩
/-- Rotation entry 164 in the panel certificates modulo 47. -/
noncomputable def e47x164 : Entry := ⟨((90,-570,405),(678,171,90),(171,-378,-570)),0,4,17⟩
/-- Rotation entry 165 in the panel certificates modulo 47. -/
noncomputable def e47x165 : Entry := ⟨((440,-220,505),(-263,484,440),(-484,-463,220)),2,4,48⟩
/-- Rotation entry 166 in the panel certificates modulo 47. -/
noncomputable def e47x166 : Entry := ⟨((-470,235,470),(-470,-470,-235),(235,-470,470)),2,0,0⟩
/-- Rotation entry 167 in the panel certificates modulo 47. -/
noncomputable def e47x167 : Entry := ⟨((470,235,470),(470,-470,-235),(-235,-470,470)),3,0,0⟩
/-- Rotation entry 168 in the panel certificates modulo 47. -/
noncomputable def e47x168 : Entry := ⟨((0,0,705),(564,423,0),(-423,564,0)),0,4,0⟩
/-- Rotation entry 169 in the panel certificates modulo 47. -/
noncomputable def e47x169 : Entry := ⟨((0,-423,564),(0,-564,-423),(-705,0,0)),0,6,0⟩
/-- Rotation entry 170 in the panel certificates modulo 47. -/
noncomputable def e47x170 : Entry := ⟨((90,270,645),(-405,-510,270),(570,-405,90)),0,0,2⟩
/-- Rotation entry 171 in the panel certificates modulo 47. -/
noncomputable def e47x171 : Entry := ⟨((405,90,570),(510,270,-405),(-270,645,90)),0,0,10⟩
/-- Rotation entry 172 in the panel certificates modulo 47. -/
noncomputable def e47x172 : Entry := ⟨((-90,-405,570),(-645,270,90),(-270,-510,-405)),0,0,15⟩
/-- Rotation entry 173 in the panel certificates modulo 47. -/
noncomputable def e47x173 : Entry := ⟨((30,-315,630),(-315,-570,-270),(-630,270,165)),0,0,34⟩
/-- Rotation entry 174 in the panel certificates modulo 47. -/
noncomputable def e47x174 : Entry := ⟨((-570,-315,270),(270,-630,-165),(315,-30,630)),0,0,39⟩
/-- Rotation entry 175 in the panel certificates modulo 47. -/
noncomputable def e47x175 : Entry := ⟨((140,220,655),(620,-335,-20),(-305,-580,260)),4,0,23⟩
/-- Rotation entry 176 in the panel certificates modulo 47. -/
noncomputable def e47x176 : Entry := ⟨((-20,185,680),(640,-280,95),(-295,-620,160)),4,0,30⟩
/-- Rotation entry 177 in the panel certificates modulo 47. -/
noncomputable def e47x177 : Entry := ⟨((-30,315,630),(693,126,-30),(126,-618,315)),0,4,40⟩
/-- Rotation entry 178 in the panel certificates modulo 47. -/
noncomputable def e47x178 : Entry := ⟨((440,-545,-80),(-479,-328,-400),(-272,-304,575)),4,4,44⟩
/-- Rotation entry 179 in the panel certificates modulo 47. -/
noncomputable def e47x179 : Entry := ⟨((-80,-545,440),(220,-440,-505),(-665,-80,-220)),2,0,29⟩
/-- Rotation entry 180 in the panel certificates modulo 47. -/
noncomputable def e47x180 : Entry := ⟨((30,-315,-630),(-630,-294,117),(315,-558,294)),0,6,40⟩
/-- Rotation entry 181 in the panel certificates modulo 47. -/
noncomputable def e47x181 : Entry := ⟨((-620,-280,185),(-295,640,-20),(160,95,680)),4,0,11⟩
/-- Rotation entry 182 in the panel certificates modulo 47. -/
noncomputable def e47x182 : Entry := ⟨((-95,-640,-280),(-680,20,185),(-160,295,-620)),4,0,33⟩
/-- Rotation entry 183 in the panel certificates modulo 47. -/
noncomputable def e47x183 : Entry := ⟨((-400,-25,580),(-80,700,-25),(575,80,400)),2,0,2⟩
/-- Rotation entry 184 in the panel certificates modulo 47. -/
noncomputable def e47x184 : Entry := ⟨((655,-220,140),(260,580,-305),(-20,335,620)),4,0,4⟩
/-- Rotation entry 185 in the panel certificates modulo 47. -/
noncomputable def e47x185 : Entry := ⟨((260,-305,580),(-655,-140,220),(-20,620,335)),4,0,9⟩
/-- Rotation entry 186 in the panel certificates modulo 47. -/
noncomputable def e47x186 : Entry := ⟨((-545,-400,200),(-200,500,455),(400,-295,500)),4,0,37⟩
/-- Rotation entry 187 in the panel certificates modulo 47. -/
noncomputable def e47x187 : Entry := ⟨((315,270,570),(-486,510,27),(-402,-405,414)),0,2,37⟩
/-- Rotation entry 188 in the panel certificates modulo 47. -/
noncomputable def e47x188 : Entry := ⟨((-234,-645,-162),(213,90,-666),(-630,270,-165)),0,2,40⟩
/-- Rotation entry 189 in the panel certificates modulo 47. -/
noncomputable def e47x189 : Entry := ⟨((-570,-315,-270),(-414,402,405),(27,-486,510)),0,4,33⟩
/-- Rotation entry 190 in the panel certificates modulo 47. -/
noncomputable def e47x190 : Entry := ⟨((270,-630,165),(-90,-213,-666),(-645,-234,162)),0,6,33⟩
/-- Rotation entry 191 in the panel certificates modulo 47. -/
noncomputable def e47x191 : Entry := ⟨((630,117,294),(-315,294,558),(-30,-630,315)),0,6,37⟩
/-- Rotation entry 192 in the panel certificates modulo 47. -/
noncomputable def e47x192 : Entry := ⟨((-645,90,270),(270,405,510),(90,-570,405)),0,0,17⟩
/-- Rotation entry 193 in the panel certificates modulo 47. -/
noncomputable def e47x193 : Entry := ⟨((-630,-213,234),(165,-666,-162),(270,-90,645)),0,6,12⟩
/-- Rotation entry 194 in the panel certificates modulo 47. -/
noncomputable def e47x194 : Entry := ⟨((-270,18,651),(-645,90,-270),(-90,-699,-18)),0,6,14⟩
/-- Rotation entry 195 in the panel certificates modulo 47. -/
noncomputable def e47x195 : Entry := ⟨((-630,117,294),(315,294,558),(30,-630,315)),0,6,44⟩
/-- Rotation entry 196 in the panel certificates modulo 47. -/
noncomputable def e47x196 : Entry := ⟨((570,-315,270),(-270,-630,-165),(-315,-30,630)),0,0,42⟩
/-- Rotation entry 197 in the panel certificates modulo 47. -/
noncomputable def e47x197 : Entry := ⟨((-20,-640,-295),(185,280,-620),(-680,95,-160)),4,0,3⟩
/-- Rotation entry 198 in the panel certificates modulo 47. -/
noncomputable def e47x198 : Entry := ⟨((700,-25,80),(25,-580,-400),(-80,-400,575)),4,0,5⟩
/-- Rotation entry 199 in the panel certificates modulo 47. -/
noncomputable def e47x199 : Entry := ⟨((80,25,700),(575,400,-80),(-400,580,25)),4,0,6⟩
/-- Rotation entry 200 in the panel certificates modulo 47. -/
noncomputable def e47x200 : Entry := ⟨((-220,-140,655),(-335,620,20),(-580,-305,-260)),4,0,19⟩
/-- Rotation entry 201 in the panel certificates modulo 47. -/
noncomputable def e47x201 : Entry := ⟨((-405,-570,90),(-246,270,603),(522,-315,354)),0,3,12⟩
/-- Rotation entry 202 in the panel certificates modulo 47. -/
noncomputable def e47x202 : Entry := ⟨((315,30,630),(-294,630,117),(558,315,-294)),0,3,32⟩
/-- Rotation entry 203 in the panel certificates modulo 47. -/
noncomputable def e47x203 : Entry := ⟨((-315,-570,270),(-522,405,246),(354,90,603)),0,3,40⟩
/-- Rotation entry 204 in the panel certificates modulo 47. -/
noncomputable def e47x204 : Entry := ⟨((-315,270,570),(486,510,27),(402,-405,414)),0,3,44⟩
/-- Rotation entry 205 in the panel certificates modulo 47. -/
noncomputable def e47x205 : Entry := ⟨((-165,-630,270),(-594,270,267),(342,165,594)),0,3,47⟩
/-- Rotation entry 206 in the panel certificates modulo 47. -/
noncomputable def e47x206 : Entry := ⟨((-270,-630,165),(90,-213,-666),(645,-234,162)),0,6,32⟩
/-- Rotation entry 207 in the panel certificates modulo 47. -/
noncomputable def e47x207 : Entry := ⟨((160,-295,620),(487,-400,-316),(484,500,113)),4,3,33⟩
/-- Rotation entry 208 in the panel certificates modulo 47. -/
noncomputable def e47x208 : Entry := ⟨((20,-680,-185),(-620,71,-328),(-335,-172,596)),4,6,40⟩
/-- Rotation entry 209 in the panel certificates modulo 47. -/
noncomputable def e47x209 : Entry := ⟨((517,-470,94),(94,235,658),(-470,-470,235)),1,3,0⟩
/-- Rotation entry 210 in the panel certificates modulo 47. -/
noncomputable def e47x210 : Entry := ⟨((-405,90,570),(-510,270,-405),(270,645,90)),0,0,11⟩
/-- Rotation entry 211 in the panel certificates modulo 47. -/
noncomputable def e47x211 : Entry := ⟨((-570,-90,405),(-405,270,-510),(90,645,270)),0,0,23⟩
/-- Rotation entry 212 in the panel certificates modulo 47. -/
noncomputable def e47x212 : Entry := ⟨((-630,-165,270),(-315,270,-570),(-30,630,315)),0,0,30⟩
/-- Rotation entry 213 in the panel certificates modulo 47. -/
noncomputable def e47x213 : Entry := ⟨((-80,25,700),(-575,400,-80),(400,580,25)),1,0,3⟩
/-- Rotation entry 214 in the panel certificates modulo 47. -/
noncomputable def e47x214 : Entry := ⟨((-700,-25,80),(-25,-580,-400),(80,-400,575)),1,0,4⟩
/-- Rotation entry 215 in the panel certificates modulo 47. -/
noncomputable def e47x215 : Entry := ⟨((-655,-220,140),(-260,580,-305),(20,335,620)),1,0,5⟩
/-- Rotation entry 216 in the panel certificates modulo 47. -/
noncomputable def e47x216 : Entry := ⟨((20,-640,-295),(-185,280,-620),(680,95,-160)),1,0,6⟩
/-- Rotation entry 217 in the panel certificates modulo 47. -/
noncomputable def e47x217 : Entry := ⟨((620,-280,185),(295,640,-20),(-160,95,680)),1,0,10⟩
/-- Rotation entry 218 in the panel certificates modulo 47. -/
noncomputable def e47x218 : Entry := ⟨((-260,-305,580),(655,-140,220),(20,620,335)),1,0,12⟩
/-- Rotation entry 219 in the panel certificates modulo 47. -/
noncomputable def e47x219 : Entry := ⟨((220,-140,655),(335,620,20),(580,-305,-260)),1,0,14⟩
/-- Rotation entry 220 in the panel certificates modulo 47. -/
noncomputable def e47x220 : Entry := ⟨((-140,220,655),(-620,-335,-20),(305,-580,260)),1,0,22⟩
/-- Rotation entry 221 in the panel certificates modulo 47. -/
noncomputable def e47x221 : Entry := ⟨((20,185,680),(-640,-280,95),(295,-620,160)),1,0,35⟩
/-- Rotation entry 222 in the panel certificates modulo 47. -/
noncomputable def e47x222 : Entry := ⟨((260,-655,20),(305,140,620),(-580,-220,335)),1,0,36⟩
/-- Rotation entry 223 in the panel certificates modulo 47. -/
noncomputable def e47x223 : Entry := ⟨((-20,-260,655),(-335,580,220),(-620,-305,-140)),1,0,40⟩
/-- Rotation entry 224 in the panel certificates modulo 47. -/
noncomputable def e47x224 : Entry := ⟨((545,-400,200),(200,500,455),(-400,-295,500)),1,0,44⟩
/-- Rotation entry 225 in the panel certificates modulo 47. -/
noncomputable def e47x225 : Entry := ⟨((-140,-620,-305),(655,-20,-260),(220,-335,580)),1,0,47⟩
/-- Rotation entry 226 in the panel certificates modulo 47. -/
noncomputable def e47x226 : Entry := ⟨((405,-570,90),(246,270,603),(-522,-315,354)),0,2,9⟩
/-- Rotation entry 227 in the panel certificates modulo 47. -/
noncomputable def e47x227 : Entry := ⟨((-315,30,630),(294,630,117),(-558,315,-294)),0,2,33⟩
/-- Rotation entry 228 in the panel certificates modulo 47. -/
noncomputable def e47x228 : Entry := ⟨((315,-570,270),(522,405,246),(-354,90,603)),0,2,41⟩
/-- Rotation entry 229 in the panel certificates modulo 47. -/
noncomputable def e47x229 : Entry := ⟨((165,-630,270),(594,270,267),(-342,165,594)),0,2,46⟩
/-- Rotation entry 230 in the panel certificates modulo 47. -/
noncomputable def e47x230 : Entry := ⟨((630,-213,234),(-165,-666,-162),(-270,-90,645)),0,6,9⟩
/-- Rotation entry 231 in the panel certificates modulo 47. -/
noncomputable def e47x231 : Entry := ⟨((270,18,651),(645,90,-270),(90,-699,-18)),0,6,19⟩
/-- Rotation entry 232 in the panel certificates modulo 47. -/
noncomputable def e47x232 : Entry := ⟨((-160,-295,620),(-487,-400,-316),(-484,500,113)),1,2,32⟩
/-- Rotation entry 233 in the panel certificates modulo 47. -/
noncomputable def e47x233 : Entry := ⟨((-20,-680,-185),(620,71,-328),(335,-172,596)),1,6,41⟩
/-- Rotation entry 234 in the panel certificates modulo 47. -/
noncomputable def e47x234 : Entry := ⟨((0,-705,0),(423,0,564),(-564,0,423)),0,2,0⟩
/-- Rotation entry 235 in the panel certificates modulo 47. -/
noncomputable def e47x235 : Entry := ⟨((-570,-90,-405),(405,-270,-510),(-90,-645,270)),0,0,6⟩
/-- Rotation entry 236 in the panel certificates modulo 47. -/
noncomputable def e47x236 : Entry := ⟨((-270,-405,510),(645,-90,270),(-90,570,405)),0,0,14⟩
/-- Rotation entry 237 in the panel certificates modulo 47. -/
noncomputable def e47x237 : Entry := ⟨((-25,-580,-400),(-80,400,-575),(-700,-25,80)),1,0,4⟩
/-- Rotation entry 238 in the panel certificates modulo 47. -/
noncomputable def e47x238 : Entry := ⟨((-220,-505,440),(80,440,545),(665,-220,80)),1,0,33⟩
/-- Rotation entry 239 in the panel certificates modulo 47. -/
noncomputable def e47x239 : Entry := ⟨((-90,270,645),(405,-510,270),(-570,-405,90)),0,0,7⟩
/-- Rotation entry 240 in the panel certificates modulo 47. -/
noncomputable def e47x240 : Entry := ⟨((-645,-90,270),(90,570,405),(-270,405,-510)),0,0,19⟩
/-- Rotation entry 241 in the panel certificates modulo 47. -/
noncomputable def e47x241 : Entry := ⟨((-30,-315,630),(315,-570,-270),(630,270,165)),0,0,31⟩
/-- Rotation entry 242 in the panel certificates modulo 47. -/
noncomputable def e47x242 : Entry := ⟨((-165,-666,-162),(630,-213,234),(270,90,-645)),0,6,9⟩
/-- Rotation entry 243 in the panel certificates modulo 47. -/
noncomputable def e47x243 : Entry := ⟨((94,-658,235),(-470,-235,-470),(517,-94,-470)),3,1,0⟩
/-- Rotation entry 244 in the panel certificates modulo 47. -/
noncomputable def e47x244 : Entry := ⟨((-90,-570,405),(270,-405,-510),(-645,-90,-270)),0,0,16⟩
/-- Rotation entry 245 in the panel certificates modulo 47. -/
noncomputable def e47x245 : Entry := ⟨((-305,-260,580),(620,20,335),(140,-655,-220)),1,0,7⟩
/-- Rotation entry 246 in the panel certificates modulo 47. -/
noncomputable def e47x246 : Entry := ⟨((-520,-455,140),(-280,460,455),(-385,280,-520)),3,0,4⟩
/-- Rotation entry 247 in the panel certificates modulo 47. -/
noncomputable def e47x247 : Entry := ⟨((-160,-95,680),(620,280,185),(-295,640,20)),3,0,5⟩
/-- Rotation entry 248 in the panel certificates modulo 47. -/
noncomputable def e47x248 : Entry := ⟨((400,-25,580),(80,700,-25),(-575,80,400)),3,0,7⟩
/-- Rotation entry 249 in the panel certificates modulo 47. -/
noncomputable def e47x249 : Entry := ⟨((-160,-680,95),(-295,-20,-640),(620,-185,-280)),3,0,9⟩
/-- Rotation entry 250 in the panel certificates modulo 47. -/
noncomputable def e47x250 : Entry := ⟨((385,-520,280),(520,140,-455),(280,455,460)),3,0,12⟩
/-- Rotation entry 251 in the panel certificates modulo 47. -/
noncomputable def e47x251 : Entry := ⟨((-680,95,160),(-185,-280,-620),(-20,-640,295)),3,0,22⟩
/-- Rotation entry 252 in the panel certificates modulo 47. -/
noncomputable def e47x252 : Entry := ⟨((-580,-335,-220),(-305,620,-140),(-260,20,655)),3,0,32⟩
/-- Rotation entry 253 in the panel certificates modulo 47. -/
noncomputable def e47x253 : Entry := ⟨((-500,-400,295),(-200,545,400),(-455,200,-500)),3,0,33⟩
/-- Rotation entry 254 in the panel certificates modulo 47. -/
noncomputable def e47x254 : Entry := ⟨((80,-545,440),(-220,-440,-505),(665,-80,-220)),3,0,36⟩
/-- Rotation entry 255 in the panel certificates modulo 47. -/
noncomputable def e47x255 : Entry := ⟨((-335,-220,580),(-620,140,-305),(-20,-655,-260)),3,0,37⟩
/-- Rotation entry 256 in the panel certificates modulo 47. -/
noncomputable def e47x256 : Entry := ⟨((200,-455,500),(545,-200,-400),(-400,-500,-295)),3,0,40⟩
/-- Rotation entry 257 in the panel certificates modulo 47. -/
noncomputable def e47x257 : Entry := ⟨((-510,-405,-270),(-27,414,-570),(-486,402,315)),0,1,9⟩
/-- Rotation entry 258 in the panel certificates modulo 47. -/
noncomputable def e47x258 : Entry := ⟨((570,-315,-270),(414,402,405),(-27,-486,510)),0,1,32⟩
/-- Rotation entry 259 in the panel certificates modulo 47. -/
noncomputable def e47x259 : Entry := ⟨((354,-603,90),(-315,-270,-570),(522,246,-405)),0,1,37⟩
/-- Rotation entry 260 in the panel certificates modulo 47. -/
noncomputable def e47x260 : Entry := ⟨((486,-315,402),(27,570,414),(510,270,-405)),0,3,10⟩
/-- Rotation entry 261 in the panel certificates modulo 47. -/
noncomputable def e47x261 : Entry := ⟨((234,-645,-162),(-213,90,-666),(630,270,-165)),0,3,41⟩
/-- Rotation entry 262 in the panel certificates modulo 47. -/
noncomputable def e47x262 : Entry := ⟨((-165,342,594),(630,-165,270),(-270,-594,267)),0,6,35⟩
/-- Rotation entry 263 in the panel certificates modulo 47. -/
noncomputable def e47x263 : Entry := ⟨((-30,-315,-630),(630,-294,117),(-315,-558,294)),0,6,41⟩
/-- Rotation entry 264 in the panel certificates modulo 47. -/
noncomputable def e47x264 : Entry := ⟨((-510,405,270),(-270,90,-645),(-405,-570,90)),0,0,12⟩
/-- Rotation entry 265 in the panel certificates modulo 47. -/
noncomputable def e47x265 : Entry := ⟨((-645,-270,-90),(-270,510,405),(-90,405,-570)),0,0,18⟩
/-- Rotation entry 266 in the panel certificates modulo 47. -/
noncomputable def e47x266 : Entry := ⟨((-630,-165,-270),(-30,630,-315),(-315,270,570)),0,0,44⟩
/-- Rotation entry 267 in the panel certificates modulo 47. -/
noncomputable def e47x267 : Entry := ⟨((-655,-220,140),(20,335,620),(-260,580,-305)),1,0,5⟩
/-- Rotation entry 268 in the panel certificates modulo 47. -/
noncomputable def e47x268 : Entry := ⟨((95,-640,-280),(680,20,185),(160,295,-620)),1,0,32⟩
/-- Rotation entry 269 in the panel certificates modulo 47. -/
noncomputable def e47x269 : Entry := ⟨((354,-603,90),(315,270,570),(522,246,-405)),0,1,37⟩
/-- Rotation entry 270 in the panel certificates modulo 47. -/
noncomputable def e47x270 : Entry := ⟨((-315,-30,-630),(-570,315,270),(-270,-630,165)),0,0,32⟩
/-- Rotation entry 271 in the panel certificates modulo 47. -/
noncomputable def e47x271 : Entry := ⟨((-630,-165,-270),(-30,630,-315),(315,-270,-570)),0,0,44⟩
/-- Rotation entry 272 in the panel certificates modulo 47. -/
noncomputable def e47x272 : Entry := ⟨((-620,-335,-20),(-140,220,655),(-305,580,-260)),1,0,22⟩
/-- Rotation entry 273 in the panel certificates modulo 47. -/
noncomputable def e47x273 : Entry := ⟨((-640,-280,95),(20,185,680),(-295,620,-160)),1,0,35⟩
/-- Rotation entry 274 in the panel certificates modulo 47. -/
noncomputable def e47x274 : Entry := ⟨((-220,-665,80),(440,-80,545),(505,-220,-440)),3,0,41⟩
/-- Rotation entry 275 in the panel certificates modulo 47. -/
noncomputable def e47x275 : Entry := ⟨((-246,-603,270),(522,-354,-315),(405,90,570)),0,1,10⟩
/-- Rotation entry 276 in the panel certificates modulo 47. -/
noncomputable def e47x276 : Entry := ⟨((-315,-270,-570),(354,-603,90),(-522,-246,405)),0,1,37⟩
/-- Rotation entry 277 in the panel certificates modulo 47. -/
noncomputable def e47x277 : Entry := ⟨((-630,-234,-213),(165,162,-666),(-270,645,90)),0,6,10⟩
/-- Rotation entry 278 in the panel certificates modulo 47. -/
noncomputable def e47x278 : Entry := ⟨((-30,-630,315),(315,-294,-558),(-630,-117,-294)),0,6,37⟩
/-- Rotation entry 279 in the panel certificates modulo 47. -/
noncomputable def e47x279 : Entry := ⟨((0,-423,564),(0,-564,-423),(705,0,0)),0,6,0⟩
/-- Rotation entry 280 in the panel certificates modulo 47. -/
noncomputable def e47x280 : Entry := ⟨((30,315,630),(-693,126,-30),(-126,-618,315)),0,1,41⟩
/-- Rotation entry 281 in the panel certificates modulo 47. -/
noncomputable def e47x281 : Entry := ⟨((-440,-545,-80),(479,-328,-400),(272,-304,575)),1,1,37⟩
/-- Rotation entry 282 in the panel certificates modulo 47. -/
noncomputable def e47x282 : Entry := ⟨((-405,-570,-90),(-270,90,645),(-510,405,-270)),0,0,1⟩
/-- Rotation entry 283 in the panel certificates modulo 47. -/
noncomputable def e47x283 : Entry := ⟨((-510,-270,-405),(405,90,-570),(-270,645,-90)),0,0,4⟩
/-- Rotation entry 284 in the panel certificates modulo 47. -/
noncomputable def e47x284 : Entry := ⟨((-405,90,-570),(-510,270,405),(-270,-645,90)),0,0,5⟩
/-- Rotation entry 285 in the panel certificates modulo 47. -/
noncomputable def e47x285 : Entry := ⟨((-645,-90,270),(270,-405,510),(-90,-570,-405)),0,0,19⟩
/-- Rotation entry 286 in the panel certificates modulo 47. -/
noncomputable def e47x286 : Entry := ⟨((270,-315,570),(165,630,270),(-630,30,315)),0,0,25⟩
/-- Rotation entry 287 in the panel certificates modulo 47. -/
noncomputable def e47x287 : Entry := ⟨((30,-630,-315),(315,-270,570),(-630,-165,270)),0,0,30⟩
/-- Rotation entry 288 in the panel certificates modulo 47. -/
noncomputable def e47x288 : Entry := ⟨((315,-570,-270),(-30,-315,630),(-630,-270,-165)),0,0,31⟩
/-- Rotation entry 289 in the panel certificates modulo 47. -/
noncomputable def e47x289 : Entry := ⟨((-30,-315,-630),(-315,570,-270),(-630,-270,165)),0,0,41⟩
/-- Rotation entry 290 in the panel certificates modulo 47. -/
noncomputable def e47x290 : Entry := ⟨((-700,25,80),(-25,580,-400),(-80,-400,-575)),3,0,11⟩
/-- Rotation entry 291 in the panel certificates modulo 47. -/
noncomputable def e47x291 : Entry := ⟨((-455,-520,-140),(-280,385,-520),(460,-280,-455)),3,0,13⟩
/-- Rotation entry 292 in the panel certificates modulo 47. -/
noncomputable def e47x292 : Entry := ⟨((-575,-400,-80),(-400,580,-25),(-80,-25,700)),3,0,23⟩
/-- Rotation entry 293 in the panel certificates modulo 47. -/
noncomputable def e47x293 : Entry := ⟨((-90,-570,405),(-678,171,90),(-171,-378,-570)),0,1,16⟩
/-- Rotation entry 294 in the panel certificates modulo 47. -/
noncomputable def e47x294 : Entry := ⟨((-315,-270,570),(522,246,405),(-354,603,90)),0,1,35⟩
/-- Rotation entry 295 in the panel certificates modulo 47. -/
noncomputable def e47x295 : Entry := ⟨((-213,-630,234),(666,-165,162),(-90,270,645)),0,3,7⟩
/-- Rotation entry 296 in the panel certificates modulo 47. -/
noncomputable def e47x296 : Entry := ⟨((-459,-510,162),(-270,405,510),(462,-270,459)),0,3,16⟩
/-- Rotation entry 297 in the panel certificates modulo 47. -/
noncomputable def e47x297 : Entry := ⟨((486,-510,27),(402,405,414),(315,270,-570)),0,3,35⟩
/-- Rotation entry 298 in the panel certificates modulo 47. -/
noncomputable def e47x298 : Entry := ⟨((-246,-405,-522),(-270,570,-315),(603,90,-354)),0,3,45⟩
/-- Rotation entry 299 in the panel certificates modulo 47. -/
noncomputable def e47x299 : Entry := ⟨((-165,-270,-630),(666,90,-213),(162,-645,234)),0,3,48⟩
/-- Rotation entry 300 in the panel certificates modulo 47. -/
noncomputable def e47x300 : Entry := ⟨((90,-270,-645),(699,18,90),(-18,-651,270)),0,4,7⟩
/-- Rotation entry 301 in the panel certificates modulo 47. -/
noncomputable def e47x301 : Entry := ⟨((459,-462,270),(510,270,-405),(-162,-459,-510)),0,4,10⟩
/-- Rotation entry 302 in the panel certificates modulo 47. -/
noncomputable def e47x302 : Entry := ⟨((-630,165,-270),(234,-162,-645),(-213,-666,90)),0,4,35⟩
/-- Rotation entry 303 in the panel certificates modulo 47. -/
noncomputable def e47x303 : Entry := ⟨((-117,-294,630),(294,558,315),(-630,315,30)),0,4,48⟩
/-- Rotation entry 304 in the panel certificates modulo 47. -/
noncomputable def e47x304 : Entry := ⟨((-570,-405,90),(-315,522,354),(-270,246,-603)),0,6,7⟩
/-- Rotation entry 305 in the panel certificates modulo 47. -/
noncomputable def e47x305 : Entry := ⟨((270,-645,-90),(-165,-162,666),(-630,-234,-213)),0,6,10⟩
/-- Rotation entry 306 in the panel certificates modulo 47. -/
noncomputable def e47x306 : Entry := ⟨((-570,-414,27),(-315,402,-486),(-270,405,510)),0,6,16⟩
/-- Rotation entry 307 in the panel certificates modulo 47. -/
noncomputable def e47x307 : Entry := ⟨((-630,-315,-30),(-315,618,126),(30,-126,693)),0,6,45⟩
/-- Rotation entry 308 in the panel certificates modulo 47. -/
noncomputable def e47x308 : Entry := ⟨((-30,-126,693),(630,-315,-30),(-315,-618,-126)),0,6,48⟩
/-- Rotation entry 309 in the panel certificates modulo 47. -/
noncomputable def e47x309 : Entry := ⟨((-440,-220,505),(263,484,440),(484,-463,220)),3,1,45⟩
/-- Rotation entry 310 in the panel certificates modulo 47. -/
noncomputable def e47x310 : Entry := ⟨((335,-620,20),(-220,-140,-655),(580,305,-260)),3,0,16⟩
/-- Rotation entry 311 in the panel certificates modulo 47. -/
noncomputable def e47x311 : Entry := ⟨((80,-545,440),(-665,80,220),(220,440,505)),3,0,36⟩
/-- Rotation entry 312 in the panel certificates modulo 47. -/
noncomputable def e47x312 : Entry := ⟨((-414,-27,570),(-405,510,-270),(402,486,315)),0,1,7⟩
/-- Rotation entry 313 in the panel certificates modulo 47. -/
noncomputable def e47x313 : Entry := ⟨((-280,-460,455),(520,-455,-140),(385,280,520)),1,0,11⟩
/-- Rotation entry 314 in the panel certificates modulo 47. -/
noncomputable def e47x314 : Entry := ⟨((460,-455,280),(-280,-520,-385),(-455,-140,520)),1,0,16⟩
/-- Rotation entry 315 in the panel certificates modulo 47. -/
noncomputable def e47x315 : Entry := ⟨((27,-510,-486),(-570,270,-315),(-414,-405,402)),0,3,36⟩
/-- Rotation entry 316 in the panel certificates modulo 47. -/
noncomputable def e47x316 : Entry := ⟨((-172,-80,-679),(-655,220,140),(-196,-665,128)),3,3,10⟩
/-- Rotation entry 317 in the panel certificates modulo 47. -/
noncomputable def e47x317 : Entry := ⟨((-270,-645,-90),(510,-270,405),(-405,90,570)),0,0,11⟩
/-- Rotation entry 318 in the panel certificates modulo 47. -/
noncomputable def e47x318 : Entry := ⟨((-645,270,-90),(-90,-405,-570),(-270,-510,405)),0,0,13⟩
/-- Rotation entry 319 in the panel certificates modulo 47. -/
noncomputable def e47x319 : Entry := ⟨((280,-455,460),(385,520,280),(-520,140,455)),1,0,8⟩
/-- Rotation entry 320 in the panel certificates modulo 47. -/
noncomputable def e47x320 : Entry := ⟨((-185,-680,-20),(620,-160,-295),(280,-95,640)),1,0,45⟩
/-- Rotation entry 321 in the panel certificates modulo 47. -/
noncomputable def e47x321 : Entry := ⟨((-400,200,545),(500,455,200),(295,-500,400)),1,0,48⟩
/-- Rotation entry 322 in the panel certificates modulo 47. -/
noncomputable def e47x322 : Entry := ⟨((20,-620,335),(655,140,220),(260,-305,-580)),3,0,8⟩
/-- Rotation entry 323 in the panel certificates modulo 47. -/
noncomputable def e47x323 : Entry := ⟨((267,-594,270),(594,342,165),(270,-165,-630)),0,1,36⟩
/-- Rotation entry 324 in the panel certificates modulo 47. -/
noncomputable def e47x324 : Entry := ⟨((246,-522,405),(603,354,90),(-270,315,570)),0,1,47⟩
/-- Rotation entry 325 in the panel certificates modulo 47. -/
noncomputable def e47x325 : Entry := ⟨((270,-570,315),(603,90,-354),(-246,-405,-522)),0,3,45⟩
/-- Rotation entry 326 in the panel certificates modulo 47. -/
noncomputable def e47x326 : Entry := ⟨((-270,-90,645),(651,-18,270),(18,-699,-90)),0,4,9⟩
/-- Rotation entry 327 in the panel certificates modulo 47. -/
noncomputable def e47x327 : Entry := ⟨((-315,-630,30),(-294,117,-630),(558,-294,-315)),0,4,36⟩
/-- Rotation entry 328 in the panel certificates modulo 47. -/
noncomputable def e47x328 : Entry := ⟨((-165,270,630),(594,-267,270),(-342,-594,165)),0,4,45⟩
/-- Rotation entry 329 in the panel certificates modulo 47. -/
noncomputable def e47x329 : Entry := ⟨((-666,213,90),(-162,-234,-645),(-165,-630,270)),0,4,47⟩
/-- Rotation entry 330 in the panel certificates modulo 47. -/
noncomputable def e47x330 : Entry := ⟨((90,-666,213),(270,-165,-630),(-645,-162,-234)),0,6,36⟩
/-- Rotation entry 331 in the panel certificates modulo 47. -/
noncomputable def e47x331 : Entry := ⟨((-630,30,-315),(315,126,-618),(30,-693,-126)),0,6,47⟩
/-- Rotation entry 332 in the panel certificates modulo 47. -/
noncomputable def e47x332 : Entry := ⟨((-487,160,-484),(-400,295,500),(-316,-620,113)),3,3,35⟩
/-- Rotation entry 333 in the panel certificates modulo 47. -/
noncomputable def e47x333 : Entry := ⟨((113,-500,-484),(620,295,-160),(316,-400,487)),3,3,47⟩
/-- Rotation entry 334 in the panel certificates modulo 47. -/
noncomputable def e47x334 : Entry := ⟨((-564,423,0),(0,0,705),(-423,-564,0)),0,1,0⟩
/-- Rotation entry 335 in the panel certificates modulo 47. -/
noncomputable def e47x335 : Entry := ⟨((-405,-270,-510),(570,-90,-405),(-90,645,-270)),0,0,3⟩
/-- Rotation entry 336 in the panel certificates modulo 47. -/
noncomputable def e47x336 : Entry := ⟨((-220,-655,140),(-335,-20,-620),(580,-260,-305)),1,0,20⟩
/-- Rotation entry 337 in the panel certificates modulo 47. -/
noncomputable def e47x337 : Entry := ⟨((-520,-280,-385),(-455,460,280),(-140,-455,520)),1,0,23⟩
/-- Rotation entry 338 in the panel certificates modulo 47. -/
noncomputable def e47x338 : Entry := ⟨((-580,25,-400),(-400,-80,575),(25,-700,-80)),3,0,20⟩
/-- Rotation entry 339 in the panel certificates modulo 47. -/
noncomputable def e47x339 : Entry := ⟨((-213,-666,-90),(-234,162,-645),(630,-165,-270)),0,4,37⟩
/-- Rotation entry 340 in the panel certificates modulo 47. -/
noncomputable def e47x340 : Entry := ⟨((-470,94,517),(-470,235,-470),(235,658,94)),1,5,0⟩
/-- Rotation entry 341 in the panel certificates modulo 47. -/
noncomputable def e47x341 : Entry := ⟨((470,94,517),(470,235,-470),(-235,658,94)),4,5,0⟩
/-- Rotation entry 342 in the panel certificates modulo 47. -/
noncomputable def e47x342 : Entry := ⟨((-270,90,645),(-405,-570,-90),(510,-405,270)),0,0,1⟩
/-- Rotation entry 343 in the panel certificates modulo 47. -/
noncomputable def e47x343 : Entry := ⟨((510,270,405),(405,90,-570),(-270,645,-90)),0,0,4⟩
/-- Rotation entry 344 in the panel certificates modulo 47. -/
noncomputable def e47x344 : Entry := ⟨((-510,270,405),(-405,90,-570),(270,645,-90)),0,0,5⟩
/-- Rotation entry 345 in the panel certificates modulo 47. -/
noncomputable def e47x345 : Entry := ⟨((270,90,645),(405,-570,-90),(-510,-405,270)),0,0,8⟩
/-- Rotation entry 346 in the panel certificates modulo 47. -/
noncomputable def e47x346 : Entry := ⟨((510,405,270),(-405,570,-90),(-270,-90,645)),0,0,9⟩
/-- Rotation entry 347 in the panel certificates modulo 47. -/
noncomputable def e47x347 : Entry := ⟨((-510,405,270),(405,570,-90),(270,-90,645)),0,0,12⟩
/-- Rotation entry 348 in the panel certificates modulo 47. -/
noncomputable def e47x348 : Entry := ⟨((-645,270,90),(-90,-405,570),(270,510,405)),0,0,15⟩
/-- Rotation entry 349 in the panel certificates modulo 47. -/
noncomputable def e47x349 : Entry := ⟨((645,270,90),(90,-405,570),(-270,510,405)),0,0,18⟩
/-- Rotation entry 350 in the panel certificates modulo 47. -/
noncomputable def e47x350 : Entry := ⟨((-570,405,90),(-90,-270,645),(405,510,270)),0,0,21⟩
/-- Rotation entry 351 in the panel certificates modulo 47. -/
noncomputable def e47x351 : Entry := ⟨((-90,645,270),(405,270,-510),(570,-90,405)),0,0,22⟩
/-- Rotation entry 352 in the panel certificates modulo 47. -/
noncomputable def e47x352 : Entry := ⟨((90,645,270),(-405,270,-510),(-570,-90,405)),0,0,23⟩
/-- Rotation entry 353 in the panel certificates modulo 47. -/
noncomputable def e47x353 : Entry := ⟨((570,405,90),(90,-270,645),(-405,510,270)),0,0,24⟩
/-- Rotation entry 354 in the panel certificates modulo 47. -/
noncomputable def e47x354 : Entry := ⟨((-630,315,-30),(-165,-270,630),(270,570,315)),0,0,26⟩
/-- Rotation entry 355 in the panel certificates modulo 47. -/
noncomputable def e47x355 : Entry := ⟨((630,315,-30),(165,-270,630),(-270,570,315)),0,0,27⟩
/-- Rotation entry 356 in the panel certificates modulo 47. -/
noncomputable def e47x356 : Entry := ⟨((-165,630,270),(-270,-315,570),(-630,-30,-315)),0,0,28⟩
/-- Rotation entry 357 in the panel certificates modulo 47. -/
noncomputable def e47x357 : Entry := ⟨((-315,630,-30),(570,270,-315),(270,165,630)),0,0,29⟩
/-- Rotation entry 358 in the panel certificates modulo 47. -/
noncomputable def e47x358 : Entry := ⟨((315,-270,570),(30,-630,-315),(630,165,-270)),0,0,30⟩
/-- Rotation entry 359 in the panel certificates modulo 47. -/
noncomputable def e47x359 : Entry := ⟨((-570,315,270),(-315,-30,-630),(270,630,-165)),0,0,32⟩
/-- Rotation entry 360 in the panel certificates modulo 47. -/
noncomputable def e47x360 : Entry := ⟨((570,315,270),(315,-30,-630),(-270,630,-165)),0,0,33⟩
/-- Rotation entry 361 in the panel certificates modulo 47. -/
noncomputable def e47x361 : Entry := ⟨((315,630,-30),(-570,270,-315),(-270,165,630)),0,0,36⟩
/-- Rotation entry 362 in the panel certificates modulo 47. -/
noncomputable def e47x362 : Entry := ⟨((30,630,-315),(630,-165,-270),(315,270,570)),0,0,37⟩
/-- Rotation entry 363 in the panel certificates modulo 47. -/
noncomputable def e47x363 : Entry := ⟨((-630,270,-165),(315,570,-270),(-30,315,630)),0,0,40⟩
/-- Rotation entry 364 in the panel certificates modulo 47. -/
noncomputable def e47x364 : Entry := ⟨((630,270,-165),(-315,570,-270),(30,315,630)),0,0,41⟩
/-- Rotation entry 365 in the panel certificates modulo 47. -/
noncomputable def e47x365 : Entry := ⟨((-30,630,-315),(-630,-165,-270),(-315,270,570)),0,0,44⟩
/-- Rotation entry 366 in the panel certificates modulo 47. -/
noncomputable def e47x366 : Entry := ⟨((-270,570,-315),(630,315,30),(-165,270,630)),0,0,45⟩
/-- Rotation entry 367 in the panel certificates modulo 47. -/
noncomputable def e47x367 : Entry := ⟨((-270,315,570),(165,630,-270),(-630,30,-315)),0,0,47⟩
/-- Rotation entry 368 in the panel certificates modulo 47. -/
noncomputable def e47x368 : Entry := ⟨((270,570,-315),(-630,315,30),(165,270,630)),0,0,48⟩
/-- Rotation entry 369 in the panel certificates modulo 47. -/
noncomputable def e47x369 : Entry := ⟨((-95,280,640),(-680,-185,-20),(160,-620,295)),1,0,38⟩
/-- Rotation entry 370 in the panel certificates modulo 47. -/
noncomputable def e47x370 : Entry := ⟨((305,620,140),(260,20,-655),(-580,335,-220)),1,0,39⟩
/-- Rotation entry 371 in the panel certificates modulo 47. -/
noncomputable def e47x371 : Entry := ⟨((455,200,500),(500,-400,-295),(200,545,-400)),1,0,42⟩
/-- Rotation entry 372 in the panel certificates modulo 47. -/
noncomputable def e47x372 : Entry := ⟨((-280,640,-95),(620,295,160),(-185,20,680)),4,0,25⟩
/-- Rotation entry 373 in the panel certificates modulo 47. -/
noncomputable def e47x373 : Entry := ⟨((-455,200,500),(-500,-400,-295),(-200,545,-400)),4,0,39⟩
/-- Rotation entry 374 in the panel certificates modulo 47. -/
noncomputable def e47x374 : Entry := ⟨((-305,620,140),(-260,20,-655),(580,335,-220)),4,0,42⟩
/-- Rotation entry 375 in the panel certificates modulo 47. -/
noncomputable def e47x375 : Entry := ⟨((95,280,640),(680,-185,-20),(-160,-620,295)),4,0,43⟩
/-- Rotation entry 376 in the panel certificates modulo 47. -/
noncomputable def e47x376 : Entry := ⟨((270,603,246),(-315,354,-522),(570,-90,-405)),0,6,3⟩
/-- Rotation entry 377 in the panel certificates modulo 47. -/
noncomputable def e47x377 : Entry := ⟨((-270,603,246),(315,354,-522),(-570,-90,-405)),0,6,6⟩
/-- Rotation entry 378 in the panel certificates modulo 47. -/
noncomputable def e47x378 : Entry := ⟨((-315,486,402),(270,510,-405),(-570,-27,-414)),0,6,13⟩
/-- Rotation entry 379 in the panel certificates modulo 47. -/
noncomputable def e47x379 : Entry := ⟨((315,486,402),(-270,510,-405),(570,-27,-414)),0,6,20⟩
/-- Rotation entry 380 in the panel certificates modulo 47. -/
noncomputable def e47x380 : Entry := ⟨((510,486,27),(-270,315,-570),(-405,402,414)),0,6,25⟩
/-- Rotation entry 381 in the panel certificates modulo 47. -/
noncomputable def e47x381 : Entry := ⟨((-570,270,315),(-405,-246,-522),(-90,-603,354)),0,6,38⟩
/-- Rotation entry 382 in the panel certificates modulo 47. -/
noncomputable def e47x382 : Entry := ⟨((570,270,315),(405,-246,-522),(90,-603,354)),0,6,43⟩
/-- Rotation entry 383 in the panel certificates modulo 47. -/
noncomputable def e47x383 : Entry := ⟨((315,-126,618),(-30,-693,-126),(630,30,-315)),0,6,46⟩
/-- Rotation entry 384 in the panel certificates modulo 47. -/
noncomputable def e47x384 : Entry := ⟨((-455,-140,520),(200,-676,-7),(500,143,476)),1,6,16⟩
/-- Rotation entry 385 in the panel certificates modulo 47. -/
noncomputable def e47x385 : Entry := ⟨((455,-140,520),(-200,-676,-7),(-500,143,476)),4,6,17⟩
/-- Rotation entry 386 in the panel certificates modulo 47. -/
noncomputable def e47x386 : Entry := ⟨((90,270,645),(-570,405,-90),(405,510,-270)),0,0,2⟩
/-- Rotation entry 387 in the panel certificates modulo 47. -/
noncomputable def e47x387 : Entry := ⟨((-90,270,645),(570,405,-90),(-405,510,-270)),0,0,7⟩
/-- Rotation entry 388 in the panel certificates modulo 47. -/
noncomputable def e47x388 : Entry := ⟨((-90,570,405),(645,-90,270),(-270,-405,510)),0,0,14⟩
/-- Rotation entry 389 in the panel certificates modulo 47. -/
noncomputable def e47x389 : Entry := ⟨((270,405,510),(-645,90,270),(-90,570,-405)),0,0,17⟩
/-- Rotation entry 390 in the panel certificates modulo 47. -/
noncomputable def e47x390 : Entry := ⟨((-270,510,405),(-645,-270,-90),(90,-405,570)),0,0,18⟩
/-- Rotation entry 391 in the panel certificates modulo 47. -/
noncomputable def e47x391 : Entry := ⟨((270,165,630),(315,-630,30),(570,270,-315)),0,0,29⟩
/-- Rotation entry 392 in the panel certificates modulo 47. -/
noncomputable def e47x392 : Entry := ⟨((-315,-270,570),(-30,-630,-315),(-630,165,-270)),0,0,35⟩
/-- Rotation entry 393 in the panel certificates modulo 47. -/
noncomputable def e47x393 : Entry := ⟨((-270,165,630),(-315,-630,30),(-570,270,-315)),0,0,36⟩
/-- Rotation entry 394 in the panel certificates modulo 47. -/
noncomputable def e47x394 : Entry := ⟨((570,315,-270),(270,-630,-165),(315,-30,630)),0,0,39⟩
/-- Rotation entry 395 in the panel certificates modulo 47. -/
noncomputable def e47x395 : Entry := ⟨((270,315,570),(-165,630,-270),(630,30,-315)),0,0,46⟩
/-- Rotation entry 396 in the panel certificates modulo 47. -/
noncomputable def e47x396 : Entry := ⟨((20,335,620),(-655,-220,140),(260,-580,305)),1,0,5⟩
/-- Rotation entry 397 in the panel certificates modulo 47. -/
noncomputable def e47x397 : Entry := ⟨((-520,140,455),(-280,455,-460),(385,520,280)),1,0,8⟩
/-- Rotation entry 398 in the panel certificates modulo 47. -/
noncomputable def e47x398 : Entry := ⟨((-295,-400,500),(-500,-200,-455),(-400,545,200)),1,0,25⟩
/-- Rotation entry 399 in the panel certificates modulo 47. -/
noncomputable def e47x399 : Entry := ⟨((-160,-295,620),(95,-640,-280),(680,20,185)),1,0,32⟩
/-- Rotation entry 400 in the panel certificates modulo 47. -/
noncomputable def e47x400 : Entry := ⟨((440,545,80),(220,-80,-665),(505,-440,220)),1,0,37⟩
/-- Rotation entry 401 in the panel certificates modulo 47. -/
noncomputable def e47x401 : Entry := ⟨((545,-400,200),(-400,-295,500),(200,500,455)),1,0,44⟩
/-- Rotation entry 402 in the panel certificates modulo 47. -/
noncomputable def e47x402 : Entry := ⟨((295,-500,400),(-500,-455,-200),(400,-200,-545)),1,0,48⟩
/-- Rotation entry 403 in the panel certificates modulo 47. -/
noncomputable def e47x403 : Entry := ⟨((-90,-645,270),(699,-90,18),(18,270,651)),0,3,6⟩
/-- Rotation entry 404 in the panel certificates modulo 47. -/
noncomputable def e47x404 : Entry := ⟨((90,570,405),(-645,-90,270),(270,-405,510)),0,0,19⟩
/-- Rotation entry 405 in the panel certificates modulo 47. -/
noncomputable def e47x405 : Entry := ⟨((665,-220,80),(220,505,-440),(80,440,545)),1,0,33⟩
/-- Rotation entry 406 in the panel certificates modulo 47. -/
noncomputable def e47x406 : Entry := ⟨((160,-295,620),(-95,-640,-280),(-680,20,185)),4,0,33⟩
/-- Rotation entry 407 in the panel certificates modulo 47. -/
noncomputable def e47x407 : Entry := ⟨((405,270,510),(402,315,-486),(-414,570,27)),0,3,3⟩
/-- Rotation entry 408 in the panel certificates modulo 47. -/
noncomputable def e47x408 : Entry := ⟨((-246,-270,603),(-522,-315,-354),(-405,570,90)),0,3,8⟩
/-- Rotation entry 409 in the panel certificates modulo 47. -/
noncomputable def e47x409 : Entry := ⟨((-171,-570,378),(678,-90,171),(-90,405,570)),0,3,20⟩
/-- Rotation entry 410 in the panel certificates modulo 47. -/
noncomputable def e47x410 : Entry := ⟨((-30,-630,315),(693,30,126),(-126,315,618)),0,3,37⟩
/-- Rotation entry 411 in the panel certificates modulo 47. -/
noncomputable def e47x411 : Entry := ⟨((-27,-510,486),(414,-405,-402),(-570,-270,-315)),0,3,43⟩
/-- Rotation entry 412 in the panel certificates modulo 47. -/
noncomputable def e47x412 : Entry := ⟨((-80,545,440),(-223,400,-536),(-664,-200,127)),4,3,38⟩
/-- Rotation entry 413 in the panel certificates modulo 47. -/
noncomputable def e47x413 : Entry := ⟨((508,-400,281),(356,25,-608),(-335,-580,-220)),4,3,41⟩
/-- Rotation entry 414 in the panel certificates modulo 47. -/
noncomputable def e47x414 : Entry := ⟨((-20,-640,-295),(185,280,-620),(680,-95,160)),4,0,3⟩
/-- Rotation entry 415 in the panel certificates modulo 47. -/
noncomputable def e47x415 : Entry := ⟨((260,-305,580),(20,-620,-335),(655,140,-220)),4,0,9⟩
/-- Rotation entry 416 in the panel certificates modulo 47. -/
noncomputable def e47x416 : Entry := ⟨((-220,-665,-80),(-505,220,-440),(-440,80,545)),4,0,31⟩
/-- Rotation entry 417 in the panel certificates modulo 47. -/
noncomputable def e47x417 : Entry := ⟨((-680,20,185),(-95,-640,-280),(160,-295,620)),4,0,33⟩
/-- Rotation entry 418 in the panel certificates modulo 47. -/
noncomputable def e47x418 : Entry := ⟨((666,-165,162),(90,-270,-645),(-213,-630,234)),0,3,7⟩
/-- Rotation entry 419 in the panel certificates modulo 47. -/
noncomputable def e47x419 : Entry := ⟨((165,630,270),(270,-315,570),(630,-30,-315)),0,0,25⟩
/-- Rotation entry 420 in the panel certificates modulo 47. -/
noncomputable def e47x420 : Entry := ⟨((280,640,-95),(-620,295,160),(185,20,680)),1,0,28⟩
/-- Rotation entry 421 in the panel certificates modulo 47. -/
noncomputable def e47x421 : Entry := ⟨((-510,486,27),(270,315,-570),(405,402,414)),0,6,28⟩
/-- Rotation entry 422 in the panel certificates modulo 47. -/
noncomputable def e47x422 : Entry := ⟨((-315,-126,618),(30,-693,-126),(-630,30,-315)),0,6,47⟩
/-- Rotation entry 423 in the panel certificates modulo 47. -/
noncomputable def e47x423 : Entry := ⟨((-580,400,25),(-305,-412,-484),(260,409,-512)),4,6,16⟩
/-- Rotation entry 424 in the panel certificates modulo 47. -/
noncomputable def e47x424 : Entry := ⟨((295,-400,500),(500,-200,-455),(400,545,200)),4,0,28⟩
/-- Rotation entry 425 in the panel certificates modulo 47. -/
noncomputable def e47x425 : Entry := ⟨((-665,-220,80),(-220,505,-440),(-80,440,545)),4,0,32⟩
/-- Rotation entry 426 in the panel certificates modulo 47. -/
noncomputable def e47x426 : Entry := ⟨((246,-270,603),(522,-315,-354),(405,570,90)),0,2,1⟩
/-- Rotation entry 427 in the panel certificates modulo 47. -/
noncomputable def e47x427 : Entry := ⟨((90,-645,270),(-699,-90,18),(-18,270,651)),0,2,3⟩
/-- Rotation entry 428 in the panel certificates modulo 47. -/
noncomputable def e47x428 : Entry := ⟨((-405,270,510),(-402,315,-486),(414,570,27)),0,2,6⟩
/-- Rotation entry 429 in the panel certificates modulo 47. -/
noncomputable def e47x429 : Entry := ⟨((171,-570,378),(-678,-90,171),(90,405,570)),0,2,13⟩
/-- Rotation entry 430 in the panel certificates modulo 47. -/
noncomputable def e47x430 : Entry := ⟨((27,-510,486),(-414,-405,-402),(570,-270,-315)),0,2,38⟩
/-- Rotation entry 431 in the panel certificates modulo 47. -/
noncomputable def e47x431 : Entry := ⟨((30,-630,315),(-693,30,126),(126,315,618)),0,2,44⟩
/-- Rotation entry 432 in the panel certificates modulo 47. -/
noncomputable def e47x432 : Entry := ⟨((-508,-400,281),(-356,25,-608),(335,-580,-220)),1,2,40⟩
/-- Rotation entry 433 in the panel certificates modulo 47. -/
noncomputable def e47x433 : Entry := ⟨((80,545,440),(223,400,-536),(664,-200,127)),1,2,43⟩
/-- Rotation entry 434 in the panel certificates modulo 47. -/
noncomputable def e47x434 : Entry := ⟨((270,510,405),(645,-270,-90),(-90,-405,570)),0,0,15⟩
/-- Rotation entry 435 in the panel certificates modulo 47. -/
noncomputable def e47x435 : Entry := ⟨((-270,405,510),(645,90,270),(90,570,-405)),0,0,16⟩
/-- Rotation entry 436 in the panel certificates modulo 47. -/
noncomputable def e47x436 : Entry := ⟨((-570,315,-270),(-270,-630,-165),(-315,-30,630)),0,0,42⟩
/-- Rotation entry 437 in the panel certificates modulo 47. -/
noncomputable def e47x437 : Entry := ⟨((520,140,455),(280,455,-460),(-385,520,280)),4,0,1⟩
/-- Rotation entry 438 in the panel certificates modulo 47. -/
noncomputable def e47x438 : Entry := ⟨((-20,335,620),(655,-220,140),(-260,-580,305)),4,0,4⟩
/-- Rotation entry 439 in the panel certificates modulo 47. -/
noncomputable def e47x439 : Entry := ⟨((-545,-400,200),(400,-295,500),(-200,500,455)),4,0,37⟩
/-- Rotation entry 440 in the panel certificates modulo 47. -/
noncomputable def e47x440 : Entry := ⟨((-440,545,80),(-220,-80,-665),(-505,-440,220)),4,0,44⟩
/-- Rotation entry 441 in the panel certificates modulo 47. -/
noncomputable def e47x441 : Entry := ⟨((-295,-500,400),(500,-455,-200),(-400,-200,-545)),4,0,45⟩
/-- Rotation entry 442 in the panel certificates modulo 47. -/
noncomputable def e47x442 : Entry := ⟨((20,-640,-295),(-185,280,-620),(-680,-95,160)),1,0,6⟩
/-- Rotation entry 443 in the panel certificates modulo 47. -/
noncomputable def e47x443 : Entry := ⟨((-260,-305,580),(-20,-620,-335),(-655,140,-220)),1,0,12⟩
/-- Rotation entry 444 in the panel certificates modulo 47. -/
noncomputable def e47x444 : Entry := ⟨((680,20,185),(95,-640,-280),(-160,-295,620)),1,0,32⟩
/-- Rotation entry 445 in the panel certificates modulo 47. -/
noncomputable def e47x445 : Entry := ⟨((220,-665,-80),(505,220,-440),(440,80,545)),1,0,34⟩
/-- Rotation entry 446 in the panel certificates modulo 47. -/
noncomputable def e47x446 : Entry := ⟨((-666,-165,162),(-90,-270,-645),(213,-630,234)),0,2,2⟩
/-- Rotation entry 447 in the panel certificates modulo 47. -/
noncomputable def e47x447 : Entry := ⟨((564,0,-423),(0,705,0),(-423,0,-564)),0,2,0⟩
/-- Rotation entry 448 in the panel certificates modulo 47. -/
noncomputable def e47x448 : Entry := ⟨((470,470,235),(-235,-94,658),(470,-517,94)),2,5,0⟩
/-- Rotation entry 449 in the panel certificates modulo 47. -/
noncomputable def e47x449 : Entry := ⟨((517,-94,-470),(-470,-235,-470),(94,-658,235)),3,1,0⟩
/-- Rotation entry 450 in the panel certificates modulo 47. -/
noncomputable def e47x450 : Entry := ⟨((470,235,-470),(470,94,517),(235,-658,-94)),4,5,0⟩
/-- Rotation entry 451 in the panel certificates modulo 47. -/
noncomputable def e47x451 : Entry := ⟨((270,-90,-645),(510,-405,270),(405,570,90)),0,0,1⟩
/-- Rotation entry 452 in the panel certificates modulo 47. -/
noncomputable def e47x452 : Entry := ⟨((570,-90,-405),(-405,-270,-510),(-90,645,-270)),0,0,3⟩
/-- Rotation entry 453 in the panel certificates modulo 47. -/
noncomputable def e47x453 : Entry := ⟨((405,90,-570),(-510,-270,-405),(270,-645,90)),0,0,4⟩
/-- Rotation entry 454 in the panel certificates modulo 47. -/
noncomputable def e47x454 : Entry := ⟨((510,-270,405),(-270,-645,-90),(405,-90,-570)),0,0,11⟩
/-- Rotation entry 455 in the panel certificates modulo 47. -/
noncomputable def e47x455 : Entry := ⟨((405,570,-90),(-510,405,270),(-270,90,-645)),0,0,12⟩
/-- Rotation entry 456 in the panel certificates modulo 47. -/
noncomputable def e47x456 : Entry := ⟨((630,30,315),(165,-630,-270),(270,315,-570)),0,0,28⟩
/-- Rotation entry 457 in the panel certificates modulo 47. -/
noncomputable def e47x457 : Entry := ⟨((570,270,-315),(-315,630,-30),(-270,-165,-630)),0,0,29⟩
/-- Rotation entry 458 in the panel certificates modulo 47. -/
noncomputable def e47x458 : Entry := ⟨((630,270,165),(-30,-315,630),(-315,570,270)),0,0,31⟩
/-- Rotation entry 459 in the panel certificates modulo 47. -/
noncomputable def e47x459 : Entry := ⟨((570,-270,-315),(-270,165,-630),(315,630,30)),0,0,38⟩
/-- Rotation entry 460 in the panel certificates modulo 47. -/
noncomputable def e47x460 : Entry := ⟨((315,570,-270),(-630,270,-165),(30,-315,-630)),0,0,40⟩
/-- Rotation entry 461 in the panel certificates modulo 47. -/
noncomputable def e47x461 : Entry := ⟨((270,165,-630),(-570,-270,-315),(315,-630,-30)),0,0,43⟩
/-- Rotation entry 462 in the panel certificates modulo 47. -/
noncomputable def e47x462 : Entry := ⟨((165,630,-270),(-270,315,570),(630,-30,315)),0,0,47⟩
/-- Rotation entry 463 in the panel certificates modulo 47. -/
noncomputable def e47x463 : Entry := ⟨((305,-260,-580),(140,655,-220),(620,-20,335)),3,0,21⟩
/-- Rotation entry 464 in the panel certificates modulo 47. -/
noncomputable def e47x464 : Entry := ⟨((260,-20,-655),(-305,620,-140),(580,335,220)),3,0,32⟩
/-- Rotation entry 465 in the panel certificates modulo 47. -/
noncomputable def e47x465 : Entry := ⟨((500,400,-295),(-455,200,-500),(200,-545,-400)),3,0,33⟩
/-- Rotation entry 466 in the panel certificates modulo 47. -/
noncomputable def e47x466 : Entry := ⟨((295,-160,-620),(-20,680,-185),(640,95,280)),3,0,34⟩
/-- Rotation entry 467 in the panel certificates modulo 47. -/
noncomputable def e47x467 : Entry := ⟨((95,640,-280),(-160,295,620),(680,-20,185)),3,0,39⟩
/-- Rotation entry 468 in the panel certificates modulo 47. -/
noncomputable def e47x468 : Entry := ⟨((665,220,80),(-220,505,440),(80,-440,545)),3,0,42⟩
/-- Rotation entry 469 in the panel certificates modulo 47. -/
noncomputable def e47x469 : Entry := ⟨((378,570,171),(-570,405,-90),(-171,-90,678)),0,3,2⟩
/-- Rotation entry 470 in the panel certificates modulo 47. -/
noncomputable def e47x470 : Entry := ⟨((162,165,-666),(234,630,213),(645,-270,90)),0,3,13⟩
/-- Rotation entry 471 in the panel certificates modulo 47. -/
noncomputable def e47x471 : Entry := ⟨((678,90,171),(-171,570,378),(-90,-405,570)),0,3,15⟩
/-- Rotation entry 472 in the panel certificates modulo 47. -/
noncomputable def e47x472 : Entry := ⟨((354,315,-522),(-603,270,-246),(90,570,405)),0,3,19⟩
/-- Rotation entry 473 in the panel certificates modulo 47. -/
noncomputable def e47x473 : Entry := ⟨((678,-90,171),(-171,-570,378),(90,-405,-570)),0,3,20⟩
/-- Rotation entry 474 in the panel certificates modulo 47. -/
noncomputable def e47x474 : Entry := ⟨((-18,270,-651),(90,-645,-270),(699,90,18)),0,3,22⟩
/-- Rotation entry 475 in the panel certificates modulo 47. -/
noncomputable def e47x475 : Entry := ⟨((405,-270,510),(-402,315,486),(414,570,-27)),0,3,23⟩
/-- Rotation entry 476 in the panel certificates modulo 47. -/
noncomputable def e47x476 : Entry := ⟨((603,-90,-354),(-246,405,-522),(-270,-570,-315)),0,3,26⟩
/-- Rotation entry 477 in the panel certificates modulo 47. -/
noncomputable def e47x477 : Entry := ⟨((693,30,126),(-30,-630,315),(126,-315,-618)),0,3,37⟩
/-- Rotation entry 478 in the panel certificates modulo 47. -/
noncomputable def e47x478 : Entry := ⟨((486,510,27),(-315,270,570),(-402,405,-414)),0,3,44⟩
/-- Rotation entry 479 in the panel certificates modulo 47. -/
noncomputable def e47x479 : Entry := ⟨((570,-414,27),(-315,-402,486),(270,405,510)),0,6,17⟩
/-- Rotation entry 480 in the panel certificates modulo 47. -/
noncomputable def e47x480 : Entry := ⟨((630,-165,270),(-165,342,594),(270,594,-267)),0,6,35⟩
/-- Rotation entry 481 in the panel certificates modulo 47. -/
noncomputable def e47x481 : Entry := ⟨((-564,0,-423),(0,705,0),(423,0,-564)),0,3,0⟩
/-- Rotation entry 482 in the panel certificates modulo 47. -/
noncomputable def e47x482 : Entry := ⟨((-470,235,-470),(-470,94,517),(-235,-658,-94)),1,5,0⟩
/-- Rotation entry 483 in the panel certificates modulo 47. -/
noncomputable def e47x483 : Entry := ⟨((-517,-94,-470),(470,-235,-470),(-94,-658,235)),2,4,0⟩
/-- Rotation entry 484 in the panel certificates modulo 47. -/
noncomputable def e47x484 : Entry := ⟨((-470,470,235),(235,-94,658),(-470,-517,94)),3,5,0⟩
/-- Rotation entry 485 in the panel certificates modulo 47. -/
noncomputable def e47x485 : Entry := ⟨((-405,90,-570),(510,-270,-405),(-270,-645,90)),0,0,5⟩
/-- Rotation entry 486 in the panel certificates modulo 47. -/
noncomputable def e47x486 : Entry := ⟨((-570,-90,-405),(405,-270,-510),(90,645,-270)),0,0,6⟩
/-- Rotation entry 487 in the panel certificates modulo 47. -/
noncomputable def e47x487 : Entry := ⟨((-270,-90,-645),(-510,-405,270),(-405,570,90)),0,0,8⟩
/-- Rotation entry 488 in the panel certificates modulo 47. -/
noncomputable def e47x488 : Entry := ⟨((-405,570,-90),(510,405,270),(270,90,-645)),0,0,9⟩
/-- Rotation entry 489 in the panel certificates modulo 47. -/
noncomputable def e47x489 : Entry := ⟨((-510,-270,405),(270,-645,-90),(-405,-90,-570)),0,0,10⟩
/-- Rotation entry 490 in the panel certificates modulo 47. -/
noncomputable def e47x490 : Entry := ⟨((-630,30,315),(-165,-630,-270),(-270,315,-570)),0,0,25⟩
/-- Rotation entry 491 in the panel certificates modulo 47. -/
noncomputable def e47x491 : Entry := ⟨((-630,270,165),(30,-315,630),(315,570,270)),0,0,34⟩
/-- Rotation entry 492 in the panel certificates modulo 47. -/
noncomputable def e47x492 : Entry := ⟨((-570,270,-315),(315,630,-30),(270,-165,-630)),0,0,36⟩
/-- Rotation entry 493 in the panel certificates modulo 47. -/
noncomputable def e47x493 : Entry := ⟨((-270,165,-630),(570,-270,-315),(-315,-630,-30)),0,0,38⟩
/-- Rotation entry 494 in the panel certificates modulo 47. -/
noncomputable def e47x494 : Entry := ⟨((-315,570,-270),(630,270,-165),(-30,-315,-630)),0,0,41⟩
/-- Rotation entry 495 in the panel certificates modulo 47. -/
noncomputable def e47x495 : Entry := ⟨((-570,-270,-315),(270,165,-630),(-315,630,30)),0,0,43⟩
/-- Rotation entry 496 in the panel certificates modulo 47. -/
noncomputable def e47x496 : Entry := ⟨((-165,630,-270),(270,315,570),(-630,-30,315)),0,0,46⟩
/-- Rotation entry 497 in the panel certificates modulo 47. -/
noncomputable def e47x497 : Entry := ⟨((-305,-260,-580),(-140,655,-220),(-620,-20,335)),2,0,24⟩
/-- Rotation entry 498 in the panel certificates modulo 47. -/
noncomputable def e47x498 : Entry := ⟨((-295,-160,-620),(20,680,-185),(-640,95,280)),2,0,31⟩
/-- Rotation entry 499 in the panel certificates modulo 47. -/
noncomputable def e47x499 : Entry := ⟨((-500,400,-295),(455,200,-500),(-200,-545,-400)),2,0,32⟩
/-- Rotation entry 500 in the panel certificates modulo 47. -/
noncomputable def e47x500 : Entry := ⟨((-260,-20,-655),(305,620,-140),(-580,335,220)),2,0,33⟩
/-- Rotation entry 501 in the panel certificates modulo 47. -/
noncomputable def e47x501 : Entry := ⟨((-665,220,80),(220,505,440),(-80,-440,545)),2,0,39⟩
/-- Rotation entry 502 in the panel certificates modulo 47. -/
noncomputable def e47x502 : Entry := ⟨((-95,640,-280),(160,295,620),(-680,-20,185)),2,0,42⟩
/-- Rotation entry 503 in the panel certificates modulo 47. -/
noncomputable def e47x503 : Entry := ⟨((-378,570,171),(570,405,-90),(171,-90,678)),0,2,7⟩
/-- Rotation entry 504 in the panel certificates modulo 47. -/
noncomputable def e47x504 : Entry := ⟨((-678,-90,171),(171,-570,378),(-90,-405,-570)),0,2,13⟩
/-- Rotation entry 505 in the panel certificates modulo 47. -/
noncomputable def e47x505 : Entry := ⟨((-354,315,-522),(603,270,-246),(-90,570,405)),0,2,14⟩
/-- Rotation entry 506 in the panel certificates modulo 47. -/
noncomputable def e47x506 : Entry := ⟨((-678,90,171),(171,570,378),(90,-405,570)),0,2,18⟩
/-- Rotation entry 507 in the panel certificates modulo 47. -/
noncomputable def e47x507 : Entry := ⟨((-162,165,-666),(-234,630,213),(-645,-270,90)),0,2,20⟩
/-- Rotation entry 508 in the panel certificates modulo 47. -/
noncomputable def e47x508 : Entry := ⟨((-405,-270,510),(402,315,486),(-414,570,-27)),0,2,22⟩
/-- Rotation entry 509 in the panel certificates modulo 47. -/
noncomputable def e47x509 : Entry := ⟨((18,270,-651),(-90,-645,-270),(-699,90,18)),0,2,23⟩
/-- Rotation entry 510 in the panel certificates modulo 47. -/
noncomputable def e47x510 : Entry := ⟨((-603,-90,-354),(246,405,-522),(270,-570,-315)),0,2,27⟩
/-- Rotation entry 511 in the panel certificates modulo 47. -/
noncomputable def e47x511 : Entry := ⟨((-486,510,27),(315,270,570),(402,405,-414)),0,2,37⟩
/-- Rotation entry 512 in the panel certificates modulo 47. -/
noncomputable def e47x512 : Entry := ⟨((-693,30,126),(30,-630,315),(-126,-315,-618)),0,2,44⟩
/-- Rotation entry 513 in the panel certificates modulo 47. -/
noncomputable def e47x513 : Entry := ⟨((-570,-414,27),(315,-402,486),(-270,405,510)),0,6,16⟩
/-- Rotation entry 514 in the panel certificates modulo 47. -/
noncomputable def e47x514 : Entry := ⟨((-630,-165,270),(165,342,594),(-270,594,-267)),0,6,30⟩
/-- Rotation entry 515 in the panel certificates modulo 47. -/
noncomputable def e47x515 : Entry := ⟨((-220,-655,-140),(-580,260,-305),(-335,-20,620)),2,0,18⟩
/-- Rotation entry 516 in the panel certificates modulo 47. -/
noncomputable def e47x516 : Entry := ⟨((-305,-140,620),(580,220,335),(260,-655,-20)),2,0,38⟩
/-- Rotation entry 517 in the panel certificates modulo 47. -/
noncomputable def e47x517 : Entry := ⟨((-80,-440,545),(-220,-505,-440),(665,-220,-80)),2,0,39⟩
/-- Rotation entry 518 in the panel certificates modulo 47. -/
noncomputable def e47x518 : Entry := ⟨((558,315,294),(315,30,-630),(294,-630,117)),0,2,42⟩
/-- Rotation entry 519 in the panel certificates modulo 47. -/
noncomputable def e47x519 : Entry := ⟨((666,-90,213),(162,645,-234),(-165,270,630)),0,2,45⟩
/-- Rotation entry 520 in the panel certificates modulo 47. -/
noncomputable def e47x520 : Entry := ⟨((699,18,90),(18,651,-270),(90,-270,-645)),0,4,7⟩
/-- Rotation entry 521 in the panel certificates modulo 47. -/
noncomputable def e47x521 : Entry := ⟨((640,-295,20),(95,160,-680),(-280,-620,-185)),4,0,20⟩
/-- Rotation entry 522 in the panel certificates modulo 47. -/
noncomputable def e47x522 : Entry := ⟨((486,-402,-315),(-27,414,-570),(510,405,270)),0,1,9⟩
/-- Rotation entry 523 in the panel certificates modulo 47. -/
noncomputable def e47x523 : Entry := ⟨((315,-270,-570),(-354,-603,90),(522,-246,405)),0,4,44⟩
/-- Rotation entry 524 in the panel certificates modulo 47. -/
noncomputable def e47x524 : Entry := ⟨((-470,-235,470),(-94,658,235),(517,-94,470)),4,1,0⟩
/-- Rotation entry 525 in the panel certificates modulo 47. -/
noncomputable def e47x525 : Entry := ⟨((405,-270,510),(-270,462,459),(-510,-459,162)),0,6,23⟩
/-- Rotation entry 526 in the panel certificates modulo 47. -/
noncomputable def e47x526 : Entry := ⟨((305,-580,-260),(-140,220,-655),(620,335,-20)),2,0,3⟩
/-- Rotation entry 527 in the panel certificates modulo 47. -/
noncomputable def e47x527 : Entry := ⟨((620,-280,-185),(295,640,20),(160,-95,680)),2,0,4⟩
/-- Rotation entry 528 in the panel certificates modulo 47. -/
noncomputable def e47x528 : Entry := ⟨((455,-460,280),(140,455,520),(520,280,-385)),2,0,6⟩
/-- Rotation entry 529 in the panel certificates modulo 47. -/
noncomputable def e47x529 : Entry := ⟨((-25,80,700),(580,400,-25),(400,-575,80)),2,0,14⟩
/-- Rotation entry 530 in the panel certificates modulo 47. -/
noncomputable def e47x530 : Entry := ⟨((-335,-20,620),(-580,260,-305),(-220,-655,-140)),2,0,18⟩
/-- Rotation entry 531 in the panel certificates modulo 47. -/
noncomputable def e47x531 : Entry := ⟨((400,-545,200),(295,400,500),(500,200,-455)),2,0,47⟩
/-- Rotation entry 532 in the panel certificates modulo 47. -/
noncomputable def e47x532 : Entry := ⟨((80,25,700),(-400,580,25),(575,400,-80)),4,0,6⟩
/-- Rotation entry 533 in the panel certificates modulo 47. -/
noncomputable def e47x533 : Entry := ⟨((-580,-335,220),(-260,20,-655),(305,-620,-140)),4,0,42⟩
/-- Rotation entry 534 in the panel certificates modulo 47. -/
noncomputable def e47x534 : Entry := ⟨((165,-630,270),(594,270,267),(342,-165,-594)),0,2,46⟩
/-- Rotation entry 535 in the panel certificates modulo 47. -/
noncomputable def e47x535 : Entry := ⟨((510,-270,-405),(-486,-315,-402),(27,-570,414)),0,3,5⟩
/-- Rotation entry 536 in the panel certificates modulo 47. -/
noncomputable def e47x536 : Entry := ⟨((651,-270,-18),(270,645,90),(-18,-90,699)),0,3,11⟩
/-- Rotation entry 537 in the panel certificates modulo 47. -/
noncomputable def e47x537 : Entry := ⟨((267,-270,594),(-594,165,342),(-270,-630,-165)),0,3,42⟩
/-- Rotation entry 538 in the panel certificates modulo 47. -/
noncomputable def e47x538 : Entry := ⟨((405,-90,570),(-246,603,270),(522,354,-315)),0,4,5⟩
/-- Rotation entry 539 in the panel certificates modulo 47. -/
noncomputable def e47x539 : Entry := ⟨((-462,-459,270),(-270,510,405),(459,-162,510)),0,4,18⟩
/-- Rotation entry 540 in the panel certificates modulo 47. -/
noncomputable def e47x540 : Entry := ⟨((315,30,630),(-126,693,30),(-618,-126,315)),0,4,32⟩
/-- Rotation entry 541 in the panel certificates modulo 47. -/
noncomputable def e47x541 : Entry := ⟨((270,-651,18),(90,18,-699),(-645,-270,-90)),0,6,18⟩
/-- Rotation entry 542 in the panel certificates modulo 47. -/
noncomputable def e47x542 : Entry := ⟨((172,-335,596),(-680,-20,185),(71,620,328)),2,2,42⟩
/-- Rotation entry 543 in the panel certificates modulo 47. -/
noncomputable def e47x543 : Entry := ⟨((460,-455,-280),(-497,-500,-4),(196,-200,647)),2,3,19⟩
/-- Rotation entry 544 in the panel certificates modulo 47. -/
noncomputable def e47x544 : Entry := ⟨((-556,20,433),(-400,-295,-500),(167,-640,244)),2,3,30⟩
/-- Rotation entry 545 in the panel certificates modulo 47. -/
noncomputable def e47x545 : Entry := ⟨((-455,-536,-52),(-140,52,689),(520,-455,140)),2,6,5⟩
/-- Rotation entry 546 in the panel certificates modulo 47. -/
noncomputable def e47x546 : Entry := ⟨((-220,263,616),(-655,-220,-140),(140,-616,313)),2,6,11⟩
/-- Rotation entry 547 in the panel certificates modulo 47. -/
noncomputable def e47x547 : Entry := ⟨((545,-400,-200),(-440,-536,-127),(80,-223,664)),2,6,30⟩
/-- Rotation entry 548 in the panel certificates modulo 47. -/
noncomputable def e47x548 : Entry := ⟨((601,-160,332),(-20,620,335),(-368,-295,524)),4,3,9⟩
/-- Rotation entry 549 in the panel certificates modulo 47. -/
noncomputable def e47x549 : Entry := ⟨((49,-700,68),(-668,-25,224),(-220,-80,-665)),4,3,44⟩
/-- Rotation entry 550 in the panel certificates modulo 47. -/
noncomputable def e47x550 : Entry := ⟨((160,95,680),(319,608,-160),(608,-344,-95)),4,4,11⟩
/-- Rotation entry 551 in the panel certificates modulo 47. -/
noncomputable def e47x551 : Entry := ⟨((-308,-556,305),(-280,-185,-620),(569,-392,-140)),4,4,14⟩
/-- Rotation entry 552 in the panel certificates modulo 47. -/
noncomputable def e47x552 : Entry := ⟨((80,-575,400),(-545,-304,-328),(440,-272,-479)),4,6,12⟩
/-- Rotation entry 553 in the panel certificates modulo 47. -/
noncomputable def e47x553 : Entry := ⟨((-80,25,700),(400,580,25),(-575,400,-80)),1,0,3⟩
/-- Rotation entry 554 in the panel certificates modulo 47. -/
noncomputable def e47x554 : Entry := ⟨((580,-335,220),(260,20,-655),(-305,-620,-140)),1,0,39⟩
/-- Rotation entry 555 in the panel certificates modulo 47. -/
noncomputable def e47x555 : Entry := ⟨((-455,-460,280),(-140,455,520),(-520,280,-385)),3,0,3⟩
/-- Rotation entry 556 in the panel certificates modulo 47. -/
noncomputable def e47x556 : Entry := ⟨((-620,-280,-185),(-295,640,20),(-160,-95,680)),3,0,5⟩
/-- Rotation entry 557 in the panel certificates modulo 47. -/
noncomputable def e47x557 : Entry := ⟨((-305,-580,-260),(140,220,-655),(-620,335,-20)),3,0,6⟩
/-- Rotation entry 558 in the panel certificates modulo 47. -/
noncomputable def e47x558 : Entry := ⟨((335,-20,620),(580,260,-305),(220,-655,-140)),3,0,15⟩
/-- Rotation entry 559 in the panel certificates modulo 47. -/
noncomputable def e47x559 : Entry := ⟨((25,80,700),(-580,400,-25),(-400,-575,80)),3,0,19⟩
/-- Rotation entry 560 in the panel certificates modulo 47. -/
noncomputable def e47x560 : Entry := ⟨((-400,-545,200),(-295,400,500),(-500,200,-455)),3,0,46⟩
/-- Rotation entry 561 in the panel certificates modulo 47. -/
noncomputable def e47x561 : Entry := ⟨((-405,-90,570),(246,603,270),(-522,354,-315)),0,1,4⟩
/-- Rotation entry 562 in the panel certificates modulo 47. -/
noncomputable def e47x562 : Entry := ⟨((462,-459,270),(270,510,405),(-459,-162,510)),0,1,15⟩
/-- Rotation entry 563 in the panel certificates modulo 47. -/
noncomputable def e47x563 : Entry := ⟨((-315,30,630),(126,693,30),(618,-126,315)),0,1,33⟩
/-- Rotation entry 564 in the panel certificates modulo 47. -/
noncomputable def e47x564 : Entry := ⟨((-510,-270,-405),(486,-315,-402),(-27,-570,414)),0,2,4⟩
/-- Rotation entry 565 in the panel certificates modulo 47. -/
noncomputable def e47x565 : Entry := ⟨((-651,-270,-18),(-270,645,90),(18,-90,699)),0,2,10⟩
/-- Rotation entry 566 in the panel certificates modulo 47. -/
noncomputable def e47x566 : Entry := ⟨((-267,-270,594),(594,165,342),(270,-630,-165)),0,2,39⟩
/-- Rotation entry 567 in the panel certificates modulo 47. -/
noncomputable def e47x567 : Entry := ⟨((-165,-630,270),(-594,270,267),(-342,-165,-594)),0,3,47⟩
/-- Rotation entry 568 in the panel certificates modulo 47. -/
noncomputable def e47x568 : Entry := ⟨((-270,-651,18),(-90,18,-699),(645,-270,-90)),0,6,15⟩
/-- Rotation entry 569 in the panel certificates modulo 47. -/
noncomputable def e47x569 : Entry := ⟨((-405,-270,510),(270,462,459),(510,-459,162)),0,6,22⟩
/-- Rotation entry 570 in the panel certificates modulo 47. -/
noncomputable def e47x570 : Entry := ⟨((-160,95,680),(-319,608,-160),(-608,-344,-95)),1,1,10⟩
/-- Rotation entry 571 in the panel certificates modulo 47. -/
noncomputable def e47x571 : Entry := ⟨((308,-556,305),(280,-185,-620),(-569,-392,-140)),1,1,19⟩
/-- Rotation entry 572 in the panel certificates modulo 47. -/
noncomputable def e47x572 : Entry := ⟨((-601,-160,332),(20,620,335),(368,-295,524)),1,2,12⟩
/-- Rotation entry 573 in the panel certificates modulo 47. -/
noncomputable def e47x573 : Entry := ⟨((-80,-575,400),(545,-304,-328),(-440,-272,-479)),1,6,9⟩
/-- Rotation entry 574 in the panel certificates modulo 47. -/
noncomputable def e47x574 : Entry := ⟨((-460,-455,-280),(497,-500,-4),(-196,-200,647)),3,2,14⟩
/-- Rotation entry 575 in the panel certificates modulo 47. -/
noncomputable def e47x575 : Entry := ⟨((556,20,433),(400,-295,-500),(-167,-640,244)),3,2,35⟩
/-- Rotation entry 576 in the panel certificates modulo 47. -/
noncomputable def e47x576 : Entry := ⟨((-172,-335,596),(680,-20,185),(-71,620,328)),3,3,39⟩
/-- Rotation entry 577 in the panel certificates modulo 47. -/
noncomputable def e47x577 : Entry := ⟨((455,-536,-52),(140,52,689),(-520,-455,140)),3,6,4⟩
/-- Rotation entry 578 in the panel certificates modulo 47. -/
noncomputable def e47x578 : Entry := ⟨((220,263,616),(655,-220,-140),(-140,-616,313)),3,6,10⟩
/-- Rotation entry 579 in the panel certificates modulo 47. -/
noncomputable def e47x579 : Entry := ⟨((-545,-400,-200),(440,-536,-127),(-80,-223,664)),3,6,35⟩
/-- Rotation entry 580 in the panel certificates modulo 47. -/
noncomputable def e47x580 : Entry := ⟨((470,-235,470),(94,658,235),(-517,-94,470)),1,4,0⟩
/-- Rotation entry 581 in the panel certificates modulo 47. -/
noncomputable def e47x581 : Entry := ⟨((-640,-295,20),(-95,160,-680),(280,-620,-185)),1,0,13⟩
/-- Rotation entry 582 in the panel certificates modulo 47. -/
noncomputable def e47x582 : Entry := ⟨((-486,-402,-315),(27,414,-570),(-510,405,270)),0,4,12⟩
/-- Rotation entry 583 in the panel certificates modulo 47. -/
noncomputable def e47x583 : Entry := ⟨((220,-655,-140),(580,260,-305),(335,-20,620)),3,0,15⟩
/-- Rotation entry 584 in the panel certificates modulo 47. -/
noncomputable def e47x584 : Entry := ⟨((80,-440,545),(220,-505,-440),(-665,-220,-80)),3,0,42⟩
/-- Rotation entry 585 in the panel certificates modulo 47. -/
noncomputable def e47x585 : Entry := ⟨((305,-140,620),(-580,220,335),(-260,-655,-20)),3,0,43⟩
/-- Rotation entry 586 in the panel certificates modulo 47. -/
noncomputable def e47x586 : Entry := ⟨((-699,18,90),(-18,651,-270),(-90,-270,-645)),0,1,2⟩
/-- Rotation entry 587 in the panel certificates modulo 47. -/
noncomputable def e47x587 : Entry := ⟨((-666,-213,-90),(-165,630,-270),(162,-234,-645)),0,1,46⟩
/-- Rotation entry 588 in the panel certificates modulo 47. -/
noncomputable def e47x588 : Entry := ⟨((-558,315,294),(-315,30,-630),(-294,-630,117)),0,3,39⟩
/-- Rotation entry 589 in the panel certificates modulo 47. -/
noncomputable def e47x589 : Entry := ⟨((0,705,0),(-564,0,-423),(-423,0,564)),0,3,0⟩
/-- Rotation entry 590 in the panel certificates modulo 47. -/
noncomputable def e47x590 : Entry := ⟨((235,470,470),(-94,517,-470),(658,-94,-235)),4,4,0⟩
/-- Rotation entry 591 in the panel certificates modulo 47. -/
noncomputable def e47x591 : Entry := ⟨((-400,80,575),(-580,-25,-400),(25,700,-80)),1,0,15⟩
/-- Rotation entry 592 in the panel certificates modulo 47. -/
noncomputable def e47x592 : Entry := ⟨((-655,260,20),(-220,-580,335),(140,305,620)),1,0,27⟩
/-- Rotation entry 593 in the panel certificates modulo 47. -/
noncomputable def e47x593 : Entry := ⟨((-335,580,220),(20,260,-655),(620,305,140)),1,0,40⟩
/-- Rotation entry 594 in the panel certificates modulo 47. -/
noncomputable def e47x594 : Entry := ⟨((200,500,455),(545,-400,200),(400,295,-500)),1,0,44⟩
/-- Rotation entry 595 in the panel certificates modulo 47. -/
noncomputable def e47x595 : Entry := ⟨((570,90,405),(378,171,-570),(-171,678,90)),0,4,6⟩
/-- Rotation entry 596 in the panel certificates modulo 47. -/
noncomputable def e47x596 : Entry := ⟨((90,405,570),(354,-522,315),(-603,-246,270)),0,4,13⟩
/-- Rotation entry 597 in the panel certificates modulo 47. -/
noncomputable def e47x597 : Entry := ⟨((-162,666,165),(-645,-90,-270),(-234,-213,630)),0,4,16⟩
/-- Rotation entry 598 in the panel certificates modulo 47. -/
noncomputable def e47x598 : Entry := ⟨((-171,378,570),(-678,-171,-90),(90,-570,405)),0,4,17⟩
/-- Rotation entry 599 in the panel certificates modulo 47. -/
noncomputable def e47x599 : Entry := ⟨((18,651,270),(-699,-18,90),(-90,270,-645)),0,4,24⟩
/-- Rotation entry 600 in the panel certificates modulo 47. -/
noncomputable def e47x600 : Entry := ⟨((165,630,270),(-666,213,-90),(162,234,-645)),0,4,25⟩
/-- Rotation entry 601 in the panel certificates modulo 47. -/
noncomputable def e47x601 : Entry := ⟨((117,294,630),(-294,-558,315),(-630,315,-30)),0,4,26⟩
/-- Rotation entry 602 in the panel certificates modulo 47. -/
noncomputable def e47x602 : Entry := ⟨((267,594,270),(-594,342,-165),(270,165,-630)),0,4,43⟩
/-- Rotation entry 603 in the panel certificates modulo 47. -/
noncomputable def e47x603 : Entry := ⟨((165,630,-270),(666,-213,-90),(162,234,645)),0,4,47⟩
/-- Rotation entry 604 in the panel certificates modulo 47. -/
noncomputable def e47x604 : Entry := ⟨((94,235,658),(517,-470,94),(470,470,-235)),1,3,0⟩
/-- Rotation entry 605 in the panel certificates modulo 47. -/
noncomputable def e47x605 : Entry := ⟨((414,-405,402),(27,510,486),(570,270,-315)),0,2,29⟩
/-- Rotation entry 606 in the panel certificates modulo 47. -/
noncomputable def e47x606 : Entry := ⟨((0,705,0),(564,0,-423),(423,0,564)),0,2,0⟩
/-- Rotation entry 607 in the panel certificates modulo 47. -/
noncomputable def e47x607 : Entry := ⟨((-235,470,470),(94,517,-470),(-658,-94,-235)),1,1,0⟩
/-- Rotation entry 608 in the panel certificates modulo 47. -/
noncomputable def e47x608 : Entry := ⟨((90,-270,645),(570,405,90),(-405,510,270)),0,0,24⟩
/-- Rotation entry 609 in the panel certificates modulo 47. -/
noncomputable def e47x609 : Entry := ⟨((400,80,575),(580,-25,-400),(-25,700,-80)),4,0,18⟩
/-- Rotation entry 610 in the panel certificates modulo 47. -/
noncomputable def e47x610 : Entry := ⟨((655,260,20),(220,-580,335),(-140,305,620)),4,0,26⟩
/-- Rotation entry 611 in the panel certificates modulo 47. -/
noncomputable def e47x611 : Entry := ⟨((-200,500,455),(-545,-400,200),(-400,295,-500)),4,0,37⟩
/-- Rotation entry 612 in the panel certificates modulo 47. -/
noncomputable def e47x612 : Entry := ⟨((335,580,220),(-20,260,-655),(-620,305,140)),4,0,41⟩
/-- Rotation entry 613 in the panel certificates modulo 47. -/
noncomputable def e47x613 : Entry := ⟨((-570,90,405),(-378,171,-570),(171,678,90)),0,1,3⟩
/-- Rotation entry 614 in the panel certificates modulo 47. -/
noncomputable def e47x614 : Entry := ⟨((171,378,570),(678,-171,-90),(-90,-570,405)),0,1,16⟩
/-- Rotation entry 615 in the panel certificates modulo 47. -/
noncomputable def e47x615 : Entry := ⟨((162,666,165),(645,-90,-270),(234,-213,630)),0,1,17⟩
/-- Rotation entry 616 in the panel certificates modulo 47. -/
noncomputable def e47x616 : Entry := ⟨((-90,405,570),(-354,-522,315),(603,-246,270)),0,1,20⟩
/-- Rotation entry 617 in the panel certificates modulo 47. -/
noncomputable def e47x617 : Entry := ⟨((-18,651,270),(699,-18,90),(90,270,-645)),0,1,21⟩
/-- Rotation entry 618 in the panel certificates modulo 47. -/
noncomputable def e47x618 : Entry := ⟨((-117,294,630),(294,-558,315),(630,315,-30)),0,1,27⟩
/-- Rotation entry 619 in the panel certificates modulo 47. -/
noncomputable def e47x619 : Entry := ⟨((-165,630,270),(666,213,-90),(-162,234,-645)),0,1,28⟩
/-- Rotation entry 620 in the panel certificates modulo 47. -/
noncomputable def e47x620 : Entry := ⟨((-267,594,270),(594,342,-165),(-270,165,-630)),0,1,38⟩
/-- Rotation entry 621 in the panel certificates modulo 47. -/
noncomputable def e47x621 : Entry := ⟨((-165,630,-270),(-666,-213,-90),(-162,234,645)),0,1,46⟩
/-- Rotation entry 622 in the panel certificates modulo 47. -/
noncomputable def e47x622 : Entry := ⟨((-94,235,658),(-517,-470,94),(-470,470,-235)),4,2,0⟩
/-- Rotation entry 623 in the panel certificates modulo 47. -/
noncomputable def e47x623 : Entry := ⟨((-414,-405,402),(-27,510,486),(-570,270,-315)),0,3,36⟩
/-- Rotation entry 624 in the panel certificates modulo 47. -/
noncomputable def e47x624 : Entry := ⟨((0,705,0),(0,0,705),(705,0,0)),0,0,0⟩
/-- Rotation entry 625 in the panel certificates modulo 47. -/
noncomputable def e47x625 : Entry := ⟨((0,0,705),(0,705,0),(705,0,0)),0,0,0⟩
/-- Rotation entry 626 in the panel certificates modulo 47. -/
noncomputable def e47x626 : Entry := ⟨((235,-470,-470),(-470,235,-470),(-470,-470,235)),1,0,0⟩
/-- Rotation entry 627 in the panel certificates modulo 47. -/
noncomputable def e47x627 : Entry := ⟨((470,470,235),(-470,235,470),(235,-470,470)),2,0,0⟩
/-- Rotation entry 628 in the panel certificates modulo 47. -/
noncomputable def e47x628 : Entry := ⟨((470,235,470),(-470,470,235),(235,470,-470)),3,0,0⟩
/-- Rotation entry 629 in the panel certificates modulo 47. -/
noncomputable def e47x629 : Entry := ⟨((470,235,-470),(-235,-470,-470),(-470,470,-235)),4,0,0⟩
/-- Rotation entry 630 in the panel certificates modulo 47. -/
noncomputable def e47x630 : Entry := ⟨((0,0,-705),(423,564,0),(564,-423,0)),0,1,0⟩
/-- Rotation entry 631 in the panel certificates modulo 47. -/
noncomputable def e47x631 : Entry := ⟨((0,-705,0),(423,0,564),(564,0,-423)),0,2,0⟩
/-- Rotation entry 632 in the panel certificates modulo 47. -/
noncomputable def e47x632 : Entry := ⟨((705,0,0),(0,-564,423),(0,-423,-564)),0,5,0⟩
/-- Rotation entry 633 in the panel certificates modulo 47. -/
noncomputable def e47x633 : Entry := ⟨((705,0,0),(0,423,-564),(0,-564,-423)),0,6,0⟩
/-- Rotation entry 634 in the panel certificates modulo 47. -/
noncomputable def e47x634 : Entry := ⟨((235,-470,470),(-658,-235,94),(94,-470,-517)),2,3,0⟩
/-- Rotation entry 635 in the panel certificates modulo 47. -/
noncomputable def e47x635 : Entry := ⟨((235,470,-470),(-658,94,-235),(94,-517,-470)),3,4,0⟩
/-- Rotation entry 636 in the panel certificates modulo 47. -/
noncomputable def e47x636 : Entry := ⟨((94,470,-517),(235,470,470),(658,-235,-94)),4,3,0⟩
/-- Rotation entry 637 in the panel certificates modulo 47. -/
noncomputable def e47x637 : Entry := ⟨((94,-517,470),(235,470,470),(658,-94,-235)),4,4,0⟩
/-- Rotation entry 638 in the panel certificates modulo 47. -/
noncomputable def e47x638 : Entry := ⟨((270,-90,-645),(-405,-570,-90),(510,-405,270)),0,0,1⟩
/-- Rotation entry 639 in the panel certificates modulo 47. -/
noncomputable def e47x639 : Entry := ⟨((270,-645,90),(-405,-90,570),(-510,-270,-405)),0,0,4⟩
/-- Rotation entry 640 in the panel certificates modulo 47. -/
noncomputable def e47x640 : Entry := ⟨((510,-270,-405),(-270,-645,90),(-405,90,-570)),0,0,5⟩
/-- Rotation entry 641 in the panel certificates modulo 47. -/
noncomputable def e47x641 : Entry := ⟨((405,-270,-510),(90,645,-270),(570,90,405)),0,0,6⟩
/-- Rotation entry 642 in the panel certificates modulo 47. -/
noncomputable def e47x642 : Entry := ⟨((90,-270,-645),(-570,-405,90),(-405,510,-270)),0,0,7⟩
/-- Rotation entry 643 in the panel certificates modulo 47. -/
noncomputable def e47x643 : Entry := ⟨((405,-570,-90),(-270,-90,-645),(510,405,-270)),0,0,8⟩
/-- Rotation entry 644 in the panel certificates modulo 47. -/
noncomputable def e47x644 : Entry := ⟨((270,90,-645),(-405,570,-90),(-510,-405,-270)),0,0,9⟩
/-- Rotation entry 645 in the panel certificates modulo 47. -/
noncomputable def e47x645 : Entry := ⟨((270,-645,-90),(405,90,570),(510,270,-405)),0,0,10⟩
/-- Rotation entry 646 in the panel certificates modulo 47. -/
noncomputable def e47x646 : Entry := ⟨((405,-90,-570),(-270,-645,-90),(510,-270,405)),0,0,11⟩
/-- Rotation entry 647 in the panel certificates modulo 47. -/
noncomputable def e47x647 : Entry := ⟨((510,-405,-270),(-270,90,-645),(-405,-570,90)),0,0,12⟩
/-- Rotation entry 648 in the panel certificates modulo 47. -/
noncomputable def e47x648 : Entry := ⟨((270,510,-405),(90,405,570),(645,-270,90)),0,0,13⟩
/-- Rotation entry 649 in the panel certificates modulo 47. -/
noncomputable def e47x649 : Entry := ⟨((90,405,-570),(270,510,405),(645,-270,-90)),0,0,15⟩
/-- Rotation entry 650 in the panel certificates modulo 47. -/
noncomputable def e47x650 : Entry := ⟨((90,-570,405),(270,405,510),(645,-90,-270)),0,0,17⟩
/-- Rotation entry 651 in the panel certificates modulo 47. -/
noncomputable def e47x651 : Entry := ⟨((270,-405,510),(90,570,405),(645,90,-270)),0,0,19⟩
/-- Rotation entry 652 in the panel certificates modulo 47. -/
noncomputable def e47x652 : Entry := ⟨((90,-645,-270),(-570,90,-405),(-405,-270,510)),0,0,22⟩
/-- Rotation entry 653 in the panel certificates modulo 47. -/
noncomputable def e47x653 : Entry := ⟨((405,-510,-270),(90,-270,645),(-570,-405,-90)),0,0,24⟩
/-- Rotation entry 654 in the panel certificates modulo 47. -/
noncomputable def e47x654 : Entry := ⟨((630,315,-30),(-165,270,-630),(270,-570,-315)),0,0,27⟩
/-- Rotation entry 655 in the panel certificates modulo 47. -/
noncomputable def e47x655 : Entry := ⟨((630,30,315),(-165,630,270),(-270,-315,570)),0,0,28⟩
/-- Rotation entry 656 in the panel certificates modulo 47. -/
noncomputable def e47x656 : Entry := ⟨((315,-630,30),(-270,-165,-630),(570,270,-315)),0,0,29⟩
/-- Rotation entry 657 in the panel certificates modulo 47. -/
noncomputable def e47x657 : Entry := ⟨((315,-270,570),(-30,630,315),(630,165,-270)),0,0,30⟩
/-- Rotation entry 658 in the panel certificates modulo 47. -/
noncomputable def e47x658 : Entry := ⟨((630,270,165),(-30,-315,630),(315,-570,-270)),0,0,31⟩
/-- Rotation entry 659 in the panel certificates modulo 47. -/
noncomputable def e47x659 : Entry := ⟨((570,315,270),(-315,30,630),(270,-630,165)),0,0,33⟩
/-- Rotation entry 660 in the panel certificates modulo 47. -/
noncomputable def e47x660 : Entry := ⟨((315,270,-570),(-630,165,-270),(-30,-630,-315)),0,0,35⟩
/-- Rotation entry 661 in the panel certificates modulo 47. -/
noncomputable def e47x661 : Entry := ⟨((270,-165,-630),(-315,-630,30),(570,-270,315)),0,0,36⟩
/-- Rotation entry 662 in the panel certificates modulo 47. -/
noncomputable def e47x662 : Entry := ⟨((270,-630,-165),(-315,30,-630),(570,315,-270)),0,0,39⟩
/-- Rotation entry 663 in the panel certificates modulo 47. -/
noncomputable def e47x663 : Entry := ⟨((315,570,-270),(-30,315,630),(630,-270,165)),0,0,40⟩
/-- Rotation entry 664 in the panel certificates modulo 47. -/
noncomputable def e47x664 : Entry := ⟨((315,-570,270),(-630,-270,165),(-30,-315,-630)),0,0,41⟩
/-- Rotation entry 665 in the panel certificates modulo 47. -/
noncomputable def e47x665 : Entry := ⟨((315,30,-630),(-270,-630,-165),(570,-315,270)),0,0,42⟩
/-- Rotation entry 666 in the panel certificates modulo 47. -/
noncomputable def e47x666 : Entry := ⟨((570,270,315),(-315,630,30),(270,165,-630)),0,0,43⟩
/-- Rotation entry 667 in the panel certificates modulo 47. -/
noncomputable def e47x667 : Entry := ⟨((630,165,270),(-30,630,-315),(315,-270,-570)),0,0,44⟩
/-- Rotation entry 668 in the panel certificates modulo 47. -/
noncomputable def e47x668 : Entry := ⟨((630,315,30),(-165,270,630),(-270,570,-315)),0,0,45⟩
/-- Rotation entry 669 in the panel certificates modulo 47. -/
noncomputable def e47x669 : Entry := ⟨((630,-30,315),(-165,-630,270),(270,-315,-570)),0,0,47⟩
/-- Rotation entry 670 in the panel certificates modulo 47. -/
noncomputable def e47x670 : Entry := ⟨((305,-580,-260),(140,-220,655),(-620,-335,20)),2,0,3⟩
/-- Rotation entry 671 in the panel certificates modulo 47. -/
noncomputable def e47x671 : Entry := ⟨((25,-80,-700),(580,400,-25),(400,-575,80)),2,0,14⟩
/-- Rotation entry 672 in the panel certificates modulo 47. -/
noncomputable def e47x672 : Entry := ⟨((-95,-680,-160),(280,-185,620),(640,-20,-295)),2,0,16⟩
/-- Rotation entry 673 in the panel certificates modulo 47. -/
noncomputable def e47x673 : Entry := ⟨((455,-520,-140),(-460,-280,-455),(-280,-385,520)),2,0,20⟩
/-- Rotation entry 674 in the panel certificates modulo 47. -/
noncomputable def e47x674 : Entry := ⟨((520,385,-280),(-455,280,-460),(-140,520,455)),2,0,21⟩
/-- Rotation entry 675 in the panel certificates modulo 47. -/
noncomputable def e47x675 : Entry := ⟨((655,-20,260),(-140,-620,305),(220,-335,-580)),2,0,25⟩
/-- Rotation entry 676 in the panel certificates modulo 47. -/
noncomputable def e47x676 : Entry := ⟨((400,-200,545),(-295,500,400),(500,455,-200)),2,0,26⟩
/-- Rotation entry 677 in the panel certificates modulo 47. -/
noncomputable def e47x677 : Entry := ⟨((620,305,-140),(20,260,655),(335,-580,220)),2,0,34⟩
/-- Rotation entry 678 in the panel certificates modulo 47. -/
noncomputable def e47x678 : Entry := ⟨((260,-655,-20),(-580,-220,-335),(305,140,-620)),2,0,38⟩
/-- Rotation entry 679 in the panel certificates modulo 47. -/
noncomputable def e47x679 : Entry := ⟨((520,-280,385),(-455,-460,280),(-140,455,520)),3,0,3⟩
/-- Rotation entry 680 in the panel certificates modulo 47. -/
noncomputable def e47x680 : Entry := ⟨((455,-140,-520),(-460,-455,-280),(-280,520,-385)),3,0,14⟩
/-- Rotation entry 681 in the panel certificates modulo 47. -/
noncomputable def e47x681 : Entry := ⟨((-95,-160,-680),(280,620,-185),(640,-295,-20)),3,0,18⟩
/-- Rotation entry 682 in the panel certificates modulo 47. -/
noncomputable def e47x682 : Entry := ⟨((25,-700,-80),(580,-25,400),(400,80,-575)),3,0,20⟩
/-- Rotation entry 683 in the panel certificates modulo 47. -/
noncomputable def e47x683 : Entry := ⟨((305,-260,-580),(140,655,-220),(-620,20,-335)),3,0,21⟩
/-- Rotation entry 684 in the panel certificates modulo 47. -/
noncomputable def e47x684 : Entry := ⟨((260,-20,-655),(-580,-335,-220),(305,-620,140)),3,0,32⟩
/-- Rotation entry 685 in the panel certificates modulo 47. -/
noncomputable def e47x685 : Entry := ⟨((620,-140,305),(20,655,260),(335,220,-580)),3,0,37⟩
/-- Rotation entry 686 in the panel certificates modulo 47. -/
noncomputable def e47x686 : Entry := ⟨((400,545,-200),(-295,400,500),(500,-200,455)),3,0,46⟩
/-- Rotation entry 687 in the panel certificates modulo 47. -/
noncomputable def e47x687 : Entry := ⟨((655,260,-20),(-140,305,-620),(220,-580,-335)),3,0,48⟩
/-- Rotation entry 688 in the panel certificates modulo 47. -/
noncomputable def e47x688 : Entry := ⟨((171,90,-678),(-570,405,-90),(-378,-570,-171)),0,3,2⟩
/-- Rotation entry 689 in the panel certificates modulo 47. -/
noncomputable def e47x689 : Entry := ⟨((270,-405,-510),(-459,-510,162),(-462,270,-459)),0,3,16⟩
/-- Rotation entry 690 in the panel certificates modulo 47. -/
noncomputable def e47x690 : Entry := ⟨((414,570,-27),(405,-270,510),(402,-315,-486)),0,3,23⟩
/-- Rotation entry 691 in the panel certificates modulo 47. -/
noncomputable def e47x691 : Entry := ⟨((630,-30,-315),(-117,630,-294),(294,315,558)),0,3,25⟩
/-- Rotation entry 692 in the panel certificates modulo 47. -/
noncomputable def e47x692 : Entry := ⟨((603,-90,-354),(-270,-570,-315),(-246,405,-522)),0,3,26⟩
/-- Rotation entry 693 in the panel certificates modulo 47. -/
noncomputable def e47x693 : Entry := ⟨((-213,-90,-666),(234,645,-162),(630,-270,-165)),0,3,34⟩
/-- Rotation entry 694 in the panel certificates modulo 47. -/
noncomputable def e47x694 : Entry := ⟨((414,-27,570),(405,510,-270),(402,-486,-315)),0,4,2⟩
/-- Rotation entry 695 in the panel certificates modulo 47. -/
noncomputable def e47x695 : Entry := ⟨((270,-510,-405),(-459,162,-510),(-462,-459,270)),0,4,18⟩
/-- Rotation entry 696 in the panel certificates modulo 47. -/
noncomputable def e47x696 : Entry := ⟨((171,-678,90),(-570,-90,405),(-378,-171,-570)),0,4,23⟩
/-- Rotation entry 697 in the panel certificates modulo 47. -/
noncomputable def e47x697 : Entry := ⟨((-213,-666,-90),(234,-162,645),(630,-165,-270)),0,4,37⟩
/-- Rotation entry 698 in the panel certificates modulo 47. -/
noncomputable def e47x698 : Entry := ⟨((603,-354,-90),(-270,-315,-570),(-246,-522,405)),0,4,46⟩
/-- Rotation entry 699 in the panel certificates modulo 47. -/
noncomputable def e47x699 : Entry := ⟨((630,-315,-30),(-117,-294,630),(294,558,315)),0,4,48⟩
/-- Rotation entry 700 in the panel certificates modulo 47. -/
noncomputable def e47x700 : Entry := ⟨((470,-470,235),(-235,-470,-470),(-470,-235,470)),4,0,0⟩
/-- Rotation entry 701 in the panel certificates modulo 47. -/
noncomputable def e47x701 : Entry := ⟨((0,-705,0),(-423,0,564),(-564,0,-423)),0,3,0⟩
/-- Rotation entry 702 in the panel certificates modulo 47. -/
noncomputable def e47x702 : Entry := ⟨((0,0,-705),(-423,564,0),(-564,-423,0)),0,4,0⟩
/-- Rotation entry 703 in the panel certificates modulo 47. -/
noncomputable def e47x703 : Entry := ⟨((-235,-470,-470),(470,-470,235),(470,235,-470)),4,0,0⟩
/-- Rotation entry 704 in the panel certificates modulo 47. -/
noncomputable def e47x704 : Entry := ⟨((470,-94,517),(-235,-658,94),(470,-235,-470)),2,6,0⟩
/-- Rotation entry 705 in the panel certificates modulo 47. -/
noncomputable def e47x705 : Entry := ⟨((-90,-270,-645),(570,-405,90),(405,510,-270)),0,0,2⟩
/-- Rotation entry 706 in the panel certificates modulo 47. -/
noncomputable def e47x706 : Entry := ⟨((-405,-270,-510),(-90,645,-270),(570,-90,-405)),0,0,3⟩
/-- Rotation entry 707 in the panel certificates modulo 47. -/
noncomputable def e47x707 : Entry := ⟨((405,-270,-510),(90,645,-270),(-570,-90,-405)),0,0,6⟩
/-- Rotation entry 708 in the panel certificates modulo 47. -/
noncomputable def e47x708 : Entry := ⟨((-90,570,-405),(270,405,510),(645,-90,-270)),0,0,17⟩
/-- Rotation entry 709 in the panel certificates modulo 47. -/
noncomputable def e47x709 : Entry := ⟨((570,90,-405),(405,-270,510),(90,645,270)),0,0,23⟩
/-- Rotation entry 710 in the panel certificates modulo 47. -/
noncomputable def e47x710 : Entry := ⟨((165,270,-630),(-630,315,-30),(270,570,315)),0,0,26⟩
/-- Rotation entry 711 in the panel certificates modulo 47. -/
noncomputable def e47x711 : Entry := ⟨((570,270,315),(315,-630,-30),(270,165,-630)),0,0,43⟩
/-- Rotation entry 712 in the panel certificates modulo 47. -/
noncomputable def e47x712 : Entry := ⟨((335,20,-620),(-220,-655,-140),(-580,260,-305)),2,0,18⟩
/-- Rotation entry 713 in the panel certificates modulo 47. -/
noncomputable def e47x713 : Entry := ⟨((-80,25,-700),(-400,-580,25),(575,-400,-80)),2,0,22⟩
/-- Rotation entry 714 in the panel certificates modulo 47. -/
noncomputable def e47x714 : Entry := ⟨((185,20,-680),(-280,-640,-95),(-620,295,-160)),2,0,46⟩
/-- Rotation entry 715 in the panel certificates modulo 47. -/
noncomputable def e47x715 : Entry := ⟨((545,80,-440),(440,-220,505),(80,665,220)),2,0,48⟩
/-- Rotation entry 716 in the panel certificates modulo 47. -/
noncomputable def e47x716 : Entry := ⟨((280,-460,-455),(-520,-455,140),(385,-280,520)),3,0,4⟩
/-- Rotation entry 717 in the panel certificates modulo 47. -/
noncomputable def e47x717 : Entry := ⟨((-220,-140,-655),(335,-620,20),(580,305,-260)),3,0,16⟩
/-- Rotation entry 718 in the panel certificates modulo 47. -/
noncomputable def e47x718 : Entry := ⟨((680,-95,-160),(20,640,-295),(185,280,620)),3,0,22⟩
/-- Rotation entry 719 in the panel certificates modulo 47. -/
noncomputable def e47x719 : Entry := ⟨((459,-510,-162),(462,270,459),(-270,-405,510)),0,3,14⟩
/-- Rotation entry 720 in the panel certificates modulo 47. -/
noncomputable def e47x720 : Entry := ⟨((-117,630,-294),(-294,-315,-558),(630,-30,-315)),0,3,25⟩
/-- Rotation entry 721 in the panel certificates modulo 47. -/
noncomputable def e47x721 : Entry := ⟨((294,-630,-117),(-558,-315,294),(-315,-30,-630)),0,3,32⟩
/-- Rotation entry 722 in the panel certificates modulo 47. -/
noncomputable def e47x722 : Entry := ⟨((405,-402,-414),(-510,-486,-27),(-270,315,-570)),0,6,25⟩
/-- Rotation entry 723 in the panel certificates modulo 47. -/
noncomputable def e47x723 : Entry := ⟨((405,246,522),(-90,-603,354),(570,-270,-315)),0,6,38⟩
/-- Rotation entry 724 in the panel certificates modulo 47. -/
noncomputable def e47x724 : Entry := ⟨((524,335,-332),(-295,620,160),(368,20,601)),2,3,37⟩
/-- Rotation entry 725 in the panel certificates modulo 47. -/
noncomputable def e47x725 : Entry := ⟨((423,0,-564),(564,0,423),(0,705,0)),0,3,0⟩
/-- Rotation entry 726 in the panel certificates modulo 47. -/
noncomputable def e47x726 : Entry := ⟨((564,423,0),(423,-564,0),(0,0,-705)),0,4,0⟩
/-- Rotation entry 727 in the panel certificates modulo 47. -/
noncomputable def e47x727 : Entry := ⟨((0,423,-564),(-705,0,0),(0,564,423)),0,6,0⟩
/-- Rotation entry 728 in the panel certificates modulo 47. -/
noncomputable def e47x728 : Entry := ⟨((645,90,-270),(270,-405,510),(-90,-570,-405)),0,0,19⟩
/-- Rotation entry 729 in the panel certificates modulo 47. -/
noncomputable def e47x729 : Entry := ⟨((630,165,-270),(-315,270,-570),(-30,630,315)),0,0,30⟩
/-- Rotation entry 730 in the panel certificates modulo 47. -/
noncomputable def e47x730 : Entry := ⟨((315,-570,-270),(630,270,165),(30,315,-630)),0,0,31⟩
/-- Rotation entry 731 in the panel certificates modulo 47. -/
noncomputable def e47x731 : Entry := ⟨((-315,-30,-630),(-570,315,270),(270,630,-165)),0,0,32⟩
/-- Rotation entry 732 in the panel certificates modulo 47. -/
noncomputable def e47x732 : Entry := ⟨((-165,630,-270),(270,315,570),(630,30,-315)),0,0,46⟩
/-- Rotation entry 733 in the panel certificates modulo 47. -/
noncomputable def e47x733 : Entry := ⟨((455,-460,280),(-520,-280,385),(-140,-455,-520)),2,0,6⟩
/-- Rotation entry 734 in the panel certificates modulo 47. -/
noncomputable def e47x734 : Entry := ⟨((545,440,-80),(-80,220,665),(440,-505,220)),2,0,28⟩
/-- Rotation entry 735 in the panel certificates modulo 47. -/
noncomputable def e47x735 : Entry := ⟨((295,-620,-160),(640,280,95),(20,185,-680)),2,0,37⟩
/-- Rotation entry 736 in the panel certificates modulo 47. -/
noncomputable def e47x736 : Entry := ⟨((200,455,-500),(-400,500,295),(545,200,400)),2,0,41⟩
/-- Rotation entry 737 in the panel certificates modulo 47. -/
noncomputable def e47x737 : Entry := ⟨((440,505,-220),(545,-440,80),(-80,-220,-665)),3,0,25⟩
/-- Rotation entry 738 in the panel certificates modulo 47. -/
noncomputable def e47x738 : Entry := ⟨((699,-90,18),(18,270,651),(-90,-645,270)),0,3,6⟩
/-- Rotation entry 739 in the panel certificates modulo 47. -/
noncomputable def e47x739 : Entry := ⟨((-342,165,-594),(165,-630,-270),(594,270,-267)),0,3,28⟩
/-- Rotation entry 740 in the panel certificates modulo 47. -/
noncomputable def e47x740 : Entry := ⟨((315,630,30),(-618,315,-126),(126,-30,-693)),0,3,38⟩
/-- Rotation entry 741 in the panel certificates modulo 47. -/
noncomputable def e47x741 : Entry := ⟨((-270,-645,90),(405,-90,570),(510,-270,-405)),0,0,5⟩
/-- Rotation entry 742 in the panel certificates modulo 47. -/
noncomputable def e47x742 : Entry := ⟨((630,30,-315),(294,-315,558),(117,630,294)),0,3,46⟩
/-- Rotation entry 743 in the panel certificates modulo 47. -/
noncomputable def e47x743 : Entry := ⟨((-235,-470,-470),(470,235,-470),(470,-470,235)),4,0,0⟩
/-- Rotation entry 744 in the panel certificates modulo 47. -/
noncomputable def e47x744 : Entry := ⟨((470,517,-94),(-235,94,-658),(470,-470,-235)),3,5,0⟩
/-- Rotation entry 745 in the panel certificates modulo 47. -/
noncomputable def e47x745 : Entry := ⟨((570,-405,90),(405,510,-270),(90,270,645)),0,0,2⟩
/-- Rotation entry 746 in the panel certificates modulo 47. -/
noncomputable def e47x746 : Entry := ⟨((270,-645,-90),(-405,-90,-570),(510,270,-405)),0,0,10⟩
/-- Rotation entry 747 in the panel certificates modulo 47. -/
noncomputable def e47x747 : Entry := ⟨((-90,-405,570),(270,510,405),(645,-270,-90)),0,0,15⟩
/-- Rotation entry 748 in the panel certificates modulo 47. -/
noncomputable def e47x748 : Entry := ⟨((-405,-510,-270),(-90,-270,645),(570,-405,-90)),0,0,21⟩
/-- Rotation entry 749 in the panel certificates modulo 47. -/
noncomputable def e47x749 : Entry := ⟨((-90,-645,-270),(570,90,-405),(405,-270,510)),0,0,23⟩
/-- Rotation entry 750 in the panel certificates modulo 47. -/
noncomputable def e47x750 : Entry := ⟨((570,315,270),(315,-30,-630),(270,-630,165)),0,0,33⟩
/-- Rotation entry 751 in the panel certificates modulo 47. -/
noncomputable def e47x751 : Entry := ⟨((165,-630,270),(-630,-30,315),(270,315,570)),0,0,46⟩
/-- Rotation entry 752 in the panel certificates modulo 47. -/
noncomputable def e47x752 : Entry := ⟨((680,-160,-95),(20,-295,640),(185,620,280)),2,0,7⟩
/-- Rotation entry 753 in the panel certificates modulo 47. -/
noncomputable def e47x753 : Entry := ⟨((280,-455,-460),(-520,140,-455),(385,520,-280)),2,0,9⟩
/-- Rotation entry 754 in the panel certificates modulo 47. -/
noncomputable def e47x754 : Entry := ⟨((-220,-655,-140),(335,20,-620),(580,-260,305)),2,0,18⟩
/-- Rotation entry 755 in the panel certificates modulo 47. -/
noncomputable def e47x755 : Entry := ⟨((-80,-700,25),(-400,25,-580),(575,-80,-400)),3,0,7⟩
/-- Rotation entry 756 in the panel certificates modulo 47. -/
noncomputable def e47x756 : Entry := ⟨((335,-620,20),(-220,-140,-655),(-580,-305,260)),3,0,16⟩
/-- Rotation entry 757 in the panel certificates modulo 47. -/
noncomputable def e47x757 : Entry := ⟨((545,-440,80),(440,505,-220),(80,220,665)),3,0,25⟩
/-- Rotation entry 758 in the panel certificates modulo 47. -/
noncomputable def e47x758 : Entry := ⟨((185,-680,20),(-280,-95,-640),(-620,-160,295)),3,0,26⟩
/-- Rotation entry 759 in the panel certificates modulo 47. -/
noncomputable def e47x759 : Entry := ⟨((459,-162,-510),(462,459,270),(-270,510,-405)),0,4,20⟩
/-- Rotation entry 760 in the panel certificates modulo 47. -/
noncomputable def e47x760 : Entry := ⟨((315,30,630),(-618,-126,315),(126,-693,-30)),0,4,32⟩
/-- Rotation entry 761 in the panel certificates modulo 47. -/
noncomputable def e47x761 : Entry := ⟨((294,-117,-630),(-558,294,-315),(-315,-630,-30)),0,4,38⟩
/-- Rotation entry 762 in the panel certificates modulo 47. -/
noncomputable def e47x762 : Entry := ⟨((405,522,246),(-90,354,-603),(570,-315,-270)),0,5,32⟩
/-- Rotation entry 763 in the panel certificates modulo 47. -/
noncomputable def e47x763 : Entry := ⟨((405,-414,-402),(-510,-27,-486),(-270,-570,315)),0,5,48⟩
/-- Rotation entry 764 in the panel certificates modulo 47. -/
noncomputable def e47x764 : Entry := ⟨((524,-332,335),(-295,160,620),(368,601,20)),3,4,34⟩
/-- Rotation entry 765 in the panel certificates modulo 47. -/
noncomputable def e47x765 : Entry := ⟨((423,-564,0),(564,423,0),(0,0,705)),0,4,0⟩
/-- Rotation entry 766 in the panel certificates modulo 47. -/
noncomputable def e47x766 : Entry := ⟨((645,-270,90),(270,510,-405),(-90,-405,-570)),0,0,13⟩
/-- Rotation entry 767 in the panel certificates modulo 47. -/
noncomputable def e47x767 : Entry := ⟨((630,-315,30),(294,558,-315),(117,294,630)),0,4,26⟩
/-- Rotation entry 768 in the panel certificates modulo 47. -/
noncomputable def e47x768 : Entry := ⟨((0,-564,423),(-705,0,0),(0,423,564)),0,5,0⟩
/-- Rotation entry 769 in the panel certificates modulo 47. -/
noncomputable def e47x769 : Entry := ⟨((-165,-270,630),(270,570,315),(630,-315,30)),0,0,26⟩
/-- Rotation entry 770 in the panel certificates modulo 47. -/
noncomputable def e47x770 : Entry := ⟨((-315,-630,-30),(-570,270,315),(270,-165,630)),0,0,38⟩
/-- Rotation entry 771 in the panel certificates modulo 47. -/
noncomputable def e47x771 : Entry := ⟨((630,-270,165),(-315,-570,270),(-30,315,630)),0,0,40⟩
/-- Rotation entry 772 in the panel certificates modulo 47. -/
noncomputable def e47x772 : Entry := ⟨((315,-270,-570),(630,165,270),(30,-630,315)),0,0,44⟩
/-- Rotation entry 773 in the panel certificates modulo 47. -/
noncomputable def e47x773 : Entry := ⟨((440,-220,505),(545,80,-440),(-80,-665,-220)),2,0,48⟩
/-- Rotation entry 774 in the panel certificates modulo 47. -/
noncomputable def e47x774 : Entry := ⟨((455,280,-460),(-520,385,-280),(-140,-520,-455)),3,0,24⟩
/-- Rotation entry 775 in the panel certificates modulo 47. -/
noncomputable def e47x775 : Entry := ⟨((295,-160,-620),(640,95,280),(20,-680,185)),3,0,34⟩
/-- Rotation entry 776 in the panel certificates modulo 47. -/
noncomputable def e47x776 : Entry := ⟨((400,-295,-500),(-545,-400,-200),(-200,500,-455)),3,0,35⟩
/-- Rotation entry 777 in the panel certificates modulo 47. -/
noncomputable def e47x777 : Entry := ⟨((545,-80,440),(-80,665,220),(440,220,-505)),3,0,45⟩
/-- Rotation entry 778 in the panel certificates modulo 47. -/
noncomputable def e47x778 : Entry := ⟨((699,18,-90),(18,651,270),(-90,270,-645)),0,4,24⟩
/-- Rotation entry 779 in the panel certificates modulo 47. -/
noncomputable def e47x779 : Entry := ⟨((-342,-594,165),(165,-270,-630),(594,-267,270)),0,4,45⟩
/-- Rotation entry 780 in the panel certificates modulo 47. -/
noncomputable def e47x780 : Entry := ⟨((0,705,0),(0,0,705),(-705,0,0)),0,0,0⟩
/-- Rotation entry 781 in the panel certificates modulo 47. -/
noncomputable def e47x781 : Entry := ⟨((0,0,705),(0,705,0),(-705,0,0)),0,0,0⟩
/-- Rotation entry 782 in the panel certificates modulo 47. -/
noncomputable def e47x782 : Entry := ⟨((-470,235,-470),(235,-470,-470),(470,470,-235)),1,0,0⟩
/-- Rotation entry 783 in the panel certificates modulo 47. -/
noncomputable def e47x783 : Entry := ⟨((-470,235,470),(470,470,235),(235,-470,470)),2,0,0⟩
/-- Rotation entry 784 in the panel certificates modulo 47. -/
noncomputable def e47x784 : Entry := ⟨((-470,470,235),(470,235,470),(235,470,-470)),3,0,0⟩
/-- Rotation entry 785 in the panel certificates modulo 47. -/
noncomputable def e47x785 : Entry := ⟨((-705,0,0),(0,-564,423),(0,-423,-564)),0,5,0⟩
/-- Rotation entry 786 in the panel certificates modulo 47. -/
noncomputable def e47x786 : Entry := ⟨((-705,0,0),(0,423,-564),(0,-564,-423)),0,6,0⟩
/-- Rotation entry 787 in the panel certificates modulo 47. -/
noncomputable def e47x787 : Entry := ⟨((-94,-517,470),(-235,470,470),(-658,-94,-235)),1,1,0⟩
/-- Rotation entry 788 in the panel certificates modulo 47. -/
noncomputable def e47x788 : Entry := ⟨((-94,470,-517),(-235,470,470),(-658,-235,-94)),1,2,0⟩
/-- Rotation entry 789 in the panel certificates modulo 47. -/
noncomputable def e47x789 : Entry := ⟨((-235,470,-470),(658,94,-235),(-94,-517,-470)),2,1,0⟩
/-- Rotation entry 790 in the panel certificates modulo 47. -/
noncomputable def e47x790 : Entry := ⟨((-235,-470,470),(658,-235,94),(-94,-470,-517)),3,2,0⟩
/-- Rotation entry 791 in the panel certificates modulo 47. -/
noncomputable def e47x791 : Entry := ⟨((-405,-570,-90),(270,-90,-645),(-510,405,-270)),0,0,1⟩
/-- Rotation entry 792 in the panel certificates modulo 47. -/
noncomputable def e47x792 : Entry := ⟨((-405,-270,-510),(-90,645,-270),(-570,90,405)),0,0,3⟩
/-- Rotation entry 793 in the panel certificates modulo 47. -/
noncomputable def e47x793 : Entry := ⟨((-510,-270,-405),(270,-645,90),(405,90,-570)),0,0,4⟩
/-- Rotation entry 794 in the panel certificates modulo 47. -/
noncomputable def e47x794 : Entry := ⟨((-270,-90,-645),(-405,570,90),(-510,-405,270)),0,0,8⟩
/-- Rotation entry 795 in the panel certificates modulo 47. -/
noncomputable def e47x795 : Entry := ⟨((-510,-405,-270),(270,90,-645),(405,-570,90)),0,0,9⟩
/-- Rotation entry 796 in the panel certificates modulo 47. -/
noncomputable def e47x796 : Entry := ⟨((-405,-90,-570),(270,-645,-90),(-510,-270,405)),0,0,10⟩
/-- Rotation entry 797 in the panel certificates modulo 47. -/
noncomputable def e47x797 : Entry := ⟨((-270,-645,-90),(405,-90,-570),(-510,270,-405)),0,0,11⟩
/-- Rotation entry 798 in the panel certificates modulo 47. -/
noncomputable def e47x798 : Entry := ⟨((-270,90,-645),(405,570,-90),(510,-405,-270)),0,0,12⟩
/-- Rotation entry 799 in the panel certificates modulo 47. -/
noncomputable def e47x799 : Entry := ⟨((-270,-405,510),(-90,570,405),(-645,90,-270)),0,0,14⟩
/-- Rotation entry 800 in the panel certificates modulo 47. -/
noncomputable def e47x800 : Entry := ⟨((-90,-570,405),(-270,405,510),(-645,-90,-270)),0,0,16⟩
/-- Rotation entry 801 in the panel certificates modulo 47. -/
noncomputable def e47x801 : Entry := ⟨((-90,405,-570),(-270,510,405),(-645,-270,-90)),0,0,18⟩
/-- Rotation entry 802 in the panel certificates modulo 47. -/
noncomputable def e47x802 : Entry := ⟨((-270,510,-405),(-90,405,570),(-645,-270,90)),0,0,20⟩
/-- Rotation entry 803 in the panel certificates modulo 47. -/
noncomputable def e47x803 : Entry := ⟨((-630,30,315),(165,630,270),(270,-315,570)),0,0,25⟩
/-- Rotation entry 804 in the panel certificates modulo 47. -/
noncomputable def e47x804 : Entry := ⟨((-630,315,-30),(165,270,-630),(-270,-570,-315)),0,0,26⟩
/-- Rotation entry 805 in the panel certificates modulo 47. -/
noncomputable def e47x805 : Entry := ⟨((-270,-165,-630),(315,-630,30),(-570,-270,315)),0,0,29⟩
/-- Rotation entry 806 in the panel certificates modulo 47. -/
noncomputable def e47x806 : Entry := ⟨((-315,270,-570),(630,165,-270),(30,-630,-315)),0,0,30⟩
/-- Rotation entry 807 in the panel certificates modulo 47. -/
noncomputable def e47x807 : Entry := ⟨((-570,315,270),(315,30,630),(-270,-630,165)),0,0,32⟩
/-- Rotation entry 808 in the panel certificates modulo 47. -/
noncomputable def e47x808 : Entry := ⟨((-630,270,165),(30,-315,630),(-315,-570,-270)),0,0,34⟩
/-- Rotation entry 809 in the panel certificates modulo 47. -/
noncomputable def e47x809 : Entry := ⟨((-315,-270,570),(30,630,315),(-630,165,-270)),0,0,35⟩
/-- Rotation entry 810 in the panel certificates modulo 47. -/
noncomputable def e47x810 : Entry := ⟨((-315,-630,30),(270,-165,-630),(-570,270,-315)),0,0,36⟩
/-- Rotation entry 811 in the panel certificates modulo 47. -/
noncomputable def e47x811 : Entry := ⟨((-630,165,270),(30,630,-315),(-315,-270,-570)),0,0,37⟩
/-- Rotation entry 812 in the panel certificates modulo 47. -/
noncomputable def e47x812 : Entry := ⟨((-570,270,315),(315,630,30),(-270,165,-630)),0,0,38⟩
/-- Rotation entry 813 in the panel certificates modulo 47. -/
noncomputable def e47x813 : Entry := ⟨((-315,30,-630),(270,-630,-165),(-570,-315,270)),0,0,39⟩
/-- Rotation entry 814 in the panel certificates modulo 47. -/
noncomputable def e47x814 : Entry := ⟨((-315,-570,270),(630,-270,165),(30,-315,-630)),0,0,40⟩
/-- Rotation entry 815 in the panel certificates modulo 47. -/
noncomputable def e47x815 : Entry := ⟨((-315,570,-270),(30,315,630),(-630,-270,165)),0,0,41⟩
/-- Rotation entry 816 in the panel certificates modulo 47. -/
noncomputable def e47x816 : Entry := ⟨((-270,-630,-165),(315,30,-630),(-570,315,-270)),0,0,42⟩
/-- Rotation entry 817 in the panel certificates modulo 47. -/
noncomputable def e47x817 : Entry := ⟨((-630,-30,315),(165,-630,270),(-270,-315,-570)),0,0,46⟩
/-- Rotation entry 818 in the panel certificates modulo 47. -/
noncomputable def e47x818 : Entry := ⟨((-630,315,30),(165,270,630),(270,570,-315)),0,0,48⟩
/-- Rotation entry 819 in the panel certificates modulo 47. -/
noncomputable def e47x819 : Entry := ⟨((-520,-280,385),(455,-460,280),(140,455,520)),2,0,6⟩
/-- Rotation entry 820 in the panel certificates modulo 47. -/
noncomputable def e47x820 : Entry := ⟨((-25,-700,-80),(-580,-25,400),(-400,80,-575)),2,0,13⟩
/-- Rotation entry 821 in the panel certificates modulo 47. -/
noncomputable def e47x821 : Entry := ⟨((95,-160,-680),(-280,620,-185),(-640,-295,-20)),2,0,15⟩
/-- Rotation entry 822 in the panel certificates modulo 47. -/
noncomputable def e47x822 : Entry := ⟨((-455,-140,-520),(460,-455,-280),(280,520,-385)),2,0,19⟩
/-- Rotation entry 823 in the panel certificates modulo 47. -/
noncomputable def e47x823 : Entry := ⟨((-305,-260,-580),(-140,655,-220),(620,20,-335)),2,0,24⟩
/-- Rotation entry 824 in the panel certificates modulo 47. -/
noncomputable def e47x824 : Entry := ⟨((-260,-20,-655),(580,-335,-220),(-305,-620,140)),2,0,33⟩
/-- Rotation entry 825 in the panel certificates modulo 47. -/
noncomputable def e47x825 : Entry := ⟨((-620,-140,305),(-20,655,260),(-335,220,-580)),2,0,44⟩
/-- Rotation entry 826 in the panel certificates modulo 47. -/
noncomputable def e47x826 : Entry := ⟨((-655,260,-20),(140,305,-620),(-220,-580,-335)),2,0,45⟩
/-- Rotation entry 827 in the panel certificates modulo 47. -/
noncomputable def e47x827 : Entry := ⟨((-400,545,-200),(295,400,500),(-500,-200,455)),2,0,47⟩
/-- Rotation entry 828 in the panel certificates modulo 47. -/
noncomputable def e47x828 : Entry := ⟨((-305,-580,-260),(-140,-220,655),(620,-335,20)),3,0,6⟩
/-- Rotation entry 829 in the panel certificates modulo 47. -/
noncomputable def e47x829 : Entry := ⟨((-455,-520,-140),(460,-280,-455),(280,-385,520)),3,0,13⟩
/-- Rotation entry 830 in the panel certificates modulo 47. -/
noncomputable def e47x830 : Entry := ⟨((95,-680,-160),(-280,-185,620),(-640,-20,-295)),3,0,17⟩
/-- Rotation entry 831 in the panel certificates modulo 47. -/
noncomputable def e47x831 : Entry := ⟨((-25,-80,-700),(-580,400,-25),(-400,-575,80)),3,0,19⟩
/-- Rotation entry 832 in the panel certificates modulo 47. -/
noncomputable def e47x832 : Entry := ⟨((-520,385,-280),(455,280,-460),(140,520,455)),3,0,24⟩
/-- Rotation entry 833 in the panel certificates modulo 47. -/
noncomputable def e47x833 : Entry := ⟨((-400,-200,545),(295,500,400),(-500,455,-200)),3,0,27⟩
/-- Rotation entry 834 in the panel certificates modulo 47. -/
noncomputable def e47x834 : Entry := ⟨((-655,-20,260),(140,-620,305),(-220,-335,-580)),3,0,28⟩
/-- Rotation entry 835 in the panel certificates modulo 47. -/
noncomputable def e47x835 : Entry := ⟨((-620,305,-140),(-20,260,655),(-335,-580,220)),3,0,31⟩
/-- Rotation entry 836 in the panel certificates modulo 47. -/
noncomputable def e47x836 : Entry := ⟨((-260,-655,-20),(580,-220,-335),(-305,140,-620)),3,0,43⟩
/-- Rotation entry 837 in the panel certificates modulo 47. -/
noncomputable def e47x837 : Entry := ⟨((-414,-27,570),(-405,510,-270),(-402,-486,-315)),0,1,7⟩
/-- Rotation entry 838 in the panel certificates modulo 47. -/
noncomputable def e47x838 : Entry := ⟨((-270,-510,-405),(459,162,-510),(462,-459,270)),0,1,15⟩
/-- Rotation entry 839 in the panel certificates modulo 47. -/
noncomputable def e47x839 : Entry := ⟨((-171,-678,90),(570,-90,405),(378,-171,-570)),0,1,22⟩
/-- Rotation entry 840 in the panel certificates modulo 47. -/
noncomputable def e47x840 : Entry := ⟨((213,-666,-90),(-234,-162,645),(-630,-165,-270)),0,1,44⟩
/-- Rotation entry 841 in the panel certificates modulo 47. -/
noncomputable def e47x841 : Entry := ⟨((-630,-315,-30),(117,-294,630),(-294,558,315)),0,1,45⟩
/-- Rotation entry 842 in the panel certificates modulo 47. -/
noncomputable def e47x842 : Entry := ⟨((-603,-354,-90),(270,-315,-570),(246,-522,405)),0,1,47⟩
/-- Rotation entry 843 in the panel certificates modulo 47. -/
noncomputable def e47x843 : Entry := ⟨((-171,90,-678),(570,405,-90),(378,-570,-171)),0,2,7⟩
/-- Rotation entry 844 in the panel certificates modulo 47. -/
noncomputable def e47x844 : Entry := ⟨((-270,-405,-510),(459,-510,162),(462,270,-459)),0,2,17⟩
/-- Rotation entry 845 in the panel certificates modulo 47. -/
noncomputable def e47x845 : Entry := ⟨((-414,570,-27),(-405,-270,510),(-402,-315,-486)),0,2,22⟩
/-- Rotation entry 846 in the panel certificates modulo 47. -/
noncomputable def e47x846 : Entry := ⟨((-603,-90,-354),(270,-570,-315),(246,405,-522)),0,2,27⟩
/-- Rotation entry 847 in the panel certificates modulo 47. -/
noncomputable def e47x847 : Entry := ⟨((-630,-30,-315),(117,630,-294),(-294,315,558)),0,2,28⟩
/-- Rotation entry 848 in the panel certificates modulo 47. -/
noncomputable def e47x848 : Entry := ⟨((213,-90,-666),(-234,645,-162),(-630,-270,-165)),0,2,31⟩
/-- Rotation entry 849 in the panel certificates modulo 47. -/
noncomputable def e47x849 : Entry := ⟨((-470,235,470),(470,470,235),(-235,470,-470)),2,0,0⟩
/-- Rotation entry 850 in the panel certificates modulo 47. -/
noncomputable def e47x850 : Entry := ⟨((-470,-470,235),(235,-470,-470),(470,-235,470)),1,0,0⟩
/-- Rotation entry 851 in the panel certificates modulo 47. -/
noncomputable def e47x851 : Entry := ⟨((-470,470,235),(470,235,470),(-235,-470,470)),3,0,0⟩
/-- Rotation entry 852 in the panel certificates modulo 47. -/
noncomputable def e47x852 : Entry := ⟨((235,-470,-470),(-470,-470,235),(-470,235,-470)),1,0,0⟩
/-- Rotation entry 853 in the panel certificates modulo 47. -/
noncomputable def e47x853 : Entry := ⟨((-470,-94,517),(235,-658,94),(-470,-235,-470)),3,6,0⟩
/-- Rotation entry 854 in the panel certificates modulo 47. -/
noncomputable def e47x854 : Entry := ⟨((-270,-90,-645),(405,-570,-90),(-510,-405,270)),0,0,8⟩
/-- Rotation entry 855 in the panel certificates modulo 47. -/
noncomputable def e47x855 : Entry := ⟨((90,570,-405),(-270,405,510),(-645,-90,-270)),0,0,16⟩
/-- Rotation entry 856 in the panel certificates modulo 47. -/
noncomputable def e47x856 : Entry := ⟨((-570,90,-405),(-405,-270,510),(-90,645,270)),0,0,22⟩
/-- Rotation entry 857 in the panel certificates modulo 47. -/
noncomputable def e47x857 : Entry := ⟨((-165,270,-630),(630,315,-30),(-270,570,315)),0,0,27⟩
/-- Rotation entry 858 in the panel certificates modulo 47. -/
noncomputable def e47x858 : Entry := ⟨((-280,-460,-455),(520,-455,140),(-385,-280,520)),2,0,5⟩
/-- Rotation entry 859 in the panel certificates modulo 47. -/
noncomputable def e47x859 : Entry := ⟨((220,-140,-655),(-335,-620,20),(-580,305,-260)),2,0,17⟩
/-- Rotation entry 860 in the panel certificates modulo 47. -/
noncomputable def e47x860 : Entry := ⟨((-680,-95,-160),(-20,640,-295),(-185,280,620)),2,0,23⟩
/-- Rotation entry 861 in the panel certificates modulo 47. -/
noncomputable def e47x861 : Entry := ⟨((-335,20,-620),(220,-655,-140),(580,260,-305)),3,0,15⟩
/-- Rotation entry 862 in the panel certificates modulo 47. -/
noncomputable def e47x862 : Entry := ⟨((80,25,-700),(400,-580,25),(-575,-400,-80)),3,0,23⟩
/-- Rotation entry 863 in the panel certificates modulo 47. -/
noncomputable def e47x863 : Entry := ⟨((-545,80,-440),(-440,-220,505),(-80,665,220)),3,0,45⟩
/-- Rotation entry 864 in the panel certificates modulo 47. -/
noncomputable def e47x864 : Entry := ⟨((-185,20,-680),(280,-640,-95),(620,295,-160)),3,0,47⟩
/-- Rotation entry 865 in the panel certificates modulo 47. -/
noncomputable def e47x865 : Entry := ⟨((-459,-510,-162),(-462,270,459),(270,-405,510)),0,2,19⟩
/-- Rotation entry 866 in the panel certificates modulo 47. -/
noncomputable def e47x866 : Entry := ⟨((117,630,-294),(294,-315,-558),(-630,-30,-315)),0,2,28⟩
/-- Rotation entry 867 in the panel certificates modulo 47. -/
noncomputable def e47x867 : Entry := ⟨((-294,-630,-117),(558,-315,294),(-315,30,630)),0,2,33⟩
/-- Rotation entry 868 in the panel certificates modulo 47. -/
noncomputable def e47x868 : Entry := ⟨((-405,-402,-414),(510,-486,-27),(270,315,-570)),0,6,28⟩
/-- Rotation entry 869 in the panel certificates modulo 47. -/
noncomputable def e47x869 : Entry := ⟨((-405,246,522),(90,-603,354),(-570,-270,-315)),0,6,43⟩
/-- Rotation entry 870 in the panel certificates modulo 47. -/
noncomputable def e47x870 : Entry := ⟨((-524,335,-332),(295,620,160),(-368,20,601)),3,2,44⟩
/-- Rotation entry 871 in the panel certificates modulo 47. -/
noncomputable def e47x871 : Entry := ⟨((-564,423,0),(-423,-564,0),(0,0,-705)),0,1,0⟩
/-- Rotation entry 872 in the panel certificates modulo 47. -/
noncomputable def e47x872 : Entry := ⟨((-423,0,-564),(-564,0,423),(0,705,0)),0,2,0⟩
/-- Rotation entry 873 in the panel certificates modulo 47. -/
noncomputable def e47x873 : Entry := ⟨((0,423,-564),(705,0,0),(0,564,423)),0,6,0⟩
/-- Rotation entry 874 in the panel certificates modulo 47. -/
noncomputable def e47x874 : Entry := ⟨((-645,90,-270),(-270,-405,510),(90,-570,-405)),0,0,14⟩
/-- Rotation entry 875 in the panel certificates modulo 47. -/
noncomputable def e47x875 : Entry := ⟨((315,-30,-630),(570,315,270),(-270,630,-165)),0,0,33⟩
/-- Rotation entry 876 in the panel certificates modulo 47. -/
noncomputable def e47x876 : Entry := ⟨((-315,-570,-270),(-630,270,165),(-30,315,-630)),0,0,34⟩
/-- Rotation entry 877 in the panel certificates modulo 47. -/
noncomputable def e47x877 : Entry := ⟨((-630,165,-270),(315,270,-570),(30,630,315)),0,0,35⟩
/-- Rotation entry 878 in the panel certificates modulo 47. -/
noncomputable def e47x878 : Entry := ⟨((165,630,-270),(-270,315,570),(-630,30,-315)),0,0,47⟩
/-- Rotation entry 879 in the panel certificates modulo 47. -/
noncomputable def e47x879 : Entry := ⟨((-440,505,-220),(-545,-440,80),(80,-220,-665)),2,0,28⟩
/-- Rotation entry 880 in the panel certificates modulo 47. -/
noncomputable def e47x880 : Entry := ⟨((-455,-460,280),(520,-280,385),(140,-455,-520)),3,0,3⟩
/-- Rotation entry 881 in the panel certificates modulo 47. -/
noncomputable def e47x881 : Entry := ⟨((-545,440,-80),(80,220,665),(-440,-505,220)),3,0,25⟩
/-- Rotation entry 882 in the panel certificates modulo 47. -/
noncomputable def e47x882 : Entry := ⟨((-200,455,-500),(400,500,295),(-545,200,400)),3,0,40⟩
/-- Rotation entry 883 in the panel certificates modulo 47. -/
noncomputable def e47x883 : Entry := ⟨((-295,-620,-160),(-640,280,95),(-20,185,-680)),3,0,44⟩
/-- Rotation entry 884 in the panel certificates modulo 47. -/
noncomputable def e47x884 : Entry := ⟨((-699,-90,18),(-18,270,651),(90,-645,270)),0,2,3⟩
/-- Rotation entry 885 in the panel certificates modulo 47. -/
noncomputable def e47x885 : Entry := ⟨((342,165,-594),(-165,-630,-270),(-594,270,-267)),0,2,25⟩
/-- Rotation entry 886 in the panel certificates modulo 47. -/
noncomputable def e47x886 : Entry := ⟨((-315,630,30),(618,315,-126),(-126,-30,-693)),0,2,43⟩
/-- Rotation entry 887 in the panel certificates modulo 47. -/
noncomputable def e47x887 : Entry := ⟨((-630,30,-315),(-294,-315,558),(-117,630,294)),0,2,47⟩
/-- Rotation entry 888 in the panel certificates modulo 47. -/
noncomputable def e47x888 : Entry := ⟨((-470,517,-94),(235,94,-658),(-470,-470,-235)),2,5,0⟩
/-- Rotation entry 889 in the panel certificates modulo 47. -/
noncomputable def e47x889 : Entry := ⟨((-570,-405,90),(-405,510,-270),(-90,270,645)),0,0,7⟩
/-- Rotation entry 890 in the panel certificates modulo 47. -/
noncomputable def e47x890 : Entry := ⟨((90,-405,570),(-270,510,405),(-645,-270,-90)),0,0,18⟩
/-- Rotation entry 891 in the panel certificates modulo 47. -/
noncomputable def e47x891 : Entry := ⟨((-165,-630,270),(630,-30,315),(-270,315,570)),0,0,47⟩
/-- Rotation entry 892 in the panel certificates modulo 47. -/
noncomputable def e47x892 : Entry := ⟨((80,-700,25),(400,25,-580),(-575,-80,-400)),2,0,2⟩
/-- Rotation entry 893 in the panel certificates modulo 47. -/
noncomputable def e47x893 : Entry := ⟨((-335,-620,20),(220,-140,-655),(580,-305,260)),2,0,17⟩
/-- Rotation entry 894 in the panel certificates modulo 47. -/
noncomputable def e47x894 : Entry := ⟨((-185,-680,20),(280,-95,-640),(620,-160,295)),2,0,27⟩
/-- Rotation entry 895 in the panel certificates modulo 47. -/
noncomputable def e47x895 : Entry := ⟨((-545,-440,80),(-440,505,-220),(-80,220,665)),2,0,28⟩
/-- Rotation entry 896 in the panel certificates modulo 47. -/
noncomputable def e47x896 : Entry := ⟨((-680,-160,-95),(-20,-295,640),(-185,620,280)),3,0,2⟩
/-- Rotation entry 897 in the panel certificates modulo 47. -/
noncomputable def e47x897 : Entry := ⟨((-280,-455,-460),(520,140,-455),(-385,520,-280)),3,0,12⟩
/-- Rotation entry 898 in the panel certificates modulo 47. -/
noncomputable def e47x898 : Entry := ⟨((220,-655,-140),(-335,20,-620),(-580,-260,305)),3,0,15⟩
/-- Rotation entry 899 in the panel certificates modulo 47. -/
noncomputable def e47x899 : Entry := ⟨((-459,-162,-510),(-462,459,270),(270,510,-405)),0,1,13⟩
/-- Rotation entry 900 in the panel certificates modulo 47. -/
noncomputable def e47x900 : Entry := ⟨((-315,30,630),(618,-126,315),(-126,-693,-30)),0,1,33⟩
/-- Rotation entry 901 in the panel certificates modulo 47. -/
noncomputable def e47x901 : Entry := ⟨((-294,-117,-630),(558,294,-315),(-315,630,30)),0,1,43⟩
/-- Rotation entry 902 in the panel certificates modulo 47. -/
noncomputable def e47x902 : Entry := ⟨((-405,522,246),(90,354,-603),(-570,-315,-270)),0,5,33⟩
/-- Rotation entry 903 in the panel certificates modulo 47. -/
noncomputable def e47x903 : Entry := ⟨((-405,-414,-402),(510,-27,-486),(270,-570,315)),0,5,45⟩
/-- Rotation entry 904 in the panel certificates modulo 47. -/
noncomputable def e47x904 : Entry := ⟨((-524,-332,335),(295,160,620),(-368,601,20)),2,1,31⟩
/-- Rotation entry 905 in the panel certificates modulo 47. -/
noncomputable def e47x905 : Entry := ⟨((-423,-564,0),(-564,423,0),(0,0,705)),0,1,0⟩
/-- Rotation entry 906 in the panel certificates modulo 47. -/
noncomputable def e47x906 : Entry := ⟨((-645,-270,90),(-270,510,-405),(90,-405,-570)),0,0,20⟩
/-- Rotation entry 907 in the panel certificates modulo 47. -/
noncomputable def e47x907 : Entry := ⟨((-630,-315,30),(-294,558,-315),(-117,294,630)),0,1,27⟩
/-- Rotation entry 908 in the panel certificates modulo 47. -/
noncomputable def e47x908 : Entry := ⟨((0,-564,423),(705,0,0),(0,423,564)),0,5,0⟩
/-- Rotation entry 909 in the panel certificates modulo 47. -/
noncomputable def e47x909 : Entry := ⟨((165,-270,630),(-270,570,315),(-630,-315,30)),0,0,27⟩
/-- Rotation entry 910 in the panel certificates modulo 47. -/
noncomputable def e47x910 : Entry := ⟨((-315,-270,-570),(-630,165,270),(-30,-630,315)),0,0,37⟩
/-- Rotation entry 911 in the panel certificates modulo 47. -/
noncomputable def e47x911 : Entry := ⟨((-630,-270,165),(315,-570,270),(30,315,630)),0,0,41⟩
/-- Rotation entry 912 in the panel certificates modulo 47. -/
noncomputable def e47x912 : Entry := ⟨((315,-630,-30),(570,270,315),(-270,-165,630)),0,0,43⟩
/-- Rotation entry 913 in the panel certificates modulo 47. -/
noncomputable def e47x913 : Entry := ⟨((-455,280,-460),(520,385,-280),(140,-520,-455)),2,0,21⟩
/-- Rotation entry 914 in the panel certificates modulo 47. -/
noncomputable def e47x914 : Entry := ⟨((-400,-295,-500),(545,-400,-200),(200,500,-455)),2,0,30⟩
/-- Rotation entry 915 in the panel certificates modulo 47. -/
noncomputable def e47x915 : Entry := ⟨((-295,-160,-620),(-640,95,280),(-20,-680,185)),2,0,31⟩
/-- Rotation entry 916 in the panel certificates modulo 47. -/
noncomputable def e47x916 : Entry := ⟨((-545,-80,440),(80,665,220),(-440,220,-505)),2,0,48⟩
/-- Rotation entry 917 in the panel certificates modulo 47. -/
noncomputable def e47x917 : Entry := ⟨((-440,-220,505),(-545,80,-440),(80,-665,-220)),3,0,45⟩
/-- Rotation entry 918 in the panel certificates modulo 47. -/
noncomputable def e47x918 : Entry := ⟨((-699,18,-90),(-18,651,270),(90,270,-645)),0,1,21⟩
/-- Rotation entry 919 in the panel certificates modulo 47. -/
noncomputable def e47x919 : Entry := ⟨((342,-594,165),(-165,-270,-630),(-594,-267,270)),0,1,48⟩
/-- Rotation entry 920 in the panel certificates modulo 47. -/
noncomputable def e47x920 : Entry := ⟨((423,564,0),(0,0,-705),(-564,423,0)),0,1,0⟩
/-- Rotation entry 921 in the panel certificates modulo 47. -/
noncomputable def e47x921 : Entry := ⟨((423,0,564),(0,-705,0),(-564,0,423)),0,2,0⟩
/-- Rotation entry 922 in the panel certificates modulo 47. -/
noncomputable def e47x922 : Entry := ⟨((564,0,423),(423,0,-564),(0,-705,0)),0,3,0⟩
/-- Rotation entry 923 in the panel certificates modulo 47. -/
noncomputable def e47x923 : Entry := ⟨((-423,564,0),(0,0,-705),(564,423,0)),0,4,0⟩
/-- Rotation entry 924 in the panel certificates modulo 47. -/
noncomputable def e47x924 : Entry := ⟨((235,-94,658),(470,-470,-235),(470,517,-94)),3,5,0⟩
/-- Rotation entry 925 in the panel certificates modulo 47. -/
noncomputable def e47x925 : Entry := ⟨((470,94,517),(235,-658,-94),(470,235,-470)),4,5,0⟩
/-- Rotation entry 926 in the panel certificates modulo 47. -/
noncomputable def e47x926 : Entry := ⟨((405,570,90),(270,-90,-645),(-510,405,-270)),0,0,1⟩
/-- Rotation entry 927 in the panel certificates modulo 47. -/
noncomputable def e47x927 : Entry := ⟨((-90,645,-270),(-405,-270,-510),(-570,90,405)),0,0,3⟩
/-- Rotation entry 928 in the panel certificates modulo 47. -/
noncomputable def e47x928 : Entry := ⟨((-405,-90,570),(270,-645,90),(510,270,405)),0,0,4⟩
/-- Rotation entry 929 in the panel certificates modulo 47. -/
noncomputable def e47x929 : Entry := ⟨((405,-90,570),(-270,-645,90),(-510,270,405)),0,0,5⟩
/-- Rotation entry 930 in the panel certificates modulo 47. -/
noncomputable def e47x930 : Entry := ⟨((90,645,-270),(405,-270,-510),(570,90,405)),0,0,6⟩
/-- Rotation entry 931 in the panel certificates modulo 47. -/
noncomputable def e47x931 : Entry := ⟨((-405,570,90),(-270,-90,-645),(510,405,-270)),0,0,8⟩
/-- Rotation entry 932 in the panel certificates modulo 47. -/
noncomputable def e47x932 : Entry := ⟨((-405,570,-90),(270,90,-645),(510,405,270)),0,0,9⟩
/-- Rotation entry 933 in the panel certificates modulo 47. -/
noncomputable def e47x933 : Entry := ⟨((405,90,570),(270,-645,-90),(-510,-270,405)),0,0,10⟩
/-- Rotation entry 934 in the panel certificates modulo 47. -/
noncomputable def e47x934 : Entry := ⟨((405,570,-90),(-270,90,-645),(-510,405,270)),0,0,12⟩
/-- Rotation entry 935 in the panel certificates modulo 47. -/
noncomputable def e47x935 : Entry := ⟨((270,510,-405),(645,-270,90),(90,405,570)),0,0,13⟩
/-- Rotation entry 936 in the panel certificates modulo 47. -/
noncomputable def e47x936 : Entry := ⟨((-90,570,405),(-270,-405,510),(645,-90,270)),0,0,14⟩
/-- Rotation entry 937 in the panel certificates modulo 47. -/
noncomputable def e47x937 : Entry := ⟨((270,510,405),(90,405,-570),(-645,270,90)),0,0,15⟩
/-- Rotation entry 938 in the panel certificates modulo 47. -/
noncomputable def e47x938 : Entry := ⟨((-270,405,510),(90,570,-405),(645,90,270)),0,0,16⟩
/-- Rotation entry 939 in the panel certificates modulo 47. -/
noncomputable def e47x939 : Entry := ⟨((270,405,510),(90,-570,405),(-645,90,270)),0,0,17⟩
/-- Rotation entry 940 in the panel certificates modulo 47. -/
noncomputable def e47x940 : Entry := ⟨((-270,510,405),(-90,405,-570),(645,270,90)),0,0,18⟩
/-- Rotation entry 941 in the panel certificates modulo 47. -/
noncomputable def e47x941 : Entry := ⟨((270,-405,510),(645,90,-270),(90,570,405)),0,0,19⟩
/-- Rotation entry 942 in the panel certificates modulo 47. -/
noncomputable def e47x942 : Entry := ⟨((-90,405,570),(-270,510,-405),(645,270,-90)),0,0,20⟩
/-- Rotation entry 943 in the panel certificates modulo 47. -/
noncomputable def e47x943 : Entry := ⟨((90,-270,645),(405,-510,-270),(570,405,90)),0,0,24⟩
/-- Rotation entry 944 in the panel certificates modulo 47. -/
noncomputable def e47x944 : Entry := ⟨((165,630,270),(-630,30,315),(-270,315,-570)),0,0,25⟩
/-- Rotation entry 945 in the panel certificates modulo 47. -/
noncomputable def e47x945 : Entry := ⟨((630,270,165),(315,-570,-270),(-30,-315,630)),0,0,31⟩
/-- Rotation entry 946 in the panel certificates modulo 47. -/
noncomputable def e47x946 : Entry := ⟨((315,30,630),(-570,315,270),(270,630,-165)),0,0,32⟩
/-- Rotation entry 947 in the panel certificates modulo 47. -/
noncomputable def e47x947 : Entry := ⟨((30,-315,630),(-630,270,165),(315,570,270)),0,0,34⟩
/-- Rotation entry 948 in the panel certificates modulo 47. -/
noncomputable def e47x948 : Entry := ⟨((30,630,315),(-315,-270,570),(630,-165,270)),0,0,35⟩
/-- Rotation entry 949 in the panel certificates modulo 47. -/
noncomputable def e47x949 : Entry := ⟨((30,630,-315),(-630,165,270),(315,270,570)),0,0,37⟩
/-- Rotation entry 950 in the panel certificates modulo 47. -/
noncomputable def e47x950 : Entry := ⟨((315,630,30),(-570,270,315),(270,-165,630)),0,0,38⟩
/-- Rotation entry 951 in the panel certificates modulo 47. -/
noncomputable def e47x951 : Entry := ⟨((-270,630,165),(-570,-315,270),(-315,30,-630)),0,0,39⟩
/-- Rotation entry 952 in the panel certificates modulo 47. -/
noncomputable def e47x952 : Entry := ⟨((30,315,630),(-315,570,-270),(630,270,-165)),0,0,41⟩
/-- Rotation entry 953 in the panel certificates modulo 47. -/
noncomputable def e47x953 : Entry := ⟨((270,630,165),(570,-315,270),(315,30,-630)),0,0,42⟩
/-- Rotation entry 954 in the panel certificates modulo 47. -/
noncomputable def e47x954 : Entry := ⟨((630,165,270),(315,-270,-570),(-30,630,-315)),0,0,44⟩
/-- Rotation entry 955 in the panel certificates modulo 47. -/
noncomputable def e47x955 : Entry := ⟨((630,315,30),(270,-570,315),(165,-270,-630)),0,0,45⟩
/-- Rotation entry 956 in the panel certificates modulo 47. -/
noncomputable def e47x956 : Entry := ⟨((-270,315,570),(165,630,-270),(630,-30,315)),0,0,47⟩
/-- Rotation entry 957 in the panel certificates modulo 47. -/
noncomputable def e47x957 : Entry := ⟨((165,270,630),(-630,315,30),(-270,-570,315)),0,0,48⟩
/-- Rotation entry 958 in the panel certificates modulo 47. -/
noncomputable def e47x958 : Entry := ⟨((-455,280,460),(-140,520,-455),(520,385,280)),1,0,2⟩
/-- Rotation entry 959 in the panel certificates modulo 47. -/
noncomputable def e47x959 : Entry := ⟨((620,335,20),(305,-580,260),(140,-220,-655)),1,0,22⟩
/-- Rotation entry 960 in the panel certificates modulo 47. -/
noncomputable def e47x960 : Entry := ⟨((280,640,-95),(620,-295,-160),(185,20,680)),1,0,28⟩
/-- Rotation entry 961 in the panel certificates modulo 47. -/
noncomputable def e47x961 : Entry := ⟨((-260,655,-20),(-580,-220,335),(305,140,620)),1,0,36⟩
/-- Rotation entry 962 in the panel certificates modulo 47. -/
noncomputable def e47x962 : Entry := ⟨((80,-220,665),(-545,-440,-80),(-440,505,220)),1,0,46⟩
/-- Rotation entry 963 in the panel certificates modulo 47. -/
noncomputable def e47x963 : Entry := ⟨((575,80,400),(400,25,-580),(-80,700,-25)),2,0,2⟩
/-- Rotation entry 964 in the panel certificates modulo 47. -/
noncomputable def e47x964 : Entry := ⟨((-160,620,295),(-680,-185,20),(95,-280,640)),2,0,36⟩
/-- Rotation entry 965 in the panel certificates modulo 47. -/
noncomputable def e47x965 : Entry := ⟨((-90,678,-171),(-570,-171,-378),(405,-90,-570)),0,5,11⟩
/-- Rotation entry 966 in the panel certificates modulo 47. -/
noncomputable def e47x966 : Entry := ⟨((270,246,603),(-570,405,90),(-315,-522,354)),0,5,21⟩
/-- Rotation entry 967 in the panel certificates modulo 47. -/
noncomputable def e47x967 : Entry := ⟨((-315,354,522),(-270,-603,246),(-570,90,-405)),0,5,22⟩
/-- Rotation entry 968 in the panel certificates modulo 47. -/
noncomputable def e47x968 : Entry := ⟨((-315,126,618),(30,693,-126),(630,30,315)),0,5,28⟩
/-- Rotation entry 969 in the panel certificates modulo 47. -/
noncomputable def e47x969 : Entry := ⟨((405,-246,522),(-570,-270,315),(-90,603,354)),0,5,29⟩
/-- Rotation entry 970 in the panel certificates modulo 47. -/
noncomputable def e47x970 : Entry := ⟨((-423,0,564),(0,-705,0),(564,0,423)),0,3,0⟩
/-- Rotation entry 971 in the panel certificates modulo 47. -/
noncomputable def e47x971 : Entry := ⟨((235,658,-94),(470,-235,-470),(470,-94,517)),2,6,0⟩
/-- Rotation entry 972 in the panel certificates modulo 47. -/
noncomputable def e47x972 : Entry := ⟨((-235,658,-94),(-470,-235,-470),(-470,-94,517)),3,6,0⟩
/-- Rotation entry 973 in the panel certificates modulo 47. -/
noncomputable def e47x973 : Entry := ⟨((470,517,94),(235,-94,-658),(470,-470,235)),4,6,0⟩
/-- Rotation entry 974 in the panel certificates modulo 47. -/
noncomputable def e47x974 : Entry := ⟨((-405,90,570),(-270,-645,-90),(510,-270,405)),0,0,11⟩
/-- Rotation entry 975 in the panel certificates modulo 47. -/
noncomputable def e47x975 : Entry := ⟨((270,405,510),(-90,570,-405),(-645,90,270)),0,0,17⟩
/-- Rotation entry 976 in the panel certificates modulo 47. -/
noncomputable def e47x976 : Entry := ⟨((630,30,315),(270,315,-570),(165,-630,-270)),0,0,28⟩
/-- Rotation entry 977 in the panel certificates modulo 47. -/
noncomputable def e47x977 : Entry := ⟨((-270,165,630),(-570,270,-315),(-315,-630,30)),0,0,36⟩
/-- Rotation entry 978 in the panel certificates modulo 47. -/
noncomputable def e47x978 : Entry := ⟨((620,20,335),(305,260,-580),(140,-655,-220)),1,0,7⟩
/-- Rotation entry 979 in the panel certificates modulo 47. -/
noncomputable def e47x979 : Entry := ⟨((545,80,440),(-440,220,505),(80,665,-220)),1,0,26⟩
/-- Rotation entry 980 in the panel certificates modulo 47. -/
noncomputable def e47x980 : Entry := ⟨((400,-200,545),(-500,-455,200),(295,-500,-400)),2,0,26⟩
/-- Rotation entry 981 in the panel certificates modulo 47. -/
noncomputable def e47x981 : Entry := ⟨((-185,-20,680),(-280,-640,-95),(-620,295,-160)),2,0,46⟩
/-- Rotation entry 982 in the panel certificates modulo 47. -/
noncomputable def e47x982 : Entry := ⟨((405,510,270),(270,-459,462),(510,-162,-459)),0,6,21⟩
/-- Rotation entry 983 in the panel certificates modulo 47. -/
noncomputable def e47x983 : Entry := ⟨((470,470,-235),(517,-470,94),(94,235,658)),1,3,0⟩
/-- Rotation entry 984 in the panel certificates modulo 47. -/
noncomputable def e47x984 : Entry := ⟨((517,470,94),(470,-470,-235),(94,-235,658)),3,3,0⟩
/-- Rotation entry 985 in the panel certificates modulo 47. -/
noncomputable def e47x985 : Entry := ⟨((405,510,-270),(570,-405,90),(-90,-270,-645)),0,0,2⟩
/-- Rotation entry 986 in the panel certificates modulo 47. -/
noncomputable def e47x986 : Entry := ⟨((270,510,405),(-90,-405,570),(-645,270,90)),0,0,15⟩
/-- Rotation entry 987 in the panel certificates modulo 47. -/
noncomputable def e47x987 : Entry := ⟨((270,315,-570),(630,30,315),(-165,630,270)),0,0,28⟩
/-- Rotation entry 988 in the panel certificates modulo 47. -/
noncomputable def e47x988 : Entry := ⟨((570,270,-315),(270,165,630),(-315,630,-30)),0,0,29⟩
/-- Rotation entry 989 in the panel certificates modulo 47. -/
noncomputable def e47x989 : Entry := ⟨((25,580,400),(-80,400,-575),(-700,-25,80)),1,0,4⟩
/-- Rotation entry 990 in the panel certificates modulo 47. -/
noncomputable def e47x990 : Entry := ⟨((305,260,-580),(620,20,335),(-140,655,220)),1,0,7⟩
/-- Rotation entry 991 in the panel certificates modulo 47. -/
noncomputable def e47x991 : Entry := ⟨((-160,620,-295),(-95,280,640),(680,185,20)),1,0,38⟩
/-- Rotation entry 992 in the panel certificates modulo 47. -/
noncomputable def e47x992 : Entry := ⟨((160,-95,680),(-295,-640,-20),(620,-280,-185)),2,0,4⟩
/-- Rotation entry 993 in the panel certificates modulo 47. -/
noncomputable def e47x993 : Entry := ⟨((185,620,280),(20,-295,640),(680,-160,-95)),2,0,7⟩
/-- Rotation entry 994 in the panel certificates modulo 47. -/
noncomputable def e47x994 : Entry := ⟨((-575,400,80),(-400,-580,25),(80,-25,700)),2,0,22⟩
/-- Rotation entry 995 in the panel certificates modulo 47. -/
noncomputable def e47x995 : Entry := ⟨((651,-270,-18),(-18,-90,699),(270,645,90)),0,3,11⟩
/-- Rotation entry 996 in the panel certificates modulo 47. -/
noncomputable def e47x996 : Entry := ⟨((645,162,-234),(-270,165,-630),(-90,666,213)),0,5,38⟩
/-- Rotation entry 997 in the panel certificates modulo 47. -/
noncomputable def e47x997 : Entry := ⟨((-470,235,-470),(-470,94,517),(235,658,94)),1,5,0⟩
/-- Rotation entry 998 in the panel certificates modulo 47. -/
noncomputable def e47x998 : Entry := ⟨((470,235,-470),(470,94,517),(-235,658,94)),4,5,0⟩
/-- Rotation entry 999 in the panel certificates modulo 47. -/
noncomputable def e47x999 : Entry := ⟨((-630,165,270),(-315,-270,-570),(30,630,-315)),0,0,37⟩
/-- Rotation entry 1000 in the panel certificates modulo 47. -/
noncomputable def e47x1000 : Entry := ⟨((-220,665,-80),(-505,-220,-440),(440,80,-545)),2,0,40⟩
/-- Rotation entry 1001 in the panel certificates modulo 47. -/
noncomputable def e47x1001 : Entry := ⟨((500,200,-455),(-400,545,-200),(295,400,500)),2,0,47⟩
/-- Rotation entry 1002 in the panel certificates modulo 47. -/
noncomputable def e47x1002 : Entry := ⟨((260,580,-305),(20,-335,-620),(-655,220,-140)),4,0,4⟩
/-- Rotation entry 1003 in the panel certificates modulo 47. -/
noncomputable def e47x1003 : Entry := ⟨((-520,385,280),(-455,-280,-460),(140,520,-455)),4,0,7⟩
/-- Rotation entry 1004 in the panel certificates modulo 47. -/
noncomputable def e47x1004 : Entry := ⟨((620,280,-185),(-160,-95,-680),(-295,640,-20)),4,0,11⟩
/-- Rotation entry 1005 in the panel certificates modulo 47. -/
noncomputable def e47x1005 : Entry := ⟨((455,460,280),(140,-455,520),(-520,280,385)),4,0,22⟩
/-- Rotation entry 1006 in the panel certificates modulo 47. -/
noncomputable def e47x1006 : Entry := ⟨((665,-80,220),(80,-545,-440),(220,440,-505)),4,0,38⟩
/-- Rotation entry 1007 in the panel certificates modulo 47. -/
noncomputable def e47x1007 : Entry := ⟨((220,335,-580),(655,20,260),(-140,620,305)),4,0,46⟩
/-- Rotation entry 1008 in the panel certificates modulo 47. -/
noncomputable def e47x1008 : Entry := ⟨((-80,-220,665),(545,-440,-80),(440,505,220)),4,0,47⟩
/-- Rotation entry 1009 in the panel certificates modulo 47. -/
noncomputable def e47x1009 : Entry := ⟨((651,270,-18),(18,-90,-699),(270,-645,90)),0,3,4⟩
/-- Rotation entry 1010 in the panel certificates modulo 47. -/
noncomputable def e47x1010 : Entry := ⟨((666,165,162),(213,-630,-234),(-90,-270,645)),0,3,21⟩
/-- Rotation entry 1011 in the panel certificates modulo 47. -/
noncomputable def e47x1011 : Entry := ⟨((-522,405,246),(-354,-90,-603),(-315,-570,270)),0,3,40⟩
/-- Rotation entry 1012 in the panel certificates modulo 47. -/
noncomputable def e47x1012 : Entry := ⟨((165,162,666),(630,234,-213),(-270,645,-90)),0,5,4⟩
/-- Rotation entry 1013 in the panel certificates modulo 47. -/
noncomputable def e47x1013 : Entry := ⟨((-235,-94,658),(-470,-470,-235),(-470,517,-94)),2,5,0⟩
/-- Rotation entry 1014 in the panel certificates modulo 47. -/
noncomputable def e47x1014 : Entry := ⟨((-405,510,-270),(-570,-405,90),(90,-270,-645)),0,0,7⟩
/-- Rotation entry 1015 in the panel certificates modulo 47. -/
noncomputable def e47x1015 : Entry := ⟨((-270,405,510),(-90,-570,405),(645,90,270)),0,0,16⟩
/-- Rotation entry 1016 in the panel certificates modulo 47. -/
noncomputable def e47x1016 : Entry := ⟨((90,570,405),(270,-405,510),(-645,-90,270)),0,0,19⟩
/-- Rotation entry 1017 in the panel certificates modulo 47. -/
noncomputable def e47x1017 : Entry := ⟨((-270,570,315),(165,-270,630),(630,315,-30)),0,0,27⟩
/-- Rotation entry 1018 in the panel certificates modulo 47. -/
noncomputable def e47x1018 : Entry := ⟨((-570,270,-315),(-270,165,630),(315,630,-30)),0,0,36⟩
/-- Rotation entry 1019 in the panel certificates modulo 47. -/
noncomputable def e47x1019 : Entry := ⟨((-570,270,315),(-315,-630,-30),(-270,165,-630)),0,0,38⟩
/-- Rotation entry 1020 in the panel certificates modulo 47. -/
noncomputable def e47x1020 : Entry := ⟨((-140,655,-220),(-305,-260,-580),(-620,-20,335)),2,0,24⟩
/-- Rotation entry 1021 in the panel certificates modulo 47. -/
noncomputable def e47x1021 : Entry := ⟨((20,260,655),(620,305,-140),(-335,580,-220)),2,0,34⟩
/-- Rotation entry 1022 in the panel certificates modulo 47. -/
noncomputable def e47x1022 : Entry := ⟨((270,645,90),(-18,-90,699),(651,-270,-18)),0,3,11⟩
/-- Rotation entry 1023 in the panel certificates modulo 47. -/
noncomputable def e47x1023 : Entry := ⟨((-517,470,94),(-470,-470,-235),(-94,-235,658)),2,2,0⟩
/-- Rotation entry 1024 in the panel certificates modulo 47. -/
noncomputable def e47x1024 : Entry := ⟨((-470,470,-235),(-517,-470,94),(-94,235,658)),4,2,0⟩
/-- Rotation entry 1025 in the panel certificates modulo 47. -/
noncomputable def e47x1025 : Entry := ⟨((-270,510,-405),(-645,-270,90),(-90,405,570)),0,0,20⟩
/-- Rotation entry 1026 in the panel certificates modulo 47. -/
noncomputable def e47x1026 : Entry := ⟨((-270,315,-570),(-630,30,315),(165,630,270)),0,0,25⟩
/-- Rotation entry 1027 in the panel certificates modulo 47. -/
noncomputable def e47x1027 : Entry := ⟨((-315,30,630),(570,315,270),(-270,630,-165)),0,0,33⟩
/-- Rotation entry 1028 in the panel certificates modulo 47. -/
noncomputable def e47x1028 : Entry := ⟨((-630,270,165),(-315,-570,-270),(30,-315,630)),0,0,34⟩
/-- Rotation entry 1029 in the panel certificates modulo 47. -/
noncomputable def e47x1029 : Entry := ⟨((-260,580,-305),(-20,-335,-620),(655,220,-140)),1,0,5⟩
/-- Rotation entry 1030 in the panel certificates modulo 47. -/
noncomputable def e47x1030 : Entry := ⟨((385,280,520),(280,460,-455),(-520,455,140)),1,0,11⟩
/-- Rotation entry 1031 in the panel certificates modulo 47. -/
noncomputable def e47x1031 : Entry := ⟨((-220,335,-580),(-655,20,260),(140,620,305)),1,0,47⟩
/-- Rotation entry 1032 in the panel certificates modulo 47. -/
noncomputable def e47x1032 : Entry := ⟨((295,640,20),(160,-95,680),(-620,280,185)),2,0,4⟩
/-- Rotation entry 1033 in the panel certificates modulo 47. -/
noncomputable def e47x1033 : Entry := ⟨((-295,640,20),(-160,-95,680),(620,280,185)),3,0,5⟩
/-- Rotation entry 1034 in the panel certificates modulo 47. -/
noncomputable def e47x1034 : Entry := ⟨((80,400,575),(-700,25,80),(-25,580,-400)),3,0,11⟩
/-- Rotation entry 1035 in the panel certificates modulo 47. -/
noncomputable def e47x1035 : Entry := ⟨((140,655,-220),(305,-260,-580),(620,-20,335)),3,0,21⟩
/-- Rotation entry 1036 in the panel certificates modulo 47. -/
noncomputable def e47x1036 : Entry := ⟨((220,665,-80),(505,-220,-440),(-440,80,-545)),3,0,41⟩
/-- Rotation entry 1037 in the panel certificates modulo 47. -/
noncomputable def e47x1037 : Entry := ⟨((400,545,-200),(-500,200,-455),(295,-400,-500)),3,0,46⟩
/-- Rotation entry 1038 in the panel certificates modulo 47. -/
noncomputable def e47x1038 : Entry := ⟨((185,-20,680),(280,-640,-95),(620,295,-160)),3,0,47⟩
/-- Rotation entry 1039 in the panel certificates modulo 47. -/
noncomputable def e47x1039 : Entry := ⟨((510,270,405),(-27,-570,414),(-486,315,402)),0,2,4⟩
/-- Rotation entry 1040 in the panel certificates modulo 47. -/
noncomputable def e47x1040 : Entry := ⟨((-570,405,90),(-171,-90,-678),(378,570,-171)),0,2,21⟩
/-- Rotation entry 1041 in the panel certificates modulo 47. -/
noncomputable def e47x1041 : Entry := ⟨((-90,270,-645),(666,-165,-162),(213,630,234)),0,2,24⟩
/-- Rotation entry 1042 in the panel certificates modulo 47. -/
noncomputable def e47x1042 : Entry := ⟨((522,405,246),(354,-90,-603),(315,-570,270)),0,2,41⟩
/-- Rotation entry 1043 in the panel certificates modulo 47. -/
noncomputable def e47x1043 : Entry := ⟨((-342,165,594),(-594,-270,-267),(165,-630,270)),0,2,46⟩
/-- Rotation entry 1044 in the panel certificates modulo 47. -/
noncomputable def e47x1044 : Entry := ⟨((-510,270,405),(27,-570,414),(486,315,402)),0,3,5⟩
/-- Rotation entry 1045 in the panel certificates modulo 47. -/
noncomputable def e47x1045 : Entry := ⟨((570,405,90),(171,-90,-678),(-378,570,-171)),0,3,24⟩
/-- Rotation entry 1046 in the panel certificates modulo 47. -/
noncomputable def e47x1046 : Entry := ⟨((342,165,594),(594,-270,-267),(-165,-630,270)),0,3,47⟩
/-- Rotation entry 1047 in the panel certificates modulo 47. -/
noncomputable def e47x1047 : Entry := ⟨((270,165,630),(570,270,-315),(315,-630,30)),0,0,29⟩
/-- Rotation entry 1048 in the panel certificates modulo 47. -/
noncomputable def e47x1048 : Entry := ⟨((-455,460,280),(-140,-455,520),(520,280,385)),1,0,23⟩
/-- Rotation entry 1049 in the panel certificates modulo 47. -/
noncomputable def e47x1049 : Entry := ⟨((80,665,-220),(-545,-80,-440),(-440,220,505)),1,0,26⟩
/-- Rotation entry 1050 in the panel certificates modulo 47. -/
noncomputable def e47x1050 : Entry := ⟨((-295,620,-160),(-20,-185,-680),(640,280,-95)),1,0,35⟩
/-- Rotation entry 1051 in the panel certificates modulo 47. -/
noncomputable def e47x1051 : Entry := ⟨((-295,-160,620),(-20,-680,-185),(640,-95,280)),1,0,41⟩
/-- Rotation entry 1052 in the panel certificates modulo 47. -/
noncomputable def e47x1052 : Entry := ⟨((405,-510,270),(-510,-162,459),(270,459,462)),0,5,7⟩
/-- Rotation entry 1053 in the panel certificates modulo 47. -/
noncomputable def e47x1053 : Entry := ⟨((-160,620,-295),(680,185,20),(-95,280,640)),1,0,38⟩
/-- Rotation entry 1054 in the panel certificates modulo 47. -/
noncomputable def e47x1054 : Entry := ⟨((640,-95,280),(-20,-680,-185),(-295,-160,620)),1,0,41⟩
/-- Rotation entry 1055 in the panel certificates modulo 47. -/
noncomputable def e47x1055 : Entry := ⟨((30,693,-126),(-630,-30,-315),(-315,126,618)),0,5,28⟩
/-- Rotation entry 1056 in the panel certificates modulo 47. -/
noncomputable def e47x1056 : Entry := ⟨((-270,-267,594),(630,-270,165),(165,594,342)),0,5,40⟩
/-- Rotation entry 1057 in the panel certificates modulo 47. -/
noncomputable def e47x1057 : Entry := ⟨((270,-267,594),(-630,-270,165),(-165,594,342)),0,5,41⟩
/-- Rotation entry 1058 in the panel certificates modulo 47. -/
noncomputable def e47x1058 : Entry := ⟨((-470,94,517),(-235,-658,-94),(-470,235,-470)),1,5,0⟩
/-- Rotation entry 1059 in the panel certificates modulo 47. -/
noncomputable def e47x1059 : Entry := ⟨((90,405,570),(270,510,-405),(-645,270,-90)),0,0,13⟩
/-- Rotation entry 1060 in the panel certificates modulo 47. -/
noncomputable def e47x1060 : Entry := ⟨((-270,-405,510),(-645,90,-270),(-90,570,405)),0,0,14⟩
/-- Rotation entry 1061 in the panel certificates modulo 47. -/
noncomputable def e47x1061 : Entry := ⟨((-270,510,405),(90,-405,570),(645,270,90)),0,0,18⟩
/-- Rotation entry 1062 in the panel certificates modulo 47. -/
noncomputable def e47x1062 : Entry := ⟨((-90,-270,645),(-405,-510,-270),(-570,405,90)),0,0,21⟩
/-- Rotation entry 1063 in the panel certificates modulo 47. -/
noncomputable def e47x1063 : Entry := ⟨((-165,630,270),(630,30,315),(270,315,-570)),0,0,28⟩
/-- Rotation entry 1064 in the panel certificates modulo 47. -/
noncomputable def e47x1064 : Entry := ⟨((-30,630,315),(315,-270,570),(-630,-165,270)),0,0,30⟩
/-- Rotation entry 1065 in the panel certificates modulo 47. -/
noncomputable def e47x1065 : Entry := ⟨((-30,-315,630),(630,270,165),(-315,570,270)),0,0,31⟩
/-- Rotation entry 1066 in the panel certificates modulo 47. -/
noncomputable def e47x1066 : Entry := ⟨((-570,315,270),(-315,-30,-630),(-270,-630,165)),0,0,32⟩
/-- Rotation entry 1067 in the panel certificates modulo 47. -/
noncomputable def e47x1067 : Entry := ⟨((-30,630,-315),(630,165,270),(-315,270,570)),0,0,44⟩
/-- Rotation entry 1068 in the panel certificates modulo 47. -/
noncomputable def e47x1068 : Entry := ⟨((-165,270,630),(630,315,30),(270,-570,315)),0,0,45⟩
/-- Rotation entry 1069 in the panel certificates modulo 47. -/
noncomputable def e47x1069 : Entry := ⟨((-630,315,30),(-270,-570,315),(-165,-270,-630)),0,0,48⟩
/-- Rotation entry 1070 in the panel certificates modulo 47. -/
noncomputable def e47x1070 : Entry := ⟨((-575,80,400),(-400,25,-580),(80,700,-25)),3,0,7⟩
/-- Rotation entry 1071 in the panel certificates modulo 47. -/
noncomputable def e47x1071 : Entry := ⟨((575,400,80),(400,-580,25),(-80,-25,700)),3,0,23⟩
/-- Rotation entry 1072 in the panel certificates modulo 47. -/
noncomputable def e47x1072 : Entry := ⟨((160,620,295),(680,-185,20),(-95,-280,640)),3,0,29⟩
/-- Rotation entry 1073 in the panel certificates modulo 47. -/
noncomputable def e47x1073 : Entry := ⟨((455,280,460),(140,520,-455),(-520,385,280)),4,0,7⟩
/-- Rotation entry 1074 in the panel certificates modulo 47. -/
noncomputable def e47x1074 : Entry := ⟨((-620,335,20),(-305,-580,260),(-140,-220,-655)),4,0,23⟩
/-- Rotation entry 1075 in the panel certificates modulo 47. -/
noncomputable def e47x1075 : Entry := ⟨((-280,640,-95),(-620,-295,-160),(-185,20,680)),4,0,25⟩
/-- Rotation entry 1076 in the panel certificates modulo 47. -/
noncomputable def e47x1076 : Entry := ⟨((260,655,-20),(580,-220,335),(-305,140,620)),4,0,29⟩
/-- Rotation entry 1077 in the panel certificates modulo 47. -/
noncomputable def e47x1077 : Entry := ⟨((-640,-95,280),(20,-680,-185),(295,-160,620)),4,0,40⟩
/-- Rotation entry 1078 in the panel certificates modulo 47. -/
noncomputable def e47x1078 : Entry := ⟨((160,620,-295),(-680,185,20),(95,280,640)),4,0,43⟩
/-- Rotation entry 1079 in the panel certificates modulo 47. -/
noncomputable def e47x1079 : Entry := ⟨((-270,246,603),(570,405,90),(315,-522,354)),0,5,24⟩
/-- Rotation entry 1080 in the panel certificates modulo 47. -/
noncomputable def e47x1080 : Entry := ⟨((-30,693,-126),(630,-30,-315),(315,126,618)),0,5,25⟩
/-- Rotation entry 1081 in the panel certificates modulo 47. -/
noncomputable def e47x1081 : Entry := ⟨((-405,-246,522),(570,-270,315),(90,603,354)),0,5,36⟩
/-- Rotation entry 1082 in the panel certificates modulo 47. -/
noncomputable def e47x1082 : Entry := ⟨((-645,162,-234),(270,165,-630),(90,666,213)),0,5,43⟩
/-- Rotation entry 1083 in the panel certificates modulo 47. -/
noncomputable def e47x1083 : Entry := ⟨((-315,630,30),(570,270,315),(-270,-165,630)),0,0,43⟩
/-- Rotation entry 1084 in the panel certificates modulo 47. -/
noncomputable def e47x1084 : Entry := ⟨((-80,665,-220),(545,-80,-440),(440,220,505)),4,0,27⟩
/-- Rotation entry 1085 in the panel certificates modulo 47. -/
noncomputable def e47x1085 : Entry := ⟨((295,620,-160),(20,-185,-680),(-640,280,-95)),4,0,30⟩
/-- Rotation entry 1086 in the panel certificates modulo 47. -/
noncomputable def e47x1086 : Entry := ⟨((295,-160,620),(20,-680,-185),(-640,-95,280)),4,0,40⟩
/-- Rotation entry 1087 in the panel certificates modulo 47. -/
noncomputable def e47x1087 : Entry := ⟨((-405,-510,270),(510,-162,459),(-270,459,462)),0,5,2⟩
/-- Rotation entry 1088 in the panel certificates modulo 47. -/
noncomputable def e47x1088 : Entry := ⟨((-620,280,-185),(160,-95,-680),(295,640,-20)),1,0,10⟩
/-- Rotation entry 1089 in the panel certificates modulo 47. -/
noncomputable def e47x1089 : Entry := ⟨((-80,400,575),(700,25,80),(25,580,-400)),2,0,10⟩
/-- Rotation entry 1090 in the panel certificates modulo 47. -/
noncomputable def e47x1090 : Entry := ⟨((-400,545,-200),(500,200,-455),(-295,-400,-500)),2,0,47⟩
/-- Rotation entry 1091 in the panel certificates modulo 47. -/
noncomputable def e47x1091 : Entry := ⟨((-385,280,520),(-280,460,-455),(520,455,140)),4,0,10⟩
/-- Rotation entry 1092 in the panel certificates modulo 47. -/
noncomputable def e47x1092 : Entry := ⟨((-270,645,90),(18,-90,699),(-651,-270,-18)),0,2,10⟩
/-- Rotation entry 1093 in the panel certificates modulo 47. -/
noncomputable def e47x1093 : Entry := ⟨((-666,165,162),(-213,-630,-234),(90,-270,645)),0,2,24⟩
/-- Rotation entry 1094 in the panel certificates modulo 47. -/
noncomputable def e47x1094 : Entry := ⟨((90,270,-645),(-666,-165,-162),(-213,630,234)),0,3,21⟩
/-- Rotation entry 1095 in the panel certificates modulo 47. -/
noncomputable def e47x1095 : Entry := ⟨((270,570,315),(-165,-270,630),(-630,315,-30)),0,0,26⟩
/-- Rotation entry 1096 in the panel certificates modulo 47. -/
noncomputable def e47x1096 : Entry := ⟨((-20,260,655),(-620,305,-140),(335,580,-220)),3,0,31⟩
/-- Rotation entry 1097 in the panel certificates modulo 47. -/
noncomputable def e47x1097 : Entry := ⟨((-500,200,-455),(400,545,-200),(-295,400,500)),3,0,46⟩
/-- Rotation entry 1098 in the panel certificates modulo 47. -/
noncomputable def e47x1098 : Entry := ⟨((-651,270,-18),(-18,-90,-699),(-270,-645,90)),0,2,5⟩
/-- Rotation entry 1099 in the panel certificates modulo 47. -/
noncomputable def e47x1099 : Entry := ⟨((-165,162,666),(-630,234,-213),(270,645,-90)),0,5,5⟩
/-- Rotation entry 1100 in the panel certificates modulo 47. -/
noncomputable def e47x1100 : Entry := ⟨((90,678,-171),(570,-171,-378),(405,90,570)),0,5,10⟩
/-- Rotation entry 1101 in the panel certificates modulo 47. -/
noncomputable def e47x1101 : Entry := ⟨((-30,315,630),(315,570,-270),(-630,270,-165)),0,0,40⟩
/-- Rotation entry 1102 in the panel certificates modulo 47. -/
noncomputable def e47x1102 : Entry := ⟨((520,385,280),(455,-280,-460),(-140,520,-455)),1,0,2⟩
/-- Rotation entry 1103 in the panel certificates modulo 47. -/
noncomputable def e47x1103 : Entry := ⟨((-665,-80,220),(-80,-545,-440),(-220,440,-505)),1,0,43⟩
/-- Rotation entry 1104 in the panel certificates modulo 47. -/
noncomputable def e47x1104 : Entry := ⟨((-185,620,280),(-20,-295,640),(-680,-160,-95)),3,0,2⟩
/-- Rotation entry 1105 in the panel certificates modulo 47. -/
noncomputable def e47x1105 : Entry := ⟨((-651,-270,-18),(18,-90,699),(-270,645,90)),0,2,10⟩
/-- Rotation entry 1106 in the panel certificates modulo 47. -/
noncomputable def e47x1106 : Entry := ⟨((-160,-95,680),(295,-640,-20),(-620,-280,-185)),3,0,5⟩
/-- Rotation entry 1107 in the panel certificates modulo 47. -/
noncomputable def e47x1107 : Entry := ⟨((-305,260,-580),(-620,20,335),(140,655,220)),4,0,2⟩
/-- Rotation entry 1108 in the panel certificates modulo 47. -/
noncomputable def e47x1108 : Entry := ⟨((-25,580,400),(80,400,-575),(700,-25,80)),4,0,5⟩
/-- Rotation entry 1109 in the panel certificates modulo 47. -/
noncomputable def e47x1109 : Entry := ⟨((160,620,-295),(95,280,640),(-680,185,20)),4,0,43⟩
/-- Rotation entry 1110 in the panel certificates modulo 47. -/
noncomputable def e47x1110 : Entry := ⟨((-470,517,94),(-235,-94,-658),(-470,-470,235)),1,6,0⟩
/-- Rotation entry 1111 in the panel certificates modulo 47. -/
noncomputable def e47x1111 : Entry := ⟨((-630,30,315),(-270,315,-570),(-165,-630,-270)),0,0,25⟩
/-- Rotation entry 1112 in the panel certificates modulo 47. -/
noncomputable def e47x1112 : Entry := ⟨((270,315,570),(-165,630,-270),(-630,-30,315)),0,0,46⟩
/-- Rotation entry 1113 in the panel certificates modulo 47. -/
noncomputable def e47x1113 : Entry := ⟨((-400,-200,545),(500,-455,200),(-295,-500,-400)),3,0,27⟩
/-- Rotation entry 1114 in the panel certificates modulo 47. -/
noncomputable def e47x1114 : Entry := ⟨((-620,20,335),(-305,260,-580),(-140,-655,-220)),4,0,2⟩
/-- Rotation entry 1115 in the panel certificates modulo 47. -/
noncomputable def e47x1115 : Entry := ⟨((-545,80,440),(440,220,505),(-80,665,-220)),4,0,27⟩
/-- Rotation entry 1116 in the panel certificates modulo 47. -/
noncomputable def e47x1116 : Entry := ⟨((315,354,522),(270,-603,246),(570,90,-405)),0,5,23⟩
/-- Rotation entry 1117 in the panel certificates modulo 47. -/
noncomputable def e47x1117 : Entry := ⟨((-405,510,270),(-270,-459,462),(-510,-162,-459)),0,6,24⟩
/-- Rotation entry 1118 in the panel certificates modulo 47. -/
noncomputable def e47x1118 : Entry := ⟨((-564,0,423),(-423,0,-564),(0,-705,0)),0,2,0⟩
/-- Rotation entry 1119 in the panel certificates modulo 47. -/
noncomputable def e47x1119 : Entry := ⟨((315,126,618),(-30,693,-126),(-630,30,315)),0,5,25⟩
/-- Rotation entry 1120 in the panel certificates modulo 47. -/
noncomputable def e47x1120 : Entry := ⟨((658,94,-235),(-235,470,-470),(94,517,470)),2,1,0⟩
/-- Rotation entry 1121 in the panel certificates modulo 47. -/
noncomputable def e47x1121 : Entry := ⟨((517,-94,-470),(-94,658,-235),(470,235,470)),3,1,0⟩
/-- Rotation entry 1122 in the panel certificates modulo 47. -/
noncomputable def e47x1122 : Entry := ⟨((658,-235,94),(235,470,-470),(94,470,517)),3,2,0⟩
/-- Rotation entry 1123 in the panel certificates modulo 47. -/
noncomputable def e47x1123 : Entry := ⟨((405,-270,510),(570,90,-405),(-90,-645,-270)),0,0,23⟩
/-- Rotation entry 1124 in the panel certificates modulo 47. -/
noncomputable def e47x1124 : Entry := ⟨((270,-570,315),(630,315,30),(-165,270,630)),0,0,45⟩
/-- Rotation entry 1125 in the panel certificates modulo 47. -/
noncomputable def e47x1125 : Entry := ⟨((-270,-570,315),(-630,315,30),(165,270,630)),0,0,48⟩
/-- Rotation entry 1126 in the panel certificates modulo 47. -/
noncomputable def e47x1126 : Entry := ⟨((140,-220,655),(620,335,-20),(305,-580,-260)),2,0,3⟩
/-- Rotation entry 1127 in the panel certificates modulo 47. -/
noncomputable def e47x1127 : Entry := ⟨((220,-335,-580),(-140,-620,305),(655,-20,260)),2,0,25⟩
/-- Rotation entry 1128 in the panel certificates modulo 47. -/
noncomputable def e47x1128 : Entry := ⟨((500,-400,295),(455,200,-500),(200,545,400)),2,0,32⟩
/-- Rotation entry 1129 in the panel certificates modulo 47. -/
noncomputable def e47x1129 : Entry := ⟨((220,-80,665),(-505,440,220),(-440,-545,80)),2,0,35⟩
/-- Rotation entry 1130 in the panel certificates modulo 47. -/
noncomputable def e47x1130 : Entry := ⟨((378,-570,-171),(-171,90,-678),(-570,-405,90)),0,2,7⟩
/-- Rotation entry 1131 in the panel certificates modulo 47. -/
noncomputable def e47x1131 : Entry := ⟨((-213,-630,-234),(-666,165,162),(-90,270,-645)),0,2,24⟩
/-- Rotation entry 1132 in the panel certificates modulo 47. -/
noncomputable def e47x1132 : Entry := ⟨((315,270,570),(-402,-405,414),(486,-510,-27)),0,2,37⟩
/-- Rotation entry 1133 in the panel certificates modulo 47. -/
noncomputable def e47x1133 : Entry := ⟨((-234,-645,-162),(-630,270,-165),(-213,-90,666)),0,2,40⟩
/-- Rotation entry 1134 in the panel certificates modulo 47. -/
noncomputable def e47x1134 : Entry := ⟨((-294,-315,558),(-630,30,-315),(117,-630,-294)),0,2,47⟩
/-- Rotation entry 1135 in the panel certificates modulo 47. -/
noncomputable def e47x1135 : Entry := ⟨((-570,-405,90),(90,-270,-645),(405,-510,270)),0,0,7⟩
/-- Rotation entry 1136 in the panel certificates modulo 47. -/
noncomputable def e47x1136 : Entry := ⟨((-405,-270,510),(-570,90,-405),(90,-645,-270)),0,0,22⟩
/-- Rotation entry 1137 in the panel certificates modulo 47. -/
noncomputable def e47x1137 : Entry := ⟨((570,-315,270),(270,630,165),(-315,-30,630)),0,0,42⟩
/-- Rotation entry 1138 in the panel certificates modulo 47. -/
noncomputable def e47x1138 : Entry := ⟨((-455,-500,200),(-500,295,-400),(200,-400,-545)),2,0,43⟩
/-- Rotation entry 1139 in the panel certificates modulo 47. -/
noncomputable def e47x1139 : Entry := ⟨((-165,-630,-270),(342,165,-594),(594,-270,267)),0,2,25⟩
/-- Rotation entry 1140 in the panel certificates modulo 47. -/
noncomputable def e47x1140 : Entry := ⟨((270,-90,-645),(405,570,90),(510,-405,270)),0,0,1⟩
/-- Rotation entry 1141 in the panel certificates modulo 47. -/
noncomputable def e47x1141 : Entry := ⟨((-270,-645,-90),(-405,90,570),(-510,270,-405)),0,0,11⟩
/-- Rotation entry 1142 in the panel certificates modulo 47. -/
noncomputable def e47x1142 : Entry := ⟨((-455,-200,500),(200,545,400),(500,-400,295)),2,0,32⟩
/-- Rotation entry 1143 in the panel certificates modulo 47. -/
noncomputable def e47x1143 : Entry := ⟨((580,-335,-220),(305,620,-140),(-260,-20,-655)),2,0,33⟩
/-- Rotation entry 1144 in the panel certificates modulo 47. -/
noncomputable def e47x1144 : Entry := ⟨((400,-500,-295),(-545,-200,-400),(-200,-455,500)),2,0,41⟩
/-- Rotation entry 1145 in the panel certificates modulo 47. -/
noncomputable def e47x1145 : Entry := ⟨((-315,-630,30),(-126,30,-693),(618,-315,-126)),0,2,36⟩
/-- Rotation entry 1146 in the panel certificates modulo 47. -/
noncomputable def e47x1146 : Entry := ⟨((235,-658,94),(-470,-94,517),(470,235,470)),3,6,0⟩
/-- Rotation entry 1147 in the panel certificates modulo 47. -/
noncomputable def e47x1147 : Entry := ⟨((-570,-315,270),(-270,630,165),(315,-30,630)),0,0,39⟩
/-- Rotation entry 1148 in the panel certificates modulo 47. -/
noncomputable def e47x1148 : Entry := ⟨((-295,-640,-20),(160,-95,680),(-620,280,185)),2,0,4⟩
/-- Rotation entry 1149 in the panel certificates modulo 47. -/
noncomputable def e47x1149 : Entry := ⟨((-140,-620,305),(655,-20,260),(-220,335,580)),2,0,25⟩
/-- Rotation entry 1150 in the panel certificates modulo 47. -/
noncomputable def e47x1150 : Entry := ⟨((-570,-171,378),(-405,90,-570),(90,-678,-171)),0,6,5⟩
/-- Rotation entry 1151 in the panel certificates modulo 47. -/
noncomputable def e47x1151 : Entry := ⟨((-270,-459,462),(-405,510,270),(510,162,459)),0,6,24⟩
/-- Rotation entry 1152 in the panel certificates modulo 47. -/
noncomputable def e47x1152 : Entry := ⟨((-470,-470,-235),(-517,470,94),(94,235,-658)),2,2,0⟩
/-- Rotation entry 1153 in the panel certificates modulo 47. -/
noncomputable def e47x1153 : Entry := ⟨((-470,-470,-235),(-235,-94,658),(470,-517,94)),2,5,0⟩
/-- Rotation entry 1154 in the panel certificates modulo 47. -/
noncomputable def e47x1154 : Entry := ⟨((470,-470,-235),(235,-94,658),(-470,-517,94)),3,5,0⟩
/-- Rotation entry 1155 in the panel certificates modulo 47. -/
noncomputable def e47x1155 : Entry := ⟨((470,-470,-235),(517,470,94),(-94,235,-658)),3,3,0⟩
/-- Rotation entry 1156 in the panel certificates modulo 47. -/
noncomputable def e47x1156 : Entry := ⟨((-235,-658,94),(470,-94,517),(-470,235,470)),2,6,0⟩
/-- Rotation entry 1157 in the panel certificates modulo 47. -/
noncomputable def e47x1157 : Entry := ⟨((295,-640,-20),(-160,-95,680),(620,280,185)),3,0,5⟩
/-- Rotation entry 1158 in the panel certificates modulo 47. -/
noncomputable def e47x1158 : Entry := ⟨((-140,-220,655),(-620,335,-20),(-305,-580,-260)),3,0,6⟩
/-- Rotation entry 1159 in the panel certificates modulo 47. -/
noncomputable def e47x1159 : Entry := ⟨((140,-620,305),(-655,-20,260),(220,335,580)),3,0,28⟩
/-- Rotation entry 1160 in the panel certificates modulo 47. -/
noncomputable def e47x1160 : Entry := ⟨((-220,-80,665),(505,440,220),(440,-545,80)),3,0,30⟩
/-- Rotation entry 1161 in the panel certificates modulo 47. -/
noncomputable def e47x1161 : Entry := ⟨((-580,-335,-220),(-305,620,-140),(260,-20,-655)),3,0,32⟩
/-- Rotation entry 1162 in the panel certificates modulo 47. -/
noncomputable def e47x1162 : Entry := ⟨((455,-200,500),(-200,545,400),(-500,-400,295)),3,0,33⟩
/-- Rotation entry 1163 in the panel certificates modulo 47. -/
noncomputable def e47x1163 : Entry := ⟨((-400,-500,-295),(545,-200,-400),(200,-455,500)),3,0,40⟩
/-- Rotation entry 1164 in the panel certificates modulo 47. -/
noncomputable def e47x1164 : Entry := ⟨((570,-171,378),(405,90,-570),(-90,-678,-171)),0,6,4⟩
/-- Rotation entry 1165 in the panel certificates modulo 47. -/
noncomputable def e47x1165 : Entry := ⟨((270,-459,462),(405,510,270),(-510,162,459)),0,6,21⟩
/-- Rotation entry 1166 in the panel certificates modulo 47. -/
noncomputable def e47x1166 : Entry := ⟨((-658,-235,94),(-235,470,-470),(-94,470,517)),2,3,0⟩
/-- Rotation entry 1167 in the panel certificates modulo 47. -/
noncomputable def e47x1167 : Entry := ⟨((570,-405,90),(-90,-270,-645),(-405,-510,270)),0,0,2⟩
/-- Rotation entry 1168 in the panel certificates modulo 47. -/
noncomputable def e47x1168 : Entry := ⟨((213,-630,-234),(666,165,162),(90,270,-645)),0,3,21⟩
/-- Rotation entry 1169 in the panel certificates modulo 47. -/
noncomputable def e47x1169 : Entry := ⟨((165,-630,-270),(-342,165,-594),(-594,-270,267)),0,3,28⟩
/-- Rotation entry 1170 in the panel certificates modulo 47. -/
noncomputable def e47x1170 : Entry := ⟨((315,-630,30),(126,30,-693),(-618,-315,-126)),0,3,29⟩
/-- Rotation entry 1171 in the panel certificates modulo 47. -/
noncomputable def e47x1171 : Entry := ⟨((234,-645,-162),(630,270,-165),(213,-90,666)),0,3,41⟩
/-- Rotation entry 1172 in the panel certificates modulo 47. -/
noncomputable def e47x1172 : Entry := ⟨((294,-315,558),(630,30,-315),(-117,-630,-294)),0,3,46⟩
/-- Rotation entry 1173 in the panel certificates modulo 47. -/
noncomputable def e47x1173 : Entry := ⟨((-500,-400,295),(-455,200,-500),(-200,545,400)),3,0,33⟩
/-- Rotation entry 1174 in the panel certificates modulo 47. -/
noncomputable def e47x1174 : Entry := ⟨((455,-500,200),(500,295,-400),(-200,-400,-545)),3,0,38⟩
/-- Rotation entry 1175 in the panel certificates modulo 47. -/
noncomputable def e47x1175 : Entry := ⟨((-517,-94,-470),(94,658,-235),(-470,235,470)),2,4,0⟩
/-- Rotation entry 1176 in the panel certificates modulo 47. -/
noncomputable def e47x1176 : Entry := ⟨((-658,94,-235),(235,470,-470),(-94,517,470)),3,4,0⟩
/-- Rotation entry 1177 in the panel certificates modulo 47. -/
noncomputable def e47x1177 : Entry := ⟨((-220,-335,-580),(140,-620,305),(-655,-20,260)),3,0,28⟩
/-- Rotation entry 1178 in the panel certificates modulo 47. -/
noncomputable def e47x1178 : Entry := ⟨((-378,-570,-171),(171,90,-678),(570,-405,90)),0,3,2⟩
/-- Rotation entry 1179 in the panel certificates modulo 47. -/
noncomputable def e47x1179 : Entry := ⟨((-315,270,570),(402,-405,414),(-486,-510,-27)),0,3,44⟩
/-- Rotation entry 1180 in the panel certificates modulo 47. -/
noncomputable def e47x1180 : Entry := ⟨((-90,-270,645),(-405,-510,-270),(570,-405,-90)),0,0,21⟩
/-- Rotation entry 1181 in the panel certificates modulo 47. -/
noncomputable def e47x1181 : Entry := ⟨((90,-270,645),(405,-510,-270),(-570,-405,-90)),0,0,24⟩
/-- Rotation entry 1182 in the panel certificates modulo 47. -/
noncomputable def e47x1182 : Entry := ⟨((545,440,80),(-440,505,220),(80,-220,665)),1,0,46⟩
/-- Rotation entry 1183 in the panel certificates modulo 47. -/
noncomputable def e47x1183 : Entry := ⟨((-185,680,-20),(-280,-95,-640),(-620,-160,295)),3,0,26⟩
/-- Rotation entry 1184 in the panel certificates modulo 47. -/
noncomputable def e47x1184 : Entry := ⟨((405,270,510),(270,462,-459),(510,-459,-162)),0,5,3⟩
/-- Rotation entry 1185 in the panel certificates modulo 47. -/
noncomputable def e47x1185 : Entry := ⟨((270,603,246),(570,-90,-405),(-315,354,-522)),0,6,3⟩
/-- Rotation entry 1186 in the panel certificates modulo 47. -/
noncomputable def e47x1186 : Entry := ⟨((-315,522,354),(-270,246,-603),(-570,-405,90)),0,6,7⟩
/-- Rotation entry 1187 in the panel certificates modulo 47. -/
noncomputable def e47x1187 : Entry := ⟨((-260,-20,655),(-580,335,-220),(305,620,140)),1,0,39⟩
/-- Rotation entry 1188 in the panel certificates modulo 47. -/
noncomputable def e47x1188 : Entry := ⟨((280,-95,640),(620,-160,-295),(185,680,20)),1,0,45⟩
/-- Rotation entry 1189 in the panel certificates modulo 47. -/
noncomputable def e47x1189 : Entry := ⟨((-160,295,620),(-680,20,-185),(95,640,-280)),3,0,39⟩
/-- Rotation entry 1190 in the panel certificates modulo 47. -/
noncomputable def e47x1190 : Entry := ⟨((-90,-171,678),(-570,-378,-171),(-405,570,90)),0,6,8⟩
/-- Rotation entry 1191 in the panel certificates modulo 47. -/
noncomputable def e47x1191 : Entry := ⟨((405,522,-246),(-570,315,-270),(-90,354,603)),0,6,42⟩
/-- Rotation entry 1192 in the panel certificates modulo 47. -/
noncomputable def e47x1192 : Entry := ⟨((-315,618,126),(30,-126,693),(630,315,30)),0,6,45⟩
/-- Rotation entry 1193 in the panel certificates modulo 47. -/
noncomputable def e47x1193 : Entry := ⟨((-160,-295,620),(680,20,185),(-95,640,280)),1,0,32⟩
/-- Rotation entry 1194 in the panel certificates modulo 47. -/
noncomputable def e47x1194 : Entry := ⟨((640,280,-95),(-20,-185,-680),(-295,620,-160)),1,0,35⟩
/-- Rotation entry 1195 in the panel certificates modulo 47. -/
noncomputable def e47x1195 : Entry := ⟨((-220,-80,665),(-505,-440,-220),(440,-545,80)),3,0,30⟩
/-- Rotation entry 1196 in the panel certificates modulo 47. -/
noncomputable def e47x1196 : Entry := ⟨((-270,594,-267),(630,165,-270),(165,342,594)),0,6,30⟩
/-- Rotation entry 1197 in the panel certificates modulo 47. -/
noncomputable def e47x1197 : Entry := ⟨((645,-234,162),(-270,-630,165),(-90,213,666)),0,6,32⟩
/-- Rotation entry 1198 in the panel certificates modulo 47. -/
noncomputable def e47x1198 : Entry := ⟨((270,594,-267),(-630,165,-270),(-165,342,594)),0,6,35⟩
/-- Rotation entry 1199 in the panel certificates modulo 47. -/
noncomputable def e47x1199 : Entry := ⟨((30,-126,693),(-630,-315,-30),(-315,618,126)),0,6,45⟩
/-- Rotation entry 1200 in the panel certificates modulo 47. -/
noncomputable def e47x1200 : Entry := ⟨((470,-235,470),(517,94,-470),(94,658,235)),1,4,0⟩
/-- Rotation entry 1201 in the panel certificates modulo 47. -/
noncomputable def e47x1201 : Entry := ⟨((517,94,470),(470,-235,-470),(94,658,-235)),2,4,0⟩
/-- Rotation entry 1202 in the panel certificates modulo 47. -/
noncomputable def e47x1202 : Entry := ⟨((25,400,580),(-80,-575,400),(-700,80,-25)),1,0,9⟩
/-- Rotation entry 1203 in the panel certificates modulo 47. -/
noncomputable def e47x1203 : Entry := ⟨((305,-580,260),(620,335,20),(-140,220,655)),1,0,22⟩
/-- Rotation entry 1204 in the panel certificates modulo 47. -/
noncomputable def e47x1204 : Entry := ⟨((-160,-295,620),(-95,640,280),(680,20,185)),1,0,32⟩
/-- Rotation entry 1205 in the panel certificates modulo 47. -/
noncomputable def e47x1205 : Entry := ⟨((160,680,-95),(-295,-20,-640),(620,-185,-280)),3,0,9⟩
/-- Rotation entry 1206 in the panel certificates modulo 47. -/
noncomputable def e47x1206 : Entry := ⟨((185,280,620),(20,640,-295),(680,-95,-160)),3,0,22⟩
/-- Rotation entry 1207 in the panel certificates modulo 47. -/
noncomputable def e47x1207 : Entry := ⟨((651,-18,-270),(-18,699,-90),(270,90,645)),0,4,8⟩
/-- Rotation entry 1208 in the panel certificates modulo 47. -/
noncomputable def e47x1208 : Entry := ⟨((405,-414,402),(510,27,-486),(-270,-570,-315)),0,6,26⟩
/-- Rotation entry 1209 in the panel certificates modulo 47. -/
noncomputable def e47x1209 : Entry := ⟨((-470,-470,235),(-470,517,94),(235,94,658)),1,6,0⟩
/-- Rotation entry 1210 in the panel certificates modulo 47. -/
noncomputable def e47x1210 : Entry := ⟨((500,-455,200),(-400,-200,545),(295,500,400)),3,0,27⟩
/-- Rotation entry 1211 in the panel certificates modulo 47. -/
noncomputable def e47x1211 : Entry := ⟨((620,-185,280),(-160,-680,-95),(-295,-20,640)),4,0,8⟩
/-- Rotation entry 1212 in the panel certificates modulo 47. -/
noncomputable def e47x1212 : Entry := ⟨((260,-305,580),(20,-620,-335),(-655,-140,220)),4,0,9⟩
/-- Rotation entry 1213 in the panel certificates modulo 47. -/
noncomputable def e47x1213 : Entry := ⟨((-520,280,385),(-455,-460,-280),(140,-455,520)),4,0,22⟩
/-- Rotation entry 1214 in the panel certificates modulo 47. -/
noncomputable def e47x1214 : Entry := ⟨((220,-580,335),(655,260,20),(-140,305,620)),4,0,26⟩
/-- Rotation entry 1215 in the panel certificates modulo 47. -/
noncomputable def e47x1215 : Entry := ⟨((665,220,-80),(80,-440,-545),(220,-505,440)),4,0,32⟩
/-- Rotation entry 1216 in the panel certificates modulo 47. -/
noncomputable def e47x1216 : Entry := ⟨((90,-645,270),(-666,-162,-165),(-213,234,630)),0,4,3⟩
/-- Rotation entry 1217 in the panel certificates modulo 47. -/
noncomputable def e47x1217 : Entry := ⟨((651,-18,270),(18,-699,-90),(270,90,-645)),0,4,9⟩
/-- Rotation entry 1218 in the panel certificates modulo 47. -/
noncomputable def e47x1218 : Entry := ⟨((354,603,90),(-522,246,405),(315,-270,570)),0,4,30⟩
/-- Rotation entry 1219 in the panel certificates modulo 47. -/
noncomputable def e47x1219 : Entry := ⟨((165,666,162),(630,-213,234),(-270,-90,645)),0,6,9⟩
/-- Rotation entry 1220 in the panel certificates modulo 47. -/
noncomputable def e47x1220 : Entry := ⟨((-140,-220,655),(-305,-580,-260),(-620,335,-20)),3,0,6⟩
/-- Rotation entry 1221 in the panel certificates modulo 47. -/
noncomputable def e47x1221 : Entry := ⟨((200,-500,455),(-400,295,500),(545,400,200)),3,0,35⟩
/-- Rotation entry 1222 in the panel certificates modulo 47. -/
noncomputable def e47x1222 : Entry := ⟨((20,655,260),(-620,140,-305),(-335,-220,580)),3,0,37⟩
/-- Rotation entry 1223 in the panel certificates modulo 47. -/
noncomputable def e47x1223 : Entry := ⟨((270,90,645),(-18,699,-90),(651,-18,-270)),0,4,8⟩
/-- Rotation entry 1224 in the panel certificates modulo 47. -/
noncomputable def e47x1224 : Entry := ⟨((-517,94,470),(-470,-235,-470),(-94,658,-235)),3,1,0⟩
/-- Rotation entry 1225 in the panel certificates modulo 47. -/
noncomputable def e47x1225 : Entry := ⟨((-470,-235,470),(-517,94,-470),(-94,658,235)),4,1,0⟩
/-- Rotation entry 1226 in the panel certificates modulo 47. -/
noncomputable def e47x1226 : Entry := ⟨((385,520,280),(280,-455,460),(-520,140,455)),1,0,8⟩
/-- Rotation entry 1227 in the panel certificates modulo 47. -/
noncomputable def e47x1227 : Entry := ⟨((-260,-305,580),(-20,-620,-335),(655,-140,220)),1,0,12⟩
/-- Rotation entry 1228 in the panel certificates modulo 47. -/
noncomputable def e47x1228 : Entry := ⟨((-220,-580,335),(-655,260,20),(140,305,620)),1,0,27⟩
/-- Rotation entry 1229 in the panel certificates modulo 47. -/
noncomputable def e47x1229 : Entry := ⟨((140,-220,655),(305,-580,-260),(620,335,-20)),2,0,3⟩
/-- Rotation entry 1230 in the panel certificates modulo 47. -/
noncomputable def e47x1230 : Entry := ⟨((80,575,400),(-700,80,25),(-25,-400,580)),2,0,8⟩
/-- Rotation entry 1231 in the panel certificates modulo 47. -/
noncomputable def e47x1231 : Entry := ⟨((-295,20,640),(-160,680,-95),(620,185,280)),2,0,12⟩
/-- Rotation entry 1232 in the panel certificates modulo 47. -/
noncomputable def e47x1232 : Entry := ⟨((185,680,-20),(280,-95,-640),(620,-160,295)),2,0,27⟩
/-- Rotation entry 1233 in the panel certificates modulo 47. -/
noncomputable def e47x1233 : Entry := ⟨((220,-80,665),(505,-440,-220),(-440,-545,80)),2,0,35⟩
/-- Rotation entry 1234 in the panel certificates modulo 47. -/
noncomputable def e47x1234 : Entry := ⟨((295,20,640),(160,680,-95),(-620,185,280)),3,0,9⟩
/-- Rotation entry 1235 in the panel certificates modulo 47. -/
noncomputable def e47x1235 : Entry := ⟨((-570,90,405),(-171,-678,-90),(378,-171,570)),0,1,3⟩
/-- Rotation entry 1236 in the panel certificates modulo 47. -/
noncomputable def e47x1236 : Entry := ⟨((-90,-645,270),(666,-162,-165),(213,234,630)),0,1,6⟩
/-- Rotation entry 1237 in the panel certificates modulo 47. -/
noncomputable def e47x1237 : Entry := ⟨((510,405,270),(-27,414,-570),(-486,402,315)),0,1,9⟩
/-- Rotation entry 1238 in the panel certificates modulo 47. -/
noncomputable def e47x1238 : Entry := ⟨((-342,594,165),(-594,-267,-270),(165,270,-630)),0,1,26⟩
/-- Rotation entry 1239 in the panel certificates modulo 47. -/
noncomputable def e47x1239 : Entry := ⟨((-354,603,90),(522,246,405),(-315,-270,570)),0,1,35⟩
/-- Rotation entry 1240 in the panel certificates modulo 47. -/
noncomputable def e47x1240 : Entry := ⟨((570,90,405),(171,-678,-90),(-378,-171,570)),0,4,6⟩
/-- Rotation entry 1241 in the panel certificates modulo 47. -/
noncomputable def e47x1241 : Entry := ⟨((-510,405,270),(27,414,-570),(486,402,315)),0,4,12⟩
/-- Rotation entry 1242 in the panel certificates modulo 47. -/
noncomputable def e47x1242 : Entry := ⟨((342,594,165),(594,-267,-270),(-165,270,-630)),0,4,27⟩
/-- Rotation entry 1243 in the panel certificates modulo 47. -/
noncomputable def e47x1243 : Entry := ⟨((-280,-95,640),(-620,-160,-295),(-185,680,20)),4,0,48⟩
/-- Rotation entry 1244 in the panel certificates modulo 47. -/
noncomputable def e47x1244 : Entry := ⟨((-270,603,246),(-570,-90,-405),(315,354,-522)),0,6,6⟩
/-- Rotation entry 1245 in the panel certificates modulo 47. -/
noncomputable def e47x1245 : Entry := ⟨((160,295,620),(680,20,-185),(-95,640,-280)),2,0,42⟩
/-- Rotation entry 1246 in the panel certificates modulo 47. -/
noncomputable def e47x1246 : Entry := ⟨((-640,280,-95),(20,-185,-680),(295,620,-160)),4,0,30⟩
/-- Rotation entry 1247 in the panel certificates modulo 47. -/
noncomputable def e47x1247 : Entry := ⟨((160,-295,620),(-680,20,185),(95,640,280)),4,0,33⟩
/-- Rotation entry 1248 in the panel certificates modulo 47. -/
noncomputable def e47x1248 : Entry := ⟨((260,-20,655),(580,335,-220),(-305,620,140)),4,0,42⟩
/-- Rotation entry 1249 in the panel certificates modulo 47. -/
noncomputable def e47x1249 : Entry := ⟨((-645,-234,162),(270,-630,165),(90,213,666)),0,6,33⟩
/-- Rotation entry 1250 in the panel certificates modulo 47. -/
noncomputable def e47x1250 : Entry := ⟨((-405,522,-246),(570,315,-270),(90,354,603)),0,6,39⟩
/-- Rotation entry 1251 in the panel certificates modulo 47. -/
noncomputable def e47x1251 : Entry := ⟨((-30,-126,693),(630,-315,-30),(315,618,126)),0,6,48⟩
/-- Rotation entry 1252 in the panel certificates modulo 47. -/
noncomputable def e47x1252 : Entry := ⟨((-620,-185,280),(160,-680,-95),(295,-20,640)),1,0,1⟩
/-- Rotation entry 1253 in the panel certificates modulo 47. -/
noncomputable def e47x1253 : Entry := ⟨((-80,575,400),(700,80,25),(25,-400,580)),3,0,1⟩
/-- Rotation entry 1254 in the panel certificates modulo 47. -/
noncomputable def e47x1254 : Entry := ⟨((-385,520,280),(-280,-455,460),(520,140,455)),4,0,1⟩
/-- Rotation entry 1255 in the panel certificates modulo 47. -/
noncomputable def e47x1255 : Entry := ⟨((-270,90,645),(18,699,-90),(-651,-18,-270)),0,1,1⟩
/-- Rotation entry 1256 in the panel certificates modulo 47. -/
noncomputable def e47x1256 : Entry := ⟨((470,-470,235),(470,517,94),(-235,94,658)),4,6,0⟩
/-- Rotation entry 1257 in the panel certificates modulo 47. -/
noncomputable def e47x1257 : Entry := ⟨((-500,-455,200),(400,-200,545),(-295,500,400)),2,0,26⟩
/-- Rotation entry 1258 in the panel certificates modulo 47. -/
noncomputable def e47x1258 : Entry := ⟨((-200,-500,455),(400,295,500),(-545,400,200)),2,0,30⟩
/-- Rotation entry 1259 in the panel certificates modulo 47. -/
noncomputable def e47x1259 : Entry := ⟨((-20,655,260),(620,140,-305),(335,-220,580)),2,0,44⟩
/-- Rotation entry 1260 in the panel certificates modulo 47. -/
noncomputable def e47x1260 : Entry := ⟨((-651,-18,270),(-18,-699,-90),(-270,90,-645)),0,1,12⟩
/-- Rotation entry 1261 in the panel certificates modulo 47. -/
noncomputable def e47x1261 : Entry := ⟨((90,-171,678),(570,-378,-171),(-405,-570,-90)),0,6,1⟩
/-- Rotation entry 1262 in the panel certificates modulo 47. -/
noncomputable def e47x1262 : Entry := ⟨((-165,666,162),(-630,-213,234),(270,-90,645)),0,6,12⟩
/-- Rotation entry 1263 in the panel certificates modulo 47. -/
noncomputable def e47x1263 : Entry := ⟨((520,280,385),(455,-460,-280),(-140,-455,520)),1,0,23⟩
/-- Rotation entry 1264 in the panel certificates modulo 47. -/
noncomputable def e47x1264 : Entry := ⟨((-665,220,-80),(-80,-440,-545),(-220,-505,440)),1,0,33⟩
/-- Rotation entry 1265 in the panel certificates modulo 47. -/
noncomputable def e47x1265 : Entry := ⟨((-185,280,620),(-20,640,-295),(-680,-95,-160)),2,0,23⟩
/-- Rotation entry 1266 in the panel certificates modulo 47. -/
noncomputable def e47x1266 : Entry := ⟨((-651,-18,-270),(18,699,-90),(-270,90,645)),0,1,1⟩
/-- Rotation entry 1267 in the panel certificates modulo 47. -/
noncomputable def e47x1267 : Entry := ⟨((-405,-414,402),(-510,27,-486),(270,-570,-315)),0,6,27⟩
/-- Rotation entry 1268 in the panel certificates modulo 47. -/
noncomputable def e47x1268 : Entry := ⟨((-160,680,-95),(295,-20,-640),(-620,-185,-280)),2,0,12⟩
/-- Rotation entry 1269 in the panel certificates modulo 47. -/
noncomputable def e47x1269 : Entry := ⟨((-25,400,580),(80,-575,400),(700,80,-25)),4,0,12⟩
/-- Rotation entry 1270 in the panel certificates modulo 47. -/
noncomputable def e47x1270 : Entry := ⟨((-305,-580,260),(-620,335,20),(140,220,655)),4,0,23⟩
/-- Rotation entry 1271 in the panel certificates modulo 47. -/
noncomputable def e47x1271 : Entry := ⟨((160,-295,620),(95,640,280),(-680,20,185)),4,0,33⟩
/-- Rotation entry 1272 in the panel certificates modulo 47. -/
noncomputable def e47x1272 : Entry := ⟨((-545,440,80),(440,505,220),(-80,-220,665)),4,0,47⟩
/-- Rotation entry 1273 in the panel certificates modulo 47. -/
noncomputable def e47x1273 : Entry := ⟨((-405,270,510),(-270,462,-459),(-510,-459,-162)),0,5,6⟩
/-- Rotation entry 1274 in the panel certificates modulo 47. -/
noncomputable def e47x1274 : Entry := ⟨((315,522,354),(270,246,-603),(570,-405,90)),0,6,2⟩
/-- Rotation entry 1275 in the panel certificates modulo 47. -/
noncomputable def e47x1275 : Entry := ⟨((315,618,126),(-30,-126,693),(-630,315,30)),0,6,48⟩
/-- Rotation entry 1276 in the panel certificates modulo 47. -/
noncomputable def e47x1276 : Entry := ⟨((658,94,-235),(235,-470,470),(94,517,470)),2,1,0⟩
/-- Rotation entry 1277 in the panel certificates modulo 47. -/
noncomputable def e47x1277 : Entry := ⟨((517,-470,-94),(-94,-235,658),(470,470,235)),2,2,0⟩
/-- Rotation entry 1278 in the panel certificates modulo 47. -/
noncomputable def e47x1278 : Entry := ⟨((658,-235,94),(-235,-470,470),(94,470,517)),3,2,0⟩
/-- Rotation entry 1279 in the panel certificates modulo 47. -/
noncomputable def e47x1279 : Entry := ⟨((140,655,-220),(620,-20,335),(305,-260,-580)),3,0,21⟩
/-- Rotation entry 1280 in the panel certificates modulo 47. -/
noncomputable def e47x1280 : Entry := ⟨((500,295,-400),(455,-500,200),(200,400,545)),3,0,38⟩
/-- Rotation entry 1281 in the panel certificates modulo 47. -/
noncomputable def e47x1281 : Entry := ⟨((220,665,-80),(-505,220,440),(-440,80,-545)),3,0,41⟩
/-- Rotation entry 1282 in the panel certificates modulo 47. -/
noncomputable def e47x1282 : Entry := ⟨((220,-580,-335),(-140,305,-620),(655,260,-20)),3,0,48⟩
/-- Rotation entry 1283 in the panel certificates modulo 47. -/
noncomputable def e47x1283 : Entry := ⟨((-213,-234,-630),(-666,162,165),(-90,-645,270)),0,1,6⟩
/-- Rotation entry 1284 in the panel certificates modulo 47. -/
noncomputable def e47x1284 : Entry := ⟨((378,-171,-570),(-171,-678,90),(-570,90,-405)),0,1,22⟩
/-- Rotation entry 1285 in the panel certificates modulo 47. -/
noncomputable def e47x1285 : Entry := ⟨((-294,558,-315),(-630,-315,30),(117,-294,-630)),0,1,27⟩
/-- Rotation entry 1286 in the panel certificates modulo 47. -/
noncomputable def e47x1286 : Entry := ⟨((-234,-162,-645),(-630,-165,270),(-213,666,-90)),0,1,30⟩
/-- Rotation entry 1287 in the panel certificates modulo 47. -/
noncomputable def e47x1287 : Entry := ⟨((315,570,270),(-402,414,-405),(486,-27,-510)),0,1,34⟩
/-- Rotation entry 1288 in the panel certificates modulo 47. -/
noncomputable def e47x1288 : Entry := ⟨((-570,90,-405),(90,-645,-270),(405,270,-510)),0,0,22⟩
/-- Rotation entry 1289 in the panel certificates modulo 47. -/
noncomputable def e47x1289 : Entry := ⟨((-455,200,-500),(-500,-400,295),(200,-545,-400)),3,0,33⟩
/-- Rotation entry 1290 in the panel certificates modulo 47. -/
noncomputable def e47x1290 : Entry := ⟨((-455,500,-200),(200,400,545),(500,295,-400)),3,0,38⟩
/-- Rotation entry 1291 in the panel certificates modulo 47. -/
noncomputable def e47x1291 : Entry := ⟨((580,-220,-335),(305,-140,620),(-260,-655,-20)),3,0,43⟩
/-- Rotation entry 1292 in the panel certificates modulo 47. -/
noncomputable def e47x1292 : Entry := ⟨((-315,30,-630),(-126,-693,30),(618,-126,-315)),0,1,39⟩
/-- Rotation entry 1293 in the panel certificates modulo 47. -/
noncomputable def e47x1293 : Entry := ⟨((-165,-270,-630),(342,-594,165),(594,267,-270)),0,1,48⟩
/-- Rotation entry 1294 in the panel certificates modulo 47. -/
noncomputable def e47x1294 : Entry := ⟨((235,94,-658),(-470,517,-94),(470,470,235)),2,5,0⟩
/-- Rotation entry 1295 in the panel certificates modulo 47. -/
noncomputable def e47x1295 : Entry := ⟨((-295,-20,-640),(160,680,-95),(-620,185,280)),3,0,9⟩
/-- Rotation entry 1296 in the panel certificates modulo 47. -/
noncomputable def e47x1296 : Entry := ⟨((-140,305,-620),(655,260,-20),(-220,580,335)),3,0,48⟩
/-- Rotation entry 1297 in the panel certificates modulo 47. -/
noncomputable def e47x1297 : Entry := ⟨((-270,462,-459),(-405,270,510),(510,459,162)),0,5,6⟩
/-- Rotation entry 1298 in the panel certificates modulo 47. -/
noncomputable def e47x1298 : Entry := ⟨((90,-171,-678),(-405,-570,90),(-570,378,-171)),0,5,12⟩
/-- Rotation entry 1299 in the panel certificates modulo 47. -/
noncomputable def e47x1299 : Entry := ⟨((470,-235,-470),(235,658,-94),(-470,94,-517)),2,6,0⟩
/-- Rotation entry 1300 in the panel certificates modulo 47. -/
noncomputable def e47x1300 : Entry := ⟨((-470,-235,-470),(-517,94,470),(94,-658,235)),3,1,0⟩
/-- Rotation entry 1301 in the panel certificates modulo 47. -/
noncomputable def e47x1301 : Entry := ⟨((-470,-235,-470),(-235,658,-94),(470,94,-517)),3,6,0⟩
/-- Rotation entry 1302 in the panel certificates modulo 47. -/
noncomputable def e47x1302 : Entry := ⟨((-235,94,-658),(470,517,-94),(-470,470,235)),3,5,0⟩
/-- Rotation entry 1303 in the panel certificates modulo 47. -/
noncomputable def e47x1303 : Entry := ⟨((295,-20,-640),(-160,680,-95),(620,185,280)),2,0,12⟩
/-- Rotation entry 1304 in the panel certificates modulo 47. -/
noncomputable def e47x1304 : Entry := ⟨((-140,655,-220),(-620,-20,335),(-305,-260,-580)),2,0,24⟩
/-- Rotation entry 1305 in the panel certificates modulo 47. -/
noncomputable def e47x1305 : Entry := ⟨((-580,-220,-335),(-305,-140,620),(260,-655,-20)),2,0,38⟩
/-- Rotation entry 1306 in the panel certificates modulo 47. -/
noncomputable def e47x1306 : Entry := ⟨((-220,665,-80),(505,220,440),(440,80,-545)),2,0,40⟩
/-- Rotation entry 1307 in the panel certificates modulo 47. -/
noncomputable def e47x1307 : Entry := ⟨((455,500,-200),(-200,400,545),(-500,295,-400)),2,0,43⟩
/-- Rotation entry 1308 in the panel certificates modulo 47. -/
noncomputable def e47x1308 : Entry := ⟨((140,305,-620),(-655,260,-20),(220,580,335)),2,0,45⟩
/-- Rotation entry 1309 in the panel certificates modulo 47. -/
noncomputable def e47x1309 : Entry := ⟨((270,462,-459),(405,270,510),(-510,459,162)),0,5,3⟩
/-- Rotation entry 1310 in the panel certificates modulo 47. -/
noncomputable def e47x1310 : Entry := ⟨((-90,-171,-678),(405,-570,90),(570,378,-171)),0,5,9⟩
/-- Rotation entry 1311 in the panel certificates modulo 47. -/
noncomputable def e47x1311 : Entry := ⟨((-658,94,-235),(-235,-470,470),(-94,517,470)),3,4,0⟩
/-- Rotation entry 1312 in the panel certificates modulo 47. -/
noncomputable def e47x1312 : Entry := ⟨((570,90,-405),(-90,-645,-270),(-405,270,-510)),0,0,23⟩
/-- Rotation entry 1313 in the panel certificates modulo 47. -/
noncomputable def e47x1313 : Entry := ⟨((213,-234,-630),(666,162,165),(90,-645,270)),0,4,3⟩
/-- Rotation entry 1314 in the panel certificates modulo 47. -/
noncomputable def e47x1314 : Entry := ⟨((294,558,-315),(630,-315,30),(-117,-294,-630)),0,4,26⟩
/-- Rotation entry 1315 in the panel certificates modulo 47. -/
noncomputable def e47x1315 : Entry := ⟨((234,-162,-645),(630,-165,270),(213,666,-90)),0,4,35⟩
/-- Rotation entry 1316 in the panel certificates modulo 47. -/
noncomputable def e47x1316 : Entry := ⟨((315,30,-630),(126,-693,30),(-618,-126,-315)),0,4,42⟩
/-- Rotation entry 1317 in the panel certificates modulo 47. -/
noncomputable def e47x1317 : Entry := ⟨((165,-270,-630),(-342,-594,165),(-594,267,-270)),0,4,45⟩
/-- Rotation entry 1318 in the panel certificates modulo 47. -/
noncomputable def e47x1318 : Entry := ⟨((455,200,-500),(500,-400,295),(-200,-545,-400)),2,0,32⟩
/-- Rotation entry 1319 in the panel certificates modulo 47. -/
noncomputable def e47x1319 : Entry := ⟨((-500,295,-400),(-455,-500,200),(-200,400,545)),2,0,43⟩
/-- Rotation entry 1320 in the panel certificates modulo 47. -/
noncomputable def e47x1320 : Entry := ⟨((-658,-235,94),(235,-470,470),(-94,470,517)),2,3,0⟩
/-- Rotation entry 1321 in the panel certificates modulo 47. -/
noncomputable def e47x1321 : Entry := ⟨((-517,-470,-94),(94,-235,658),(-470,470,235)),3,3,0⟩
/-- Rotation entry 1322 in the panel certificates modulo 47. -/
noncomputable def e47x1322 : Entry := ⟨((-220,-580,-335),(140,305,-620),(-655,260,-20)),2,0,45⟩
/-- Rotation entry 1323 in the panel certificates modulo 47. -/
noncomputable def e47x1323 : Entry := ⟨((-378,-171,-570),(171,-678,90),(570,90,-405)),0,4,23⟩
/-- Rotation entry 1324 in the panel certificates modulo 47. -/
noncomputable def e47x1324 : Entry := ⟨((-315,570,270),(402,414,-405),(-486,-27,-510)),0,4,31⟩
/-- Rotation entry 1325 in the panel certificates modulo 47. -/
noncomputable def e47x1325 : Entry := ⟨((470,-235,-470),(517,94,470),(-94,-658,235)),2,4,0⟩
/-- Rotation entry 1326 in the panel certificates modulo 47. -/
noncomputable def e47x1326 : Entry := ⟨((405,-510,-270),(90,-270,645),(570,405,90)),0,0,24⟩
/-- Rotation entry 1327 in the panel certificates modulo 47. -/
noncomputable def e47x1327 : Entry := ⟨((400,575,80),(-580,400,25),(25,80,-700)),4,0,16⟩
/-- Rotation entry 1328 in the panel certificates modulo 47. -/
noncomputable def e47x1328 : Entry := ⟨((400,80,575),(-580,25,400),(25,-700,80)),4,0,18⟩
/-- Rotation entry 1329 in the panel certificates modulo 47. -/
noncomputable def e47x1329 : Entry := ⟨((570,-90,-405),(-171,-678,-90),(378,-171,570)),0,1,3⟩
/-- Rotation entry 1330 in the panel certificates modulo 47. -/
noncomputable def e47x1330 : Entry := ⟨((90,-405,-570),(354,522,-315),(603,-246,270)),0,1,20⟩
/-- Rotation entry 1331 in the panel certificates modulo 47. -/
noncomputable def e47x1331 : Entry := ⟨((90,270,-645),(18,-651,-270),(699,-18,90)),0,1,21⟩
/-- Rotation entry 1332 in the panel certificates modulo 47. -/
noncomputable def e47x1332 : Entry := ⟨((570,-90,405),(-171,-678,90),(-378,171,570)),0,1,22⟩
/-- Rotation entry 1333 in the panel certificates modulo 47. -/
noncomputable def e47x1333 : Entry := ⟨((270,-315,570),(-603,-354,90),(246,-522,-405)),0,1,25⟩
/-- Rotation entry 1334 in the panel certificates modulo 47. -/
noncomputable def e47x1334 : Entry := ⟨((342,-594,-165),(-594,-267,-270),(165,270,-630)),0,1,26⟩
/-- Rotation entry 1335 in the panel certificates modulo 47. -/
noncomputable def e47x1335 : Entry := ⟨((315,570,270),(-486,27,510),(402,-414,405)),0,1,34⟩
/-- Rotation entry 1336 in the panel certificates modulo 47. -/
noncomputable def e47x1336 : Entry := ⟨((522,246,-405),(-315,-270,-570),(-354,603,-90)),0,1,37⟩
/-- Rotation entry 1337 in the panel certificates modulo 47. -/
noncomputable def e47x1337 : Entry := ⟨((570,405,-90),(-171,90,-678),(-378,570,171)),0,2,7⟩
/-- Rotation entry 1338 in the panel certificates modulo 47. -/
noncomputable def e47x1338 : Entry := ⟨((90,-570,-405),(354,-315,522),(603,270,-246)),0,2,14⟩
/-- Rotation entry 1339 in the panel certificates modulo 47. -/
noncomputable def e47x1339 : Entry := ⟨((342,-165,-594),(-594,-270,-267),(165,-630,270)),0,2,46⟩
/-- Rotation entry 1340 in the panel certificates modulo 47. -/
noncomputable def e47x1340 : Entry := ⟨((-25,-80,-700),(-580,400,-25),(400,575,-80)),3,0,19⟩
/-- Rotation entry 1341 in the panel certificates modulo 47. -/
noncomputable def e47x1341 : Entry := ⟨((580,-25,400),(25,-700,-80),(400,80,-575)),3,0,20⟩
/-- Rotation entry 1342 in the panel certificates modulo 47. -/
noncomputable def e47x1342 : Entry := ⟨((570,-90,-405),(270,603,246),(315,-354,522)),0,6,3⟩
/-- Rotation entry 1343 in the panel certificates modulo 47. -/
noncomputable def e47x1343 : Entry := ⟨((570,-270,-315),(-90,-603,354),(405,246,522)),0,6,38⟩
/-- Rotation entry 1344 in the panel certificates modulo 47. -/
noncomputable def e47x1344 : Entry := ⟨((-30,-315,-630),(-630,294,-117),(-315,-558,294)),0,6,41⟩
/-- Rotation entry 1345 in the panel certificates modulo 47. -/
noncomputable def e47x1345 : Entry := ⟨((392,-185,-556),(-569,-280,-308),(140,-620,305)),3,3,28⟩
/-- Rotation entry 1346 in the panel certificates modulo 47. -/
noncomputable def e47x1346 : Entry := ⟨((580,400,-25),(25,-80,-700),(400,-575,80)),2,0,14⟩
/-- Rotation entry 1347 in the panel certificates modulo 47. -/
noncomputable def e47x1347 : Entry := ⟨((570,-405,-90),(270,246,603),(315,522,-354)),0,5,21⟩
/-- Rotation entry 1348 in the panel certificates modulo 47. -/
noncomputable def e47x1348 : Entry := ⟨((570,-315,-270),(-90,354,-603),(405,522,246)),0,5,32⟩
/-- Rotation entry 1349 in the panel certificates modulo 47. -/
noncomputable def e47x1349 : Entry := ⟨((-30,-630,-315),(-630,-117,294),(-315,294,-558)),0,5,35⟩
/-- Rotation entry 1350 in the panel certificates modulo 47. -/
noncomputable def e47x1350 : Entry := ⟨((392,-556,-185),(-569,-308,-280),(140,305,-620)),2,4,45⟩
/-- Rotation entry 1351 in the panel certificates modulo 47. -/
noncomputable def e47x1351 : Entry := ⟨((-405,-510,-270),(-90,-270,645),(-570,405,90)),0,0,21⟩
/-- Rotation entry 1352 in the panel certificates modulo 47. -/
noncomputable def e47x1352 : Entry := ⟨((-400,80,575),(580,25,400),(-25,-700,80)),1,0,15⟩
/-- Rotation entry 1353 in the panel certificates modulo 47. -/
noncomputable def e47x1353 : Entry := ⟨((-400,575,80),(580,400,25),(-25,80,-700)),1,0,17⟩
/-- Rotation entry 1354 in the panel certificates modulo 47. -/
noncomputable def e47x1354 : Entry := ⟨((-570,405,-90),(171,90,-678),(378,570,171)),0,3,2⟩
/-- Rotation entry 1355 in the panel certificates modulo 47. -/
noncomputable def e47x1355 : Entry := ⟨((-90,-645,270),(-18,-270,-651),(-699,90,-18)),0,3,6⟩
/-- Rotation entry 1356 in the panel certificates modulo 47. -/
noncomputable def e47x1356 : Entry := ⟨((-90,-570,-405),(-354,-315,522),(-603,270,-246)),0,3,19⟩
/-- Rotation entry 1357 in the panel certificates modulo 47. -/
noncomputable def e47x1357 : Entry := ⟨((-570,-405,-90),(171,-90,-678),(-378,570,-171)),0,3,24⟩
/-- Rotation entry 1358 in the panel certificates modulo 47. -/
noncomputable def e47x1358 : Entry := ⟨((-522,-405,246),(315,-570,-270),(354,-90,603)),0,3,31⟩
/-- Rotation entry 1359 in the panel certificates modulo 47. -/
noncomputable def e47x1359 : Entry := ⟨((-270,570,-315),(603,90,-354),(-246,-405,-522)),0,3,45⟩
/-- Rotation entry 1360 in the panel certificates modulo 47. -/
noncomputable def e47x1360 : Entry := ⟨((-342,-165,-594),(594,-270,-267),(-165,-630,270)),0,3,47⟩
/-- Rotation entry 1361 in the panel certificates modulo 47. -/
noncomputable def e47x1361 : Entry := ⟨((-90,-405,-570),(-354,522,-315),(-603,-246,270)),0,4,13⟩
/-- Rotation entry 1362 in the panel certificates modulo 47. -/
noncomputable def e47x1362 : Entry := ⟨((-570,-90,405),(171,-678,90),(378,171,570)),0,4,23⟩
/-- Rotation entry 1363 in the panel certificates modulo 47. -/
noncomputable def e47x1363 : Entry := ⟨((-342,-594,-165),(594,-267,-270),(-165,270,-630)),0,4,27⟩
/-- Rotation entry 1364 in the panel certificates modulo 47. -/
noncomputable def e47x1364 : Entry := ⟨((-580,-25,400),(-25,-700,-80),(-400,80,-575)),2,0,13⟩
/-- Rotation entry 1365 in the panel certificates modulo 47. -/
noncomputable def e47x1365 : Entry := ⟨((25,-80,-700),(580,400,-25),(-400,575,-80)),2,0,14⟩
/-- Rotation entry 1366 in the panel certificates modulo 47. -/
noncomputable def e47x1366 : Entry := ⟨((-570,-90,-405),(-270,603,246),(-315,-354,522)),0,6,6⟩
/-- Rotation entry 1367 in the panel certificates modulo 47. -/
noncomputable def e47x1367 : Entry := ⟨((30,-315,-630),(630,294,-117),(-315,558,-294)),0,6,40⟩
/-- Rotation entry 1368 in the panel certificates modulo 47. -/
noncomputable def e47x1368 : Entry := ⟨((-570,-270,-315),(90,-603,354),(-405,246,522)),0,6,43⟩
/-- Rotation entry 1369 in the panel certificates modulo 47. -/
noncomputable def e47x1369 : Entry := ⟨((-392,-185,-556),(569,-280,-308),(-140,-620,305)),2,2,25⟩
/-- Rotation entry 1370 in the panel certificates modulo 47. -/
noncomputable def e47x1370 : Entry := ⟨((-580,400,-25),(-25,-80,-700),(-400,-575,80)),3,0,19⟩
/-- Rotation entry 1371 in the panel certificates modulo 47. -/
noncomputable def e47x1371 : Entry := ⟨((-570,-405,-90),(-270,246,603),(-315,522,-354)),0,5,24⟩
/-- Rotation entry 1372 in the panel certificates modulo 47. -/
noncomputable def e47x1372 : Entry := ⟨((30,-630,-315),(630,-117,294),(-315,-294,558)),0,5,30⟩
/-- Rotation entry 1373 in the panel certificates modulo 47. -/
noncomputable def e47x1373 : Entry := ⟨((-570,-315,-270),(90,354,-603),(-405,522,246)),0,5,33⟩
/-- Rotation entry 1374 in the panel certificates modulo 47. -/
noncomputable def e47x1374 : Entry := ⟨((-392,-556,-185),(569,-308,-280),(-140,305,-620)),3,1,48⟩
/-- Rotation entry 1375 in the panel certificates modulo 47. -/
noncomputable def e47x1375 : Entry := ⟨((-90,645,-270),(-405,-270,-510),(570,-90,-405)),0,0,3⟩
/-- Rotation entry 1376 in the panel certificates modulo 47. -/
noncomputable def e47x1376 : Entry := ⟨((25,580,400),(-80,400,-575),(700,25,-80)),1,0,4⟩
/-- Rotation entry 1377 in the panel certificates modulo 47. -/
noncomputable def e47x1377 : Entry := ⟨((160,295,620),(-680,-20,185),(-95,640,-280)),2,0,42⟩
/-- Rotation entry 1378 in the panel certificates modulo 47. -/
noncomputable def e47x1378 : Entry := ⟨((342,-165,594),(165,-630,-270),(594,270,-267)),0,3,28⟩
/-- Rotation entry 1379 in the panel certificates modulo 47. -/
noncomputable def e47x1379 : Entry := ⟨((294,-315,558),(630,30,-315),(117,630,294)),0,3,46⟩
/-- Rotation entry 1380 in the panel certificates modulo 47. -/
noncomputable def e47x1380 : Entry := ⟨((570,-90,405),(-270,-603,246),(315,-354,-522)),0,5,22⟩
/-- Rotation entry 1381 in the panel certificates modulo 47. -/
noncomputable def e47x1381 : Entry := ⟨((570,405,-90),(-270,246,-603),(315,-522,-354)),0,6,7⟩
/-- Rotation entry 1382 in the panel certificates modulo 47. -/
noncomputable def e47x1382 : Entry := ⟨((20,260,655),(-620,-305,140),(-335,580,-220)),2,0,34⟩
/-- Rotation entry 1383 in the panel certificates modulo 47. -/
noncomputable def e47x1383 : Entry := ⟨((220,505,-440),(665,-220,80),(80,440,545)),1,0,33⟩
/-- Rotation entry 1384 in the panel certificates modulo 47. -/
noncomputable def e47x1384 : Entry := ⟨((-400,200,545),(-500,-455,-200),(-295,500,-400)),1,0,48⟩
/-- Rotation entry 1385 in the panel certificates modulo 47. -/
noncomputable def e47x1385 : Entry := ⟨((-295,500,400),(400,-200,545),(-500,-455,200)),2,0,26⟩
/-- Rotation entry 1386 in the panel certificates modulo 47. -/
noncomputable def e47x1386 : Entry := ⟨((-220,440,505),(665,80,220),(80,545,-440)),2,0,29⟩
/-- Rotation entry 1387 in the panel certificates modulo 47. -/
noncomputable def e47x1387 : Entry := ⟨((305,620,-140),(580,-335,-220),(260,20,655)),2,0,33⟩
/-- Rotation entry 1388 in the panel certificates modulo 47. -/
noncomputable def e47x1388 : Entry := ⟨((570,270,-315),(-414,405,-402),(27,510,486)),0,2,29⟩
/-- Rotation entry 1389 in the panel certificates modulo 47. -/
noncomputable def e47x1389 : Entry := ⟨((-354,-90,603),(522,-405,246),(315,570,270)),0,2,34⟩
/-- Rotation entry 1390 in the panel certificates modulo 47. -/
noncomputable def e47x1390 : Entry := ⟨((-185,556,-392),(280,-308,-569),(-620,-305,-140)),1,5,40⟩
/-- Rotation entry 1391 in the panel certificates modulo 47. -/
noncomputable def e47x1391 : Entry := ⟨((-647,280,-4),(-200,-455,500),(196,460,497)),2,3,41⟩
/-- Rotation entry 1392 in the panel certificates modulo 47. -/
noncomputable def e47x1392 : Entry := ⟨((295,500,400),(-400,-200,545),(500,-455,200)),3,0,27⟩
/-- Rotation entry 1393 in the panel certificates modulo 47. -/
noncomputable def e47x1393 : Entry := ⟨((-305,620,-140),(-580,-335,-220),(-260,20,655)),3,0,32⟩
/-- Rotation entry 1394 in the panel certificates modulo 47. -/
noncomputable def e47x1394 : Entry := ⟨((220,440,505),(-665,80,220),(-80,545,-440)),3,0,36⟩
/-- Rotation entry 1395 in the panel certificates modulo 47. -/
noncomputable def e47x1395 : Entry := ⟨((-220,505,-440),(-665,-220,80),(-80,440,545)),4,0,32⟩
/-- Rotation entry 1396 in the panel certificates modulo 47. -/
noncomputable def e47x1396 : Entry := ⟨((400,200,545),(500,-455,-200),(295,500,-400)),4,0,45⟩
/-- Rotation entry 1397 in the panel certificates modulo 47. -/
noncomputable def e47x1397 : Entry := ⟨((354,-90,603),(-522,-405,246),(-315,570,270)),0,3,31⟩
/-- Rotation entry 1398 in the panel certificates modulo 47. -/
noncomputable def e47x1398 : Entry := ⟨((-570,270,-315),(414,405,-402),(-27,510,486)),0,3,36⟩
/-- Rotation entry 1399 in the panel certificates modulo 47. -/
noncomputable def e47x1399 : Entry := ⟨((647,280,-4),(200,-455,500),(-196,460,497)),3,2,40⟩
/-- Rotation entry 1400 in the panel certificates modulo 47. -/
noncomputable def e47x1400 : Entry := ⟨((185,556,-392),(-280,-308,-569),(620,-305,-140)),4,5,41⟩
/-- Rotation entry 1401 in the panel certificates modulo 47. -/
noncomputable def e47x1401 : Entry := ⟨((-20,260,655),(620,-305,140),(335,580,-220)),3,0,31⟩
/-- Rotation entry 1402 in the panel certificates modulo 47. -/
noncomputable def e47x1402 : Entry := ⟨((90,645,-270),(405,-270,-510),(-570,-90,-405)),0,0,6⟩
/-- Rotation entry 1403 in the panel certificates modulo 47. -/
noncomputable def e47x1403 : Entry := ⟨((-160,295,620),(680,-20,185),(95,640,-280)),3,0,39⟩
/-- Rotation entry 1404 in the panel certificates modulo 47. -/
noncomputable def e47x1404 : Entry := ⟨((-25,580,400),(80,400,-575),(-700,25,-80)),4,0,5⟩
/-- Rotation entry 1405 in the panel certificates modulo 47. -/
noncomputable def e47x1405 : Entry := ⟨((-342,-165,594),(-165,-630,-270),(-594,270,-267)),0,2,25⟩
/-- Rotation entry 1406 in the panel certificates modulo 47. -/
noncomputable def e47x1406 : Entry := ⟨((-294,-315,558),(-630,30,-315),(-117,630,294)),0,2,47⟩
/-- Rotation entry 1407 in the panel certificates modulo 47. -/
noncomputable def e47x1407 : Entry := ⟨((-570,-90,405),(270,-603,246),(-315,-354,-522)),0,5,23⟩
/-- Rotation entry 1408 in the panel certificates modulo 47. -/
noncomputable def e47x1408 : Entry := ⟨((-570,405,-90),(270,246,-603),(-315,-522,-354)),0,6,2⟩
/-- Rotation entry 1409 in the panel certificates modulo 47. -/
noncomputable def e47x1409 : Entry := ⟨((-235,-470,470),(-658,94,-235),(94,-517,-470)),3,4,0⟩
/-- Rotation entry 1410 in the panel certificates modulo 47. -/
noncomputable def e47x1410 : Entry := ⟨((-20,-335,620),(-655,-220,-140),(260,-580,-305)),2,0,11⟩
/-- Rotation entry 1411 in the panel certificates modulo 47. -/
noncomputable def e47x1411 : Entry := ⟨((414,27,570),(-405,510,270),(-402,-486,315)),0,1,24⟩
/-- Rotation entry 1412 in the panel certificates modulo 47. -/
noncomputable def e47x1412 : Entry := ⟨((270,-315,570),(603,354,-90),(246,-522,-405)),0,1,25⟩
/-- Rotation entry 1413 in the panel certificates modulo 47. -/
noncomputable def e47x1413 : Entry := ⟨((693,-126,-30),(30,315,-630),(126,618,315)),0,1,31⟩
/-- Rotation entry 1414 in the panel certificates modulo 47. -/
noncomputable def e47x1414 : Entry := ⟨((486,-27,510),(315,570,-270),(402,-414,-405)),0,1,40⟩
/-- Rotation entry 1415 in the panel certificates modulo 47. -/
noncomputable def e47x1415 : Entry := ⟨((117,-294,630),(-630,-315,-30),(294,-558,-315)),0,1,45⟩
/-- Rotation entry 1416 in the panel certificates modulo 47. -/
noncomputable def e47x1416 : Entry := ⟨((584,-88,385),(385,280,-520),(88,-641,-280)),2,1,5⟩
/-- Rotation entry 1417 in the panel certificates modulo 47. -/
noncomputable def e47x1417 : Entry := ⟨((200,-400,-545),(64,577,-400),(673,64,200)),2,1,43⟩
/-- Rotation entry 1418 in the panel certificates modulo 47. -/
noncomputable def e47x1418 : Entry := ⟨((161,-520,448),(-248,385,536),(-640,-280,-95)),2,2,37⟩
/-- Rotation entry 1419 in the panel certificates modulo 47. -/
noncomputable def e47x1419 : Entry := ⟨((235,-470,470),(658,94,-235),(-94,-517,-470)),2,1,0⟩
/-- Rotation entry 1420 in the panel certificates modulo 47. -/
noncomputable def e47x1420 : Entry := ⟨((20,-335,620),(655,-220,-140),(-260,-580,-305)),3,0,10⟩
/-- Rotation entry 1421 in the panel certificates modulo 47. -/
noncomputable def e47x1421 : Entry := ⟨((-666,-165,-162),(90,270,-645),(213,-630,-234)),0,3,21⟩
/-- Rotation entry 1422 in the panel certificates modulo 47. -/
noncomputable def e47x1422 : Entry := ⟨((-693,-126,-30),(-30,315,-630),(-126,618,315)),0,4,34⟩
/-- Rotation entry 1423 in the panel certificates modulo 47. -/
noncomputable def e47x1423 : Entry := ⟨((-117,-294,630),(630,-315,-30),(-294,-558,-315)),0,4,48⟩
/-- Rotation entry 1424 in the panel certificates modulo 47. -/
noncomputable def e47x1424 : Entry := ⟨((-536,95,448),(385,-280,520),(-248,-640,-161)),3,3,4⟩
/-- Rotation entry 1425 in the panel certificates modulo 47. -/
noncomputable def e47x1425 : Entry := ⟨((-161,-520,448),(248,385,536),(640,-280,-95)),3,3,44⟩
/-- Rotation entry 1426 in the panel certificates modulo 47. -/
noncomputable def e47x1426 : Entry := ⟨((-200,-400,-545),(-64,577,-400),(-673,64,200)),3,4,38⟩
/-- Rotation entry 1427 in the panel certificates modulo 47. -/
noncomputable def e47x1427 : Entry := ⟨((160,620,295),(-680,185,-20),(-95,-280,640)),3,0,29⟩
/-- Rotation entry 1428 in the panel certificates modulo 47. -/
noncomputable def e47x1428 : Entry := ⟨((342,594,-165),(165,-270,-630),(594,-267,270)),0,4,45⟩
/-- Rotation entry 1429 in the panel certificates modulo 47. -/
noncomputable def e47x1429 : Entry := ⟨((165,666,-162),(630,-213,-234),(270,90,645)),0,5,8⟩
/-- Rotation entry 1430 in the panel certificates modulo 47. -/
noncomputable def e47x1430 : Entry := ⟨((-400,545,200),(-500,-200,-455),(-295,-400,500)),1,0,25⟩
/-- Rotation entry 1431 in the panel certificates modulo 47. -/
noncomputable def e47x1431 : Entry := ⟨((220,-440,505),(665,80,-220),(80,545,440)),1,0,43⟩
/-- Rotation entry 1432 in the panel certificates modulo 47. -/
noncomputable def e47x1432 : Entry := ⟨((-220,505,440),(665,220,80),(80,-440,545)),3,0,42⟩
/-- Rotation entry 1433 in the panel certificates modulo 47. -/
noncomputable def e47x1433 : Entry := ⟨((305,-140,620),(580,-220,-335),(260,655,20)),3,0,43⟩
/-- Rotation entry 1434 in the panel certificates modulo 47. -/
noncomputable def e47x1434 : Entry := ⟨((-295,400,500),(400,545,-200),(-500,200,-455)),3,0,46⟩
/-- Rotation entry 1435 in the panel certificates modulo 47. -/
noncomputable def e47x1435 : Entry := ⟨((522,246,405),(354,-603,-90),(315,270,-570)),0,1,35⟩
/-- Rotation entry 1436 in the panel certificates modulo 47. -/
noncomputable def e47x1436 : Entry := ⟨((-354,603,-90),(522,246,-405),(315,270,570)),0,1,37⟩
/-- Rotation entry 1437 in the panel certificates modulo 47. -/
noncomputable def e47x1437 : Entry := ⟨((570,-315,270),(-414,-402,405),(27,486,510)),0,1,42⟩
/-- Rotation entry 1438 in the panel certificates modulo 47. -/
noncomputable def e47x1438 : Entry := ⟨((-185,-392,556),(280,-569,-308),(-620,-140,-305)),1,6,30⟩
/-- Rotation entry 1439 in the panel certificates modulo 47. -/
noncomputable def e47x1439 : Entry := ⟨((536,127,440),(400,200,-545),(-223,664,80)),3,4,27⟩
/-- Rotation entry 1440 in the panel certificates modulo 47. -/
noncomputable def e47x1440 : Entry := ⟨((-305,-140,620),(-580,-220,-335),(-260,655,20)),2,0,38⟩
/-- Rotation entry 1441 in the panel certificates modulo 47. -/
noncomputable def e47x1441 : Entry := ⟨((220,505,440),(-665,220,80),(-80,-440,545)),2,0,39⟩
/-- Rotation entry 1442 in the panel certificates modulo 47. -/
noncomputable def e47x1442 : Entry := ⟨((295,400,500),(-400,545,-200),(500,200,-455)),2,0,47⟩
/-- Rotation entry 1443 in the panel certificates modulo 47. -/
noncomputable def e47x1443 : Entry := ⟨((400,545,200),(500,-200,-455),(295,-400,500)),4,0,28⟩
/-- Rotation entry 1444 in the panel certificates modulo 47. -/
noncomputable def e47x1444 : Entry := ⟨((-220,-440,505),(-665,80,-220),(-80,545,440)),4,0,38⟩
/-- Rotation entry 1445 in the panel certificates modulo 47. -/
noncomputable def e47x1445 : Entry := ⟨((-522,246,405),(-354,-603,-90),(-315,270,-570)),0,4,30⟩
/-- Rotation entry 1446 in the panel certificates modulo 47. -/
noncomputable def e47x1446 : Entry := ⟨((-570,-315,270),(414,-402,405),(-27,486,510)),0,4,39⟩
/-- Rotation entry 1447 in the panel certificates modulo 47. -/
noncomputable def e47x1447 : Entry := ⟨((354,603,-90),(-522,246,-405),(-315,270,570)),0,4,44⟩
/-- Rotation entry 1448 in the panel certificates modulo 47. -/
noncomputable def e47x1448 : Entry := ⟨((-536,127,440),(-400,200,-545),(223,664,80)),2,1,26⟩
/-- Rotation entry 1449 in the panel certificates modulo 47. -/
noncomputable def e47x1449 : Entry := ⟨((185,-392,556),(-280,-569,-308),(620,-140,-305)),4,6,35⟩
/-- Rotation entry 1450 in the panel certificates modulo 47. -/
noncomputable def e47x1450 : Entry := ⟨((-160,620,295),(680,185,-20),(95,-280,640)),2,0,36⟩
/-- Rotation entry 1451 in the panel certificates modulo 47. -/
noncomputable def e47x1451 : Entry := ⟨((-342,594,-165),(-165,-270,-630),(-594,-267,270)),0,1,48⟩
/-- Rotation entry 1452 in the panel certificates modulo 47. -/
noncomputable def e47x1452 : Entry := ⟨((-165,666,-162),(-630,-213,-234),(-270,90,645)),0,5,1⟩
/-- Rotation entry 1453 in the panel certificates modulo 47. -/
noncomputable def e47x1453 : Entry := ⟨((-235,470,-470),(-658,-235,94),(94,-470,-517)),2,3,0⟩
/-- Rotation entry 1454 in the panel certificates modulo 47. -/
noncomputable def e47x1454 : Entry := ⟨((-20,620,-335),(-655,-140,-220),(260,-305,-580)),3,0,8⟩
/-- Rotation entry 1455 in the panel certificates modulo 47. -/
noncomputable def e47x1455 : Entry := ⟨((666,-162,-165),(-90,-645,270),(-213,-234,-630)),0,1,6⟩
/-- Rotation entry 1456 in the panel certificates modulo 47. -/
noncomputable def e47x1456 : Entry := ⟨((117,630,-294),(-630,-30,-315),(294,-315,-558)),0,2,28⟩
/-- Rotation entry 1457 in the panel certificates modulo 47. -/
noncomputable def e47x1457 : Entry := ⟨((693,-30,-126),(30,-630,315),(126,315,618)),0,2,44⟩
/-- Rotation entry 1458 in the panel certificates modulo 47. -/
noncomputable def e47x1458 : Entry := ⟨((536,448,95),(-385,520,-280),(248,-161,-640)),3,1,12⟩
/-- Rotation entry 1459 in the panel certificates modulo 47. -/
noncomputable def e47x1459 : Entry := ⟨((161,448,-520),(-248,536,385),(-640,-95,-280)),3,1,34⟩
/-- Rotation entry 1460 in the panel certificates modulo 47. -/
noncomputable def e47x1460 : Entry := ⟨((200,-545,-400),(64,-400,577),(673,200,64)),3,2,33⟩
/-- Rotation entry 1461 in the panel certificates modulo 47. -/
noncomputable def e47x1461 : Entry := ⟨((235,470,-470),(658,-235,94),(-94,-470,-517)),3,2,0⟩
/-- Rotation entry 1462 in the panel certificates modulo 47. -/
noncomputable def e47x1462 : Entry := ⟨((20,620,-335),(655,-140,-220),(-260,-305,-580)),2,0,1⟩
/-- Rotation entry 1463 in the panel certificates modulo 47. -/
noncomputable def e47x1463 : Entry := ⟨((-414,570,27),(405,270,510),(402,315,-486)),0,3,3⟩
/-- Rotation entry 1464 in the panel certificates modulo 47. -/
noncomputable def e47x1464 : Entry := ⟨((-117,630,-294),(630,-30,-315),(-294,-315,-558)),0,3,25⟩
/-- Rotation entry 1465 in the panel certificates modulo 47. -/
noncomputable def e47x1465 : Entry := ⟨((-486,510,-27),(-315,-270,570),(-402,-405,-414)),0,3,35⟩
/-- Rotation entry 1466 in the panel certificates modulo 47. -/
noncomputable def e47x1466 : Entry := ⟨((-693,-30,-126),(-30,-630,315),(-126,315,618)),0,3,37⟩
/-- Rotation entry 1467 in the panel certificates modulo 47. -/
noncomputable def e47x1467 : Entry := ⟨((-584,385,-88),(-385,-520,280),(-88,-280,-641)),2,3,9⟩
/-- Rotation entry 1468 in the panel certificates modulo 47. -/
noncomputable def e47x1468 : Entry := ⟨((-200,-545,-400),(-64,-400,577),(-673,200,64)),2,3,32⟩
/-- Rotation entry 1469 in the panel certificates modulo 47. -/
noncomputable def e47x1469 : Entry := ⟨((-161,448,-520),(248,536,385),(640,-95,-280)),2,4,31⟩
/-- Rotation entry 1470 in the panel certificates modulo 47. -/
noncomputable def e47x1470 : Entry := ⟨((705,0,0),(0,0,-705),(0,-705,0)),0,0,0⟩
/-- Rotation entry 1471 in the panel certificates modulo 47. -/
noncomputable def e47x1471 : Entry := ⟨((470,470,-235),(235,-470,-470),(470,-235,470)),1,0,0⟩
/-- Rotation entry 1472 in the panel certificates modulo 47. -/
noncomputable def e47x1472 : Entry := ⟨((235,-470,470),(-470,235,470),(470,470,235)),2,0,0⟩
/-- Rotation entry 1473 in the panel certificates modulo 47. -/
noncomputable def e47x1473 : Entry := ⟨((564,-423,0),(0,0,705),(-423,-564,0)),0,1,0⟩
/-- Rotation entry 1474 in the panel certificates modulo 47. -/
noncomputable def e47x1474 : Entry := ⟨((423,0,564),(0,705,0),(564,0,-423)),0,2,0⟩
/-- Rotation entry 1475 in the panel certificates modulo 47. -/
noncomputable def e47x1475 : Entry := ⟨((564,0,423),(-423,0,564),(0,-705,0)),0,3,0⟩
/-- Rotation entry 1476 in the panel certificates modulo 47. -/
noncomputable def e47x1476 : Entry := ⟨((423,-564,0),(-564,-423,0),(0,0,705)),0,4,0⟩
/-- Rotation entry 1477 in the panel certificates modulo 47. -/
noncomputable def e47x1477 : Entry := ⟨((0,-423,-564),(0,564,-423),(705,0,0)),0,5,0⟩
/-- Rotation entry 1478 in the panel certificates modulo 47. -/
noncomputable def e47x1478 : Entry := ⟨((470,-470,235),(-235,94,658),(470,517,94)),4,6,0⟩
/-- Rotation entry 1479 in the panel certificates modulo 47. -/
noncomputable def e47x1479 : Entry := ⟨((510,-405,270),(-405,-570,-90),(-270,90,645)),0,0,1⟩
/-- Rotation entry 1480 in the panel certificates modulo 47. -/
noncomputable def e47x1480 : Entry := ⟨((570,-405,90),(90,270,645),(405,510,-270)),0,0,2⟩
/-- Rotation entry 1481 in the panel certificates modulo 47. -/
noncomputable def e47x1481 : Entry := ⟨((510,270,405),(-270,645,-90),(405,90,-570)),0,0,4⟩
/-- Rotation entry 1482 in the panel certificates modulo 47. -/
noncomputable def e47x1482 : Entry := ⟨((405,-90,570),(-510,270,405),(-270,-645,90)),0,0,5⟩
/-- Rotation entry 1483 in the panel certificates modulo 47. -/
noncomputable def e47x1483 : Entry := ⟨((570,90,405),(90,645,-270),(-405,270,510)),0,0,6⟩
/-- Rotation entry 1484 in the panel certificates modulo 47. -/
noncomputable def e47x1484 : Entry := ⟨((405,-510,270),(-90,270,645),(-570,-405,90)),0,0,7⟩
/-- Rotation entry 1485 in the panel certificates modulo 47. -/
noncomputable def e47x1485 : Entry := ⟨((405,-570,90),(-510,-405,-270),(270,90,-645)),0,0,9⟩
/-- Rotation entry 1486 in the panel certificates modulo 47. -/
noncomputable def e47x1486 : Entry := ⟨((510,270,-405),(-405,-90,-570),(270,-645,-90)),0,0,10⟩
/-- Rotation entry 1487 in the panel certificates modulo 47. -/
noncomputable def e47x1487 : Entry := ⟨((405,-90,-570),(270,645,90),(510,-270,405)),0,0,11⟩
/-- Rotation entry 1488 in the panel certificates modulo 47. -/
noncomputable def e47x1488 : Entry := ⟨((645,-90,270),(-270,-405,510),(-90,570,405)),0,0,14⟩
/-- Rotation entry 1489 in the panel certificates modulo 47. -/
noncomputable def e47x1489 : Entry := ⟨((645,90,270),(-270,405,510),(90,570,-405)),0,0,16⟩
/-- Rotation entry 1490 in the panel certificates modulo 47. -/
noncomputable def e47x1490 : Entry := ⟨((270,-510,-405),(-90,405,-570),(645,270,90)),0,0,18⟩
/-- Rotation entry 1491 in the panel certificates modulo 47. -/
noncomputable def e47x1491 : Entry := ⟨((645,90,-270),(-90,-570,-405),(-270,405,-510)),0,0,19⟩
/-- Rotation entry 1492 in the panel certificates modulo 47. -/
noncomputable def e47x1492 : Entry := ⟨((645,270,-90),(-90,405,570),(270,-510,405)),0,0,20⟩
/-- Rotation entry 1493 in the panel certificates modulo 47. -/
noncomputable def e47x1493 : Entry := ⟨((570,-405,-90),(-405,-510,-270),(90,270,-645)),0,0,21⟩
/-- Rotation entry 1494 in the panel certificates modulo 47. -/
noncomputable def e47x1494 : Entry := ⟨((405,270,-510),(-90,645,270),(570,-90,405)),0,0,22⟩
/-- Rotation entry 1495 in the panel certificates modulo 47. -/
noncomputable def e47x1495 : Entry := ⟨((570,90,-405),(-405,270,-510),(-90,-645,-270)),0,0,23⟩
/-- Rotation entry 1496 in the panel certificates modulo 47. -/
noncomputable def e47x1496 : Entry := ⟨((405,-510,-270),(-570,-405,-90),(-90,270,-645)),0,0,24⟩
/-- Rotation entry 1497 in the panel certificates modulo 47. -/
noncomputable def e47x1497 : Entry := ⟨((630,-30,-315),(-270,315,-570),(-165,-630,-270)),0,0,25⟩
/-- Rotation entry 1498 in the panel certificates modulo 47. -/
noncomputable def e47x1498 : Entry := ⟨((270,570,315),(-165,-270,630),(630,-315,30)),0,0,26⟩
/-- Rotation entry 1499 in the panel certificates modulo 47. -/
noncomputable def e47x1499 : Entry := ⟨((270,-570,-315),(-630,-315,30),(-165,270,-630)),0,0,27⟩
/-- Rotation entry 1500 in the panel certificates modulo 47. -/
noncomputable def e47x1500 : Entry := ⟨((165,-630,-270),(-270,-315,570),(630,30,315)),0,0,28⟩
/-- Rotation entry 1501 in the panel certificates modulo 47. -/
noncomputable def e47x1501 : Entry := ⟨((570,270,-315),(-270,-165,-630),(315,-630,30)),0,0,29⟩
/-- Rotation entry 1502 in the panel certificates modulo 47. -/
noncomputable def e47x1502 : Entry := ⟨((315,-270,570),(-630,-165,270),(30,-630,-315)),0,0,30⟩
/-- Rotation entry 1503 in the panel certificates modulo 47. -/
noncomputable def e47x1503 : Entry := ⟨((270,-630,165),(-570,-315,-270),(315,-30,-630)),0,0,33⟩
/-- Rotation entry 1504 in the panel certificates modulo 47. -/
noncomputable def e47x1504 : Entry := ⟨((630,-270,-165),(-315,-570,-270),(30,-315,630)),0,0,34⟩
/-- Rotation entry 1505 in the panel certificates modulo 47. -/
noncomputable def e47x1505 : Entry := ⟨((315,630,-30),(270,-165,-630),(570,-270,315)),0,0,36⟩
/-- Rotation entry 1506 in the panel certificates modulo 47. -/
noncomputable def e47x1506 : Entry := ⟨((315,270,570),(30,630,-315),(630,-165,-270)),0,0,37⟩
/-- Rotation entry 1507 in the panel certificates modulo 47. -/
noncomputable def e47x1507 : Entry := ⟨((270,-165,630),(315,630,30),(570,-270,-315)),0,0,38⟩
/-- Rotation entry 1508 in the panel certificates modulo 47. -/
noncomputable def e47x1508 : Entry := ⟨((-30,-315,-630),(-315,570,-270),(630,270,-165)),0,0,41⟩
/-- Rotation entry 1509 in the panel certificates modulo 47. -/
noncomputable def e47x1509 : Entry := ⟨((570,-315,270),(-315,-30,630),(-270,-630,-165)),0,0,42⟩
/-- Rotation entry 1510 in the panel certificates modulo 47. -/
noncomputable def e47x1510 : Entry := ⟨((315,-630,-30),(-270,-165,630),(-570,-270,-315)),0,0,43⟩
/-- Rotation entry 1511 in the panel certificates modulo 47. -/
noncomputable def e47x1511 : Entry := ⟨((630,165,270),(-30,630,-315),(-315,270,570)),0,0,44⟩
/-- Rotation entry 1512 in the panel certificates modulo 47. -/
noncomputable def e47x1512 : Entry := ⟨((165,-630,270),(270,315,570),(630,30,-315)),0,0,46⟩
/-- Rotation entry 1513 in the panel certificates modulo 47. -/
noncomputable def e47x1513 : Entry := ⟨((630,-30,315),(165,630,-270),(-270,315,570)),0,0,47⟩
/-- Rotation entry 1514 in the panel certificates modulo 47. -/
noncomputable def e47x1514 : Entry := ⟨((140,-455,-520),(-455,-460,280),(520,-280,385)),3,0,3⟩
/-- Rotation entry 1515 in the panel certificates modulo 47. -/
noncomputable def e47x1515 : Entry := ⟨((655,140,220),(-260,305,580),(-20,620,-335)),3,0,8⟩
/-- Rotation entry 1516 in the panel certificates modulo 47. -/
noncomputable def e47x1516 : Entry := ⟨((385,-520,280),(280,455,460),(520,140,-455)),3,0,12⟩
/-- Rotation entry 1517 in the panel certificates modulo 47. -/
noncomputable def e47x1517 : Entry := ⟨((280,-385,520),(-455,-520,-140),(460,-280,-455)),3,0,13⟩
/-- Rotation entry 1518 in the panel certificates modulo 47. -/
noncomputable def e47x1518 : Entry := ⟨((220,-655,-140),(-335,20,-620),(580,260,-305)),3,0,15⟩
/-- Rotation entry 1519 in the panel certificates modulo 47. -/
noncomputable def e47x1519 : Entry := ⟨((95,-680,-160),(-640,-20,-295),(280,185,-620)),3,0,17⟩
/-- Rotation entry 1520 in the panel certificates modulo 47. -/
noncomputable def e47x1520 : Entry := ⟨((580,335,220),(-305,620,-140),(-260,20,655)),3,0,32⟩
/-- Rotation entry 1521 in the panel certificates modulo 47. -/
noncomputable def e47x1521 : Entry := ⟨((200,-500,455),(-545,-400,-200),(400,-295,-500)),3,0,35⟩
/-- Rotation entry 1522 in the panel certificates modulo 47. -/
noncomputable def e47x1522 : Entry := ⟨((440,220,-505),(80,-665,-220),(545,-80,440)),3,0,45⟩
/-- Rotation entry 1523 in the panel certificates modulo 47. -/
noncomputable def e47x1523 : Entry := ⟨((630,270,165),(165,-594,342),(270,-267,-594)),0,6,31⟩
/-- Rotation entry 1524 in the panel certificates modulo 47. -/
noncomputable def e47x1524 : Entry := ⟨((570,315,-270),(90,354,603),(405,-522,246)),0,6,39⟩
/-- Rotation entry 1525 in the panel certificates modulo 47. -/
noncomputable def e47x1525 : Entry := ⟨((220,-580,-335),(-440,-391,388),(505,-88,484)),3,6,48⟩
/-- Rotation entry 1526 in the panel certificates modulo 47. -/
noncomputable def e47x1526 : Entry := ⟨((0,-705,0),(-705,0,0),(0,0,-705)),0,0,0⟩
/-- Rotation entry 1527 in the panel certificates modulo 47. -/
noncomputable def e47x1527 : Entry := ⟨((470,470,-235),(-235,470,470),(470,-235,470)),1,0,0⟩
/-- Rotation entry 1528 in the panel certificates modulo 47. -/
noncomputable def e47x1528 : Entry := ⟨((235,658,-94),(-470,235,470),(470,-94,517)),2,6,0⟩
/-- Rotation entry 1529 in the panel certificates modulo 47. -/
noncomputable def e47x1529 : Entry := ⟨((470,94,-517),(235,-658,94),(-470,-235,-470)),3,6,0⟩
/-- Rotation entry 1530 in the panel certificates modulo 47. -/
noncomputable def e47x1530 : Entry := ⟨((0,423,-564),(-705,0,0),(0,-564,-423)),0,6,0⟩
/-- Rotation entry 1531 in the panel certificates modulo 47. -/
noncomputable def e47x1531 : Entry := ⟨((270,510,-405),(-645,270,-90),(90,405,570)),0,0,13⟩
/-- Rotation entry 1532 in the panel certificates modulo 47. -/
noncomputable def e47x1532 : Entry := ⟨((645,-90,-270),(270,405,510),(90,-570,405)),0,0,17⟩
/-- Rotation entry 1533 in the panel certificates modulo 47. -/
noncomputable def e47x1533 : Entry := ⟨((-165,-630,-270),(-270,315,-570),(630,-30,-315)),0,0,25⟩
/-- Rotation entry 1534 in the panel certificates modulo 47. -/
noncomputable def e47x1534 : Entry := ⟨((270,-630,-165),(-315,30,-630),(-570,-315,270)),0,0,39⟩
/-- Rotation entry 1535 in the panel certificates modulo 47. -/
noncomputable def e47x1535 : Entry := ⟨((295,-640,-20),(160,95,-680),(620,280,185)),3,0,5⟩
/-- Rotation entry 1536 in the panel certificates modulo 47. -/
noncomputable def e47x1536 : Entry := ⟨((80,-665,-220),(440,220,-505),(545,-80,440)),3,0,45⟩
/-- Rotation entry 1537 in the panel certificates modulo 47. -/
noncomputable def e47x1537 : Entry := ⟨((315,354,-522),(-270,603,246),(-570,-90,-405)),0,6,6⟩
/-- Rotation entry 1538 in the panel certificates modulo 47. -/
noncomputable def e47x1538 : Entry := ⟨((94,-470,-517),(-658,-235,94),(235,-470,470)),2,3,0⟩
/-- Rotation entry 1539 in the panel certificates modulo 47. -/
noncomputable def e47x1539 : Entry := ⟨((270,-90,-645),(-510,405,-270),(405,570,90)),0,0,1⟩
/-- Rotation entry 1540 in the panel certificates modulo 47. -/
noncomputable def e47x1540 : Entry := ⟨((-405,-270,-510),(90,-645,270),(570,-90,-405)),0,0,3⟩
/-- Rotation entry 1541 in the panel certificates modulo 47. -/
noncomputable def e47x1541 : Entry := ⟨((510,-270,-405),(405,-90,570),(270,645,-90)),0,0,5⟩
/-- Rotation entry 1542 in the panel certificates modulo 47. -/
noncomputable def e47x1542 : Entry := ⟨((90,645,-270),(570,90,405),(405,-270,-510)),0,0,6⟩
/-- Rotation entry 1543 in the panel certificates modulo 47. -/
noncomputable def e47x1543 : Entry := ⟨((-270,-90,-645),(-510,-405,270),(405,-570,-90)),0,0,8⟩
/-- Rotation entry 1544 in the panel certificates modulo 47. -/
noncomputable def e47x1544 : Entry := ⟨((90,405,-570),(-645,270,90),(-270,-510,-405)),0,0,15⟩
/-- Rotation entry 1545 in the panel certificates modulo 47. -/
noncomputable def e47x1545 : Entry := ⟨((-90,405,-570),(-645,-270,-90),(270,-510,-405)),0,0,18⟩
/-- Rotation entry 1546 in the panel certificates modulo 47. -/
noncomputable def e47x1546 : Entry := ⟨((165,270,-630),(270,570,315),(-630,315,-30)),0,0,26⟩
/-- Rotation entry 1547 in the panel certificates modulo 47. -/
noncomputable def e47x1547 : Entry := ⟨((570,270,-315),(-270,-165,-630),(-315,630,-30)),0,0,29⟩
/-- Rotation entry 1548 in the panel certificates modulo 47. -/
noncomputable def e47x1548 : Entry := ⟨((270,630,-165),(-570,315,270),(-315,-30,-630)),0,0,32⟩
/-- Rotation entry 1549 in the panel certificates modulo 47. -/
noncomputable def e47x1549 : Entry := ⟨((270,-165,-630),(315,630,-30),(-570,270,-315)),0,0,36⟩
/-- Rotation entry 1550 in the panel certificates modulo 47. -/
noncomputable def e47x1550 : Entry := ⟨((-315,-270,-570),(30,630,-315),(630,-165,-270)),0,0,37⟩
/-- Rotation entry 1551 in the panel certificates modulo 47. -/
noncomputable def e47x1551 : Entry := ⟨((-315,30,-630),(270,-630,-165),(570,315,-270)),0,0,39⟩
/-- Rotation entry 1552 in the panel certificates modulo 47. -/
noncomputable def e47x1552 : Entry := ⟨((315,570,-270),(-30,315,630),(-630,270,-165)),0,0,40⟩
/-- Rotation entry 1553 in the panel certificates modulo 47. -/
noncomputable def e47x1553 : Entry := ⟨((-30,630,-315),(630,165,270),(315,-270,-570)),0,0,44⟩
/-- Rotation entry 1554 in the panel certificates modulo 47. -/
noncomputable def e47x1554 : Entry := ⟨((165,630,-270),(630,-30,315),(270,-315,-570)),0,0,47⟩
/-- Rotation entry 1555 in the panel certificates modulo 47. -/
noncomputable def e47x1555 : Entry := ⟨((-165,-270,-630),(-630,315,30),(270,570,-315)),0,0,48⟩
/-- Rotation entry 1556 in the panel certificates modulo 47. -/
noncomputable def e47x1556 : Entry := ⟨((575,-80,-400),(80,700,-25),(-400,25,-580)),3,0,7⟩
/-- Rotation entry 1557 in the panel certificates modulo 47. -/
noncomputable def e47x1557 : Entry := ⟨((-25,580,-400),(-700,25,80),(-80,-400,-575)),3,0,11⟩
/-- Rotation entry 1558 in the panel certificates modulo 47. -/
noncomputable def e47x1558 : Entry := ⟨((400,575,-80),(-580,400,-25),(-25,-80,-700)),3,0,19⟩
/-- Rotation entry 1559 in the panel certificates modulo 47. -/
noncomputable def e47x1559 : Entry := ⟨((220,80,-665),(-440,545,-80),(505,440,220)),3,0,30⟩
/-- Rotation entry 1560 in the panel certificates modulo 47. -/
noncomputable def e47x1560 : Entry := ⟨((335,580,-220),(620,-305,140),(20,-260,-655)),3,0,31⟩
/-- Rotation entry 1561 in the panel certificates modulo 47. -/
noncomputable def e47x1561 : Entry := ⟨((500,295,-400),(200,400,545),(455,-500,200)),3,0,38⟩
/-- Rotation entry 1562 in the panel certificates modulo 47. -/
noncomputable def e47x1562 : Entry := ⟨((455,280,460),(-140,-520,455),(520,-385,-280)),4,0,7⟩
/-- Rotation entry 1563 in the panel certificates modulo 47. -/
noncomputable def e47x1563 : Entry := ⟨((295,-640,20),(-620,-280,185),(-160,-95,-680)),4,0,11⟩
/-- Rotation entry 1564 in the panel certificates modulo 47. -/
noncomputable def e47x1564 : Entry := ⟨((-80,575,-400),(-700,-80,25),(25,-400,-580)),4,0,12⟩
/-- Rotation entry 1565 in the panel certificates modulo 47. -/
noncomputable def e47x1565 : Entry := ⟨((20,655,-260),(335,220,580),(620,-140,-305)),4,0,35⟩
/-- Rotation entry 1566 in the panel certificates modulo 47. -/
noncomputable def e47x1566 : Entry := ⟨((665,-80,220),(-80,545,440),(220,440,-505)),4,0,38⟩
/-- Rotation entry 1567 in the panel certificates modulo 47. -/
noncomputable def e47x1567 : Entry := ⟨((500,-455,-200),(-295,-500,400),(-400,-200,-545)),4,0,45⟩
/-- Rotation entry 1568 in the panel certificates modulo 47. -/
noncomputable def e47x1568 : Entry := ⟨((354,315,-522),(90,570,405),(603,-270,246)),0,3,19⟩
/-- Rotation entry 1569 in the panel certificates modulo 47. -/
noncomputable def e47x1569 : Entry := ⟨((693,-30,126),(-30,630,315),(-126,-315,618)),0,3,30⟩
/-- Rotation entry 1570 in the panel certificates modulo 47. -/
noncomputable def e47x1570 : Entry := ⟨((315,270,-570),(-402,-405,-414),(-486,510,-27)),0,3,35⟩
/-- Rotation entry 1571 in the panel certificates modulo 47. -/
noncomputable def e47x1571 : Entry := ⟨((0,0,-705),(-423,564,0),(564,423,0)),0,4,0⟩
/-- Rotation entry 1572 in the panel certificates modulo 47. -/
noncomputable def e47x1572 : Entry := ⟨((705,0,0),(0,-564,-423),(0,423,-564)),0,6,0⟩
/-- Rotation entry 1573 in the panel certificates modulo 47. -/
noncomputable def e47x1573 : Entry := ⟨((517,470,94),(94,-235,658),(-470,470,235)),3,3,0⟩
/-- Rotation entry 1574 in the panel certificates modulo 47. -/
noncomputable def e47x1574 : Entry := ⟨((405,270,-510),(-570,90,-405),(90,-645,-270)),0,0,22⟩
/-- Rotation entry 1575 in the panel certificates modulo 47. -/
noncomputable def e47x1575 : Entry := ⟨((630,30,315),(-270,-315,570),(165,-630,-270)),0,0,28⟩
/-- Rotation entry 1576 in the panel certificates modulo 47. -/
noncomputable def e47x1576 : Entry := ⟨((30,315,-630),(315,-570,-270),(630,270,165)),0,0,31⟩
/-- Rotation entry 1577 in the panel certificates modulo 47. -/
noncomputable def e47x1577 : Entry := ⟨((700,-80,-25),(-80,-575,-400),(25,400,-580)),2,0,8⟩
/-- Rotation entry 1578 in the panel certificates modulo 47. -/
noncomputable def e47x1578 : Entry := ⟨((25,580,-400),(80,-400,-575),(700,25,80)),2,0,10⟩
/-- Rotation entry 1579 in the panel certificates modulo 47. -/
noncomputable def e47x1579 : Entry := ⟨((280,520,-385),(-460,455,280),(-455,-140,-520)),2,0,19⟩
/-- Rotation entry 1580 in the panel certificates modulo 47. -/
noncomputable def e47x1580 : Entry := ⟨((220,-335,-580),(-655,20,-260),(140,620,-305)),2,0,25⟩
/-- Rotation entry 1581 in the panel certificates modulo 47. -/
noncomputable def e47x1581 : Entry := ⟨((305,620,-140),(-580,335,220),(260,20,655)),2,0,33⟩
/-- Rotation entry 1582 in the panel certificates modulo 47. -/
noncomputable def e47x1582 : Entry := ⟨((-220,80,-665),(-440,-545,80),(505,-440,-220)),2,0,35⟩
/-- Rotation entry 1583 in the panel certificates modulo 47. -/
noncomputable def e47x1583 : Entry := ⟨((640,280,95),(-295,620,160),(20,185,-680)),2,0,37⟩
/-- Rotation entry 1584 in the panel certificates modulo 47. -/
noncomputable def e47x1584 : Entry := ⟨((200,-400,-545),(-455,-500,200),(500,-295,400)),2,0,43⟩
/-- Rotation entry 1585 in the panel certificates modulo 47. -/
noncomputable def e47x1585 : Entry := ⟨((620,-295,160),(-185,-20,680),(280,640,95)),2,0,46⟩
/-- Rotation entry 1586 in the panel certificates modulo 47. -/
noncomputable def e47x1586 : Entry := ⟨((185,280,-620),(20,640,295),(-680,95,-160)),4,0,3⟩
/-- Rotation entry 1587 in the panel certificates modulo 47. -/
noncomputable def e47x1587 : Entry := ⟨((185,-20,-680),(-620,-295,-160),(-280,640,-95)),4,0,25⟩
/-- Rotation entry 1588 in the panel certificates modulo 47. -/
noncomputable def e47x1588 : Entry := ⟨((140,-305,-620),(-655,-260,-20),(-220,580,-335)),4,0,26⟩
/-- Rotation entry 1589 in the panel certificates modulo 47. -/
noncomputable def e47x1589 : Entry := ⟨((580,-220,335),(-305,140,620),(260,655,-20)),4,0,29⟩
/-- Rotation entry 1590 in the panel certificates modulo 47. -/
noncomputable def e47x1590 : Entry := ⟨((680,-20,-185),(95,640,280),(160,-295,620)),4,0,33⟩
/-- Rotation entry 1591 in the panel certificates modulo 47. -/
noncomputable def e47x1591 : Entry := ⟨((545,400,-200),(-200,500,455),(-400,295,-500)),4,0,37⟩
/-- Rotation entry 1592 in the panel certificates modulo 47. -/
noncomputable def e47x1592 : Entry := ⟨((-260,20,-655),(-305,620,140),(580,335,-220)),4,0,42⟩
/-- Rotation entry 1593 in the panel certificates modulo 47. -/
noncomputable def e47x1593 : Entry := ⟨((-95,-280,-640),(-160,-620,295),(680,-185,-20)),4,0,43⟩
/-- Rotation entry 1594 in the panel certificates modulo 47. -/
noncomputable def e47x1594 : Entry := ⟨((655,20,260),(-220,-335,580),(-140,620,305)),4,0,46⟩
/-- Rotation entry 1595 in the panel certificates modulo 47. -/
noncomputable def e47x1595 : Entry := ⟨((402,315,-486),(-405,-270,-510),(-414,570,27)),0,3,3⟩
/-- Rotation entry 1596 in the panel certificates modulo 47. -/
noncomputable def e47x1596 : Entry := ⟨((90,-270,-645),(-213,-630,234),(666,-165,162)),0,3,7⟩
/-- Rotation entry 1597 in the panel certificates modulo 47. -/
noncomputable def e47x1597 : Entry := ⟨((246,270,-603),(-405,570,90),(-522,-315,-354)),0,3,8⟩
/-- Rotation entry 1598 in the panel certificates modulo 47. -/
noncomputable def e47x1598 : Entry := ⟨((651,-270,-18),(-18,-90,699),(-270,-645,-90)),0,3,11⟩
/-- Rotation entry 1599 in the panel certificates modulo 47. -/
noncomputable def e47x1599 : Entry := ⟨((405,570,-90),(-246,270,603),(522,-315,354)),0,3,12⟩
/-- Rotation entry 1600 in the panel certificates modulo 47. -/
noncomputable def e47x1600 : Entry := ⟨((-246,405,-522),(-270,-570,-315),(603,-90,-354)),0,3,26⟩
/-- Rotation entry 1601 in the panel certificates modulo 47. -/
noncomputable def e47x1601 : Entry := ⟨((693,-30,126),(-30,630,315),(126,315,-618)),0,3,30⟩
/-- Rotation entry 1602 in the panel certificates modulo 47. -/
noncomputable def e47x1602 : Entry := ⟨((27,-510,-486),(-570,270,-315),(414,405,-402)),0,3,36⟩
/-- Rotation entry 1603 in the panel certificates modulo 47. -/
noncomputable def e47x1603 : Entry := ⟨((-267,270,-594),(-270,-630,-165),(594,-165,-342)),0,3,42⟩
/-- Rotation entry 1604 in the panel certificates modulo 47. -/
noncomputable def e47x1604 : Entry := ⟨((-270,570,-315),(-246,-405,-522),(603,90,-354)),0,3,45⟩
/-- Rotation entry 1605 in the panel certificates modulo 47. -/
noncomputable def e47x1605 : Entry := ⟨((664,-200,-127),(223,400,536),(-80,-545,440)),2,3,29⟩
/-- Rotation entry 1606 in the panel certificates modulo 47. -/
noncomputable def e47x1606 : Entry := ⟨((520,455,140),(-7,-200,676),(476,-500,-143)),4,3,10⟩
/-- Rotation entry 1607 in the panel certificates modulo 47. -/
noncomputable def e47x1607 : Entry := ⟨((0,0,-705),(705,0,0),(0,705,0)),0,0,0⟩
/-- Rotation entry 1608 in the panel certificates modulo 47. -/
noncomputable def e47x1608 : Entry := ⟨((564,-423,0),(0,0,705),(423,564,0)),0,1,0⟩
/-- Rotation entry 1609 in the panel certificates modulo 47. -/
noncomputable def e47x1609 : Entry := ⟨((0,705,0),(-564,0,423),(423,0,564)),0,2,0⟩
/-- Rotation entry 1610 in the panel certificates modulo 47. -/
noncomputable def e47x1610 : Entry := ⟨((0,564,-423),(0,423,564),(-705,0,0)),0,5,0⟩
/-- Rotation entry 1611 in the panel certificates modulo 47. -/
noncomputable def e47x1611 : Entry := ⟨((94,470,-517),(235,470,470),(-658,235,94)),4,3,0⟩
/-- Rotation entry 1612 in the panel certificates modulo 47. -/
noncomputable def e47x1612 : Entry := ⟨((-90,645,-270),(-570,90,405),(405,270,510)),0,0,3⟩
/-- Rotation entry 1613 in the panel certificates modulo 47. -/
noncomputable def e47x1613 : Entry := ⟨((405,-270,-510),(570,90,405),(90,645,-270)),0,0,6⟩
/-- Rotation entry 1614 in the panel certificates modulo 47. -/
noncomputable def e47x1614 : Entry := ⟨((405,-90,-570),(510,-270,405),(270,645,90)),0,0,11⟩
/-- Rotation entry 1615 in the panel certificates modulo 47. -/
noncomputable def e47x1615 : Entry := ⟨((630,165,-270),(30,-630,-315),(315,-270,570)),0,0,30⟩
/-- Rotation entry 1616 in the panel certificates modulo 47. -/
noncomputable def e47x1616 : Entry := ⟨((-270,630,-165),(-570,-315,-270),(315,-30,-630)),0,0,33⟩
/-- Rotation entry 1617 in the panel certificates modulo 47. -/
noncomputable def e47x1617 : Entry := ⟨((30,630,-315),(315,270,570),(-630,165,270)),0,0,37⟩
/-- Rotation entry 1618 in the panel certificates modulo 47. -/
noncomputable def e47x1618 : Entry := ⟨((315,630,30),(270,-165,630),(-570,270,315)),0,0,38⟩
/-- Rotation entry 1619 in the panel certificates modulo 47. -/
noncomputable def e47x1619 : Entry := ⟨((315,30,-630),(570,-315,270),(270,630,165)),0,0,42⟩
/-- Rotation entry 1620 in the panel certificates modulo 47. -/
noncomputable def e47x1620 : Entry := ⟨((315,-270,-570),(630,165,270),(-30,630,-315)),0,0,44⟩
/-- Rotation entry 1621 in the panel certificates modulo 47. -/
noncomputable def e47x1621 : Entry := ⟨((-270,570,-315),(-165,270,630),(630,315,30)),0,0,45⟩
/-- Rotation entry 1622 in the panel certificates modulo 47. -/
noncomputable def e47x1622 : Entry := ⟨((165,630,-270),(630,-30,315),(-270,315,570)),0,0,47⟩
/-- Rotation entry 1623 in the panel certificates modulo 47. -/
noncomputable def e47x1623 : Entry := ⟨((-20,295,-640),(-185,-620,-280),(-680,160,95)),2,0,7⟩
/-- Rotation entry 1624 in the panel certificates modulo 47. -/
noncomputable def e47x1624 : Entry := ⟨((280,-455,-460),(-385,-520,280),(-520,140,-455)),2,0,9⟩
/-- Rotation entry 1625 in the panel certificates modulo 47. -/
noncomputable def e47x1625 : Entry := ⟨((-160,680,-95),(-620,-185,-280),(295,-20,-640)),2,0,12⟩
/-- Rotation entry 1626 in the panel certificates modulo 47. -/
noncomputable def e47x1626 : Entry := ⟨((185,680,-20),(-280,95,640),(620,-160,295)),2,0,27⟩
/-- Rotation entry 1627 in the panel certificates modulo 47. -/
noncomputable def e47x1627 : Entry := ⟨((80,545,-440),(220,-440,-505),(665,80,220)),2,0,29⟩
/-- Rotation entry 1628 in the panel certificates modulo 47. -/
noncomputable def e47x1628 : Entry := ⟨((680,185,-20),(160,-620,-295),(-95,280,-640)),2,0,36⟩
/-- Rotation entry 1629 in the panel certificates modulo 47. -/
noncomputable def e47x1629 : Entry := ⟨((235,470,470),(-94,-470,517),(658,-235,-94)),4,3,0⟩
/-- Rotation entry 1630 in the panel certificates modulo 47. -/
noncomputable def e47x1630 : Entry := ⟨((570,-270,315),(270,-165,-630),(315,630,-30)),0,0,36⟩
/-- Rotation entry 1631 in the panel certificates modulo 47. -/
noncomputable def e47x1631 : Entry := ⟨((30,630,-315),(-315,-270,-570),(-630,165,270)),0,0,37⟩
/-- Rotation entry 1632 in the panel certificates modulo 47. -/
noncomputable def e47x1632 : Entry := ⟨((280,-455,-460),(520,-140,455),(385,520,-280)),2,0,9⟩
/-- Rotation entry 1633 in the panel certificates modulo 47. -/
noncomputable def e47x1633 : Entry := ⟨((440,545,-80),(-220,80,-665),(-505,440,220)),2,0,35⟩
/-- Rotation entry 1634 in the panel certificates modulo 47. -/
noncomputable def e47x1634 : Entry := ⟨((594,-270,-267),(-342,-165,-594),(-165,-630,270)),0,3,47⟩
/-- Rotation entry 1635 in the panel certificates modulo 47. -/
noncomputable def e47x1635 : Entry := ⟨((470,470,235),(-470,517,-94),(235,94,-658)),2,5,0⟩
/-- Rotation entry 1636 in the panel certificates modulo 47. -/
noncomputable def e47x1636 : Entry := ⟨((470,517,-94),(-470,470,235),(-235,94,-658)),3,5,0⟩
/-- Rotation entry 1637 in the panel certificates modulo 47. -/
noncomputable def e47x1637 : Entry := ⟨((470,235,-470),(-470,-94,-517),(-235,658,94)),4,5,0⟩
/-- Rotation entry 1638 in the panel certificates modulo 47. -/
noncomputable def e47x1638 : Entry := ⟨((-705,0,0),(0,-705,0),(0,0,705)),0,0,0⟩
/-- Rotation entry 1639 in the panel certificates modulo 47. -/
noncomputable def e47x1639 : Entry := ⟨((235,-470,-470),(470,470,-235),(-470,235,-470)),1,0,0⟩
/-- Rotation entry 1640 in the panel certificates modulo 47. -/
noncomputable def e47x1640 : Entry := ⟨((-470,235,470),(235,-470,470),(-470,-470,-235)),2,0,0⟩
/-- Rotation entry 1641 in the panel certificates modulo 47. -/
noncomputable def e47x1641 : Entry := ⟨((-470,470,-235),(-470,-235,470),(-235,-470,-470)),4,0,0⟩
/-- Rotation entry 1642 in the panel certificates modulo 47. -/
noncomputable def e47x1642 : Entry := ⟨((-564,0,423),(0,705,0),(-423,0,-564)),0,2,0⟩
/-- Rotation entry 1643 in the panel certificates modulo 47. -/
noncomputable def e47x1643 : Entry := ⟨((-423,564,0),(0,0,-705),(-564,-423,0)),0,4,0⟩
/-- Rotation entry 1644 in the panel certificates modulo 47. -/
noncomputable def e47x1644 : Entry := ⟨((-705,0,0),(0,423,-564),(0,564,423)),0,6,0⟩
/-- Rotation entry 1645 in the panel certificates modulo 47. -/
noncomputable def e47x1645 : Entry := ⟨((-94,235,-658),(470,-470,-235),(-517,-470,-94)),3,3,0⟩
/-- Rotation entry 1646 in the panel certificates modulo 47. -/
noncomputable def e47x1646 : Entry := ⟨((-405,-570,-90),(510,-405,270),(270,-90,-645)),0,0,1⟩
/-- Rotation entry 1647 in the panel certificates modulo 47. -/
noncomputable def e47x1647 : Entry := ⟨((-570,-405,90),(-90,270,645),(405,-510,270)),0,0,7⟩
/-- Rotation entry 1648 in the panel certificates modulo 47. -/
noncomputable def e47x1648 : Entry := ⟨((-510,-405,270),(-405,570,90),(-270,-90,-645)),0,0,8⟩
/-- Rotation entry 1649 in the panel certificates modulo 47. -/
noncomputable def e47x1649 : Entry := ⟨((-405,570,-90),(-270,-90,645),(-510,-405,-270)),0,0,9⟩
/-- Rotation entry 1650 in the panel certificates modulo 47. -/
noncomputable def e47x1650 : Entry := ⟨((-405,-90,-570),(510,270,-405),(-270,645,90)),0,0,10⟩
/-- Rotation entry 1651 in the panel certificates modulo 47. -/
noncomputable def e47x1651 : Entry := ⟨((-405,-570,90),(-510,405,270),(-270,90,-645)),0,0,12⟩
/-- Rotation entry 1652 in the panel certificates modulo 47. -/
noncomputable def e47x1652 : Entry := ⟨((-645,270,-90),(-270,-510,405),(-90,-405,-570)),0,0,13⟩
/-- Rotation entry 1653 in the panel certificates modulo 47. -/
noncomputable def e47x1653 : Entry := ⟨((90,-570,-405),(645,-90,270),(-270,-405,510)),0,0,14⟩
/-- Rotation entry 1654 in the panel certificates modulo 47. -/
noncomputable def e47x1654 : Entry := ⟨((-645,270,90),(270,510,405),(90,405,-570)),0,0,15⟩
/-- Rotation entry 1655 in the panel certificates modulo 47. -/
noncomputable def e47x1655 : Entry := ⟨((-645,90,270),(90,-570,405),(-270,-405,-510)),0,0,17⟩
/-- Rotation entry 1656 in the panel certificates modulo 47. -/
noncomputable def e47x1656 : Entry := ⟨((-90,405,-570),(270,-510,-405),(-645,-270,-90)),0,0,18⟩
/-- Rotation entry 1657 in the panel certificates modulo 47. -/
noncomputable def e47x1657 : Entry := ⟨((-270,405,-510),(90,570,405),(-645,-90,270)),0,0,19⟩
/-- Rotation entry 1658 in the panel certificates modulo 47. -/
noncomputable def e47x1658 : Entry := ⟨((-645,-270,90),(-90,405,570),(270,-510,405)),0,0,20⟩
/-- Rotation entry 1659 in the panel certificates modulo 47. -/
noncomputable def e47x1659 : Entry := ⟨((-405,-510,-270),(570,-405,-90),(-90,-270,645)),0,0,21⟩
/-- Rotation entry 1660 in the panel certificates modulo 47. -/
noncomputable def e47x1660 : Entry := ⟨((-570,90,-405),(405,270,-510),(-90,645,270)),0,0,22⟩
/-- Rotation entry 1661 in the panel certificates modulo 47. -/
noncomputable def e47x1661 : Entry := ⟨((-405,270,-510),(570,90,-405),(90,645,270)),0,0,23⟩
/-- Rotation entry 1662 in the panel certificates modulo 47. -/
noncomputable def e47x1662 : Entry := ⟨((-405,510,270),(90,-270,645),(-570,-405,-90)),0,0,24⟩
/-- Rotation entry 1663 in the panel certificates modulo 47. -/
noncomputable def e47x1663 : Entry := ⟨((-270,315,-570),(-165,-630,-270),(-630,30,315)),0,0,25⟩
/-- Rotation entry 1664 in the panel certificates modulo 47. -/
noncomputable def e47x1664 : Entry := ⟨((-630,-315,30),(270,-570,-315),(165,-270,630)),0,0,27⟩
/-- Rotation entry 1665 in the panel certificates modulo 47. -/
noncomputable def e47x1665 : Entry := ⟨((-270,-315,570),(165,-630,-270),(-630,-30,-315)),0,0,28⟩
/-- Rotation entry 1666 in the panel certificates modulo 47. -/
noncomputable def e47x1666 : Entry := ⟨((-270,-165,-630),(570,270,-315),(315,-630,30)),0,0,29⟩
/-- Rotation entry 1667 in the panel certificates modulo 47. -/
noncomputable def e47x1667 : Entry := ⟨((-630,-165,270),(315,-270,570),(-30,630,315)),0,0,30⟩
/-- Rotation entry 1668 in the panel certificates modulo 47. -/
noncomputable def e47x1668 : Entry := ⟨((315,-570,-270),(30,315,-630),(-630,-270,-165)),0,0,31⟩
/-- Rotation entry 1669 in the panel certificates modulo 47. -/
noncomputable def e47x1669 : Entry := ⟨((-570,-315,-270),(270,-630,165),(-315,30,630)),0,0,33⟩
/-- Rotation entry 1670 in the panel certificates modulo 47. -/
noncomputable def e47x1670 : Entry := ⟨((-315,-570,-270),(630,-270,-165),(-30,315,-630)),0,0,34⟩
/-- Rotation entry 1671 in the panel certificates modulo 47. -/
noncomputable def e47x1671 : Entry := ⟨((-30,-630,-315),(-315,-270,570),(-630,165,-270)),0,0,35⟩
/-- Rotation entry 1672 in the panel certificates modulo 47. -/
noncomputable def e47x1672 : Entry := ⟨((-315,-630,-30),(-570,270,315),(-270,165,-630)),0,0,38⟩
/-- Rotation entry 1673 in the panel certificates modulo 47. -/
noncomputable def e47x1673 : Entry := ⟨((-315,30,-630),(-270,630,165),(570,315,-270)),0,0,39⟩
/-- Rotation entry 1674 in the panel certificates modulo 47. -/
noncomputable def e47x1674 : Entry := ⟨((-315,570,-270),(-30,-315,-630),(-630,-270,165)),0,0,41⟩
/-- Rotation entry 1675 in the panel certificates modulo 47. -/
noncomputable def e47x1675 : Entry := ⟨((-570,-270,-315),(315,-630,-30),(270,165,-630)),0,0,43⟩
/-- Rotation entry 1676 in the panel certificates modulo 47. -/
noncomputable def e47x1676 : Entry := ⟨((-630,-315,-30),(-165,270,630),(270,-570,315)),0,0,45⟩
/-- Rotation entry 1677 in the panel certificates modulo 47. -/
noncomputable def e47x1677 : Entry := ⟨((160,95,-680),(295,-640,-20),(-620,-280,-185)),3,0,5⟩
/-- Rotation entry 1678 in the panel certificates modulo 47. -/
noncomputable def e47x1678 : Entry := ⟨((-305,-580,-260),(-140,-220,655),(-620,335,-20)),3,0,6⟩
/-- Rotation entry 1679 in the panel certificates modulo 47. -/
noncomputable def e47x1679 : Entry := ⟨((-700,25,80),(-25,580,-400),(80,400,575)),3,0,11⟩
/-- Rotation entry 1680 in the panel certificates modulo 47. -/
noncomputable def e47x1680 : Entry := ⟨((-280,-95,-640),(620,160,-295),(185,-680,20)),3,0,26⟩
/-- Rotation entry 1681 in the panel certificates modulo 47. -/
noncomputable def e47x1681 : Entry := ⟨((-665,80,220),(220,440,505),(-80,545,-440)),3,0,36⟩
/-- Rotation entry 1682 in the panel certificates modulo 47. -/
noncomputable def e47x1682 : Entry := ⟨((-400,-500,-295),(200,-455,500),(545,-200,-400)),3,0,40⟩
/-- Rotation entry 1683 in the panel certificates modulo 47. -/
noncomputable def e47x1683 : Entry := ⟨((-80,440,-545),(220,-505,-440),(-665,-220,-80)),3,0,42⟩
/-- Rotation entry 1684 in the panel certificates modulo 47. -/
noncomputable def e47x1684 : Entry := ⟨((-295,-620,-160),(20,-185,680),(-640,280,95)),3,0,44⟩
/-- Rotation entry 1685 in the panel certificates modulo 47. -/
noncomputable def e47x1685 : Entry := ⟨((-500,200,-455),(295,-400,-500),(400,545,-200)),3,0,46⟩
/-- Rotation entry 1686 in the panel certificates modulo 47. -/
noncomputable def e47x1686 : Entry := ⟨((-620,-295,160),(280,-640,-95),(-185,20,-680)),3,0,47⟩
/-- Rotation entry 1687 in the panel certificates modulo 47. -/
noncomputable def e47x1687 : Entry := ⟨((-655,-260,20),(-220,580,335),(140,-305,620)),3,0,48⟩
/-- Rotation entry 1688 in the panel certificates modulo 47. -/
noncomputable def e47x1688 : Entry := ⟨((-90,-270,-645),(699,-18,-90),(-18,651,-270)),0,1,2⟩
/-- Rotation entry 1689 in the panel certificates modulo 47. -/
noncomputable def e47x1689 : Entry := ⟨((-405,-90,570),(522,-354,315),(-246,-603,-270)),0,1,4⟩
/-- Rotation entry 1690 in the panel certificates modulo 47. -/
noncomputable def e47x1690 : Entry := ⟨((-678,171,90),(171,378,570),(90,570,-405)),0,1,16⟩
/-- Rotation entry 1691 in the panel certificates modulo 47. -/
noncomputable def e47x1691 : Entry := ⟨((-405,-510,270),(270,-459,-462),(-510,162,-459)),0,5,2⟩
/-- Rotation entry 1692 in the panel certificates modulo 47. -/
noncomputable def e47x1692 : Entry := ⟨((-165,-162,-666),(630,234,-213),(-270,645,-90)),0,5,4⟩
/-- Rotation entry 1693 in the panel certificates modulo 47. -/
noncomputable def e47x1693 : Entry := ⟨((270,18,-651),(90,-699,18),(-645,-90,-270)),0,5,16⟩
/-- Rotation entry 1694 in the panel certificates modulo 47. -/
noncomputable def e47x1694 : Entry := ⟨((-423,0,564),(564,0,423),(0,705,0)),0,3,0⟩
/-- Rotation entry 1695 in the panel certificates modulo 47. -/
noncomputable def e47x1695 : Entry := ⟨((-235,-658,-94),(470,-235,470),(470,-94,-517)),1,5,0⟩
/-- Rotation entry 1696 in the panel certificates modulo 47. -/
noncomputable def e47x1696 : Entry := ⟨((-510,270,405),(405,-90,570),(270,645,-90)),0,0,5⟩
/-- Rotation entry 1697 in the panel certificates modulo 47. -/
noncomputable def e47x1697 : Entry := ⟨((-270,90,-645),(-510,405,270),(-405,-570,90)),0,0,12⟩
/-- Rotation entry 1698 in the panel certificates modulo 47. -/
noncomputable def e47x1698 : Entry := ⟨((-645,270,-90),(270,510,-405),(-90,-405,-570)),0,0,13⟩
/-- Rotation entry 1699 in the panel certificates modulo 47. -/
noncomputable def e47x1699 : Entry := ⟨((-270,-405,510),(645,-90,270),(90,-570,-405)),0,0,14⟩
/-- Rotation entry 1700 in the panel certificates modulo 47. -/
noncomputable def e47x1700 : Entry := ⟨((-645,270,90),(90,405,-570),(270,510,405)),0,0,15⟩
/-- Rotation entry 1701 in the panel certificates modulo 47. -/
noncomputable def e47x1701 : Entry := ⟨((-645,-270,-90),(-90,405,-570),(-270,510,405)),0,0,18⟩
/-- Rotation entry 1702 in the panel certificates modulo 47. -/
noncomputable def e47x1702 : Entry := ⟨((-165,-270,630),(270,570,315),(-630,315,-30)),0,0,26⟩
/-- Rotation entry 1703 in the panel certificates modulo 47. -/
noncomputable def e47x1703 : Entry := ⟨((-630,-315,30),(270,-570,-315),(-165,270,-630)),0,0,27⟩
/-- Rotation entry 1704 in the panel certificates modulo 47. -/
noncomputable def e47x1704 : Entry := ⟨((-570,315,270),(270,630,-165),(315,30,630)),0,0,32⟩
/-- Rotation entry 1705 in the panel certificates modulo 47. -/
noncomputable def e47x1705 : Entry := ⟨((-165,270,630),(-270,570,-315),(-630,-315,-30)),0,0,45⟩
/-- Rotation entry 1706 in the panel certificates modulo 47. -/
noncomputable def e47x1706 : Entry := ⟨((-630,315,30),(-165,-270,-630),(-270,-570,315)),0,0,48⟩
/-- Rotation entry 1707 in the panel certificates modulo 47. -/
noncomputable def e47x1707 : Entry := ⟨((-680,-95,160),(-185,280,-620),(-20,640,295)),1,0,6⟩
/-- Rotation entry 1708 in the panel certificates modulo 47. -/
noncomputable def e47x1708 : Entry := ⟨((-520,455,140),(-280,-460,455),(-385,-280,-520)),1,0,11⟩
/-- Rotation entry 1709 in the panel certificates modulo 47. -/
noncomputable def e47x1709 : Entry := ⟨((-280,-520,-385),(455,140,-520),(-460,455,-280)),1,0,16⟩
/-- Rotation entry 1710 in the panel certificates modulo 47. -/
noncomputable def e47x1710 : Entry := ⟨((-200,-455,-500),(545,200,-400),(-400,500,-295)),1,0,31⟩
/-- Rotation entry 1711 in the panel certificates modulo 47. -/
noncomputable def e47x1711 : Entry := ⟨((-220,-505,440),(665,-220,80),(-80,-440,-545)),1,0,33⟩
/-- Rotation entry 1712 in the panel certificates modulo 47. -/
noncomputable def e47x1712 : Entry := ⟨((-580,-220,335),(305,140,620),(260,-655,20)),1,0,36⟩
/-- Rotation entry 1713 in the panel certificates modulo 47. -/
noncomputable def e47x1713 : Entry := ⟨((-305,-620,-140),(260,20,-655),(-580,335,-220)),1,0,39⟩
/-- Rotation entry 1714 in the panel certificates modulo 47. -/
noncomputable def e47x1714 : Entry := ⟨((-200,-545,400),(455,200,500),(-500,400,295)),1,0,42⟩
/-- Rotation entry 1715 in the panel certificates modulo 47. -/
noncomputable def e47x1715 : Entry := ⟨((-80,220,-665),(-440,505,220),(-545,-440,-80)),1,0,46⟩
/-- Rotation entry 1716 in the panel certificates modulo 47. -/
noncomputable def e47x1716 : Entry := ⟨((-335,-580,220),(-20,260,655),(620,-305,140)),3,0,31⟩
/-- Rotation entry 1717 in the panel certificates modulo 47. -/
noncomputable def e47x1717 : Entry := ⟨((-500,-400,295),(200,-545,-400),(455,-200,500)),3,0,33⟩
/-- Rotation entry 1718 in the panel certificates modulo 47. -/
noncomputable def e47x1718 : Entry := ⟨((-200,-400,-545),(-455,500,-200),(-500,-295,400)),3,0,38⟩
/-- Rotation entry 1719 in the panel certificates modulo 47. -/
noncomputable def e47x1719 : Entry := ⟨((-680,20,-185),(95,640,-280),(160,-295,-620)),3,0,39⟩
/-- Rotation entry 1720 in the panel certificates modulo 47. -/
noncomputable def e47x1720 : Entry := ⟨((-594,-342,165),(-267,594,270),(270,-165,630)),0,1,38⟩
/-- Rotation entry 1721 in the panel certificates modulo 47. -/
noncomputable def e47x1721 : Entry := ⟨((-630,-165,-270),(234,162,-645),(-213,666,90)),0,1,44⟩
/-- Rotation entry 1722 in the panel certificates modulo 47. -/
noncomputable def e47x1722 : Entry := ⟨((-165,630,-270),(-162,234,645),(-666,-213,-90)),0,1,46⟩
/-- Rotation entry 1723 in the panel certificates modulo 47. -/
noncomputable def e47x1723 : Entry := ⟨((-270,315,570),(246,-522,405),(-603,-354,-90)),0,1,47⟩
/-- Rotation entry 1724 in the panel certificates modulo 47. -/
noncomputable def e47x1724 : Entry := ⟨((-405,-402,414),(270,315,570),(-510,486,-27)),0,5,46⟩
/-- Rotation entry 1725 in the panel certificates modulo 47. -/
noncomputable def e47x1725 : Entry := ⟨((-270,315,570),(-405,402,-414),(-510,-486,27)),0,5,47⟩
/-- Rotation entry 1726 in the panel certificates modulo 47. -/
noncomputable def e47x1726 : Entry := ⟨((-697,104,20),(20,260,-655),(104,647,260)),1,1,40⟩
/-- Rotation entry 1727 in the panel certificates modulo 47. -/
noncomputable def e47x1727 : Entry := ⟨((-470,-235,470),(-470,470,-235),(235,470,470)),4,0,0⟩
/-- Rotation entry 1728 in the panel certificates modulo 47. -/
noncomputable def e47x1728 : Entry := ⟨((0,0,705),(564,-423,0),(-423,-564,0)),0,1,0⟩
/-- Rotation entry 1729 in the panel certificates modulo 47. -/
noncomputable def e47x1729 : Entry := ⟨((-570,-90,405),(90,645,270),(-405,270,-510)),0,0,23⟩
/-- Rotation entry 1730 in the panel certificates modulo 47. -/
noncomputable def e47x1730 : Entry := ⟨((-570,-315,-270),(-270,630,-165),(-315,30,630)),0,0,33⟩
/-- Rotation entry 1731 in the panel certificates modulo 47. -/
noncomputable def e47x1731 : Entry := ⟨((-80,-220,-665),(440,505,-220),(-545,440,-80)),3,0,25⟩
/-- Rotation entry 1732 in the panel certificates modulo 47. -/
noncomputable def e47x1732 : Entry := ⟨((94,-658,235),(470,235,470),(-517,94,470)),3,1,0⟩
/-- Rotation entry 1733 in the panel certificates modulo 47. -/
noncomputable def e47x1733 : Entry := ⟨((-405,-510,270),(-570,405,-90),(-90,-270,-645)),0,0,2⟩
/-- Rotation entry 1734 in the panel certificates modulo 47. -/
noncomputable def e47x1734 : Entry := ⟨((305,-620,140),(260,-20,-655),(-580,-335,-220)),3,0,32⟩
/-- Rotation entry 1735 in the panel certificates modulo 47. -/
noncomputable def e47x1735 : Entry := ⟨((295,-400,-500),(-500,200,-455),(-400,-545,200)),3,0,46⟩
/-- Rotation entry 1736 in the panel certificates modulo 47. -/
noncomputable def e47x1736 : Entry := ⟨((-645,-90,-270),(-270,-18,651),(90,-699,18)),0,5,16⟩
/-- Rotation entry 1737 in the panel certificates modulo 47. -/
noncomputable def e47x1737 : Entry := ⟨((-94,-517,470),(658,94,235),(-235,470,470)),1,1,0⟩
/-- Rotation entry 1738 in the panel certificates modulo 47. -/
noncomputable def e47x1738 : Entry := ⟨((270,-645,90),(510,270,405),(-405,-90,570)),0,0,4⟩
/-- Rotation entry 1739 in the panel certificates modulo 47. -/
noncomputable def e47x1739 : Entry := ⟨((185,-620,-280),(680,160,95),(-20,-295,640)),3,0,2⟩
/-- Rotation entry 1740 in the panel certificates modulo 47. -/
noncomputable def e47x1740 : Entry := ⟨((235,-94,658),(-470,470,235),(-470,-517,94)),3,5,0⟩
/-- Rotation entry 1741 in the panel certificates modulo 47. -/
noncomputable def e47x1741 : Entry := ⟨((470,-470,-235),(235,470,-470),(-470,-235,-470)),3,0,0⟩
/-- Rotation entry 1742 in the panel certificates modulo 47. -/
noncomputable def e47x1742 : Entry := ⟨((-630,-270,165),(30,315,630),(315,-570,270)),0,0,41⟩
/-- Rotation entry 1743 in the panel certificates modulo 47. -/
noncomputable def e47x1743 : Entry := ⟨((-517,470,-94),(-94,-235,-658),(-470,-470,235)),1,3,0⟩
/-- Rotation entry 1744 in the panel certificates modulo 47. -/
noncomputable def e47x1744 : Entry := ⟨((94,-658,235),(470,235,470),(517,-94,-470)),3,1,0⟩
/-- Rotation entry 1745 in the panel certificates modulo 47. -/
noncomputable def e47x1745 : Entry := ⟨((-517,94,-470),(470,235,-470),(-94,658,235)),4,1,0⟩
/-- Rotation entry 1746 in the panel certificates modulo 47. -/
noncomputable def e47x1746 : Entry := ⟨((-94,-470,517),(235,470,470),(-658,235,94)),4,3,0⟩
/-- Rotation entry 1747 in the panel certificates modulo 47. -/
noncomputable def e47x1747 : Entry := ⟨((90,-645,270),(-405,-270,-510),(-570,90,405)),0,0,3⟩
/-- Rotation entry 1748 in the panel certificates modulo 47. -/
noncomputable def e47x1748 : Entry := ⟨((-315,-30,630),(570,-315,270),(270,630,165)),0,0,42⟩
/-- Rotation entry 1749 in the panel certificates modulo 47. -/
noncomputable def e47x1749 : Entry := ⟨((-20,-295,640),(680,160,95),(185,-620,-280)),3,0,2⟩
/-- Rotation entry 1750 in the panel certificates modulo 47. -/
noncomputable def e47x1750 : Entry := ⟨((-655,-140,-220),(-260,305,580),(-20,620,-335)),3,0,8⟩
/-- Rotation entry 1751 in the panel certificates modulo 47. -/
noncomputable def e47x1751 : Entry := ⟨((-235,470,470),(470,470,-235),(-470,235,-470)),1,0,0⟩
/-- Rotation entry 1752 in the panel certificates modulo 47. -/
noncomputable def e47x1752 : Entry := ⟨((-470,-235,-470),(-235,-470,470),(-470,470,235)),3,0,0⟩
/-- Rotation entry 1753 in the panel certificates modulo 47. -/
noncomputable def e47x1753 : Entry := ⟨((-470,-235,470),(-235,-470,-470),(470,-470,235)),4,0,0⟩
/-- Rotation entry 1754 in the panel certificates modulo 47. -/
noncomputable def e47x1754 : Entry := ⟨((-470,470,235),(470,517,-94),(235,-94,658)),3,5,0⟩
/-- Rotation entry 1755 in the panel certificates modulo 47. -/
noncomputable def e47x1755 : Entry := ⟨((-470,-94,-517),(470,235,-470),(235,-658,-94)),4,5,0⟩
/-- Rotation entry 1756 in the panel certificates modulo 47. -/
noncomputable def e47x1756 : Entry := ⟨((-470,235,-470),(470,-94,-517),(-235,-658,-94)),1,5,0⟩
/-- Rotation entry 1757 in the panel certificates modulo 47. -/
noncomputable def e47x1757 : Entry := ⟨((-564,-423,0),(423,-564,0),(0,0,-705)),0,4,0⟩
/-- Rotation entry 1758 in the panel certificates modulo 47. -/
noncomputable def e47x1758 : Entry := ⟨((90,270,645),(570,-405,90),(-405,-510,270)),0,0,2⟩
/-- Rotation entry 1759 in the panel certificates modulo 47. -/
noncomputable def e47x1759 : Entry := ⟨((-510,-405,-270),(405,-570,90),(-270,-90,645)),0,0,9⟩
/-- Rotation entry 1760 in the panel certificates modulo 47. -/
noncomputable def e47x1760 : Entry := ⟨((-270,405,510),(645,90,270),(-90,-570,405)),0,0,16⟩
/-- Rotation entry 1761 in the panel certificates modulo 47. -/
noncomputable def e47x1761 : Entry := ⟨((-315,-270,570),(-30,-630,-315),(630,-165,270)),0,0,35⟩
/-- Rotation entry 1762 in the panel certificates modulo 47. -/
noncomputable def e47x1762 : Entry := ⟨((-270,-165,630),(315,-630,-30),(570,270,315)),0,0,43⟩
/-- Rotation entry 1763 in the panel certificates modulo 47. -/
noncomputable def e47x1763 : Entry := ⟨((-630,-30,315),(-270,-315,-570),(165,-630,270)),0,0,46⟩
/-- Rotation entry 1764 in the panel certificates modulo 47. -/
noncomputable def e47x1764 : Entry := ⟨((-160,95,680),(620,-280,185),(-295,-640,20)),1,0,10⟩
/-- Rotation entry 1765 in the panel certificates modulo 47. -/
noncomputable def e47x1765 : Entry := ⟨((-580,-400,-25),(-400,575,80),(-25,80,-700)),1,0,17⟩
/-- Rotation entry 1766 in the panel certificates modulo 47. -/
noncomputable def e47x1766 : Entry := ⟨((-95,-680,160),(640,-20,295),(280,-185,-620)),1,0,19⟩
/-- Rotation entry 1767 in the panel certificates modulo 47. -/
noncomputable def e47x1767 : Entry := ⟨((-295,-400,500),(-400,545,200),(500,200,455)),1,0,25⟩
/-- Rotation entry 1768 in the panel certificates modulo 47. -/
noncomputable def e47x1768 : Entry := ⟨((-505,440,-220),(220,-80,-665),(-440,-545,-80)),1,0,37⟩
/-- Rotation entry 1769 in the panel certificates modulo 47. -/
noncomputable def e47x1769 : Entry := ⟨((-95,280,640),(680,185,20),(160,-620,295)),1,0,38⟩
/-- Rotation entry 1770 in the panel certificates modulo 47. -/
noncomputable def e47x1770 : Entry := ⟨((-640,95,-280),(295,160,-620),(-20,-680,-185)),1,0,41⟩
/-- Rotation entry 1771 in the panel certificates modulo 47. -/
noncomputable def e47x1771 : Entry := ⟨((-165,162,666),(270,645,-90),(630,-234,213)),0,5,5⟩
/-- Rotation entry 1772 in the panel certificates modulo 47. -/
noncomputable def e47x1772 : Entry := ⟨((-405,90,570),(-90,678,-171),(-570,-171,-378)),0,5,11⟩
/-- Rotation entry 1773 in the panel certificates modulo 47. -/
noncomputable def e47x1773 : Entry := ⟨((-270,-603,246),(315,-354,-522),(-570,90,-405)),0,5,22⟩
/-- Rotation entry 1774 in the panel certificates modulo 47. -/
noncomputable def e47x1774 : Entry := ⟨((90,-603,-354),(405,-246,522),(-570,-270,315)),0,5,29⟩
/-- Rotation entry 1775 in the panel certificates modulo 47. -/
noncomputable def e47x1775 : Entry := ⟨((-315,-558,-294),(-630,294,117),(-30,-315,630)),0,5,31⟩
/-- Rotation entry 1776 in the panel certificates modulo 47. -/
noncomputable def e47x1776 : Entry := ⟨((-630,-165,-270),(165,342,-594),(270,-594,-267)),0,5,44⟩
/-- Rotation entry 1777 in the panel certificates modulo 47. -/
noncomputable def e47x1777 : Entry := ⟨((25,-512,484),(400,409,412),(580,-260,-305)),1,5,20⟩
/-- Rotation entry 1778 in the panel certificates modulo 47. -/
noncomputable def e47x1778 : Entry := ⟨((185,-556,392),(-280,308,569),(-620,-305,-140)),1,5,40⟩
/-- Rotation entry 1779 in the panel certificates modulo 47. -/
noncomputable def e47x1779 : Entry := ⟨((235,470,-470),(470,-470,-235),(470,235,470)),3,0,0⟩
/-- Rotation entry 1780 in the panel certificates modulo 47. -/
noncomputable def e47x1780 : Entry := ⟨((0,564,-423),(0,-423,-564),(-705,0,0)),0,5,0⟩
/-- Rotation entry 1781 in the panel certificates modulo 47. -/
noncomputable def e47x1781 : Entry := ⟨((-94,470,517),(235,-470,470),(658,235,-94)),2,3,0⟩
/-- Rotation entry 1782 in the panel certificates modulo 47. -/
noncomputable def e47x1782 : Entry := ⟨((94,658,-235),(-517,-94,-470),(-470,235,470)),2,4,0⟩
/-- Rotation entry 1783 in the panel certificates modulo 47. -/
noncomputable def e47x1783 : Entry := ⟨((510,270,405),(270,-645,90),(405,90,-570)),0,0,4⟩
/-- Rotation entry 1784 in the panel certificates modulo 47. -/
noncomputable def e47x1784 : Entry := ⟨((-90,270,645),(405,-510,270),(570,405,-90)),0,0,7⟩
/-- Rotation entry 1785 in the panel certificates modulo 47. -/
noncomputable def e47x1785 : Entry := ⟨((-405,570,90),(-510,-405,270),(270,90,645)),0,0,8⟩
/-- Rotation entry 1786 in the panel certificates modulo 47. -/
noncomputable def e47x1786 : Entry := ⟨((-510,405,270),(-270,90,-645),(405,570,-90)),0,0,12⟩
/-- Rotation entry 1787 in the panel certificates modulo 47. -/
noncomputable def e47x1787 : Entry := ⟨((270,510,405),(-645,270,90),(-90,-405,570)),0,0,15⟩
/-- Rotation entry 1788 in the panel certificates modulo 47. -/
noncomputable def e47x1788 : Entry := ⟨((270,405,510),(645,-90,-270),(-90,570,-405)),0,0,17⟩
/-- Rotation entry 1789 in the panel certificates modulo 47. -/
noncomputable def e47x1789 : Entry := ⟨((-90,405,570),(-645,-270,90),(-270,510,-405)),0,0,20⟩
/-- Rotation entry 1790 in the panel certificates modulo 47. -/
noncomputable def e47x1790 : Entry := ⟨((90,645,270),(-570,-90,405),(405,-270,510)),0,0,23⟩
/-- Rotation entry 1791 in the panel certificates modulo 47. -/
noncomputable def e47x1791 : Entry := ⟨((-270,315,-570),(630,-30,-315),(165,630,270)),0,0,25⟩
/-- Rotation entry 1792 in the panel certificates modulo 47. -/
noncomputable def e47x1792 : Entry := ⟨((-270,630,165),(-315,30,-630),(-570,-315,270)),0,0,39⟩
/-- Rotation entry 1793 in the panel certificates modulo 47. -/
noncomputable def e47x1793 : Entry := ⟨((30,315,630),(-630,-270,165),(-315,570,-270)),0,0,41⟩
/-- Rotation entry 1794 in the panel certificates modulo 47. -/
noncomputable def e47x1794 : Entry := ⟨((630,165,270),(315,-270,-570),(30,-630,315)),0,0,44⟩
/-- Rotation entry 1795 in the panel certificates modulo 47. -/
noncomputable def e47x1795 : Entry := ⟨((-165,270,630),(-630,-315,-30),(-270,570,-315)),0,0,45⟩
/-- Rotation entry 1796 in the panel certificates modulo 47. -/
noncomputable def e47x1796 : Entry := ⟨((270,315,570),(165,-630,270),(-630,-30,315)),0,0,46⟩
/-- Rotation entry 1797 in the panel certificates modulo 47. -/
noncomputable def e47x1797 : Entry := ⟨((270,570,-315),(630,-315,-30),(165,270,630)),0,0,48⟩
/-- Rotation entry 1798 in the panel certificates modulo 47. -/
noncomputable def e47x1798 : Entry := ⟨((575,400,-80),(400,-580,-25),(80,25,700)),4,0,6⟩
/-- Rotation entry 1799 in the panel certificates modulo 47. -/
noncomputable def e47x1799 : Entry := ⟨((-20,620,335),(-655,-140,220),(-260,305,-580)),4,0,9⟩
/-- Rotation entry 1800 in the panel certificates modulo 47. -/
noncomputable def e47x1800 : Entry := ⟨((580,-25,-400),(400,80,575),(-25,700,-80)),4,0,18⟩
/-- Rotation entry 1801 in the panel certificates modulo 47. -/
noncomputable def e47x1801 : Entry := ⟨((-185,620,-280),(-680,-160,95),(-20,-295,-640)),4,0,21⟩
/-- Rotation entry 1802 in the panel certificates modulo 47. -/
noncomputable def e47x1802 : Entry := ⟨((80,700,25),(-400,25,580),(575,-80,400)),4,0,24⟩
/-- Rotation entry 1803 in the panel certificates modulo 47. -/
noncomputable def e47x1803 : Entry := ⟨((-200,455,500),(-545,200,-400),(400,500,-295)),4,0,34⟩
/-- Rotation entry 1804 in the panel certificates modulo 47. -/
noncomputable def e47x1804 : Entry := ⟨((160,620,-295),(-95,-280,-640),(-680,185,20)),4,0,43⟩
/-- Rotation entry 1805 in the panel certificates modulo 47. -/
noncomputable def e47x1805 : Entry := ⟨((-165,270,-630),(-594,267,270),(342,594,165)),0,4,27⟩
/-- Rotation entry 1806 in the panel certificates modulo 47. -/
noncomputable def e47x1806 : Entry := ⟨((630,-165,270),(234,-162,-645),(213,666,-90)),0,4,35⟩
/-- Rotation entry 1807 in the panel certificates modulo 47. -/
noncomputable def e47x1807 : Entry := ⟨((-126,618,-315),(30,-315,-630),(693,126,-30)),0,4,40⟩
/-- Rotation entry 1808 in the panel certificates modulo 47. -/
noncomputable def e47x1808 : Entry := ⟨((666,-213,-90),(-165,-630,270),(162,234,645)),0,4,47⟩
/-- Rotation entry 1809 in the panel certificates modulo 47. -/
noncomputable def e47x1809 : Entry := ⟨((470,470,235),(470,-235,-470),(-235,470,-470)),2,0,0⟩
/-- Rotation entry 1810 in the panel certificates modulo 47. -/
noncomputable def e47x1810 : Entry := ⟨((0,0,705),(564,-423,0),(423,564,0)),0,1,0⟩
/-- Rotation entry 1811 in the panel certificates modulo 47. -/
noncomputable def e47x1811 : Entry := ⟨((570,90,405),(405,-270,-510),(-90,-645,270)),0,0,6⟩
/-- Rotation entry 1812 in the panel certificates modulo 47. -/
noncomputable def e47x1812 : Entry := ⟨((-510,405,270),(-405,-570,90),(270,-90,645)),0,0,12⟩
/-- Rotation entry 1813 in the panel certificates modulo 47. -/
noncomputable def e47x1813 : Entry := ⟨((570,-405,-90),(-90,-270,645),(405,510,270)),0,0,21⟩
/-- Rotation entry 1814 in the panel certificates modulo 47. -/
noncomputable def e47x1814 : Entry := ⟨((30,-315,630),(630,-270,-165),(315,570,270)),0,0,34⟩
/-- Rotation entry 1815 in the panel certificates modulo 47. -/
noncomputable def e47x1815 : Entry := ⟨((666,162,-165),(90,-645,-270),(-213,234,-630)),0,4,22⟩
/-- Rotation entry 1816 in the panel certificates modulo 47. -/
noncomputable def e47x1816 : Entry := ⟨((165,-270,630),(-594,267,270),(342,594,165)),0,4,27⟩
/-- Rotation entry 1817 in the panel certificates modulo 47. -/
noncomputable def e47x1817 : Entry := ⟨((630,-165,270),(-213,-666,90),(-234,162,645)),0,4,35⟩
/-- Rotation entry 1818 in the panel certificates modulo 47. -/
noncomputable def e47x1818 : Entry := ⟨((-270,-90,645),(-405,570,-90),(510,405,270)),0,0,9⟩
/-- Rotation entry 1819 in the panel certificates modulo 47. -/
noncomputable def e47x1819 : Entry := ⟨((-90,645,270),(405,270,-510),(-570,90,-405)),0,0,22⟩
/-- Rotation entry 1820 in the panel certificates modulo 47. -/
noncomputable def e47x1820 : Entry := ⟨((90,-270,645),(-405,510,270),(570,405,90)),0,0,24⟩
/-- Rotation entry 1821 in the panel certificates modulo 47. -/
noncomputable def e47x1821 : Entry := ⟨((280,455,-460),(-520,-140,-455),(-385,520,280)),4,0,1⟩
/-- Rotation entry 1822 in the panel certificates modulo 47. -/
noncomputable def e47x1822 : Entry := ⟨((580,-25,-400),(-400,-80,-575),(-25,700,-80)),4,0,18⟩
/-- Rotation entry 1823 in the panel certificates modulo 47. -/
noncomputable def e47x1823 : Entry := ⟨((-570,405,-90),(-405,-510,270),(90,270,645)),0,0,2⟩
/-- Rotation entry 1824 in the panel certificates modulo 47. -/
noncomputable def e47x1824 : Entry := ⟨((270,645,90),(405,-90,-570),(-510,270,-405)),0,0,11⟩
/-- Rotation entry 1825 in the panel certificates modulo 47. -/
noncomputable def e47x1825 : Entry := ⟨((-280,460,-455),(385,-280,-520),(520,455,140)),4,0,10⟩
/-- Rotation entry 1826 in the panel certificates modulo 47. -/
noncomputable def e47x1826 : Entry := ⟨((-80,545,440),(665,-80,220),(-220,-440,505)),4,0,38⟩
/-- Rotation entry 1827 in the panel certificates modulo 47. -/
noncomputable def e47x1827 : Entry := ⟨((505,440,-220),(440,-545,-80),(220,80,665)),4,0,44⟩
/-- Rotation entry 1828 in the panel certificates modulo 47. -/
noncomputable def e47x1828 : Entry := ⟨((-545,440,80),(-440,-505,-220),(80,220,-665)),4,0,47⟩
/-- Rotation entry 1829 in the panel certificates modulo 47. -/
noncomputable def e47x1829 : Entry := ⟨((246,522,405),(603,-354,90),(-270,-315,570)),0,4,28⟩
/-- Rotation entry 1830 in the panel certificates modulo 47. -/
noncomputable def e47x1830 : Entry := ⟨((510,270,-405),(270,-645,-90),(-405,-90,-570)),0,0,10⟩
/-- Rotation entry 1831 in the panel certificates modulo 47. -/
noncomputable def e47x1831 : Entry := ⟨((-90,405,570),(645,270,-90),(-270,510,-405)),0,0,20⟩
/-- Rotation entry 1832 in the panel certificates modulo 47. -/
noncomputable def e47x1832 : Entry := ⟨((-630,270,-165),(-315,-570,270),(-30,315,630)),0,0,40⟩
/-- Rotation entry 1833 in the panel certificates modulo 47. -/
noncomputable def e47x1833 : Entry := ⟨((-20,185,680),(-295,-620,160),(640,-280,95)),4,0,30⟩
/-- Rotation entry 1834 in the panel certificates modulo 47. -/
noncomputable def e47x1834 : Entry := ⟨((-200,455,500),(-545,200,-400),(-400,-500,295)),4,0,34⟩
/-- Rotation entry 1835 in the panel certificates modulo 47. -/
noncomputable def e47x1835 : Entry := ⟨((270,18,651),(-645,-90,270),(-90,699,18)),0,6,19⟩
/-- Rotation entry 1836 in the panel certificates modulo 47. -/
noncomputable def e47x1836 : Entry := ⟨((-510,459,-162),(-270,-462,-459),(-405,-270,510)),0,6,22⟩
/-- Rotation entry 1837 in the panel certificates modulo 47. -/
noncomputable def e47x1837 : Entry := ⟨((405,414,-402),(-510,27,-486),(270,-570,-315)),0,6,27⟩
/-- Rotation entry 1838 in the panel certificates modulo 47. -/
noncomputable def e47x1838 : Entry := ⟨((270,315,-570),(510,-486,-27),(405,402,414)),0,6,28⟩
/-- Rotation entry 1839 in the panel certificates modulo 47. -/
noncomputable def e47x1839 : Entry := ⟨((-645,234,-162),(-90,213,666),(270,630,-165)),0,6,32⟩
/-- Rotation entry 1840 in the panel certificates modulo 47. -/
noncomputable def e47x1840 : Entry := ⟨((-470,470,-235),(-94,235,658),(517,470,-94)),4,2,0⟩
/-- Rotation entry 1841 in the panel certificates modulo 47. -/
noncomputable def e47x1841 : Entry := ⟨((645,90,270),(90,570,-405),(-270,405,510)),0,0,16⟩
/-- Rotation entry 1842 in the panel certificates modulo 47. -/
noncomputable def e47x1842 : Entry := ⟨((-570,270,315),(-315,-630,-30),(270,-165,630)),0,0,38⟩
/-- Rotation entry 1843 in the panel certificates modulo 47. -/
noncomputable def e47x1843 : Entry := ⟨((-270,570,315),(-405,-414,402),(510,-27,486)),0,6,27⟩
/-- Rotation entry 1844 in the panel certificates modulo 47. -/
noncomputable def e47x1844 : Entry := ⟨((-165,342,594),(-630,165,-270),(-270,-594,267)),0,6,35⟩
/-- Rotation entry 1845 in the panel certificates modulo 47. -/
noncomputable def e47x1845 : Entry := ⟨((335,484,388),(220,-505,440),(-580,88,391)),4,6,32⟩
/-- Rotation entry 1846 in the panel certificates modulo 47. -/
noncomputable def e47x1846 : Entry := ⟨((90,570,405),(-270,405,-510),(645,90,-270)),0,0,19⟩
/-- Rotation entry 1847 in the panel certificates modulo 47. -/
noncomputable def e47x1847 : Entry := ⟨((455,-140,520),(460,455,-280),(-280,520,385)),4,0,17⟩
/-- Rotation entry 1848 in the panel certificates modulo 47. -/
noncomputable def e47x1848 : Entry := ⟨((400,80,575),(580,-25,-400),(25,-700,80)),4,0,18⟩
/-- Rotation entry 1849 in the panel certificates modulo 47. -/
noncomputable def e47x1849 : Entry := ⟨((-80,440,545),(-220,505,-440),(665,220,-80)),4,0,32⟩
/-- Rotation entry 1850 in the panel certificates modulo 47. -/
noncomputable def e47x1850 : Entry := ⟨((-20,680,185),(640,95,-280),(-295,160,-620)),4,0,40⟩
/-- Rotation entry 1851 in the panel certificates modulo 47. -/
noncomputable def e47x1851 : Entry := ⟨((405,510,270),(510,-162,-459),(-270,459,-462)),0,6,21⟩
/-- Rotation entry 1852 in the panel certificates modulo 47. -/
noncomputable def e47x1852 : Entry := ⟨((510,162,459),(-270,-459,462),(405,-510,-270)),0,6,24⟩
/-- Rotation entry 1853 in the panel certificates modulo 47. -/
noncomputable def e47x1853 : Entry := ⟨((510,486,27),(405,-402,-414),(-270,315,-570)),0,6,25⟩
/-- Rotation entry 1854 in the panel certificates modulo 47. -/
noncomputable def e47x1854 : Entry := ⟨((0,705,0),(423,0,564),(-564,0,423)),0,2,0⟩
/-- Rotation entry 1855 in the panel certificates modulo 47. -/
noncomputable def e47x1855 : Entry := ⟨((0,423,564),(0,564,-423),(705,0,0)),0,5,0⟩
/-- Rotation entry 1856 in the panel certificates modulo 47. -/
noncomputable def e47x1856 : Entry := ⟨((-270,-315,570),(630,30,315),(-165,630,270)),0,0,28⟩
/-- Rotation entry 1857 in the panel certificates modulo 47. -/
noncomputable def e47x1857 : Entry := ⟨((-620,-185,280),(295,-20,640),(-160,680,95)),1,0,1⟩
/-- Rotation entry 1858 in the panel certificates modulo 47. -/
noncomputable def e47x1858 : Entry := ⟨((-455,520,-140),(-280,-385,-520),(460,280,-455)),1,0,18⟩
/-- Rotation entry 1859 in the panel certificates modulo 47. -/
noncomputable def e47x1859 : Entry := ⟨((400,25,580),(80,-700,-25),(-575,-80,400)),1,0,21⟩
/-- Rotation entry 1860 in the panel certificates modulo 47. -/
noncomputable def e47x1860 : Entry := ⟨((-455,460,280),(-140,-455,520),(-520,-280,-385)),1,0,23⟩
/-- Rotation entry 1861 in the panel certificates modulo 47. -/
noncomputable def e47x1861 : Entry := ⟨((-400,545,200),(-295,-400,500),(-500,-200,-455)),1,0,25⟩
/-- Rotation entry 1862 in the panel certificates modulo 47. -/
noncomputable def e47x1862 : Entry := ⟨((25,-400,580),(700,80,25),(-80,575,400)),3,0,1⟩
/-- Rotation entry 1863 in the panel certificates modulo 47. -/
noncomputable def e47x1863 : Entry := ⟨((-655,220,140),(20,-335,620),(260,580,305)),3,0,10⟩
/-- Rotation entry 1864 in the panel certificates modulo 47. -/
noncomputable def e47x1864 : Entry := ⟨((-640,295,20),(-95,-160,-680),(280,620,-185)),3,0,18⟩
/-- Rotation entry 1865 in the panel certificates modulo 47. -/
noncomputable def e47x1865 : Entry := ⟨((620,-20,335),(-140,-655,220),(-305,260,580)),3,0,21⟩
/-- Rotation entry 1866 in the panel certificates modulo 47. -/
noncomputable def e47x1866 : Entry := ⟨((-80,-25,700),(400,-580,25),(-575,-400,-80)),3,0,23⟩
/-- Rotation entry 1867 in the panel certificates modulo 47. -/
noncomputable def e47x1867 : Entry := ⟨((80,220,665),(545,-440,80),(440,505,-220)),3,0,25⟩
/-- Rotation entry 1868 in the panel certificates modulo 47. -/
noncomputable def e47x1868 : Entry := ⟨((295,500,400),(400,200,-545),(-500,455,-200)),3,0,27⟩
/-- Rotation entry 1869 in the panel certificates modulo 47. -/
noncomputable def e47x1869 : Entry := ⟨((-95,-280,640),(-680,185,-20),(160,620,295)),3,0,29⟩
/-- Rotation entry 1870 in the panel certificates modulo 47. -/
noncomputable def e47x1870 : Entry := ⟨((-20,260,655),(-335,-580,220),(-620,305,-140)),3,0,31⟩
/-- Rotation entry 1871 in the panel certificates modulo 47. -/
noncomputable def e47x1871 : Entry := ⟨((-246,-405,522),(603,90,354),(-270,570,315)),0,2,27⟩
/-- Rotation entry 1872 in the panel certificates modulo 47. -/
noncomputable def e47x1872 : Entry := ⟨((27,510,486),(-414,405,-402),(570,270,-315)),0,2,29⟩
/-- Rotation entry 1873 in the panel certificates modulo 47. -/
noncomputable def e47x1873 : Entry := ⟨((-234,645,-162),(-630,-270,-165),(213,-90,-666)),0,2,31⟩
/-- Rotation entry 1874 in the panel certificates modulo 47. -/
noncomputable def e47x1874 : Entry := ⟨((-315,618,-126),(30,-126,-693),(-630,-315,30)),0,5,27⟩
/-- Rotation entry 1875 in the panel certificates modulo 47. -/
noncomputable def e47x1875 : Entry := ⟨((-570,-270,315),(-405,246,-522),(-90,603,354)),0,5,29⟩
/-- Rotation entry 1876 in the panel certificates modulo 47. -/
noncomputable def e47x1876 : Entry := ⟨((-630,294,117),(-315,-558,-294),(30,315,-630)),0,5,31⟩
/-- Rotation entry 1877 in the panel certificates modulo 47. -/
noncomputable def e47x1877 : Entry := ⟨((545,400,200),(200,-500,455),(-400,295,500)),3,0,35⟩
/-- Rotation entry 1878 in the panel certificates modulo 47. -/
noncomputable def e47x1878 : Entry := ⟨((-270,570,315),(-603,-90,-354),(246,405,-522)),0,2,27⟩
/-- Rotation entry 1879 in the panel certificates modulo 47. -/
noncomputable def e47x1879 : Entry := ⟨((-267,270,594),(-270,-630,165),(-594,165,-342)),0,2,32⟩
/-- Rotation entry 1880 in the panel certificates modulo 47. -/
noncomputable def e47x1880 : Entry := ⟨((-126,315,-618),(693,30,-126),(30,630,315)),0,2,35⟩
/-- Rotation entry 1881 in the panel certificates modulo 47. -/
noncomputable def e47x1881 : Entry := ⟨((-510,405,-270),(270,-90,-645),(-405,-570,-90)),0,0,1⟩
/-- Rotation entry 1882 in the panel certificates modulo 47. -/
noncomputable def e47x1882 : Entry := ⟨((20,640,295),(185,280,-620),(680,-95,160)),4,0,3⟩
/-- Rotation entry 1883 in the panel certificates modulo 47. -/
noncomputable def e47x1883 : Entry := ⟨((280,185,620),(95,-680,160),(-640,-20,295)),4,0,14⟩
/-- Rotation entry 1884 in the panel certificates modulo 47. -/
noncomputable def e47x1884 : Entry := ⟨((-440,80,545),(-220,-665,-80),(505,-220,440)),4,0,31⟩
/-- Rotation entry 1885 in the panel certificates modulo 47. -/
noncomputable def e47x1885 : Entry := ⟨((171,570,378),(678,-90,-171),(-90,405,-570)),0,2,18⟩
/-- Rotation entry 1886 in the panel certificates modulo 47. -/
noncomputable def e47x1886 : Entry := ⟨((459,510,162),(270,-405,510),(462,-270,-459)),0,2,19⟩
/-- Rotation entry 1887 in the panel certificates modulo 47. -/
noncomputable def e47x1887 : Entry := ⟨((470,-235,-470),(470,470,235),(235,-470,470)),2,0,0⟩
/-- Rotation entry 1888 in the panel certificates modulo 47. -/
noncomputable def e47x1888 : Entry := ⟨((-235,-470,470),(-470,-235,-470),(470,-470,-235)),3,0,0⟩
/-- Rotation entry 1889 in the panel certificates modulo 47. -/
noncomputable def e47x1889 : Entry := ⟨((0,-564,-423),(705,0,0),(0,-423,564)),0,6,0⟩
/-- Rotation entry 1890 in the panel certificates modulo 47. -/
noncomputable def e47x1890 : Entry := ⟨((270,-645,-90),(510,270,-405),(405,90,570)),0,0,10⟩
/-- Rotation entry 1891 in the panel certificates modulo 47. -/
noncomputable def e47x1891 : Entry := ⟨((510,-270,405),(405,-90,-570),(-270,-645,-90)),0,0,11⟩
/-- Rotation entry 1892 in the panel certificates modulo 47. -/
noncomputable def e47x1892 : Entry := ⟨((-270,-510,405),(-645,270,-90),(90,405,570)),0,0,13⟩
/-- Rotation entry 1893 in the panel certificates modulo 47. -/
noncomputable def e47x1893 : Entry := ⟨((90,-570,405),(-645,90,270),(270,405,510)),0,0,17⟩
/-- Rotation entry 1894 in the panel certificates modulo 47. -/
noncomputable def e47x1894 : Entry := ⟨((-90,-570,-405),(645,90,-270),(270,-405,510)),0,0,19⟩
/-- Rotation entry 1895 in the panel certificates modulo 47. -/
noncomputable def e47x1895 : Entry := ⟨((-90,-270,645),(570,-405,-90),(-405,-510,-270)),0,0,21⟩
/-- Rotation entry 1896 in the panel certificates modulo 47. -/
noncomputable def e47x1896 : Entry := ⟨((630,-270,-165),(30,-315,630),(-315,-570,-270)),0,0,34⟩
/-- Rotation entry 1897 in the panel certificates modulo 47. -/
noncomputable def e47x1897 : Entry := ⟨((270,-165,-630),(570,-270,315),(-315,-630,30)),0,0,36⟩
/-- Rotation entry 1898 in the panel certificates modulo 47. -/
noncomputable def e47x1898 : Entry := ⟨((-315,-570,270),(-630,270,-165),(30,-315,-630)),0,0,40⟩
/-- Rotation entry 1899 in the panel certificates modulo 47. -/
noncomputable def e47x1899 : Entry := ⟨((570,-315,270),(315,30,-630),(-270,-630,-165)),0,0,42⟩
/-- Rotation entry 1900 in the panel certificates modulo 47. -/
noncomputable def e47x1900 : Entry := ⟨((630,-315,-30),(270,570,-315),(-165,-270,-630)),0,0,48⟩
/-- Rotation entry 1901 in the panel certificates modulo 47. -/
noncomputable def e47x1901 : Entry := ⟨((-520,-140,-455),(280,455,-460),(385,-520,-280)),4,0,1⟩
/-- Rotation entry 1902 in the panel certificates modulo 47. -/
noncomputable def e47x1902 : Entry := ⟨((-80,-400,575),(-25,580,400),(-700,25,-80)),4,0,5⟩
/-- Rotation entry 1903 in the panel certificates modulo 47. -/
noncomputable def e47x1903 : Entry := ⟨((-575,-400,80),(-80,-25,-700),(400,-580,-25)),4,0,6⟩
/-- Rotation entry 1904 in the panel certificates modulo 47. -/
noncomputable def e47x1904 : Entry := ⟨((280,-385,-520),(460,-280,455),(-455,-520,140)),4,0,15⟩
/-- Rotation entry 1905 in the panel certificates modulo 47. -/
noncomputable def e47x1905 : Entry := ⟨((-400,-575,-80),(-25,-80,700),(-580,400,25)),4,0,16⟩
/-- Rotation entry 1906 in the panel certificates modulo 47. -/
noncomputable def e47x1906 : Entry := ⟨((400,-25,-580),(-575,80,-400),(-80,-700,-25)),4,0,24⟩
/-- Rotation entry 1907 in the panel certificates modulo 47. -/
noncomputable def e47x1907 : Entry := ⟨((-655,-260,-20),(140,-305,-620),(220,-580,335)),4,0,26⟩
/-- Rotation entry 1908 in the panel certificates modulo 47. -/
noncomputable def e47x1908 : Entry := ⟨((-505,-440,220),(-220,-80,-665),(440,-545,-80)),4,0,44⟩
/-- Rotation entry 1909 in the panel certificates modulo 47. -/
noncomputable def e47x1909 : Entry := ⟨((-440,-505,-220),(-545,440,80),(-80,-220,665)),4,0,47⟩
/-- Rotation entry 1910 in the panel certificates modulo 47. -/
noncomputable def e47x1910 : Entry := ⟨((18,-270,-651),(-90,645,-270),(-699,-90,18)),0,2,3⟩
/-- Rotation entry 1911 in the panel certificates modulo 47. -/
noncomputable def e47x1911 : Entry := ⟨((-405,-270,510),(-414,570,-27),(-402,-315,-486)),0,2,22⟩
/-- Rotation entry 1912 in the panel certificates modulo 47. -/
noncomputable def e47x1912 : Entry := ⟨((-90,-645,-270),(-699,90,18),(18,270,-651)),0,2,23⟩
/-- Rotation entry 1913 in the panel certificates modulo 47. -/
noncomputable def e47x1913 : Entry := ⟨((-603,-90,-354),(-270,570,315),(-246,-405,522)),0,2,27⟩
/-- Rotation entry 1914 in the panel certificates modulo 47. -/
noncomputable def e47x1914 : Entry := ⟨((-270,-630,165),(-267,270,594),(594,-165,342)),0,2,32⟩
/-- Rotation entry 1915 in the panel certificates modulo 47. -/
noncomputable def e47x1915 : Entry := ⟨((-666,-162,-165),(213,-234,-630),(90,-645,270)),0,4,3⟩
/-- Rotation entry 1916 in the panel certificates modulo 47. -/
noncomputable def e47x1916 : Entry := ⟨((90,-645,-270),(666,162,-165),(213,-234,630)),0,4,22⟩
/-- Rotation entry 1917 in the panel certificates modulo 47. -/
noncomputable def e47x1917 : Entry := ⟨((171,-678,90),(378,171,570),(-570,-90,405)),0,4,23⟩
/-- Rotation entry 1918 in the panel certificates modulo 47. -/
noncomputable def e47x1918 : Entry := ⟨((126,-693,-30),(315,30,630),(-618,-126,315)),0,4,32⟩
/-- Rotation entry 1919 in the panel certificates modulo 47. -/
noncomputable def e47x1919 : Entry := ⟨((234,-162,-645),(630,-165,270),(-213,-666,90)),0,4,35⟩
/-- Rotation entry 1920 in the panel certificates modulo 47. -/
noncomputable def e47x1920 : Entry := ⟨((-377,-580,-136),(-260,305,-580),(-536,260,377)),4,2,9⟩
/-- Rotation entry 1921 in the panel certificates modulo 47. -/
noncomputable def e47x1921 : Entry := ⟨((-335,-220,-580),(388,440,-391),(484,-505,-88)),4,2,35⟩
/-- Rotation entry 1922 in the panel certificates modulo 47. -/
noncomputable def e47x1922 : Entry := ⟨((409,-412,-400),(-260,305,-580),(512,484,25)),4,4,9⟩
/-- Rotation entry 1923 in the panel certificates modulo 47. -/
noncomputable def e47x1923 : Entry := ⟨((-679,-128,-140),(-80,665,-220),(172,-196,-655)),4,4,27⟩
/-- Rotation entry 1924 in the panel certificates modulo 47. -/
noncomputable def e47x1924 : Entry := ⟨((-235,-470,-470),(-470,-235,470),(-470,470,-235)),4,0,0⟩
/-- Rotation entry 1925 in the panel certificates modulo 47. -/
noncomputable def e47x1925 : Entry := ⟨((-280,-455,460),(385,-520,-280),(-520,-140,-455)),4,0,1⟩
/-- Rotation entry 1926 in the panel certificates modulo 47. -/
noncomputable def e47x1926 : Entry := ⟨((-655,-140,220),(-20,620,335),(260,-305,580)),4,0,9⟩
/-- Rotation entry 1927 in the panel certificates modulo 47. -/
noncomputable def e47x1927 : Entry := ⟨((-140,-220,-655),(305,580,-260),(-620,335,20)),4,0,23⟩
/-- Rotation entry 1928 in the panel certificates modulo 47. -/
noncomputable def e47x1928 : Entry := ⟨((90,-645,270),(-699,-90,18),(18,-270,-651)),0,2,3⟩
/-- Rotation entry 1929 in the panel certificates modulo 47. -/
noncomputable def e47x1929 : Entry := ⟨((459,-510,162),(-462,-270,459),(-270,-405,-510)),0,2,17⟩
/-- Rotation entry 1930 in the panel certificates modulo 47. -/
noncomputable def e47x1930 : Entry := ⟨((213,-234,-630),(666,162,165),(-90,645,-270)),0,4,3⟩
/-- Rotation entry 1931 in the panel certificates modulo 47. -/
noncomputable def e47x1931 : Entry := ⟨((171,-378,-570),(-90,570,-405),(678,171,90)),0,4,17⟩
/-- Rotation entry 1932 in the panel certificates modulo 47. -/
noncomputable def e47x1932 : Entry := ⟨((-213,-666,90),(630,-165,270),(234,-162,-645)),0,4,35⟩
/-- Rotation entry 1933 in the panel certificates modulo 47. -/
noncomputable def e47x1933 : Entry := ⟨((30,-630,-315),(630,165,-270),(-315,270,-570)),0,0,30⟩
/-- Rotation entry 1934 in the panel certificates modulo 47. -/
noncomputable def e47x1934 : Entry := ⟨((-680,95,-160),(20,640,295),(185,280,-620)),4,0,3⟩
/-- Rotation entry 1935 in the panel certificates modulo 47. -/
noncomputable def e47x1935 : Entry := ⟨((162,-645,-234),(666,90,213),(-165,-270,630)),0,2,26⟩
/-- Rotation entry 1936 in the panel certificates modulo 47. -/
noncomputable def e47x1936 : Entry := ⟨((-594,165,-342),(270,630,-165),(267,-270,-594)),0,2,32⟩
/-- Rotation entry 1937 in the panel certificates modulo 47. -/
noncomputable def e47x1937 : Entry := ⟨((-117,-294,-630),(630,-315,30),(294,558,-315)),0,4,26⟩
/-- Rotation entry 1938 in the panel certificates modulo 47. -/
noncomputable def e47x1938 : Entry := ⟨((-594,267,270),(-165,270,-630),(-342,-594,-165)),0,4,27⟩
/-- Rotation entry 1939 in the panel certificates modulo 47. -/
noncomputable def e47x1939 : Entry := ⟨((235,-470,470),(-94,470,517),(-658,-235,94)),2,3,0⟩
/-- Rotation entry 1940 in the panel certificates modulo 47. -/
noncomputable def e47x1940 : Entry := ⟨((-517,-94,-470),(94,658,-235),(470,-235,-470)),2,4,0⟩
/-- Rotation entry 1941 in the panel certificates modulo 47. -/
noncomputable def e47x1941 : Entry := ⟨((305,-580,-260),(620,335,-20),(140,-220,655)),2,0,3⟩
/-- Rotation entry 1942 in the panel certificates modulo 47. -/
noncomputable def e47x1942 : Entry := ⟨((455,-460,280),(520,280,-385),(-140,-455,-520)),2,0,6⟩
/-- Rotation entry 1943 in the panel certificates modulo 47. -/
noncomputable def e47x1943 : Entry := ⟨((280,-620,185),(-95,160,680),(640,295,20)),2,0,15⟩
/-- Rotation entry 1944 in the panel certificates modulo 47. -/
noncomputable def e47x1944 : Entry := ⟨((-400,-580,25),(575,-400,-80),(80,-25,700)),2,0,22⟩
/-- Rotation entry 1945 in the panel certificates modulo 47. -/
noncomputable def e47x1945 : Entry := ⟨((185,-280,-620),(680,95,160),(20,-640,295)),2,0,23⟩
/-- Rotation entry 1946 in the panel certificates modulo 47. -/
noncomputable def e47x1946 : Entry := ⟨((-620,-20,335),(305,260,580),(140,-655,220)),2,0,24⟩
/-- Rotation entry 1947 in the panel certificates modulo 47. -/
noncomputable def e47x1947 : Entry := ⟨((-500,-455,200),(400,-200,545),(295,-500,-400)),2,0,26⟩
/-- Rotation entry 1948 in the panel certificates modulo 47. -/
noncomputable def e47x1948 : Entry := ⟨((-440,-545,80),(-220,80,-665),(-505,440,220)),2,0,35⟩
/-- Rotation entry 1949 in the panel certificates modulo 47. -/
noncomputable def e47x1949 : Entry := ⟨((-335,220,-580),(-620,-140,305),(20,-655,-260)),2,0,44⟩
/-- Rotation entry 1950 in the panel certificates modulo 47. -/
noncomputable def e47x1950 : Entry := ⟨((440,-545,-80),(505,440,-220),(-220,-80,-665)),4,0,44⟩
/-- Rotation entry 1951 in the panel certificates modulo 47. -/
noncomputable def e47x1951 : Entry := ⟨((-90,-570,405),(603,-270,-246),(-354,-315,-522)),0,2,16⟩
/-- Rotation entry 1952 in the panel certificates modulo 47. -/
noncomputable def e47x1952 : Entry := ⟨((-630,30,-315),(294,315,-558),(117,-630,-294)),0,2,47⟩
/-- Rotation entry 1953 in the panel certificates modulo 47. -/
noncomputable def e47x1953 : Entry := ⟨((-594,267,270),(165,-270,630),(-342,-594,-165)),0,4,27⟩
/-- Rotation entry 1954 in the panel certificates modulo 47. -/
noncomputable def e47x1954 : Entry := ⟨((-260,-305,-580),(20,620,-335),(655,-140,-220)),2,0,1⟩
/-- Rotation entry 1955 in the panel certificates modulo 47. -/
noncomputable def e47x1955 : Entry := ⟨((-385,-280,520),(280,460,455),(-520,455,-140)),2,0,5⟩
/-- Rotation entry 1956 in the panel certificates modulo 47. -/
noncomputable def e47x1956 : Entry := ⟨((-335,-620,20),(-220,140,655),(580,-305,260)),2,0,17⟩
/-- Rotation entry 1957 in the panel certificates modulo 47. -/
noncomputable def e47x1957 : Entry := ⟨((440,-505,220),(-80,220,665),(-545,-440,80)),2,0,28⟩
/-- Rotation entry 1958 in the panel certificates modulo 47. -/
noncomputable def e47x1958 : Entry := ⟨((-522,-315,354),(246,270,603),(-405,570,-90)),0,2,9⟩
/-- Rotation entry 1959 in the panel certificates modulo 47. -/
noncomputable def e47x1959 : Entry := ⟨((-666,165,162),(-90,270,-645),(-213,-630,-234)),0,2,24⟩
/-- Rotation entry 1960 in the panel certificates modulo 47. -/
noncomputable def e47x1960 : Entry := ⟨((-294,-315,558),(-117,630,294),(630,-30,315)),0,2,47⟩
/-- Rotation entry 1961 in the panel certificates modulo 47. -/
noncomputable def e47x1961 : Entry := ⟨((246,-405,-522),(-603,90,-354),(-270,-570,315)),0,2,48⟩
/-- Rotation entry 1962 in the panel certificates modulo 47. -/
noncomputable def e47x1962 : Entry := ⟨((-117,-294,630),(294,558,315),(630,-315,-30)),0,4,48⟩
/-- Rotation entry 1963 in the panel certificates modulo 47. -/
noncomputable def e47x1963 : Entry := ⟨((281,-608,220),(508,356,335),(-400,25,580)),4,4,24⟩
/-- Rotation entry 1964 in the panel certificates modulo 47. -/
noncomputable def e47x1964 : Entry := ⟨((-570,90,405),(-90,645,-270),(-405,-270,-510)),0,0,3⟩
/-- Rotation entry 1965 in the panel certificates modulo 47. -/
noncomputable def e47x1965 : Entry := ⟨((-700,25,-80),(80,400,-575),(-25,580,400)),4,0,5⟩
/-- Rotation entry 1966 in the panel certificates modulo 47. -/
noncomputable def e47x1966 : Entry := ⟨((400,-580,-25),(575,400,-80),(-80,-25,-700)),4,0,6⟩
/-- Rotation entry 1967 in the panel certificates modulo 47. -/
noncomputable def e47x1967 : Entry := ⟨((295,-640,20),(620,280,-185),(-160,-95,-680)),4,0,11⟩
/-- Rotation entry 1968 in the panel certificates modulo 47. -/
noncomputable def e47x1968 : Entry := ⟨((20,-680,-185),(-295,160,-620),(-640,-95,280)),4,0,40⟩
/-- Rotation entry 1969 in the panel certificates modulo 47. -/
noncomputable def e47x1969 : Entry := ⟨((-295,400,-500),(500,-200,-455),(-400,-545,-200)),4,0,28⟩
/-- Rotation entry 1970 in the panel certificates modulo 47. -/
noncomputable def e47x1970 : Entry := ⟨((305,-620,-140),(580,335,-220),(-260,20,-655)),4,0,42⟩
/-- Rotation entry 1971 in the panel certificates modulo 47. -/
noncomputable def e47x1971 : Entry := ⟨((-235,-470,-470),(94,-517,470),(658,-94,-235)),4,4,0⟩
/-- Rotation entry 1972 in the panel certificates modulo 47. -/
noncomputable def e47x1972 : Entry := ⟨((-400,25,580),(80,700,25),(-575,80,-400)),4,0,24⟩
/-- Rotation entry 1973 in the panel certificates modulo 47. -/
noncomputable def e47x1973 : Entry := ⟨((-220,-440,505),(-665,80,-220),(80,-545,-440)),4,0,38⟩
/-- Rotation entry 1974 in the panel certificates modulo 47. -/
noncomputable def e47x1974 : Entry := ⟨((171,-678,-90),(378,171,-570),(570,90,405)),0,4,6⟩
/-- Rotation entry 1975 in the panel certificates modulo 47. -/
noncomputable def e47x1975 : Entry := ⟨((-165,-630,270),(666,-213,-90),(-162,-234,-645)),0,4,47⟩
/-- Rotation entry 1976 in the panel certificates modulo 47. -/
noncomputable def e47x1976 : Entry := ⟨((-30,-630,-315),(-630,165,-270),(-315,-270,570)),0,0,35⟩
/-- Rotation entry 1977 in the panel certificates modulo 47. -/
noncomputable def e47x1977 : Entry := ⟨((80,-25,700),(575,-400,-80),(-400,-580,25)),2,0,22⟩
/-- Rotation entry 1978 in the panel certificates modulo 47. -/
noncomputable def e47x1978 : Entry := ⟨((500,-400,295),(200,545,400),(-455,-200,500)),2,0,32⟩
/-- Rotation entry 1979 in the panel certificates modulo 47. -/
noncomputable def e47x1979 : Entry := ⟨((-440,-80,545),(-505,-220,-440),(220,-665,80)),2,0,40⟩
/-- Rotation entry 1980 in the panel certificates modulo 47. -/
noncomputable def e47x1980 : Entry := ⟨((-645,-90,-270),(234,213,-630),(162,-666,-165)),0,4,16⟩
/-- Rotation entry 1981 in the panel certificates modulo 47. -/
noncomputable def e47x1981 : Entry := ⟨((-316,-487,400),(-113,484,500),(620,-160,295)),2,4,27⟩
/-- Rotation entry 1982 in the panel certificates modulo 47. -/
noncomputable def e47x1982 : Entry := ⟨((-620,-140,305),(-217,656,-140),(-256,-217,-620)),2,4,44⟩
/-- Rotation entry 1983 in the panel certificates modulo 47. -/
noncomputable def e47x1983 : Entry := ⟨((4,-647,-280),(497,-196,460),(500,200,-455)),2,4,47⟩
/-- Rotation entry 1984 in the panel certificates modulo 47. -/
noncomputable def e47x1984 : Entry := ⟨((0,-705,0),(-564,0,-423),(-423,0,564)),0,3,0⟩
/-- Rotation entry 1985 in the panel certificates modulo 47. -/
noncomputable def e47x1985 : Entry := ⟨((470,-235,470),(-517,-94,470),(-94,-658,-235)),1,4,0⟩
/-- Rotation entry 1986 in the panel certificates modulo 47. -/
noncomputable def e47x1986 : Entry := ⟨((470,-517,94),(-235,-94,658),(-470,-470,-235)),2,5,0⟩
/-- Rotation entry 1987 in the panel certificates modulo 47. -/
noncomputable def e47x1987 : Entry := ⟨((-570,-405,-90),(405,-510,-270),(90,-270,645)),0,0,24⟩
/-- Rotation entry 1988 in the panel certificates modulo 47. -/
noncomputable def e47x1988 : Entry := ⟨((-270,-630,165),(-315,-30,-630),(570,-315,-270)),0,0,32⟩
/-- Rotation entry 1989 in the panel certificates modulo 47. -/
noncomputable def e47x1989 : Entry := ⟨((315,-630,-30),(-570,-270,-315),(-270,-165,630)),0,0,43⟩
/-- Rotation entry 1990 in the panel certificates modulo 47. -/
noncomputable def e47x1990 : Entry := ⟨((-95,160,680),(-280,620,-185),(-640,-295,-20)),2,0,15⟩
/-- Rotation entry 1991 in the panel certificates modulo 47. -/
noncomputable def e47x1991 : Entry := ⟨((160,-620,-295),(680,185,-20),(95,-280,640)),2,0,36⟩
/-- Rotation entry 1992 in the panel certificates modulo 47. -/
noncomputable def e47x1992 : Entry := ⟨((295,-620,-160),(-20,-185,680),(-640,-280,-95)),2,0,37⟩
/-- Rotation entry 1993 in the panel certificates modulo 47. -/
noncomputable def e47x1993 : Entry := ⟨((-620,-140,305),(-335,220,-580),(-20,655,260)),2,0,44⟩
/-- Rotation entry 1994 in the panel certificates modulo 47. -/
noncomputable def e47x1994 : Entry := ⟨((-140,-220,655),(-620,335,-20),(305,580,260)),3,0,6⟩
/-- Rotation entry 1995 in the panel certificates modulo 47. -/
noncomputable def e47x1995 : Entry := ⟨((-20,-655,-260),(-620,140,-305),(-335,-220,580)),3,0,37⟩
/-- Rotation entry 1996 in the panel certificates modulo 47. -/
noncomputable def e47x1996 : Entry := ⟨((-620,-295,160),(-185,20,-680),(280,-640,-95)),3,0,47⟩
/-- Rotation entry 1997 in the panel certificates modulo 47. -/
noncomputable def e47x1997 : Entry := ⟨((-678,-171,-90),(-90,570,-405),(-171,378,570)),0,4,17⟩
/-- Rotation entry 1998 in the panel certificates modulo 47. -/
noncomputable def e47x1998 : Entry := ⟨((-267,-594,270),(594,-342,-165),(-270,-165,-630)),0,4,29⟩
/-- Rotation entry 1999 in the panel certificates modulo 47. -/
noncomputable def e47x1999 : Entry := ⟨((-315,270,570),(-522,246,-405),(-354,-603,90)),0,4,44⟩
/-- Rotation entry 2000 in the panel certificates modulo 47. -/
noncomputable def e47x2000 : Entry := ⟨((-580,-25,-400),(25,700,-80),(-400,80,575)),1,0,15⟩
/-- Rotation entry 2001 in the panel certificates modulo 47. -/
noncomputable def e47x2001 : Entry := ⟨((-220,-580,335),(-140,-305,-620),(655,-260,-20)),1,0,27⟩
/-- Rotation entry 2002 in the panel certificates modulo 47. -/
noncomputable def e47x2002 : Entry := ⟨((260,-655,20),(580,220,-335),(305,140,620)),1,0,36⟩
/-- Rotation entry 2003 in the panel certificates modulo 47. -/
noncomputable def e47x2003 : Entry := ⟨((-440,-545,-80),(505,-440,220),(220,-80,-665)),1,0,37⟩
/-- Rotation entry 2004 in the panel certificates modulo 47. -/
noncomputable def e47x2004 : Entry := ⟨((335,-580,-220),(620,305,140),(-20,-260,655)),1,0,40⟩
/-- Rotation entry 2005 in the panel certificates modulo 47. -/
noncomputable def e47x2005 : Entry := ⟨((-580,-305,260),(-220,-140,-655),(335,-620,20)),3,0,16⟩
/-- Rotation entry 2006 in the panel certificates modulo 47. -/
noncomputable def e47x2006 : Entry := ⟨((-640,-20,-295),(95,-680,-160),(-280,-185,620)),3,0,17⟩
/-- Rotation entry 2007 in the panel certificates modulo 47. -/
noncomputable def e47x2007 : Entry := ⟨((-95,-280,640),(160,620,295),(-680,185,-20)),3,0,29⟩
/-- Rotation entry 2008 in the panel certificates modulo 47. -/
noncomputable def e47x2008 : Entry := ⟨((-640,280,95),(20,-185,680),(-295,-620,-160)),3,0,44⟩
/-- Rotation entry 2009 in the panel certificates modulo 47. -/
noncomputable def e47x2009 : Entry := ⟨((-90,-405,570),(-354,522,315),(603,246,270)),0,4,15⟩
/-- Rotation entry 2010 in the panel certificates modulo 47. -/
noncomputable def e47x2010 : Entry := ⟨((-470,-470,235),(-94,-235,-658),(-517,470,-94)),1,3,0⟩
/-- Rotation entry 2011 in the panel certificates modulo 47. -/
noncomputable def e47x2011 : Entry := ⟨((140,-220,-655),(-305,580,-260),(-620,-335,-20)),1,0,22⟩
/-- Rotation entry 2012 in the panel certificates modulo 47. -/
noncomputable def e47x2012 : Entry := ⟨((-185,-620,280),(20,-295,-640),(680,-160,95)),1,0,24⟩
/-- Rotation entry 2013 in the panel certificates modulo 47. -/
noncomputable def e47x2013 : Entry := ⟨((545,-400,200),(400,295,-500),(-200,-500,-455)),1,0,44⟩
/-- Rotation entry 2014 in the panel certificates modulo 47. -/
noncomputable def e47x2014 : Entry := ⟨((-658,94,-235),(235,470,-470),(94,-517,-470)),3,4,0⟩
/-- Rotation entry 2015 in the panel certificates modulo 47. -/
noncomputable def e47x2015 : Entry := ⟨((-517,-94,470),(470,-235,470),(94,658,235)),1,4,0⟩
/-- Rotation entry 2016 in the panel certificates modulo 47. -/
noncomputable def e47x2016 : Entry := ⟨((405,-90,570),(510,-270,-405),(-270,-645,90)),0,0,5⟩
/-- Rotation entry 2017 in the panel certificates modulo 47. -/
noncomputable def e47x2017 : Entry := ⟨((270,570,315),(165,270,-630),(630,-315,30)),0,0,26⟩
/-- Rotation entry 2018 in the panel certificates modulo 47. -/
noncomputable def e47x2018 : Entry := ⟨((-30,-315,630),(-630,-270,-165),(315,-570,-270)),0,0,31⟩
/-- Rotation entry 2019 in the panel certificates modulo 47. -/
noncomputable def e47x2019 : Entry := ⟨((20,-335,620),(-655,220,140),(260,580,305)),3,0,10⟩
/-- Rotation entry 2020 in the panel certificates modulo 47. -/
noncomputable def e47x2020 : Entry := ⟨((95,160,680),(-640,295,20),(-280,-620,185)),3,0,18⟩
/-- Rotation entry 2021 in the panel certificates modulo 47. -/
noncomputable def e47x2021 : Entry := ⟨((295,500,400),(-500,455,-200),(400,200,-545)),3,0,27⟩
/-- Rotation entry 2022 in the panel certificates modulo 47. -/
noncomputable def e47x2022 : Entry := ⟨((-545,200,400),(-400,-500,-295),(200,-455,500)),3,0,40⟩
/-- Rotation entry 2023 in the panel certificates modulo 47. -/
noncomputable def e47x2023 : Entry := ⟨((-630,30,315),(117,-630,294),(294,315,558)),0,3,25⟩
/-- Rotation entry 2024 in the panel certificates modulo 47. -/
noncomputable def e47x2024 : Entry := ⟨((267,270,594),(-594,-165,342),(-270,630,-165)),0,3,33⟩
/-- Rotation entry 2025 in the panel certificates modulo 47. -/
noncomputable def e47x2025 : Entry := ⟨((354,603,90),(-315,270,-570),(522,-246,-405)),0,4,30⟩
/-- Rotation entry 2026 in the panel certificates modulo 47. -/
noncomputable def e47x2026 : Entry := ⟨((570,315,270),(-27,486,-510),(414,-402,-405)),0,4,33⟩
/-- Rotation entry 2027 in the panel certificates modulo 47. -/
noncomputable def e47x2027 : Entry := ⟨((270,-315,570),(405,-402,-414),(-510,-486,-27)),0,6,25⟩
/-- Rotation entry 2028 in the panel certificates modulo 47. -/
noncomputable def e47x2028 : Entry := ⟨((270,-594,267),(630,165,-270),(165,342,594)),0,6,30⟩
/-- Rotation entry 2029 in the panel certificates modulo 47. -/
noncomputable def e47x2029 : Entry := ⟨((-235,658,-94),(-470,-235,-470),(470,94,-517)),3,6,0⟩
/-- Rotation entry 2030 in the panel certificates modulo 47. -/
noncomputable def e47x2030 : Entry := ⟨((-90,270,645),(-570,-405,90),(-405,510,-270)),0,0,7⟩
/-- Rotation entry 2031 in the panel certificates modulo 47. -/
noncomputable def e47x2031 : Entry := ⟨((140,520,455),(455,280,-460),(-520,385,-280)),3,0,24⟩
/-- Rotation entry 2032 in the panel certificates modulo 47. -/
noncomputable def e47x2032 : Entry := ⟨((-30,630,315),(693,-30,126),(-126,-315,618)),0,3,30⟩
/-- Rotation entry 2033 in the panel certificates modulo 47. -/
noncomputable def e47x2033 : Entry := ⟨((-270,630,-165),(-645,-234,162),(90,213,666)),0,6,33⟩
/-- Rotation entry 2034 in the panel certificates modulo 47. -/
noncomputable def e47x2034 : Entry := ⟨((680,160,95),(185,-620,-280),(20,295,-640)),3,0,2⟩
/-- Rotation entry 2035 in the panel certificates modulo 47. -/
noncomputable def e47x2035 : Entry := ⟨((-140,455,520),(-520,280,-385),(-455,-460,280)),3,0,3⟩
/-- Rotation entry 2036 in the panel certificates modulo 47. -/
noncomputable def e47x2036 : Entry := ⟨((455,-200,500),(500,400,-295),(200,-545,-400)),3,0,33⟩
/-- Rotation entry 2037 in the panel certificates modulo 47. -/
noncomputable def e47x2037 : Entry := ⟨((-160,295,620),(95,640,-280),(680,-20,185)),3,0,39⟩
/-- Rotation entry 2038 in the panel certificates modulo 47. -/
noncomputable def e47x2038 : Entry := ⟨((117,630,294),(-294,315,-558),(-630,-30,315)),0,3,46⟩
/-- Rotation entry 2039 in the panel certificates modulo 47. -/
noncomputable def e47x2039 : Entry := ⟨((-162,-234,645),(-666,213,-90),(-165,-630,-270)),0,4,25⟩
/-- Rotation entry 2040 in the panel certificates modulo 47. -/
noncomputable def e47x2040 : Entry := ⟨((603,-354,90),(270,315,-570),(246,522,405)),0,4,28⟩
/-- Rotation entry 2041 in the panel certificates modulo 47. -/
noncomputable def e47x2041 : Entry := ⟨((30,693,126),(630,30,-315),(315,-126,618)),0,6,46⟩
/-- Rotation entry 2042 in the panel certificates modulo 47. -/
noncomputable def e47x2042 : Entry := ⟨((-470,517,94),(-470,-470,235),(235,94,658)),1,6,0⟩
/-- Rotation entry 2043 in the panel certificates modulo 47. -/
noncomputable def e47x2043 : Entry := ⟨((-30,315,630),(315,570,-270),(630,-270,165)),0,0,40⟩
/-- Rotation entry 2044 in the panel certificates modulo 47. -/
noncomputable def e47x2044 : Entry := ⟨((-455,280,460),(-520,-385,-280),(140,-520,455)),1,0,2⟩
/-- Rotation entry 2045 in the panel certificates modulo 47. -/
noncomputable def e47x2045 : Entry := ⟨((620,-280,185),(160,-95,-680),(295,640,-20)),1,0,10⟩
/-- Rotation entry 2046 in the panel certificates modulo 47. -/
noncomputable def e47x2046 : Entry := ⟨((620,335,20),(-305,580,-260),(-140,220,655)),1,0,22⟩
/-- Rotation entry 2047 in the panel certificates modulo 47. -/
noncomputable def e47x2047 : Entry := ⟨((680,-160,95),(20,-295,-640),(-185,-620,280)),1,0,24⟩
/-- Rotation entry 2048 in the panel certificates modulo 47. -/
noncomputable def e47x2048 : Entry := ⟨((665,-220,80),(-220,-505,440),(80,440,545)),1,0,33⟩
/-- Rotation entry 2049 in the panel certificates modulo 47. -/
noncomputable def e47x2049 : Entry := ⟨((500,455,200),(400,-200,-545),(295,-500,400)),1,0,48⟩
/-- Rotation entry 2050 in the panel certificates modulo 47. -/
noncomputable def e47x2050 : Entry := ⟨((-402,-315,486),(-414,570,27),(405,270,510)),0,3,3⟩
/-- Rotation entry 2051 in the panel certificates modulo 47. -/
noncomputable def e47x2051 : Entry := ⟨((165,-270,630),(666,-90,-213),(162,645,234)),0,3,27⟩
/-- Rotation entry 2052 in the panel certificates modulo 47. -/
noncomputable def e47x2052 : Entry := ⟨((315,-630,30),(-618,-315,-126),(-126,-30,693)),0,3,29⟩
/-- Rotation entry 2053 in the panel certificates modulo 47. -/
noncomputable def e47x2053 : Entry := ⟨((-460,-280,455),(-49,620,332),(532,-185,424)),1,3,18⟩
/-- Rotation entry 2054 in the panel certificates modulo 47. -/
noncomputable def e47x2054 : Entry := ⟨((-220,580,335),(-655,-260,20),(-140,305,-620)),3,0,48⟩
/-- Rotation entry 2055 in the panel certificates modulo 47. -/
noncomputable def e47x2055 : Entry := ⟨((-522,246,405),(-315,270,-570),(-354,-603,-90)),0,4,30⟩
/-- Rotation entry 2056 in the panel certificates modulo 47. -/
noncomputable def e47x2056 : Entry := ⟨((270,-630,165),(-645,-234,162),(90,213,666)),0,6,33⟩
/-- Rotation entry 2057 in the panel certificates modulo 47. -/
noncomputable def e47x2057 : Entry := ⟨((-658,-94,235),(-235,470,-470),(94,517,470)),2,1,0⟩
/-- Rotation entry 2058 in the panel certificates modulo 47. -/
noncomputable def e47x2058 : Entry := ⟨((470,-94,517),(470,-235,-470),(-235,-658,94)),2,6,0⟩
/-- Rotation entry 2059 in the panel certificates modulo 47. -/
noncomputable def e47x2059 : Entry := ⟨((645,-90,270),(90,-570,-405),(270,405,-510)),0,0,14⟩
/-- Rotation entry 2060 in the panel certificates modulo 47. -/
noncomputable def e47x2060 : Entry := ⟨((385,520,280),(520,-140,-455),(280,-455,460)),1,0,8⟩
/-- Rotation entry 2061 in the panel certificates modulo 47. -/
noncomputable def e47x2061 : Entry := ⟨((-603,246,270),(354,522,315),(90,-405,570)),0,1,18⟩
/-- Rotation entry 2062 in the panel certificates modulo 47. -/
noncomputable def e47x2062 : Entry := ⟨((315,-630,30),(558,294,315),(-294,-117,630)),0,1,29⟩
/-- Rotation entry 2063 in the panel certificates modulo 47. -/
noncomputable def e47x2063 : Entry := ⟨((645,270,90),(-270,651,-18),(-90,-18,699)),0,6,18⟩
/-- Rotation entry 2064 in the panel certificates modulo 47. -/
noncomputable def e47x2064 : Entry := ⟨((270,165,630),(645,-162,-234),(-90,-666,213)),0,6,29⟩
/-- Rotation entry 2065 in the panel certificates modulo 47. -/
noncomputable def e47x2065 : Entry := ⟨((-510,-405,270),(-270,-90,-645),(-405,570,90)),0,0,8⟩
/-- Rotation entry 2066 in the panel certificates modulo 47. -/
noncomputable def e47x2066 : Entry := ⟨((-280,185,620),(95,680,-160),(-640,20,-295)),1,0,19⟩
/-- Rotation entry 2067 in the panel certificates modulo 47. -/
noncomputable def e47x2067 : Entry := ⟨((335,20,620),(220,655,-140),(-580,260,305)),1,0,20⟩
/-- Rotation entry 2068 in the panel certificates modulo 47. -/
noncomputable def e47x2068 : Entry := ⟨((-335,220,580),(-620,-140,-305),(-20,655,-260)),1,0,30⟩
/-- Rotation entry 2069 in the panel certificates modulo 47. -/
noncomputable def e47x2069 : Entry := ⟨((570,-90,405),(378,-171,-570),(-171,-678,90)),0,1,22⟩
/-- Rotation entry 2070 in the panel certificates modulo 47. -/
noncomputable def e47x2070 : Entry := ⟨((-405,-270,510),(-510,459,-162),(270,462,459)),0,6,22⟩
/-- Rotation entry 2071 in the panel certificates modulo 47. -/
noncomputable def e47x2071 : Entry := ⟨((-140,-455,520),(-455,460,280),(520,280,385)),1,0,23⟩
/-- Rotation entry 2072 in the panel certificates modulo 47. -/
noncomputable def e47x2072 : Entry := ⟨((20,-295,640),(-680,160,95),(185,620,280)),2,0,7⟩
/-- Rotation entry 2073 in the panel certificates modulo 47. -/
noncomputable def e47x2073 : Entry := ⟨((-280,-520,385),(-460,455,280),(-455,-140,-520)),2,0,19⟩
/-- Rotation entry 2074 in the panel certificates modulo 47. -/
noncomputable def e47x2074 : Entry := ⟨((-80,-665,-220),(-545,-80,440),(440,-220,505)),2,0,48⟩
/-- Rotation entry 2075 in the panel certificates modulo 47. -/
noncomputable def e47x2075 : Entry := ⟨((405,-510,270),(402,486,315),(414,27,-570)),0,1,7⟩
/-- Rotation entry 2076 in the panel certificates modulo 47. -/
noncomputable def e47x2076 : Entry := ⟨((-234,213,630),(-162,-666,165),(645,-90,270)),0,1,14⟩
/-- Rotation entry 2077 in the panel certificates modulo 47. -/
noncomputable def e47x2077 : Entry := ⟨((270,-315,570),(246,-522,-405),(603,354,-90)),0,1,25⟩
/-- Rotation entry 2078 in the panel certificates modulo 47. -/
noncomputable def e47x2078 : Entry := ⟨((213,-666,90),(-234,-162,-645),(630,165,-270)),0,1,30⟩
/-- Rotation entry 2079 in the panel certificates modulo 47. -/
noncomputable def e47x2079 : Entry := ⟨((-315,522,354),(570,405,-90),(270,-246,603)),0,6,7⟩
/-- Rotation entry 2080 in the panel certificates modulo 47. -/
noncomputable def e47x2080 : Entry := ⟨((-510,162,459),(405,510,270),(270,-459,462)),0,6,21⟩
/-- Rotation entry 2081 in the panel certificates modulo 47. -/
noncomputable def e47x2081 : Entry := ⟨((-520,-385,280),(-448,536,-95),(161,248,640)),2,1,21⟩
/-- Rotation entry 2082 in the panel certificates modulo 47. -/
noncomputable def e47x2082 : Entry := ⟨((-470,235,470),(235,658,-94),(-470,94,-517)),2,6,0⟩
/-- Rotation entry 2083 in the panel certificates modulo 47. -/
noncomputable def e47x2083 : Entry := ⟨((655,-140,220),(-20,-620,-335),(-260,-305,580)),1,0,12⟩
/-- Rotation entry 2084 in the panel certificates modulo 47. -/
noncomputable def e47x2084 : Entry := ⟨((25,-80,700),(-580,-400,-25),(-400,575,80)),1,0,17⟩
/-- Rotation entry 2085 in the panel certificates modulo 47. -/
noncomputable def e47x2085 : Entry := ⟨((-295,20,640),(-620,-185,-280),(160,-680,95)),2,0,12⟩
/-- Rotation entry 2086 in the panel certificates modulo 47. -/
noncomputable def e47x2086 : Entry := ⟨((-162,-666,165),(-645,90,-270),(-234,213,630)),0,1,14⟩
/-- Rotation entry 2087 in the panel certificates modulo 47. -/
noncomputable def e47x2087 : Entry := ⟨((570,-90,405),(-378,171,570),(-171,-678,90)),0,1,22⟩
/-- Rotation entry 2088 in the panel certificates modulo 47. -/
noncomputable def e47x2088 : Entry := ⟨((-594,-267,270),(342,-594,165),(165,270,630)),0,1,48⟩
/-- Rotation entry 2089 in the panel certificates modulo 47. -/
noncomputable def e47x2089 : Entry := ⟨((470,-235,470),(-235,-658,-94),(-470,94,517)),1,5,0⟩
/-- Rotation entry 2090 in the panel certificates modulo 47. -/
noncomputable def e47x2090 : Entry := ⟨((580,-305,260),(335,620,-20),(-220,140,655)),2,0,17⟩
/-- Rotation entry 2091 in the panel certificates modulo 47. -/
noncomputable def e47x2091 : Entry := ⟨((-545,400,200),(400,295,500),(-200,-500,455)),2,0,30⟩
/-- Rotation entry 2092 in the panel certificates modulo 47. -/
noncomputable def e47x2092 : Entry := ⟨((440,-220,505),(545,80,-440),(80,665,220)),2,0,48⟩
/-- Rotation entry 2093 in the panel certificates modulo 47. -/
noncomputable def e47x2093 : Entry := ⟨((-315,-486,402),(-570,27,-414),(270,-510,-405)),0,5,18⟩
/-- Rotation entry 2094 in the panel certificates modulo 47. -/
noncomputable def e47x2094 : Entry := ⟨((315,126,618),(-30,693,-126),(630,-30,-315)),0,5,25⟩
/-- Rotation entry 2095 in the panel certificates modulo 47. -/
noncomputable def e47x2095 : Entry := ⟨((405,-246,522),(90,-603,-354),(570,270,-315)),0,5,29⟩
/-- Rotation entry 2096 in the panel certificates modulo 47. -/
noncomputable def e47x2096 : Entry := ⟨((405,-522,-246),(570,315,270),(-90,-354,603)),0,5,33⟩
/-- Rotation entry 2097 in the panel certificates modulo 47. -/
noncomputable def e47x2097 : Entry := ⟨((505,-440,220),(-440,-545,-80),(-220,80,665)),1,0,37⟩
/-- Rotation entry 2098 in the panel certificates modulo 47. -/
noncomputable def e47x2098 : Entry := ⟨((-20,-680,185),(-640,95,280),(-295,-160,-620)),2,0,31⟩
/-- Rotation entry 2099 in the panel certificates modulo 47. -/
noncomputable def e47x2099 : Entry := ⟨((270,-18,651),(90,699,-18),(645,-90,-270)),0,5,17⟩
/-- Rotation entry 2100 in the panel certificates modulo 47. -/
noncomputable def e47x2100 : Entry := ⟨((-270,-570,315),(405,-414,-402),(510,27,486)),0,5,48⟩
/-- Rotation entry 2101 in the panel certificates modulo 47. -/
noncomputable def e47x2101 : Entry := ⟨((680,95,160),(185,-280,-620),(-20,640,-295)),2,0,23⟩
/-- Rotation entry 2102 in the panel certificates modulo 47. -/
noncomputable def e47x2102 : Entry := ⟨((594,270,-267),(-165,630,270),(342,-165,594)),0,3,28⟩
/-- Rotation entry 2103 in the panel certificates modulo 47. -/
noncomputable def e47x2103 : Entry := ⟨((-564,0,-423),(0,-705,0),(423,0,-564)),0,3,0⟩
/-- Rotation entry 2104 in the panel certificates modulo 47. -/
noncomputable def e47x2104 : Entry := ⟨((-517,94,-470),(-94,658,235),(470,235,-470)),4,1,0⟩
/-- Rotation entry 2105 in the panel certificates modulo 47. -/
noncomputable def e47x2105 : Entry := ⟨((-315,-30,-630),(-270,-630,165),(-570,315,270)),0,0,32⟩
/-- Rotation entry 2106 in the panel certificates modulo 47. -/
noncomputable def e47x2106 : Entry := ⟨((-630,165,-270),(-30,-630,-315),(315,270,-570)),0,0,35⟩
/-- Rotation entry 2107 in the panel certificates modulo 47. -/
noncomputable def e47x2107 : Entry := ⟨((-270,-315,-570),(-630,-30,315),(-165,630,-270)),0,0,46⟩
/-- Rotation entry 2108 in the panel certificates modulo 47. -/
noncomputable def e47x2108 : Entry := ⟨((-400,25,-580),(80,700,-25),(575,-80,-400)),3,0,7⟩
/-- Rotation entry 2109 in the panel certificates modulo 47. -/
noncomputable def e47x2109 : Entry := ⟨((-295,-20,-640),(620,-185,-280),(160,680,-95)),3,0,9⟩
/-- Rotation entry 2110 in the panel certificates modulo 47. -/
noncomputable def e47x2110 : Entry := ⟨((295,-160,-620),(20,-680,185),(640,95,280)),3,0,34⟩
/-- Rotation entry 2111 in the panel certificates modulo 47. -/
noncomputable def e47x2111 : Entry := ⟨((260,655,20),(305,-140,620),(-580,220,335)),3,0,43⟩
/-- Rotation entry 2112 in the panel certificates modulo 47. -/
noncomputable def e47x2112 : Entry := ⟨((213,234,-630),(-666,162,-165),(90,645,270)),0,1,23⟩
/-- Rotation entry 2113 in the panel certificates modulo 47. -/
noncomputable def e47x2113 : Entry := ⟨((-162,234,-645),(-666,-213,90),(165,-630,-270)),0,1,28⟩
/-- Rotation entry 2114 in the panel certificates modulo 47. -/
noncomputable def e47x2114 : Entry := ⟨((517,-470,-94),(-470,-470,-235),(94,235,-658)),2,2,0⟩
/-- Rotation entry 2115 in the panel certificates modulo 47. -/
noncomputable def e47x2115 : Entry := ⟨((517,470,-94),(-94,235,658),(-470,470,-235)),4,2,0⟩
/-- Rotation entry 2116 in the panel certificates modulo 47. -/
noncomputable def e47x2116 : Entry := ⟨((594,-270,267),(165,630,270),(342,165,-594)),0,2,25⟩
/-- Rotation entry 2117 in the panel certificates modulo 47. -/
noncomputable def e47x2117 : Entry := ⟨((400,-580,25),(-80,-25,700),(575,400,80)),3,0,23⟩
/-- Rotation entry 2118 in the panel certificates modulo 47. -/
noncomputable def e47x2118 : Entry := ⟨((220,-505,-440),(665,220,80),(-80,440,-545)),3,0,42⟩
/-- Rotation entry 2119 in the panel certificates modulo 47. -/
noncomputable def e47x2119 : Entry := ⟨((-18,90,-699),(-651,-270,-18),(-270,645,90)),0,2,10⟩
/-- Rotation entry 2120 in the panel certificates modulo 47. -/
noncomputable def e47x2120 : Entry := ⟨((-27,-510,-486),(-570,-270,315),(-414,405,-402)),0,2,29⟩
/-- Rotation entry 2121 in the panel certificates modulo 47. -/
noncomputable def e47x2121 : Entry := ⟨((117,630,-294),(-294,315,558),(630,30,315)),0,2,28⟩
/-- Rotation entry 2122 in the panel certificates modulo 47. -/
noncomputable def e47x2122 : Entry := ⟨((-94,-470,-517),(-658,235,-94),(-235,-470,470)),3,2,0⟩
/-- Rotation entry 2123 in the panel certificates modulo 47. -/
noncomputable def e47x2123 : Entry := ⟨((160,680,-95),(-620,185,280),(295,20,640)),3,0,9⟩
/-- Rotation entry 2124 in the panel certificates modulo 47. -/
noncomputable def e47x2124 : Entry := ⟨((80,-575,-400),(25,-400,580),(700,80,25)),3,0,1⟩
/-- Rotation entry 2125 in the panel certificates modulo 47. -/
noncomputable def e47x2125 : Entry := ⟨((-235,470,-470),(-658,-94,235),(-94,-517,-470)),2,1,0⟩
/-- Rotation entry 2126 in the panel certificates modulo 47. -/
noncomputable def e47x2126 : Entry := ⟨((90,570,-405),(645,90,270),(270,-405,-510)),0,0,16⟩
/-- Rotation entry 2127 in the panel certificates modulo 47. -/
noncomputable def e47x2127 : Entry := ⟨((700,80,25),(25,-400,580),(80,-575,-400)),3,0,1⟩
/-- Rotation entry 2128 in the panel certificates modulo 47. -/
noncomputable def e47x2128 : Entry := ⟨((-385,280,-520),(-520,-455,140),(-280,460,455)),3,0,4⟩
/-- Rotation entry 2129 in the panel certificates modulo 47. -/
noncomputable def e47x2129 : Entry := ⟨((455,-140,-520),(280,-520,385),(-460,-455,-280)),3,0,14⟩
/-- Rotation entry 2130 in the panel certificates modulo 47. -/
noncomputable def e47x2130 : Entry := ⟨((220,80,-665),(440,-545,80),(505,440,220)),3,0,30⟩
/-- Rotation entry 2131 in the panel certificates modulo 47. -/
noncomputable def e47x2131 : Entry := ⟨((-455,500,-200),(-200,-400,-545),(500,295,-400)),3,0,38⟩
/-- Rotation entry 2132 in the panel certificates modulo 47. -/
noncomputable def e47x2132 : Entry := ⟨((165,-630,-270),(-666,-213,90),(-162,234,-645)),0,1,28⟩
/-- Rotation entry 2133 in the panel certificates modulo 47. -/
noncomputable def e47x2133 : Entry := ⟨((655,20,-260),(-140,620,-305),(-220,-335,-580)),3,0,28⟩
/-- Rotation entry 2134 in the panel certificates modulo 47. -/
noncomputable def e47x2134 : Entry := ⟨((246,-522,-405),(-603,-354,90),(270,-315,570)),0,1,25⟩
/-- Rotation entry 2135 in the panel certificates modulo 47. -/
noncomputable def e47x2135 : Entry := ⟨((-594,270,-267),(165,630,270),(342,165,-594)),0,2,25⟩
/-- Rotation entry 2136 in the panel certificates modulo 47. -/
noncomputable def e47x2136 : Entry := ⟨((94,658,-235),(517,94,470),(-470,235,470)),2,4,0⟩
/-- Rotation entry 2137 in the panel certificates modulo 47. -/
noncomputable def e47x2137 : Entry := ⟨((-545,-400,-200),(200,-500,455),(-400,295,500)),3,0,35⟩
/-- Rotation entry 2138 in the panel certificates modulo 47. -/
noncomputable def e47x2138 : Entry := ⟨((-620,140,-305),(335,220,-580),(-20,-655,-260)),3,0,37⟩
/-- Rotation entry 2139 in the panel certificates modulo 47. -/
noncomputable def e47x2139 : Entry := ⟨((-510,270,405),(162,-459,510),(-459,-462,-270)),0,1,5⟩
/-- Rotation entry 2140 in the panel certificates modulo 47. -/
noncomputable def e47x2140 : Entry := ⟨((-162,-666,165),(-234,213,630),(-645,90,-270)),0,1,14⟩
/-- Rotation entry 2141 in the panel certificates modulo 47. -/
noncomputable def e47x2141 : Entry := ⟨((-126,-693,-30),(315,-30,-630),(-618,126,-315)),0,1,33⟩
/-- Rotation entry 2142 in the panel certificates modulo 47. -/
noncomputable def e47x2142 : Entry := ⟨((-630,213,234),(165,666,-162),(270,90,645)),0,5,8⟩
/-- Rotation entry 2143 in the panel certificates modulo 47. -/
noncomputable def e47x2143 : Entry := ⟨((-630,294,117),(315,558,294),(30,315,-630)),0,5,31⟩
/-- Rotation entry 2144 in the panel certificates modulo 47. -/
noncomputable def e47x2144 : Entry := ⟨((-270,165,-630),(-90,666,213),(-645,-162,234)),0,5,38⟩
/-- Rotation entry 2145 in the panel certificates modulo 47. -/
noncomputable def e47x2145 : Entry := ⟨((-620,-256,217),(140,217,656),(-305,620,-140)),3,5,32⟩
/-- Rotation entry 2146 in the panel certificates modulo 47. -/
noncomputable def e47x2146 : Entry := ⟨((-570,315,-270),(414,402,-405),(27,486,510)),0,1,42⟩
/-- Rotation entry 2147 in the panel certificates modulo 47. -/
noncomputable def e47x2147 : Entry := ⟨((-400,-580,-25),(575,-400,80),(-80,25,700)),1,0,3⟩
/-- Rotation entry 2148 in the panel certificates modulo 47. -/
noncomputable def e47x2148 : Entry := ⟨((-305,-260,580),(620,20,335),(-140,655,220)),1,0,7⟩
/-- Rotation entry 2149 in the panel certificates modulo 47. -/
noncomputable def e47x2149 : Entry := ⟨((-455,-460,280),(140,-455,-520),(-520,280,-385)),3,0,3⟩
/-- Rotation entry 2150 in the panel certificates modulo 47. -/
noncomputable def e47x2150 : Entry := ⟨((-580,400,-25),(400,575,-80),(25,80,700)),3,0,19⟩
/-- Rotation entry 2151 in the panel certificates modulo 47. -/
noncomputable def e47x2151 : Entry := ⟨((20,-680,185),(295,-160,-620),(-640,-95,-280)),3,0,34⟩
/-- Rotation entry 2152 in the panel certificates modulo 47. -/
noncomputable def e47x2152 : Entry := ⟨((-655,220,-140),(260,580,-305),(20,-335,-620)),4,0,4⟩
/-- Rotation entry 2153 in the panel certificates modulo 47. -/
noncomputable def e47x2153 : Entry := ⟨((-140,-520,455),(455,280,460),(-520,385,280)),4,0,7⟩
/-- Rotation entry 2154 in the panel certificates modulo 47. -/
noncomputable def e47x2154 : Entry := ⟨((-385,280,520),(-280,460,-455),(-520,-455,-140)),4,0,10⟩
/-- Rotation entry 2155 in the panel certificates modulo 47. -/
noncomputable def e47x2155 : Entry := ⟨((-620,-280,185),(295,-640,20),(160,95,680)),4,0,11⟩
/-- Rotation entry 2156 in the panel certificates modulo 47. -/
noncomputable def e47x2156 : Entry := ⟨((-700,-80,25),(-80,575,-400),(-25,400,580)),4,0,12⟩
/-- Rotation entry 2157 in the panel certificates modulo 47. -/
noncomputable def e47x2157 : Entry := ⟨((-580,-305,-260),(335,-620,-20),(220,140,-655)),4,0,19⟩
/-- Rotation entry 2158 in the panel certificates modulo 47. -/
noncomputable def e47x2158 : Entry := ⟨((-185,20,680),(280,-640,95),(-620,-295,-160)),4,0,25⟩
/-- Rotation entry 2159 in the panel certificates modulo 47. -/
noncomputable def e47x2159 : Entry := ⟨((-305,140,620),(580,-220,335),(-260,-655,20)),4,0,29⟩
/-- Rotation entry 2160 in the panel certificates modulo 47. -/
noncomputable def e47x2160 : Entry := ⟨((-440,80,545),(220,665,80),(505,-220,440)),4,0,31⟩
/-- Rotation entry 2161 in the panel certificates modulo 47. -/
noncomputable def e47x2161 : Entry := ⟨((-545,200,-400),(-200,455,500),(-400,-500,295)),4,0,34⟩
/-- Rotation entry 2162 in the panel certificates modulo 47. -/
noncomputable def e47x2162 : Entry := ⟨((-500,-400,-295),(455,-200,-500),(-200,545,-400)),4,0,39⟩
/-- Rotation entry 2163 in the panel certificates modulo 47. -/
noncomputable def e47x2163 : Entry := ⟨((-220,-335,580),(655,20,260),(140,-620,-305)),4,0,46⟩
/-- Rotation entry 2164 in the panel certificates modulo 47. -/
noncomputable def e47x2164 : Entry := ⟨((-90,-645,270),(213,234,630),(-666,162,165)),0,1,6⟩
/-- Rotation entry 2165 in the panel certificates modulo 47. -/
noncomputable def e47x2165 : Entry := ⟨((-246,-603,270),(522,-354,-315),(-405,-90,-570)),0,1,10⟩
/-- Rotation entry 2166 in the panel certificates modulo 47. -/
noncomputable def e47x2166 : Entry := ⟨((-645,90,270),(162,666,165),(-234,213,-630)),0,1,17⟩
/-- Rotation entry 2167 in the panel certificates modulo 47. -/
noncomputable def e47x2167 : Entry := ⟨((-354,-522,315),(603,-246,270),(-90,405,570)),0,1,20⟩
/-- Rotation entry 2168 in the panel certificates modulo 47. -/
noncomputable def e47x2168 : Entry := ⟨((-603,-354,90),(246,-522,-405),(-270,315,-570)),0,1,25⟩
/-- Rotation entry 2169 in the panel certificates modulo 47. -/
noncomputable def e47x2169 : Entry := ⟨((-693,126,30),(30,315,-630),(-126,-618,-315)),0,1,31⟩
/-- Rotation entry 2170 in the panel certificates modulo 47. -/
noncomputable def e47x2170 : Entry := ⟨((-486,27,510),(402,-414,405),(-315,-570,-270)),0,1,34⟩
/-- Rotation entry 2171 in the panel certificates modulo 47. -/
noncomputable def e47x2171 : Entry := ⟨((-162,234,645),(-165,630,-270),(-666,-213,-90)),0,1,46⟩
/-- Rotation entry 2172 in the panel certificates modulo 47. -/
noncomputable def e47x2172 : Entry := ⟨((-510,270,-405),(27,-570,-414),(-486,-315,402)),0,2,11⟩
/-- Rotation entry 2173 in the panel certificates modulo 47. -/
noncomputable def e47x2173 : Entry := ⟨((-459,510,-162),(270,405,510),(-462,-270,459)),0,2,17⟩
/-- Rotation entry 2174 in the panel certificates modulo 47. -/
noncomputable def e47x2174 : Entry := ⟨((-414,405,-402),(27,510,486),(-570,-270,315)),0,2,29⟩
/-- Rotation entry 2175 in the panel certificates modulo 47. -/
noncomputable def e47x2175 : Entry := ⟨((126,-315,618),(30,630,315),(-693,-30,126)),0,2,35⟩
/-- Rotation entry 2176 in the panel certificates modulo 47. -/
noncomputable def e47x2176 : Entry := ⟨((-315,-630,30),(-126,30,-693),(-618,315,126)),0,2,36⟩
/-- Rotation entry 2177 in the panel certificates modulo 47. -/
noncomputable def e47x2177 : Entry := ⟨((-414,-405,-402),(570,-270,-315),(27,-510,486)),0,2,38⟩
/-- Rotation entry 2178 in the panel certificates modulo 47. -/
noncomputable def e47x2178 : Entry := ⟨((-234,-645,-162),(630,-270,165),(-213,-90,666)),0,2,40⟩
/-- Rotation entry 2179 in the panel certificates modulo 47. -/
noncomputable def e47x2179 : Entry := ⟨((-693,30,126),(126,315,618),(-30,630,-315)),0,2,44⟩
/-- Rotation entry 2180 in the panel certificates modulo 47. -/
noncomputable def e47x2180 : Entry := ⟨((-315,-486,402),(270,-510,-405),(-570,27,-414)),0,5,18⟩
/-- Rotation entry 2181 in the panel certificates modulo 47. -/
noncomputable def e47x2181 : Entry := ⟨((-270,651,18),(-90,-18,-699),(-645,-270,90)),0,5,20⟩
/-- Rotation entry 2182 in the panel certificates modulo 47. -/
noncomputable def e47x2182 : Entry := ⟨((-520,140,455),(476,143,500),(-7,-676,200)),1,1,8⟩
/-- Rotation entry 2183 in the panel certificates modulo 47. -/
noncomputable def e47x2183 : Entry := ⟨((-512,484,25),(260,305,-580),(-409,-412,-400)),1,1,12⟩
/-- Rotation entry 2184 in the panel certificates modulo 47. -/
noncomputable def e47x2184 : Entry := ⟨((-532,49,-460),(424,332,-455),(185,-620,-280)),3,1,2⟩
/-- Rotation entry 2185 in the panel certificates modulo 47. -/
noncomputable def e47x2185 : Entry := ⟨((-196,-128,665),(655,140,220),(-172,679,80)),3,1,8⟩
/-- Rotation entry 2186 in the panel certificates modulo 47. -/
noncomputable def e47x2186 : Entry := ⟨((-385,520,-280),(-88,280,641),(-584,-385,88)),3,2,12⟩
/-- Rotation entry 2187 in the panel certificates modulo 47. -/
noncomputable def e47x2187 : Entry := ⟨((400,575,80),(-25,-80,700),(-580,400,25)),4,0,16⟩
/-- Rotation entry 2188 in the panel certificates modulo 47. -/
noncomputable def e47x2188 : Entry := ⟨((-354,522,315),(-90,-405,570),(-603,-246,-270)),0,4,15⟩
/-- Rotation entry 2189 in the panel certificates modulo 47. -/
noncomputable def e47x2189 : Entry := ⟨((234,213,630),(162,-666,165),(645,90,-270)),0,4,19⟩
/-- Rotation entry 2190 in the panel certificates modulo 47. -/
noncomputable def e47x2190 : Entry := ⟨((-315,270,-570),(-522,246,405),(354,603,90)),0,4,30⟩
/-- Rotation entry 2191 in the panel certificates modulo 47. -/
noncomputable def e47x2191 : Entry := ⟨((618,126,-315),(315,30,630),(-126,693,30)),0,4,32⟩
/-- Rotation entry 2192 in the panel certificates modulo 47. -/
noncomputable def e47x2192 : Entry := ⟨((-165,342,594),(-270,-594,267),(-630,165,-270)),0,6,35⟩
/-- Rotation entry 2193 in the panel certificates modulo 47. -/
noncomputable def e47x2193 : Entry := ⟨((-270,510,405),(-459,162,-510),(-462,-459,270)),0,4,18⟩
/-- Rotation entry 2194 in the panel certificates modulo 47. -/
noncomputable def e47x2194 : Entry := ⟨((90,-270,645),(699,18,-90),(18,651,270)),0,4,24⟩
/-- Rotation entry 2195 in the panel certificates modulo 47. -/
noncomputable def e47x2195 : Entry := ⟨((-315,570,270),(402,414,-405),(486,27,510)),0,4,31⟩
/-- Rotation entry 2196 in the panel certificates modulo 47. -/
noncomputable def e47x2196 : Entry := ⟨((305,580,-260),(-140,-220,-655),(620,-335,-20)),4,0,23⟩
/-- Rotation entry 2197 in the panel certificates modulo 47. -/
noncomputable def e47x2197 : Entry := ⟨((270,246,603),(-315,-522,354),(570,-405,-90)),0,5,21⟩
/-- Rotation entry 2198 in the panel certificates modulo 47. -/
noncomputable def e47x2198 : Entry := ⟨((570,405,90),(270,-246,-603),(-315,522,-354)),0,5,24⟩
/-- Rotation entry 2199 in the panel certificates modulo 47. -/
noncomputable def e47x2199 : Entry := ⟨((-570,315,270),(90,-354,603),(405,522,246)),0,5,32⟩
/-- Rotation entry 2200 in the panel certificates modulo 47. -/
noncomputable def e47x2200 : Entry := ⟨((315,-294,558),(630,117,-294),(30,630,315)),0,5,35⟩
/-- Rotation entry 2201 in the panel certificates modulo 47. -/
noncomputable def e47x2201 : Entry := ⟨((620,316,-113),(160,-487,-484),(295,-400,500)),4,6,28⟩
/-- Rotation entry 2202 in the panel certificates modulo 47. -/
noncomputable def e47x2202 : Entry := ⟨((-25,580,400),(-80,-400,575),(700,-25,80)),4,0,5⟩
/-- Rotation entry 2203 in the panel certificates modulo 47. -/
noncomputable def e47x2203 : Entry := ⟨((-18,651,-270),(-90,-270,-645),(-699,18,90)),0,1,2⟩
/-- Rotation entry 2204 in the panel certificates modulo 47. -/
noncomputable def e47x2204 : Entry := ⟨((570,-90,-405),(378,-171,570),(171,678,90)),0,1,3⟩
/-- Rotation entry 2205 in the panel certificates modulo 47. -/
noncomputable def e47x2205 : Entry := ⟨((405,90,-570),(-246,-603,-270),(-522,354,-315)),0,1,4⟩
/-- Rotation entry 2206 in the panel certificates modulo 47. -/
noncomputable def e47x2206 : Entry := ⟨((402,486,315),(405,-510,270),(-414,-27,570)),0,1,7⟩
/-- Rotation entry 2207 in the panel certificates modulo 47. -/
noncomputable def e47x2207 : Entry := ⟨((630,315,-30),(117,-294,-630),(-294,558,-315)),0,1,27⟩
/-- Rotation entry 2208 in the panel certificates modulo 47. -/
noncomputable def e47x2208 : Entry := ⟨((-213,666,-90),(-234,-162,-645),(630,165,-270)),0,1,30⟩
/-- Rotation entry 2209 in the panel certificates modulo 47. -/
noncomputable def e47x2209 : Entry := ⟨((27,486,-510),(570,-315,-270),(414,402,405)),0,1,32⟩
/-- Rotation entry 2210 in the panel certificates modulo 47. -/
noncomputable def e47x2210 : Entry := ⟨((-354,603,90),(-315,-270,570),(-522,-246,-405)),0,1,35⟩
/-- Rotation entry 2211 in the panel certificates modulo 47. -/
noncomputable def e47x2211 : Entry := ⟨((594,342,165),(-270,165,630),(-267,594,-270)),0,1,36⟩
/-- Rotation entry 2212 in the panel certificates modulo 47. -/
noncomputable def e47x2212 : Entry := ⟨((-402,414,405),(486,-27,510),(315,570,-270)),0,1,40⟩
/-- Rotation entry 2213 in the panel certificates modulo 47. -/
noncomputable def e47x2213 : Entry := ⟨((-459,462,270),(-510,-270,-405),(162,459,-510)),0,4,4⟩
/-- Rotation entry 2214 in the panel certificates modulo 47. -/
noncomputable def e47x2214 : Entry := ⟨((-90,570,405),(-678,-171,90),(-171,378,-570)),0,4,14⟩
/-- Rotation entry 2215 in the panel certificates modulo 47. -/
noncomputable def e47x2215 : Entry := ⟨((570,315,-270),(414,-402,405),(-27,486,510)),0,4,39⟩
/-- Rotation entry 2216 in the panel certificates modulo 47. -/
noncomputable def e47x2216 : Entry := ⟨((-126,618,-315),(30,-315,-630),(-693,-126,30)),0,4,40⟩
/-- Rotation entry 2217 in the panel certificates modulo 47. -/
noncomputable def e47x2217 : Entry := ⟨((270,246,-603),(-315,-522,-354),(-570,405,-90)),0,6,2⟩
/-- Rotation entry 2218 in the panel certificates modulo 47. -/
noncomputable def e47x2218 : Entry := ⟨((270,603,246),(315,-354,522),(570,-90,-405)),0,6,3⟩
/-- Rotation entry 2219 in the panel certificates modulo 47. -/
noncomputable def e47x2219 : Entry := ⟨((570,405,-90),(315,-522,-354),(-270,246,-603)),0,6,7⟩
/-- Rotation entry 2220 in the panel certificates modulo 47. -/
noncomputable def e47x2220 : Entry := ⟨((270,510,-405),(-570,-27,-414),(315,-486,-402)),0,6,13⟩
/-- Rotation entry 2221 in the panel certificates modulo 47. -/
noncomputable def e47x2221 : Entry := ⟨((-90,18,-699),(645,-270,-90),(270,651,-18)),0,6,15⟩
/-- Rotation entry 2222 in the panel certificates modulo 47. -/
noncomputable def e47x2222 : Entry := ⟨((-405,522,-246),(-570,-315,270),(-90,-354,-603)),0,6,39⟩
/-- Rotation entry 2223 in the panel certificates modulo 47. -/
noncomputable def e47x2223 : Entry := ⟨((630,30,-315),(-315,126,-618),(30,693,126)),0,6,46⟩
/-- Rotation entry 2224 in the panel certificates modulo 47. -/
noncomputable def e47x2224 : Entry := ⟨((-280,385,520),(641,88,280),(88,584,-385)),4,1,15⟩
/-- Rotation entry 2225 in the panel certificates modulo 47. -/
noncomputable def e47x2225 : Entry := ⟨((52,536,455),(140,-455,520),(689,52,-140)),4,1,22⟩
/-- Rotation entry 2226 in the panel certificates modulo 47. -/
noncomputable def e47x2226 : Entry := ⟨((281,508,400),(-608,356,-25),(220,335,-580)),4,1,46⟩
/-- Rotation entry 2227 in the panel certificates modulo 47. -/
noncomputable def e47x2227 : Entry := ⟨((-377,536,260),(-136,-377,580),(580,260,305)),4,4,13⟩
/-- Rotation entry 2228 in the panel certificates modulo 47. -/
noncomputable def e47x2228 : Entry := ⟨((508,281,-400),(356,-608,25),(-335,-220,-580)),4,4,35⟩
/-- Rotation entry 2229 in the panel certificates modulo 47. -/
noncomputable def e47x2229 : Entry := ⟨((-160,680,95),(-295,20,-640),(620,185,-280)),1,0,1⟩
/-- Rotation entry 2230 in the panel certificates modulo 47. -/
noncomputable def e47x2230 : Entry := ⟨((-20,620,335),(655,140,-220),(-260,305,-580)),4,0,9⟩
/-- Rotation entry 2231 in the panel certificates modulo 47. -/
noncomputable def e47x2231 : Entry := ⟨((-570,405,90),(-378,-570,171),(171,90,678)),0,2,21⟩
/-- Rotation entry 2232 in the panel certificates modulo 47. -/
noncomputable def e47x2232 : Entry := ⟨((-378,-570,171),(-570,405,90),(-171,-90,-678)),0,2,21⟩
/-- Rotation entry 2233 in the panel certificates modulo 47. -/
noncomputable def e47x2233 : Entry := ⟨((220,-655,140),(580,260,305),(-335,20,620)),4,0,13⟩
/-- Rotation entry 2234 in the panel certificates modulo 47. -/
noncomputable def e47x2234 : Entry := ⟨((455,-200,-500),(200,-545,400),(-500,-400,-295)),4,0,39⟩
/-- Rotation entry 2235 in the panel certificates modulo 47. -/
noncomputable def e47x2235 : Entry := ⟨((260,-580,-305),(655,220,140),(20,335,-620)),2,0,11⟩
/-- Rotation entry 2236 in the panel certificates modulo 47. -/
noncomputable def e47x2236 : Entry := ⟨((95,-640,280),(160,295,620),(-680,-20,185)),2,0,42⟩
/-- Rotation entry 2237 in the panel certificates modulo 47. -/
noncomputable def e47x2237 : Entry := ⟨((-308,-305,-556),(-569,-140,392),(-280,620,-185)),2,3,15⟩
/-- Rotation entry 2238 in the panel certificates modulo 47. -/
noncomputable def e47x2238 : Entry := ⟨((645,-270,-90),(162,165,666),(-234,-630,213)),0,2,15⟩
/-- Rotation entry 2239 in the panel certificates modulo 47. -/
noncomputable def e47x2239 : Entry := ⟨((220,-665,-80),(440,80,545),(-505,-220,440)),1,0,34⟩
/-- Rotation entry 2240 in the panel certificates modulo 47. -/
noncomputable def e47x2240 : Entry := ⟨((-500,-455,-200),(-295,500,-400),(400,-200,-545)),1,0,48⟩
/-- Rotation entry 2241 in the panel certificates modulo 47. -/
noncomputable def e47x2241 : Entry := ⟨((-213,-666,-90),(-630,165,270),(-234,162,-645)),0,4,37⟩
/-- Rotation entry 2242 in the panel certificates modulo 47. -/
noncomputable def e47x2242 : Entry := ⟨((140,-520,455),(520,385,280),(455,-280,-460)),1,0,2⟩
/-- Rotation entry 2243 in the panel certificates modulo 47. -/
noncomputable def e47x2243 : Entry := ⟨((260,-580,305),(655,220,-140),(-20,-335,-620)),1,0,5⟩
/-- Rotation entry 2244 in the panel certificates modulo 47. -/
noncomputable def e47x2244 : Entry := ⟨((-700,80,-25),(25,400,580),(-80,-575,400)),1,0,9⟩
/-- Rotation entry 2245 in the panel certificates modulo 47. -/
noncomputable def e47x2245 : Entry := ⟨((-280,-460,455),(-520,455,140),(385,280,520)),1,0,11⟩
/-- Rotation entry 2246 in the panel certificates modulo 47. -/
noncomputable def e47x2246 : Entry := ⟨((-400,-25,580),(-575,-80,-400),(80,-700,25)),2,0,2⟩
/-- Rotation entry 2247 in the panel certificates modulo 47. -/
noncomputable def e47x2247 : Entry := ⟨((-455,-280,460),(140,520,455),(520,-385,280)),3,0,24⟩
/-- Rotation entry 2248 in the panel certificates modulo 47. -/
noncomputable def e47x2248 : Entry := ⟨((-655,-260,20),(-140,305,-620),(220,-580,-335)),3,0,48⟩
/-- Rotation entry 2249 in the panel certificates modulo 47. -/
noncomputable def e47x2249 : Entry := ⟨((90,-570,405),(-354,315,522),(-603,-270,-246)),0,3,17⟩
/-- Rotation entry 2250 in the panel certificates modulo 47. -/
noncomputable def e47x2250 : Entry := ⟨((-618,-315,-126),(-315,630,-30),(126,30,-693)),0,3,29⟩
/-- Rotation entry 2251 in the panel certificates modulo 47. -/
noncomputable def e47x2251 : Entry := ⟨((294,-630,-117),(558,315,-294),(315,30,630)),0,3,32⟩
/-- Rotation entry 2252 in the panel certificates modulo 47. -/
noncomputable def e47x2252 : Entry := ⟨((-315,-570,270),(354,90,603),(522,-405,-246)),0,3,40⟩
/-- Rotation entry 2253 in the panel certificates modulo 47. -/
noncomputable def e47x2253 : Entry := ⟨((-270,-630,-165),(-267,270,-594),(-594,165,342)),0,3,42⟩
/-- Rotation entry 2254 in the panel certificates modulo 47. -/
noncomputable def e47x2254 : Entry := ⟨((-165,-630,270),(342,165,594),(-594,270,267)),0,3,47⟩
/-- Rotation entry 2255 in the panel certificates modulo 47. -/
noncomputable def e47x2255 : Entry := ⟨((-522,-354,-315),(-246,603,-270),(405,-90,-570)),0,4,11⟩
/-- Rotation entry 2256 in the panel certificates modulo 47. -/
noncomputable def e47x2256 : Entry := ⟨((-315,-630,-30),(558,-294,315),(294,-117,-630)),0,4,38⟩
/-- Rotation entry 2257 in the panel certificates modulo 47. -/
noncomputable def e47x2257 : Entry := ⟨((-267,-594,-270),(-594,342,-165),(270,165,-630)),0,4,43⟩
/-- Rotation entry 2258 in the panel certificates modulo 47. -/
noncomputable def e47x2258 : Entry := ⟨((-570,-378,171),(-405,570,-90),(-90,-171,-678)),0,5,9⟩
/-- Rotation entry 2259 in the panel certificates modulo 47. -/
noncomputable def e47x2259 : Entry := ⟨((-165,-594,-342),(270,267,-594),(630,-270,165)),0,5,40⟩
/-- Rotation entry 2260 in the panel certificates modulo 47. -/
noncomputable def e47x2260 : Entry := ⟨((-665,80,220),(68,700,-49),(224,25,668)),3,3,36⟩
/-- Rotation entry 2261 in the panel certificates modulo 47. -/
noncomputable def e47x2261 : Entry := ⟨((49,-532,460),(332,424,455),(-620,185,280)),3,4,9⟩
/-- Rotation entry 2262 in the panel certificates modulo 47. -/
noncomputable def e47x2262 : Entry := ⟨((-580,-260,305),(136,377,580),(377,-536,260)),3,4,15⟩
/-- Rotation entry 2263 in the panel certificates modulo 47. -/
noncomputable def e47x2263 : Entry := ⟨((94,658,235),(-470,235,-470),(517,94,-470)),1,4,0⟩
/-- Rotation entry 2264 in the panel certificates modulo 47. -/
noncomputable def e47x2264 : Entry := ⟨((-460,280,455),(-455,-520,-140),(-280,385,-520)),3,0,13⟩
/-- Rotation entry 2265 in the panel certificates modulo 47. -/
noncomputable def e47x2265 : Entry := ⟨((220,335,580),(140,-620,305),(655,20,-260)),3,0,28⟩
/-- Rotation entry 2266 in the panel certificates modulo 47. -/
noncomputable def e47x2266 : Entry := ⟨((-630,165,270),(-213,-666,-90),(234,-162,645)),0,4,37⟩
/-- Rotation entry 2267 in the panel certificates modulo 47. -/
noncomputable def e47x2267 : Entry := ⟨((630,117,294),(315,-294,-558),(30,630,-315)),0,6,37⟩
/-- Rotation entry 2268 in the panel certificates modulo 47. -/
noncomputable def e47x2268 : Entry := ⟨((-90,645,270),(699,90,18),(18,-270,651)),0,3,22⟩
/-- Rotation entry 2269 in the panel certificates modulo 47. -/
noncomputable def e47x2269 : Entry := ⟨((-246,-522,405),(603,-354,-90),(270,315,570)),0,4,46⟩
/-- Rotation entry 2270 in the panel certificates modulo 47. -/
noncomputable def e47x2270 : Entry := ⟨((80,-400,575),(700,25,-80),(25,580,400)),1,0,4⟩
/-- Rotation entry 2271 in the panel certificates modulo 47. -/
noncomputable def e47x2271 : Entry := ⟨((-220,-580,335),(-140,-305,-620),(-655,260,20)),1,0,27⟩
/-- Rotation entry 2272 in the panel certificates modulo 47. -/
noncomputable def e47x2272 : Entry := ⟨((-220,-505,440),(-80,-440,-545),(665,-220,80)),1,0,33⟩
/-- Rotation entry 2273 in the panel certificates modulo 47. -/
noncomputable def e47x2273 : Entry := ⟨((440,80,545),(220,-665,-80),(505,220,-440)),1,0,34⟩
/-- Rotation entry 2274 in the panel certificates modulo 47. -/
noncomputable def e47x2274 : Entry := ⟨((-618,126,315),(-126,-693,30),(315,-30,630)),0,1,39⟩
/-- Rotation entry 2275 in the panel certificates modulo 47. -/
noncomputable def e47x2275 : Entry := ⟨((462,270,459),(270,405,-510),(459,-510,-162)),0,3,14⟩
/-- Rotation entry 2276 in the panel certificates modulo 47. -/
noncomputable def e47x2276 : Entry := ⟨((234,-630,213),(162,-165,-666),(-645,-270,-90)),0,3,18⟩
/-- Rotation entry 2277 in the panel certificates modulo 47. -/
noncomputable def e47x2277 : Entry := ⟨((-126,-618,315),(-693,126,-30),(-30,-315,-630)),0,1,41⟩
/-- Rotation entry 2278 in the panel certificates modulo 47. -/
noncomputable def e47x2278 : Entry := ⟨((-315,-522,354),(-570,405,90),(270,246,603)),0,5,21⟩
/-- Rotation entry 2279 in the panel certificates modulo 47. -/
noncomputable def e47x2279 : Entry := ⟨((-400,80,575),(25,700,-80),(-580,-25,-400)),1,0,15⟩
/-- Rotation entry 2280 in the panel certificates modulo 47. -/
noncomputable def e47x2280 : Entry := ⟨((400,-80,575),(580,25,-400),(-25,-700,-80)),2,0,13⟩
/-- Rotation entry 2281 in the panel certificates modulo 47. -/
noncomputable def e47x2281 : Entry := ⟨((-18,-651,270),(699,18,90),(90,-270,-645)),0,4,7⟩
/-- Rotation entry 2282 in the panel certificates modulo 47. -/
noncomputable def e47x2282 : Entry := ⟨((354,-522,315),(-90,-405,-570),(-603,-246,270)),0,4,13⟩
/-- Rotation entry 2283 in the panel certificates modulo 47. -/
noncomputable def e47x2283 : Entry := ⟨((-678,-171,90),(-90,570,405),(171,-378,570)),0,4,14⟩
/-- Rotation entry 2284 in the panel certificates modulo 47. -/
noncomputable def e47x2284 : Entry := ⟨((-165,-630,-270),(-666,213,-90),(-162,-234,645)),0,4,25⟩
/-- Rotation entry 2285 in the panel certificates modulo 47. -/
noncomputable def e47x2285 : Entry := ⟨((486,27,510),(-315,570,270),(-402,-414,405)),0,4,31⟩
/-- Rotation entry 2286 in the panel certificates modulo 47. -/
noncomputable def e47x2286 : Entry := ⟨((405,90,570),(570,-171,-378),(-90,-678,171)),0,5,10⟩
/-- Rotation entry 2287 in the panel certificates modulo 47. -/
noncomputable def e47x2287 : Entry := ⟨((-90,18,699),(270,651,18),(645,-270,90)),0,5,13⟩
/-- Rotation entry 2288 in the panel certificates modulo 47. -/
noncomputable def e47x2288 : Entry := ⟨((-570,-90,405),(-270,603,-246),(315,354,522)),0,5,23⟩
/-- Rotation entry 2289 in the panel certificates modulo 47. -/
noncomputable def e47x2289 : Entry := ⟨((-315,126,618),(-630,-30,-315),(-30,-693,126)),0,5,28⟩
/-- Rotation entry 2290 in the panel certificates modulo 47. -/
noncomputable def e47x2290 : Entry := ⟨((-90,-699,-18),(270,-18,-651),(-645,90,-270)),0,6,14⟩
/-- Rotation entry 2291 in the panel certificates modulo 47. -/
noncomputable def e47x2291 : Entry := ⟨((570,-414,27),(-270,-405,-510),(-315,-402,486)),0,6,17⟩
/-- Rotation entry 2292 in the panel certificates modulo 47. -/
noncomputable def e47x2292 : Entry := ⟨((30,-630,315),(-315,-294,-558),(-630,117,294)),0,6,44⟩
/-- Rotation entry 2293 in the panel certificates modulo 47. -/
noncomputable def e47x2293 : Entry := ⟨((185,20,680),(664,148,-185),(148,-689,-20)),1,4,28⟩
/-- Rotation entry 2294 in the panel certificates modulo 47. -/
noncomputable def e47x2294 : Entry := ⟨((-305,-620,140),(-620,256,-217),(140,-217,-656)),2,5,33⟩
/-- Rotation entry 2295 in the panel certificates modulo 47. -/
noncomputable def e47x2295 : Entry := ⟨((470,-235,-470),(470,-94,517),(235,658,-94)),2,6,0⟩
/-- Rotation entry 2296 in the panel certificates modulo 47. -/
noncomputable def e47x2296 : Entry := ⟨((235,-94,-658),(470,-470,235),(-470,-517,-94)),4,6,0⟩
/-- Rotation entry 2297 in the panel certificates modulo 47. -/
noncomputable def e47x2297 : Entry := ⟨((280,185,-620),(640,20,295),(-95,680,160)),3,0,17⟩
/-- Rotation entry 2298 in the panel certificates modulo 47. -/
noncomputable def e47x2298 : Entry := ⟨((-95,-160,-680),(-640,295,20),(-280,-620,185)),3,0,18⟩
/-- Rotation entry 2299 in the panel certificates modulo 47. -/
noncomputable def e47x2299 : Entry := ⟨((400,80,-575),(25,-700,-80),(580,-25,400)),3,0,20⟩
/-- Rotation entry 2300 in the panel certificates modulo 47. -/
noncomputable def e47x2300 : Entry := ⟨((-27,414,-570),(510,405,270),(-486,402,315)),0,1,9⟩
/-- Rotation entry 2301 in the panel certificates modulo 47. -/
noncomputable def e47x2301 : Entry := ⟨((-459,-162,-510),(462,-459,-270),(270,510,-405)),0,1,13⟩
/-- Rotation entry 2302 in the panel certificates modulo 47. -/
noncomputable def e47x2302 : Entry := ⟨((-522,-246,-405),(-354,603,90),(315,270,-570)),0,1,35⟩
/-- Rotation entry 2303 in the panel certificates modulo 47. -/
noncomputable def e47x2303 : Entry := ⟨((666,165,-162),(-213,630,-234),(-90,-270,-645)),0,2,2⟩
/-- Rotation entry 2304 in the panel certificates modulo 47. -/
noncomputable def e47x2304 : Entry := ⟨((522,315,-354),(246,270,603),(-405,570,-90)),0,2,9⟩
/-- Rotation entry 2305 in the panel certificates modulo 47. -/
noncomputable def e47x2305 : Entry := ⟨((-171,570,-378),(90,405,570),(-678,-90,171)),0,2,13⟩
/-- Rotation entry 2306 in the panel certificates modulo 47. -/
noncomputable def e47x2306 : Entry := ⟨((354,-90,-603),(315,-570,270),(-522,-405,-246)),0,2,41⟩
/-- Rotation entry 2307 in the panel certificates modulo 47. -/
noncomputable def e47x2307 : Entry := ⟨((486,402,-315),(27,414,570),(510,-405,270)),0,4,1⟩
/-- Rotation entry 2308 in the panel certificates modulo 47. -/
noncomputable def e47x2308 : Entry := ⟨((405,510,-270),(-402,486,315),(-414,27,-570)),0,4,2⟩
/-- Rotation entry 2309 in the panel certificates modulo 47. -/
noncomputable def e47x2309 : Entry := ⟨((267,594,-270),(270,165,630),(594,-342,-165)),0,4,29⟩
/-- Rotation entry 2310 in the panel certificates modulo 47. -/
noncomputable def e47x2310 : Entry := ⟨((-315,570,-270),(-402,-414,-405),(486,27,-510)),0,4,41⟩
/-- Rotation entry 2311 in the panel certificates modulo 47. -/
noncomputable def e47x2311 : Entry := ⟨((-176,368,-575),(-575,-400,-80),(-368,449,400)),3,4,23⟩
/-- Rotation entry 2312 in the panel certificates modulo 47. -/
noncomputable def e47x2312 : Entry := ⟨((705,0,0),(0,-705,0),(0,0,-705)),0,0,0⟩
/-- Rotation entry 2313 in the panel certificates modulo 47. -/
noncomputable def e47x2313 : Entry := ⟨((470,-235,470),(235,-470,-470),(470,470,-235)),1,0,0⟩
/-- Rotation entry 2314 in the panel certificates modulo 47. -/
noncomputable def e47x2314 : Entry := ⟨((235,470,-470),(-470,470,235),(470,235,470)),3,0,0⟩
/-- Rotation entry 2315 in the panel certificates modulo 47. -/
noncomputable def e47x2315 : Entry := ⟨((423,564,0),(0,0,705),(564,-423,0)),0,1,0⟩
/-- Rotation entry 2316 in the panel certificates modulo 47. -/
noncomputable def e47x2316 : Entry := ⟨((423,0,-564),(-564,0,-423),(0,705,0)),0,3,0⟩
/-- Rotation entry 2317 in the panel certificates modulo 47. -/
noncomputable def e47x2317 : Entry := ⟨((235,-658,-94),(-470,-94,-517),(-470,-235,470)),4,5,0⟩
/-- Rotation entry 2318 in the panel certificates modulo 47. -/
noncomputable def e47x2318 : Entry := ⟨((235,-94,-658),(-470,-517,-94),(-470,470,-235)),4,6,0⟩
/-- Rotation entry 2319 in the panel certificates modulo 47. -/
noncomputable def e47x2319 : Entry := ⟨((470,-94,517),(-470,235,470),(-235,-658,94)),2,6,0⟩
/-- Rotation entry 2320 in the panel certificates modulo 47. -/
noncomputable def e47x2320 : Entry := ⟨((470,235,470),(-470,-94,517),(235,-658,94)),3,6,0⟩
/-- Rotation entry 2321 in the panel certificates modulo 47. -/
noncomputable def e47x2321 : Entry := ⟨((570,-405,90),(-405,-510,270),(-90,-270,-645)),0,0,2⟩
/-- Rotation entry 2322 in the panel certificates modulo 47. -/
noncomputable def e47x2322 : Entry := ⟨((570,-90,-405),(-90,645,-270),(405,270,510)),0,0,3⟩
/-- Rotation entry 2323 in the panel certificates modulo 47. -/
noncomputable def e47x2323 : Entry := ⟨((405,-510,270),(-570,-405,90),(90,-270,-645)),0,0,7⟩
/-- Rotation entry 2324 in the panel certificates modulo 47. -/
noncomputable def e47x2324 : Entry := ⟨((510,405,270),(-270,-90,645),(405,-570,90)),0,0,9⟩
/-- Rotation entry 2325 in the panel certificates modulo 47. -/
noncomputable def e47x2325 : Entry := ⟨((510,270,-405),(-405,-90,-570),(-270,645,90)),0,0,10⟩
/-- Rotation entry 2326 in the panel certificates modulo 47. -/
noncomputable def e47x2326 : Entry := ⟨((645,270,90),(-270,510,405),(90,-405,570)),0,0,18⟩
/-- Rotation entry 2327 in the panel certificates modulo 47. -/
noncomputable def e47x2327 : Entry := ⟨((645,270,-90),(-270,510,-405),(-90,405,570)),0,0,20⟩
/-- Rotation entry 2328 in the panel certificates modulo 47. -/
noncomputable def e47x2328 : Entry := ⟨((165,270,-630),(270,570,315),(630,-315,30)),0,0,26⟩
/-- Rotation entry 2329 in the panel certificates modulo 47. -/
noncomputable def e47x2329 : Entry := ⟨((630,315,-30),(165,-270,630),(270,-570,-315)),0,0,27⟩
/-- Rotation entry 2330 in the panel certificates modulo 47. -/
noncomputable def e47x2330 : Entry := ⟨((270,630,-165),(315,30,630),(570,-315,-270)),0,0,32⟩
/-- Rotation entry 2331 in the panel certificates modulo 47. -/
noncomputable def e47x2331 : Entry := ⟨((315,-30,-630),(-570,-315,-270),(-270,630,-165)),0,0,33⟩
/-- Rotation entry 2332 in the panel certificates modulo 47. -/
noncomputable def e47x2332 : Entry := ⟨((315,570,270),(30,-315,630),(630,-270,-165)),0,0,34⟩
/-- Rotation entry 2333 in the panel certificates modulo 47. -/
noncomputable def e47x2333 : Entry := ⟨((270,-165,-630),(-315,-630,30),(-570,270,-315)),0,0,36⟩
/-- Rotation entry 2334 in the panel certificates modulo 47. -/
noncomputable def e47x2334 : Entry := ⟨((570,-315,270),(-270,-630,-165),(315,30,-630)),0,0,42⟩
/-- Rotation entry 2335 in the panel certificates modulo 47. -/
noncomputable def e47x2335 : Entry := ⟨((315,-270,-570),(30,-630,315),(-630,-165,-270)),0,0,44⟩
/-- Rotation entry 2336 in the panel certificates modulo 47. -/
noncomputable def e47x2336 : Entry := ⟨((165,-270,-630),(-270,570,-315),(630,315,30)),0,0,45⟩
/-- Rotation entry 2337 in the panel certificates modulo 47. -/
noncomputable def e47x2337 : Entry := ⟨((270,-315,-570),(-630,30,-315),(165,630,-270)),0,0,47⟩
/-- Rotation entry 2338 in the panel certificates modulo 47. -/
noncomputable def e47x2338 : Entry := ⟨((630,-315,-30),(-270,-570,315),(-165,-270,-630)),0,0,48⟩
/-- Rotation entry 2339 in the panel certificates modulo 47. -/
noncomputable def e47x2339 : Entry := ⟨((520,-140,-455),(385,520,280),(-280,455,-460)),1,0,8⟩
/-- Rotation entry 2340 in the panel certificates modulo 47. -/
noncomputable def e47x2340 : Entry := ⟨((520,-455,-140),(385,280,520),(-280,-460,455)),1,0,11⟩
/-- Rotation entry 2341 in the panel certificates modulo 47. -/
noncomputable def e47x2341 : Entry := ⟨((640,295,-20),(-95,160,-680),(280,-620,-185)),1,0,13⟩
/-- Rotation entry 2342 in the panel certificates modulo 47. -/
noncomputable def e47x2342 : Entry := ⟨((640,-20,295),(-95,-680,160),(280,-185,-620)),1,0,19⟩
/-- Rotation entry 2343 in the panel certificates modulo 47. -/
noncomputable def e47x2343 : Entry := ⟨((620,140,305),(-335,220,580),(20,-655,260)),1,0,30⟩
/-- Rotation entry 2344 in the panel certificates modulo 47. -/
noncomputable def e47x2344 : Entry := ⟨((295,-620,160),(-20,-185,-680),(640,280,-95)),1,0,35⟩
/-- Rotation entry 2345 in the panel certificates modulo 47. -/
noncomputable def e47x2345 : Entry := ⟨((620,305,140),(-335,580,220),(20,260,-655)),1,0,40⟩
/-- Rotation entry 2346 in the panel certificates modulo 47. -/
noncomputable def e47x2346 : Entry := ⟨((295,160,-620),(-20,-680,-185),(640,-95,280)),1,0,41⟩
/-- Rotation entry 2347 in the panel certificates modulo 47. -/
noncomputable def e47x2347 : Entry := ⟨((270,645,-90),(-165,162,666),(630,-234,213)),0,5,5⟩
/-- Rotation entry 2348 in the panel certificates modulo 47. -/
noncomputable def e47x2348 : Entry := ⟨((510,459,162),(270,-462,459),(405,-270,-510)),0,5,6⟩
/-- Rotation entry 2349 in the panel certificates modulo 47. -/
noncomputable def e47x2349 : Entry := ⟨((570,-378,171),(-405,-570,90),(90,-171,-678)),0,5,12⟩
/-- Rotation entry 2350 in the panel certificates modulo 47. -/
noncomputable def e47x2350 : Entry := ⟨((570,27,-414),(-270,-510,-405),(-315,486,-402)),0,5,15⟩
/-- Rotation entry 2351 in the panel certificates modulo 47. -/
noncomputable def e47x2351 : Entry := ⟨((570,171,-378),(-405,90,-570),(90,-678,-171)),0,6,5⟩
/-- Rotation entry 2352 in the panel certificates modulo 47. -/
noncomputable def e47x2352 : Entry := ⟨((270,-90,645),(-165,666,162),(630,213,-234)),0,6,12⟩
/-- Rotation entry 2353 in the panel certificates modulo 47. -/
noncomputable def e47x2353 : Entry := ⟨((270,651,-18),(90,-18,699),(645,-270,-90)),0,6,15⟩
/-- Rotation entry 2354 in the panel certificates modulo 47. -/
noncomputable def e47x2354 : Entry := ⟨((570,-414,27),(270,405,510),(-315,-402,486)),0,6,17⟩
/-- Rotation entry 2355 in the panel certificates modulo 47. -/
noncomputable def e47x2355 : Entry := ⟨((470,-235,-470),(235,-470,470),(-470,-470,-235)),2,0,0⟩
/-- Rotation entry 2356 in the panel certificates modulo 47. -/
noncomputable def e47x2356 : Entry := ⟨((470,235,-470),(-235,658,94),(470,94,517)),4,5,0⟩
/-- Rotation entry 2357 in the panel certificates modulo 47. -/
noncomputable def e47x2357 : Entry := ⟨((564,0,-423),(0,705,0),(423,0,564)),0,2,0⟩
/-- Rotation entry 2358 in the panel certificates modulo 47. -/
noncomputable def e47x2358 : Entry := ⟨((-235,-94,-658),(470,470,-235),(470,-517,-94)),1,6,0⟩
/-- Rotation entry 2359 in the panel certificates modulo 47. -/
noncomputable def e47x2359 : Entry := ⟨((510,-405,270),(-405,-570,-90),(270,-90,-645)),0,0,1⟩
/-- Rotation entry 2360 in the panel certificates modulo 47. -/
noncomputable def e47x2360 : Entry := ⟨((-270,-645,-90),(-510,270,-405),(405,-90,-570)),0,0,11⟩
/-- Rotation entry 2361 in the panel certificates modulo 47. -/
noncomputable def e47x2361 : Entry := ⟨((510,-405,-270),(405,570,-90),(270,-90,645)),0,0,12⟩
/-- Rotation entry 2362 in the panel certificates modulo 47. -/
noncomputable def e47x2362 : Entry := ⟨((-405,-510,-270),(90,270,-645),(570,-405,-90)),0,0,21⟩
/-- Rotation entry 2363 in the panel certificates modulo 47. -/
noncomputable def e47x2363 : Entry := ⟨((270,-630,-165),(315,-30,630),(-570,-315,270)),0,0,39⟩
/-- Rotation entry 2364 in the panel certificates modulo 47. -/
noncomputable def e47x2364 : Entry := ⟨((-30,-315,-630),(-630,-270,165),(-315,570,-270)),0,0,41⟩
/-- Rotation entry 2365 in the panel certificates modulo 47. -/
noncomputable def e47x2365 : Entry := ⟨((580,25,-400),(400,-80,575),(25,700,80)),2,0,13⟩
/-- Rotation entry 2366 in the panel certificates modulo 47. -/
noncomputable def e47x2366 : Entry := ⟨((400,-575,80),(-25,80,700),(580,400,-25)),2,0,14⟩
/-- Rotation entry 2367 in the panel certificates modulo 47. -/
noncomputable def e47x2367 : Entry := ⟨((640,295,20),(280,-620,185),(95,-160,-680)),2,0,15⟩
/-- Rotation entry 2368 in the panel certificates modulo 47. -/
noncomputable def e47x2368 : Entry := ⟨((-95,-680,-160),(-640,20,295),(-280,185,-620)),2,0,16⟩
/-- Rotation entry 2369 in the panel certificates modulo 47. -/
noncomputable def e47x2369 : Entry := ⟨((-220,-655,-140),(-580,260,-305),(335,20,-620)),2,0,18⟩
/-- Rotation entry 2370 in the panel certificates modulo 47. -/
noncomputable def e47x2370 : Entry := ⟨((-400,-295,-500),(200,500,-455),(545,-400,-200)),2,0,30⟩
/-- Rotation entry 2371 in the panel certificates modulo 47. -/
noncomputable def e47x2371 : Entry := ⟨((-20,-260,-655),(-620,-305,140),(-335,580,-220)),2,0,34⟩
/-- Rotation entry 2372 in the panel certificates modulo 47. -/
noncomputable def e47x2372 : Entry := ⟨((260,-655,-20),(-580,-220,-335),(-305,-140,620)),2,0,38⟩
/-- Rotation entry 2373 in the panel certificates modulo 47. -/
noncomputable def e47x2373 : Entry := ⟨((580,305,-260),(-335,620,-20),(220,140,655)),3,0,16⟩
/-- Rotation entry 2374 in the panel certificates modulo 47. -/
noncomputable def e47x2374 : Entry := ⟨((280,185,-620),(-95,680,160),(640,20,295)),3,0,17⟩
/-- Rotation entry 2375 in the panel certificates modulo 47. -/
noncomputable def e47x2375 : Entry := ⟨((580,-400,25),(400,575,-80),(25,80,700)),3,0,19⟩
/-- Rotation entry 2376 in the panel certificates modulo 47. -/
noncomputable def e47x2376 : Entry := ⟨((400,80,-575),(-25,700,80),(580,-25,400)),3,0,20⟩
/-- Rotation entry 2377 in the panel certificates modulo 47. -/
noncomputable def e47x2377 : Entry := ⟨((260,-20,-655),(-580,-335,-220),(-305,620,-140)),3,0,32⟩
/-- Rotation entry 2378 in the panel certificates modulo 47. -/
noncomputable def e47x2378 : Entry := ⟨((640,95,280),(-295,160,620),(20,-680,185)),3,0,34⟩
/-- Rotation entry 2379 in the panel certificates modulo 47. -/
noncomputable def e47x2379 : Entry := ⟨((270,-645,90),(-630,-234,213),(-165,-162,-666)),0,5,4⟩
/-- Rotation entry 2380 in the panel certificates modulo 47. -/
noncomputable def e47x2380 : Entry := ⟨((405,-570,90),(90,171,678),(570,378,-171)),0,5,9⟩
/-- Rotation entry 2381 in the panel certificates modulo 47. -/
noncomputable def e47x2381 : Entry := ⟨((570,27,-414),(270,510,405),(-315,486,-402)),0,5,15⟩
/-- Rotation entry 2382 in the panel certificates modulo 47. -/
noncomputable def e47x2382 : Entry := ⟨((270,-405,510),(-570,-414,-27),(315,-402,-486)),0,5,19⟩
/-- Rotation entry 2383 in the panel certificates modulo 47. -/
noncomputable def e47x2383 : Entry := ⟨((570,405,90),(-315,522,-354),(270,-246,-603)),0,5,24⟩
/-- Rotation entry 2384 in the panel certificates modulo 47. -/
noncomputable def e47x2384 : Entry := ⟨((630,-117,294),(-315,-294,558),(-30,630,315)),0,5,30⟩
/-- Rotation entry 2385 in the panel certificates modulo 47. -/
noncomputable def e47x2385 : Entry := ⟨((-315,-558,-294),(30,315,-630),(630,-294,-117)),0,5,31⟩
/-- Rotation entry 2386 in the panel certificates modulo 47. -/
noncomputable def e47x2386 : Entry := ⟨((-90,354,-603),(-405,-522,-246),(570,-315,-270)),0,5,32⟩
/-- Rotation entry 2387 in the panel certificates modulo 47. -/
noncomputable def e47x2387 : Entry := ⟨((645,162,-234),(-90,666,213),(270,-165,630)),0,5,38⟩
/-- Rotation entry 2388 in the panel certificates modulo 47. -/
noncomputable def e47x2388 : Entry := ⟨((-165,-594,-342),(-630,270,-165),(270,267,-594)),0,5,40⟩
/-- Rotation entry 2389 in the panel certificates modulo 47. -/
noncomputable def e47x2389 : Entry := ⟨((165,342,-594),(630,165,270),(270,-594,-267)),0,5,44⟩
/-- Rotation entry 2390 in the panel certificates modulo 47. -/
noncomputable def e47x2390 : Entry := ⟨((405,90,-570),(-570,171,-378),(-90,-678,-171)),0,6,4⟩
/-- Rotation entry 2391 in the panel certificates modulo 47. -/
noncomputable def e47x2391 : Entry := ⟨((570,90,405),(-315,-354,522),(270,-603,-246)),0,6,6⟩
/-- Rotation entry 2392 in the panel certificates modulo 47. -/
noncomputable def e47x2392 : Entry := ⟨((630,-213,234),(-165,-666,-162),(270,90,-645)),0,6,9⟩
/-- Rotation entry 2393 in the panel certificates modulo 47. -/
noncomputable def e47x2393 : Entry := ⟨((-165,-342,-594),(-630,-165,270),(270,-594,267)),0,6,30⟩
/-- Rotation entry 2394 in the panel certificates modulo 47. -/
noncomputable def e47x2394 : Entry := ⟨((165,-594,342),(630,270,165),(270,-267,-594)),0,6,31⟩
/-- Rotation entry 2395 in the panel certificates modulo 47. -/
noncomputable def e47x2395 : Entry := ⟨((645,-234,162),(-90,213,666),(270,630,-165)),0,6,32⟩
/-- Rotation entry 2396 in the panel certificates modulo 47. -/
noncomputable def e47x2396 : Entry := ⟨((-90,-603,354),(-405,-246,-522),(570,-270,-315)),0,6,38⟩
/-- Rotation entry 2397 in the panel certificates modulo 47. -/
noncomputable def e47x2397 : Entry := ⟨((630,294,-117),(-315,558,-294),(-30,315,630)),0,6,40⟩
/-- Rotation entry 2398 in the panel certificates modulo 47. -/
noncomputable def e47x2398 : Entry := ⟨((-315,-294,-558),(30,-630,315),(630,-117,-294)),0,6,44⟩
/-- Rotation entry 2399 in the panel certificates modulo 47. -/
noncomputable def e47x2399 : Entry := ⟨((280,-641,-88),(-520,-280,385),(385,88,584)),2,5,6⟩
/-- Rotation entry 2400 in the panel certificates modulo 47. -/
noncomputable def e47x2400 : Entry := ⟨((-25,-484,-512),(-580,305,-260),(-400,-412,409)),2,5,17⟩
/-- Rotation entry 2401 in the panel certificates modulo 47. -/
noncomputable def e47x2401 : Entry := ⟨((95,-448,-536),(-280,-520,385),(-640,161,-248)),2,6,19⟩
/-- Rotation entry 2402 in the panel certificates modulo 47. -/
noncomputable def e47x2402 : Entry := ⟨((620,20,-335),(160,601,332),(-295,368,-524)),2,6,24⟩
/-- Rotation entry 2403 in the panel certificates modulo 47. -/
noncomputable def e47x2403 : Entry := ⟨((620,-335,20),(160,332,601),(-295,-524,368)),3,5,6⟩
/-- Rotation entry 2404 in the panel certificates modulo 47. -/
noncomputable def e47x2404 : Entry := ⟨((95,-536,-448),(-280,385,-520),(-640,-248,161)),3,5,13⟩
/-- Rotation entry 2405 in the panel certificates modulo 47. -/
noncomputable def e47x2405 : Entry := ⟨((280,-520,385),(-640,-161,248),(-95,-448,-536)),3,6,14⟩
/-- Rotation entry 2406 in the panel certificates modulo 47. -/
noncomputable def e47x2406 : Entry := ⟨((-25,-512,-484),(-580,-260,305),(-400,409,-412)),3,6,15⟩
/-- Rotation entry 2407 in the panel certificates modulo 47. -/
noncomputable def e47x2407 : Entry := ⟨((-470,470,235),(235,470,-470),(-470,-235,-470)),3,0,0⟩
/-- Rotation entry 2408 in the panel certificates modulo 47. -/
noncomputable def e47x2408 : Entry := ⟨((0,0,705),(423,564,0),(-564,423,0)),0,1,0⟩
/-- Rotation entry 2409 in the panel certificates modulo 47. -/
noncomputable def e47x2409 : Entry := ⟨((-705,0,0),(0,-564,423),(0,423,564)),0,5,0⟩
/-- Rotation entry 2410 in the panel certificates modulo 47. -/
noncomputable def e47x2410 : Entry := ⟨((-470,-470,235),(94,235,658),(-517,470,-94)),1,3,0⟩
/-- Rotation entry 2411 in the panel certificates modulo 47. -/
noncomputable def e47x2411 : Entry := ⟨((-470,235,-470),(94,658,235),(-517,-94,470)),1,4,0⟩
/-- Rotation entry 2412 in the panel certificates modulo 47. -/
noncomputable def e47x2412 : Entry := ⟨((-270,645,-90),(510,270,405),(-405,-90,570)),0,0,4⟩
/-- Rotation entry 2413 in the panel certificates modulo 47. -/
noncomputable def e47x2413 : Entry := ⟨((-510,270,405),(-270,-645,90),(405,-90,570)),0,0,5⟩
/-- Rotation entry 2414 in the panel certificates modulo 47. -/
noncomputable def e47x2414 : Entry := ⟨((-570,-405,90),(405,-510,270),(-90,270,645)),0,0,7⟩
/-- Rotation entry 2415 in the panel certificates modulo 47. -/
noncomputable def e47x2415 : Entry := ⟨((-270,-90,645),(510,405,270),(-405,570,-90)),0,0,9⟩
/-- Rotation entry 2416 in the panel certificates modulo 47. -/
noncomputable def e47x2416 : Entry := ⟨((-510,270,-405),(-270,-645,-90),(-405,90,570)),0,0,11⟩
/-- Rotation entry 2417 in the panel certificates modulo 47. -/
noncomputable def e47x2417 : Entry := ⟨((-645,270,90),(90,405,-570),(-270,-510,-405)),0,0,15⟩
/-- Rotation entry 2418 in the panel certificates modulo 47. -/
noncomputable def e47x2418 : Entry := ⟨((-645,-90,-270),(-90,-570,405),(-270,405,510)),0,0,16⟩
/-- Rotation entry 2419 in the panel certificates modulo 47. -/
noncomputable def e47x2419 : Entry := ⟨((-645,90,270),(90,-570,405),(270,405,510)),0,0,17⟩
/-- Rotation entry 2420 in the panel certificates modulo 47. -/
noncomputable def e47x2420 : Entry := ⟨((90,645,270),(570,90,-405),(-405,270,-510)),0,0,23⟩
/-- Rotation entry 2421 in the panel certificates modulo 47. -/
noncomputable def e47x2421 : Entry := ⟨((270,570,315),(165,270,-630),(-630,315,-30)),0,0,26⟩
/-- Rotation entry 2422 in the panel certificates modulo 47. -/
noncomputable def e47x2422 : Entry := ⟨((165,-270,630),(630,315,-30),(-270,570,315)),0,0,27⟩
/-- Rotation entry 2423 in the panel certificates modulo 47. -/
noncomputable def e47x2423 : Entry := ⟨((-30,630,315),(315,-270,570),(630,165,-270)),0,0,30⟩
/-- Rotation entry 2424 in the panel certificates modulo 47. -/
noncomputable def e47x2424 : Entry := ⟨((315,30,630),(270,630,-165),(-570,315,270)),0,0,32⟩
/-- Rotation entry 2425 in the panel certificates modulo 47. -/
noncomputable def e47x2425 : Entry := ⟨((30,-315,630),(315,570,270),(-630,270,165)),0,0,34⟩
/-- Rotation entry 2426 in the panel certificates modulo 47. -/
noncomputable def e47x2426 : Entry := ⟨((-630,-270,165),(-30,-315,-630),(315,-570,270)),0,0,41⟩
/-- Rotation entry 2427 in the panel certificates modulo 47. -/
noncomputable def e47x2427 : Entry := ⟨((-270,570,-315),(165,-270,-630),(-630,-315,-30)),0,0,45⟩
/-- Rotation entry 2428 in the panel certificates modulo 47. -/
noncomputable def e47x2428 : Entry := ⟨((-680,95,-160),(-185,-280,620),(20,640,295)),4,0,3⟩
/-- Rotation entry 2429 in the panel certificates modulo 47. -/
noncomputable def e47x2429 : Entry := ⟨((-575,-400,80),(400,-580,-25),(80,25,700)),4,0,6⟩
/-- Rotation entry 2430 in the panel certificates modulo 47. -/
noncomputable def e47x2430 : Entry := ⟨((-335,20,620),(-580,-260,-305),(-220,655,-140)),4,0,13⟩
/-- Rotation entry 2431 in the panel certificates modulo 47. -/
noncomputable def e47x2431 : Entry := ⟨((-335,620,20),(-580,-305,-260),(-220,-140,655)),4,0,19⟩
/-- Rotation entry 2432 in the panel certificates modulo 47. -/
noncomputable def e47x2432 : Entry := ⟨((280,620,185),(95,160,-680),(-640,295,-20)),4,0,20⟩
/-- Rotation entry 2433 in the panel certificates modulo 47. -/
noncomputable def e47x2433 : Entry := ⟨((20,295,640),(185,-620,280),(680,160,-95)),4,0,21⟩
/-- Rotation entry 2434 in the panel certificates modulo 47. -/
noncomputable def e47x2434 : Entry := ⟨((-575,80,-400),(400,-25,-580),(80,700,25)),4,0,24⟩
/-- Rotation entry 2435 in the panel certificates modulo 47. -/
noncomputable def e47x2435 : Entry := ⟨((-680,20,185),(-160,295,-620),(95,640,280)),4,0,33⟩
/-- Rotation entry 2436 in the panel certificates modulo 47. -/
noncomputable def e47x2436 : Entry := ⟨((-200,-400,545),(-500,-295,-400),(-455,500,200)),4,0,36⟩
/-- Rotation entry 2437 in the panel certificates modulo 47. -/
noncomputable def e47x2437 : Entry := ⟨((-200,545,-400),(-500,-400,-295),(-455,200,500)),4,0,39⟩
/-- Rotation entry 2438 in the panel certificates modulo 47. -/
noncomputable def e47x2438 : Entry := ⟨((-305,620,140),(580,335,-220),(-260,20,-655)),4,0,42⟩
/-- Rotation entry 2439 in the panel certificates modulo 47. -/
noncomputable def e47x2439 : Entry := ⟨((-680,185,20),(-160,-620,295),(95,280,640)),4,0,43⟩
/-- Rotation entry 2440 in the panel certificates modulo 47. -/
noncomputable def e47x2440 : Entry := ⟨((-185,680,20),(280,95,-640),(-620,-160,-295)),4,0,48⟩
/-- Rotation entry 2441 in the panel certificates modulo 47. -/
noncomputable def e47x2441 : Entry := ⟨((-510,405,-270),(-162,-510,-459),(459,270,-462)),0,3,1⟩
/-- Rotation entry 2442 in the panel certificates modulo 47. -/
noncomputable def e47x2442 : Entry := ⟨((-510,-270,405),(-486,315,-402),(27,570,414)),0,3,10⟩
/-- Rotation entry 2443 in the panel certificates modulo 47. -/
noncomputable def e47x2443 : Entry := ⟨((-315,570,270),(522,405,-246),(-354,90,-603)),0,3,31⟩
/-- Rotation entry 2444 in the panel certificates modulo 47. -/
noncomputable def e47x2444 : Entry := ⟨((-510,405,-270),(-486,-402,315),(27,414,570)),0,4,1⟩
/-- Rotation entry 2445 in the panel certificates modulo 47. -/
noncomputable def e47x2445 : Entry := ⟨((-510,-270,405),(-162,-459,-510),(459,-462,270)),0,4,10⟩
/-- Rotation entry 2446 in the panel certificates modulo 47. -/
noncomputable def e47x2446 : Entry := ⟨((-564,0,-423),(423,0,-564),(0,-705,0)),0,3,0⟩
/-- Rotation entry 2447 in the panel certificates modulo 47. -/
noncomputable def e47x2447 : Entry := ⟨((-470,517,94),(-235,-94,-658),(470,470,-235)),1,6,0⟩
/-- Rotation entry 2448 in the panel certificates modulo 47. -/
noncomputable def e47x2448 : Entry := ⟨((-235,94,658),(470,-470,235),(-470,-517,-94)),4,6,0⟩
/-- Rotation entry 2449 in the panel certificates modulo 47. -/
noncomputable def e47x2449 : Entry := ⟨((-470,94,517),(-235,-658,-94),(470,-235,470)),1,5,0⟩
/-- Rotation entry 2450 in the panel certificates modulo 47. -/
noncomputable def e47x2450 : Entry := ⟨((-235,658,94),(470,235,-470),(-470,-94,-517)),4,5,0⟩
/-- Rotation entry 2451 in the panel certificates modulo 47. -/
noncomputable def e47x2451 : Entry := ⟨((-90,645,-270),(570,-90,-405),(-405,-270,-510)),0,0,3⟩
/-- Rotation entry 2452 in the panel certificates modulo 47. -/
noncomputable def e47x2452 : Entry := ⟨((-270,405,-510),(-645,-90,270),(90,570,405)),0,0,19⟩
/-- Rotation entry 2453 in the panel certificates modulo 47. -/
noncomputable def e47x2453 : Entry := ⟨((-570,-270,-315),(-270,-165,630),(-315,630,30)),0,0,43⟩
/-- Rotation entry 2454 in the panel certificates modulo 47. -/
noncomputable def e47x2454 : Entry := ⟨((-700,-80,25),(80,-575,400),(-25,400,580)),4,0,12⟩
/-- Rotation entry 2455 in the panel certificates modulo 47. -/
noncomputable def e47x2455 : Entry := ⟨((-200,455,500),(545,-200,400),(400,500,-295)),4,0,34⟩
/-- Rotation entry 2456 in the panel certificates modulo 47. -/
noncomputable def e47x2456 : Entry := ⟨((-440,545,80),(220,80,665),(505,440,-220)),4,0,44⟩
/-- Rotation entry 2457 in the panel certificates modulo 47. -/
noncomputable def e47x2457 : Entry := ⟨((-570,-90,-405),(378,171,-570),(-171,678,90)),0,4,6⟩
/-- Rotation entry 2458 in the panel certificates modulo 47. -/
noncomputable def e47x2458 : Entry := ⟨((-658,94,-235),(94,-517,-470),(-235,-470,470)),3,4,0⟩
/-- Rotation entry 2459 in the panel certificates modulo 47. -/
noncomputable def e47x2459 : Entry := ⟨((-405,270,510),(90,645,-270),(-570,-90,-405)),0,0,6⟩
/-- Rotation entry 2460 in the panel certificates modulo 47. -/
noncomputable def e47x2460 : Entry := ⟨((90,270,-645),(-405,-510,-270),(-570,405,90)),0,0,21⟩
/-- Rotation entry 2461 in the panel certificates modulo 47. -/
noncomputable def e47x2461 : Entry := ⟨((-270,-165,-630),(570,270,-315),(-315,630,-30)),0,0,29⟩
/-- Rotation entry 2462 in the panel certificates modulo 47. -/
noncomputable def e47x2462 : Entry := ⟨((-160,295,-620),(-95,-640,-280),(-680,20,185)),4,0,33⟩
/-- Rotation entry 2463 in the panel certificates modulo 47. -/
noncomputable def e47x2463 : Entry := ⟨((-402,486,315),(405,510,-270),(414,-27,570)),0,4,2⟩
/-- Rotation entry 2464 in the panel certificates modulo 47. -/
noncomputable def e47x2464 : Entry := ⟨((-30,315,630),(693,126,-30),(-126,618,-315)),0,4,40⟩
/-- Rotation entry 2465 in the panel certificates modulo 47. -/
noncomputable def e47x2465 : Entry := ⟨((-270,-315,-570),(-246,-522,405),(-603,354,90)),0,4,46⟩
/-- Rotation entry 2466 in the panel certificates modulo 47. -/
noncomputable def e47x2466 : Entry := ⟨((-476,143,500),(520,140,455),(7,-676,200)),4,4,1⟩
/-- Rotation entry 2467 in the panel certificates modulo 47. -/
noncomputable def e47x2467 : Entry := ⟨((-470,235,-470),(-94,-658,-235),(-517,-94,470)),1,4,0⟩
/-- Rotation entry 2468 in the panel certificates modulo 47. -/
noncomputable def e47x2468 : Entry := ⟨((220,665,80),(-440,80,545),(-505,220,-440)),4,0,31⟩
/-- Rotation entry 2469 in the panel certificates modulo 47. -/
noncomputable def e47x2469 : Entry := ⟨((-80,440,545),(665,220,-80),(-220,505,-440)),4,0,32⟩
/-- Rotation entry 2470 in the panel certificates modulo 47. -/
noncomputable def e47x2470 : Entry := ⟨((-171,378,-570),(678,171,-90),(90,-570,-405)),0,4,14⟩
/-- Rotation entry 2471 in the panel certificates modulo 47. -/
noncomputable def e47x2471 : Entry := ⟨((-270,510,-405),(645,270,-90),(90,-405,-570)),0,0,20⟩
/-- Rotation entry 2472 in the panel certificates modulo 47. -/
noncomputable def e47x2472 : Entry := ⟨((-405,-570,-90),(510,-405,270),(-270,90,645)),0,0,1⟩
/-- Rotation entry 2473 in the panel certificates modulo 47. -/
noncomputable def e47x2473 : Entry := ⟨((-405,-510,270),(570,-405,90),(90,270,645)),0,0,2⟩
/-- Rotation entry 2474 in the panel certificates modulo 47. -/
noncomputable def e47x2474 : Entry := ⟨((-645,-90,270),(-270,405,-510),(-90,-570,-405)),0,0,19⟩
/-- Rotation entry 2475 in the panel certificates modulo 47. -/
noncomputable def e47x2475 : Entry := ⟨((-90,645,270),(-570,90,-405),(-405,-270,510)),0,0,22⟩
/-- Rotation entry 2476 in the panel certificates modulo 47. -/
noncomputable def e47x2476 : Entry := ⟨((-165,630,270),(-630,-30,-315),(-270,-315,570)),0,0,28⟩
/-- Rotation entry 2477 in the panel certificates modulo 47. -/
noncomputable def e47x2477 : Entry := ⟨((-270,-165,630),(-570,-270,-315),(315,-630,-30)),0,0,43⟩
/-- Rotation entry 2478 in the panel certificates modulo 47. -/
noncomputable def e47x2478 : Entry := ⟨((-630,30,-315),(270,-315,-570),(-165,-630,270)),0,0,47⟩
/-- Rotation entry 2479 in the panel certificates modulo 47. -/
noncomputable def e47x2479 : Entry := ⟨((-270,-570,315),(630,-315,-30),(165,270,630)),0,0,48⟩
/-- Rotation entry 2480 in the panel certificates modulo 47. -/
noncomputable def e47x2480 : Entry := ⟨((-700,25,-80),(-80,-400,575),(-25,580,400)),4,0,5⟩
/-- Rotation entry 2481 in the panel certificates modulo 47. -/
noncomputable def e47x2481 : Entry := ⟨((-200,500,455),(545,400,-200),(400,-295,500)),4,0,37⟩
/-- Rotation entry 2482 in the panel certificates modulo 47. -/
noncomputable def e47x2482 : Entry := ⟨((-570,-405,-90),(378,-570,171),(-171,90,678)),0,3,24⟩
/-- Rotation entry 2483 in the panel certificates modulo 47. -/
noncomputable def e47x2483 : Entry := ⟨((-126,-315,618),(30,-630,-315),(693,-30,126)),0,3,30⟩
/-- Rotation entry 2484 in the panel certificates modulo 47. -/
noncomputable def e47x2484 : Entry := ⟨((-658,-235,94),(94,-470,-517),(-235,470,-470)),2,3,0⟩
/-- Rotation entry 2485 in the panel certificates modulo 47. -/
noncomputable def e47x2485 : Entry := ⟨((-270,-510,405),(90,405,570),(-645,270,-90)),0,0,13⟩
/-- Rotation entry 2486 in the panel certificates modulo 47. -/
noncomputable def e47x2486 : Entry := ⟨((-570,-315,-270),(315,-30,-630),(270,-630,165)),0,0,33⟩
/-- Rotation entry 2487 in the panel certificates modulo 47. -/
noncomputable def e47x2487 : Entry := ⟨((-570,270,315),(270,-165,630),(315,630,30)),0,0,38⟩
/-- Rotation entry 2488 in the panel certificates modulo 47. -/
noncomputable def e47x2488 : Entry := ⟨((-270,-630,-165),(570,-315,270),(-315,-30,630)),0,0,42⟩
/-- Rotation entry 2489 in the panel certificates modulo 47. -/
noncomputable def e47x2489 : Entry := ⟨((165,-630,270),(270,315,570),(-630,-30,315)),0,0,46⟩
/-- Rotation entry 2490 in the panel certificates modulo 47. -/
noncomputable def e47x2490 : Entry := ⟨((-500,-295,-400),(455,-500,-200),(-200,-400,545)),4,0,36⟩
/-- Rotation entry 2491 in the panel certificates modulo 47. -/
noncomputable def e47x2491 : Entry := ⟨((-160,-620,295),(-95,-280,-640),(-680,185,20)),4,0,43⟩
/-- Rotation entry 2492 in the panel certificates modulo 47. -/
noncomputable def e47x2492 : Entry := ⟨((-402,315,486),(405,-270,510),(414,570,-27)),0,3,23⟩
/-- Rotation entry 2493 in the panel certificates modulo 47. -/
noncomputable def e47x2493 : Entry := ⟨((-270,-570,-315),(-246,405,-522),(-603,90,354)),0,3,26⟩
/-- Rotation entry 2494 in the panel certificates modulo 47. -/
noncomputable def e47x2494 : Entry := ⟨((-315,270,570),(402,-405,414),(486,510,27)),0,3,44⟩
/-- Rotation entry 2495 in the panel certificates modulo 47. -/
noncomputable def e47x2495 : Entry := ⟨((-476,500,143),(520,455,140),(7,200,-676)),4,3,10⟩
/-- Rotation entry 2496 in the panel certificates modulo 47. -/
noncomputable def e47x2496 : Entry := ⟨((315,-270,570),(-30,630,315),(-630,-165,270)),0,0,30⟩
/-- Rotation entry 2497 in the panel certificates modulo 47. -/
noncomputable def e47x2497 : Entry := ⟨((30,630,315),(-630,165,-270),(-315,-270,570)),0,0,35⟩
/-- Rotation entry 2498 in the panel certificates modulo 47. -/
noncomputable def e47x2498 : Entry := ⟨((220,80,665),(-440,545,80),(-505,-440,220)),4,0,44⟩
/-- Rotation entry 2499 in the panel certificates modulo 47. -/
noncomputable def e47x2499 : Entry := ⟨((-171,-570,378),(678,-90,171),(90,-405,-570)),0,3,20⟩
/-- Rotation entry 2500 in the panel certificates modulo 47. -/
noncomputable def e47x2500 : Entry := ⟨((-520,-455,-140),(-476,500,143),(-7,-200,676)),4,3,10⟩
/-- Rotation entry 2501 in the panel certificates modulo 47. -/
noncomputable def e47x2501 : Entry := ⟨((-517,-470,94),(470,-470,235),(-94,235,658)),4,2,0⟩
/-- Rotation entry 2502 in the panel certificates modulo 47. -/
noncomputable def e47x2502 : Entry := ⟨((-405,-90,570),(-270,645,-90),(-510,-270,-405)),0,0,4⟩
/-- Rotation entry 2503 in the panel certificates modulo 47. -/
noncomputable def e47x2503 : Entry := ⟨((-270,-645,90),(-510,270,405),(-405,90,-570)),0,0,5⟩
/-- Rotation entry 2504 in the panel certificates modulo 47. -/
noncomputable def e47x2504 : Entry := ⟨((-645,90,-270),(-90,570,405),(270,405,-510)),0,0,14⟩
/-- Rotation entry 2505 in the panel certificates modulo 47. -/
noncomputable def e47x2505 : Entry := ⟨((-630,165,-270),(30,630,315),(315,270,-570)),0,0,35⟩
/-- Rotation entry 2506 in the panel certificates modulo 47. -/
noncomputable def e47x2506 : Entry := ⟨((-315,-270,-570),(630,-165,-270),(-30,-630,315)),0,0,37⟩
/-- Rotation entry 2507 in the panel certificates modulo 47. -/
noncomputable def e47x2507 : Entry := ⟨((-520,140,455),(-280,455,-460),(-385,-520,-280)),1,0,8⟩
/-- Rotation entry 2508 in the panel certificates modulo 47. -/
noncomputable def e47x2508 : Entry := ⟨((-280,-385,-520),(455,-520,140),(-460,-280,455)),1,0,18⟩
/-- Rotation entry 2509 in the panel certificates modulo 47. -/
noncomputable def e47x2509 : Entry := ⟨((-160,-295,620),(95,-640,-280),(-680,-20,-185)),1,0,32⟩
/-- Rotation entry 2510 in the panel certificates modulo 47. -/
noncomputable def e47x2510 : Entry := ⟨((-305,-140,-620),(260,-655,20),(-580,-220,335)),1,0,36⟩
/-- Rotation entry 2511 in the panel certificates modulo 47. -/
noncomputable def e47x2511 : Entry := ⟨((-160,620,-295),(95,-280,-640),(-680,-185,-20)),1,0,38⟩
/-- Rotation entry 2512 in the panel certificates modulo 47. -/
noncomputable def e47x2512 : Entry := ⟨((-200,-500,-455),(545,-400,200),(-400,-295,500)),1,0,44⟩
/-- Rotation entry 2513 in the panel certificates modulo 47. -/
noncomputable def e47x2513 : Entry := ⟨((-220,335,-580),(-140,-620,-305),(-655,20,260)),1,0,47⟩
/-- Rotation entry 2514 in the panel certificates modulo 47. -/
noncomputable def e47x2514 : Entry := ⟨((-400,200,545),(-295,500,-400),(-500,-455,-200)),1,0,48⟩
/-- Rotation entry 2515 in the panel certificates modulo 47. -/
noncomputable def e47x2515 : Entry := ⟨((-234,-162,-645),(-213,666,-90),(-630,-165,270)),0,1,30⟩
/-- Rotation entry 2516 in the panel certificates modulo 47. -/
noncomputable def e47x2516 : Entry := ⟨((-486,27,-510),(315,570,-270),(402,-414,-405)),0,1,40⟩
/-- Rotation entry 2517 in the panel certificates modulo 47. -/
noncomputable def e47x2517 : Entry := ⟨((-165,-270,630),(-162,645,234),(-666,-90,-213)),0,2,26⟩
/-- Rotation entry 2518 in the panel certificates modulo 47. -/
noncomputable def e47x2518 : Entry := ⟨((-486,-510,27),(315,-270,570),(402,-405,-414)),0,2,30⟩
/-- Rotation entry 2519 in the panel certificates modulo 47. -/
noncomputable def e47x2519 : Entry := ⟨((-234,-645,-162),(-213,-90,666),(-630,270,-165)),0,2,40⟩
/-- Rotation entry 2520 in the panel certificates modulo 47. -/
noncomputable def e47x2520 : Entry := ⟨((0,-705,0),(705,0,0),(0,0,705)),0,0,0⟩
/-- Rotation entry 2521 in the panel certificates modulo 47. -/
noncomputable def e47x2521 : Entry := ⟨((0,0,-705),(-564,-423,0),(-423,564,0)),0,4,0⟩
/-- Rotation entry 2522 in the panel certificates modulo 47. -/
noncomputable def e47x2522 : Entry := ⟨((0,564,423),(0,-423,564),(705,0,0)),0,6,0⟩
/-- Rotation entry 2523 in the panel certificates modulo 47. -/
noncomputable def e47x2523 : Entry := ⟨((-235,470,470),(658,94,235),(94,517,-470)),1,1,0⟩
/-- Rotation entry 2524 in the panel certificates modulo 47. -/
noncomputable def e47x2524 : Entry := ⟨((-160,680,95),(620,185,-280),(-295,20,-640)),1,0,1⟩
/-- Rotation entry 2525 in the panel certificates modulo 47. -/
noncomputable def e47x2525 : Entry := ⟨((-220,140,-655),(335,620,20),(-580,305,260)),1,0,14⟩
/-- Rotation entry 2526 in the panel certificates modulo 47. -/
noncomputable def e47x2526 : Entry := ⟨((-620,295,160),(280,640,-95),(185,20,680)),1,0,28⟩
/-- Rotation entry 2527 in the panel certificates modulo 47. -/
noncomputable def e47x2527 : Entry := ⟨((-335,220,580),(620,140,305),(-20,655,-260)),1,0,30⟩
/-- Rotation entry 2528 in the panel certificates modulo 47. -/
noncomputable def e47x2528 : Entry := ⟨((-220,665,80),(440,80,545),(-505,-220,440)),1,0,34⟩
/-- Rotation entry 2529 in the panel certificates modulo 47. -/
noncomputable def e47x2529 : Entry := ⟨((-640,95,-280),(-20,-680,-185),(-295,-160,620)),1,0,41⟩
/-- Rotation entry 2530 in the panel certificates modulo 47. -/
noncomputable def e47x2530 : Entry := ⟨((-500,400,295),(-200,-545,400),(-455,-200,-500)),1,0,42⟩
/-- Rotation entry 2531 in the panel certificates modulo 47. -/
noncomputable def e47x2531 : Entry := ⟨((-80,220,-665),(-545,-440,-80),(-440,505,220)),1,0,46⟩
/-- Rotation entry 2532 in the panel certificates modulo 47. -/
noncomputable def e47x2532 : Entry := ⟨((20,-185,-680),(-295,-620,160),(-640,280,-95)),4,0,30⟩
/-- Rotation entry 2533 in the panel certificates modulo 47. -/
noncomputable def e47x2533 : Entry := ⟨((-620,305,140),(20,-260,655),(-335,-580,-220)),4,0,41⟩
/-- Rotation entry 2534 in the panel certificates modulo 47. -/
noncomputable def e47x2534 : Entry := ⟨((-570,378,171),(90,-171,678),(-405,-570,-90)),0,6,1⟩
/-- Rotation entry 2535 in the panel certificates modulo 47. -/
noncomputable def e47x2535 : Entry := ⟨((-570,405,-90),(-270,-246,603),(315,522,354)),0,6,2⟩
/-- Rotation entry 2536 in the panel certificates modulo 47. -/
noncomputable def e47x2536 : Entry := ⟨((-165,666,162),(270,-90,645),(630,213,-234)),0,6,12⟩
/-- Rotation entry 2537 in the panel certificates modulo 47. -/
noncomputable def e47x2537 : Entry := ⟨((-645,-234,162),(270,-630,165),(-90,-213,-666)),0,6,33⟩
/-- Rotation entry 2538 in the panel certificates modulo 47. -/
noncomputable def e47x2538 : Entry := ⟨((-630,117,294),(-315,-294,-558),(30,-630,315)),0,6,44⟩
/-- Rotation entry 2539 in the panel certificates modulo 47. -/
noncomputable def e47x2539 : Entry := ⟨((-630,315,30),(315,618,126),(-30,-126,693)),0,6,48⟩
/-- Rotation entry 2540 in the panel certificates modulo 47. -/
noncomputable def e47x2540 : Entry := ⟨((-220,608,281),(580,25,400),(335,356,-508)),1,6,15⟩
/-- Rotation entry 2541 in the panel certificates modulo 47. -/
noncomputable def e47x2541 : Entry := ⟨((-280,385,520),(95,-536,448),(-640,-248,-161)),4,6,15⟩
/-- Rotation entry 2542 in the panel certificates modulo 47. -/
noncomputable def e47x2542 : Entry := ⟨((-620,-316,113),(160,-487,-484),(295,-400,500)),4,6,28⟩
/-- Rotation entry 2543 in the panel certificates modulo 47. -/
noncomputable def e47x2543 : Entry := ⟨((-270,510,405),(645,270,90),(-90,405,-570)),0,0,18⟩
/-- Rotation entry 2544 in the panel certificates modulo 47. -/
noncomputable def e47x2544 : Entry := ⟨((-455,280,460),(-140,520,-455),(-520,-385,-280)),1,0,2⟩
/-- Rotation entry 2545 in the panel certificates modulo 47. -/
noncomputable def e47x2545 : Entry := ⟨((-440,505,220),(-80,220,-665),(545,440,80)),1,0,46⟩
/-- Rotation entry 2546 in the panel certificates modulo 47. -/
noncomputable def e47x2546 : Entry := ⟨((-295,20,-640),(-160,680,95),(-620,-185,280)),1,0,1⟩
/-- Rotation entry 2547 in the panel certificates modulo 47. -/
noncomputable def e47x2547 : Entry := ⟨((-455,-520,140),(460,-280,455),(-280,385,520)),4,0,15⟩
/-- Rotation entry 2548 in the panel certificates modulo 47. -/
noncomputable def e47x2548 : Entry := ⟨((-630,-30,315),(30,693,126),(-315,126,-618)),0,6,46⟩
/-- Rotation entry 2549 in the panel certificates modulo 47. -/
noncomputable def e47x2549 : Entry := ⟨((-545,-80,-440),(-80,-665,220),(440,-220,-505)),1,0,26⟩
/-- Rotation entry 2550 in the panel certificates modulo 47. -/
noncomputable def e47x2550 : Entry := ⟨((-335,580,220),(620,305,140),(-20,-260,655)),1,0,40⟩
/-- Rotation entry 2551 in the panel certificates modulo 47. -/
noncomputable def e47x2551 : Entry := ⟨((-459,-462,-270),(510,-270,-405),(162,-459,510)),0,1,5⟩
/-- Rotation entry 2552 in the panel certificates modulo 47. -/
noncomputable def e47x2552 : Entry := ⟨((-270,90,-645),(-18,-699,-90),(-651,-18,270)),0,1,12⟩
/-- Rotation entry 2553 in the panel certificates modulo 47. -/
noncomputable def e47x2553 : Entry := ⟨((18,-651,-270),(-90,-270,645),(-699,18,-90)),0,1,21⟩
/-- Rotation entry 2554 in the panel certificates modulo 47. -/
noncomputable def e47x2554 : Entry := ⟨((-270,-645,90),(-18,-90,-699),(-651,270,-18)),0,2,5⟩
/-- Rotation entry 2555 in the panel certificates modulo 47. -/
noncomputable def e47x2555 : Entry := ⟨((-459,-270,-462),(510,-405,-270),(162,510,-459)),0,2,12⟩
/-- Rotation entry 2556 in the panel certificates modulo 47. -/
noncomputable def e47x2556 : Entry := ⟨((-378,-570,171),(-171,-90,-678),(-570,405,90)),0,2,21⟩
/-- Rotation entry 2557 in the panel certificates modulo 47. -/
noncomputable def e47x2557 : Entry := ⟨((-30,630,-315),(-126,-315,-618),(-693,30,126)),0,2,44⟩
/-- Rotation entry 2558 in the panel certificates modulo 47. -/
noncomputable def e47x2558 : Entry := ⟨((-405,90,-570),(570,171,-378),(-90,678,171)),0,6,5⟩
/-- Rotation entry 2559 in the panel certificates modulo 47. -/
noncomputable def e47x2559 : Entry := ⟨((-165,666,162),(270,-90,645),(-630,-213,234)),0,6,12⟩
/-- Rotation entry 2560 in the panel certificates modulo 47. -/
noncomputable def e47x2560 : Entry := ⟨((-270,459,-462),(405,510,270),(510,-162,-459)),0,6,21⟩
/-- Rotation entry 2561 in the panel certificates modulo 47. -/
noncomputable def e47x2561 : Entry := ⟨((-235,470,470),(658,235,94),(94,-470,517)),1,2,0⟩
/-- Rotation entry 2562 in the panel certificates modulo 47. -/
noncomputable def e47x2562 : Entry := ⟨((-315,-630,30),(270,-165,-630),(570,-270,315)),0,0,36⟩
/-- Rotation entry 2563 in the panel certificates modulo 47. -/
noncomputable def e47x2563 : Entry := ⟨((-220,-655,140),(335,20,620),(-580,260,305)),1,0,20⟩
/-- Rotation entry 2564 in the panel certificates modulo 47. -/
noncomputable def e47x2564 : Entry := ⟨((-80,-665,220),(-545,-80,-440),(-440,220,505)),1,0,26⟩
/-- Rotation entry 2565 in the panel certificates modulo 47. -/
noncomputable def e47x2565 : Entry := ⟨((-500,295,400),(-200,400,-545),(-455,-500,-200)),1,0,29⟩
/-- Rotation entry 2566 in the panel certificates modulo 47. -/
noncomputable def e47x2566 : Entry := ⟨((-640,-280,95),(-20,-185,-680),(-295,620,-160)),1,0,35⟩
/-- Rotation entry 2567 in the panel certificates modulo 47. -/
noncomputable def e47x2567 : Entry := ⟨((-620,160,295),(280,-95,640),(185,680,20)),1,0,45⟩
/-- Rotation entry 2568 in the panel certificates modulo 47. -/
noncomputable def e47x2568 : Entry := ⟨((-620,140,305),(20,655,-260),(-335,-220,-580)),4,0,35⟩
/-- Rotation entry 2569 in the panel certificates modulo 47. -/
noncomputable def e47x2569 : Entry := ⟨((-165,162,666),(270,645,-90),(-630,234,-213)),0,5,5⟩
/-- Rotation entry 2570 in the panel certificates modulo 47. -/
noncomputable def e47x2570 : Entry := ⟨((-570,171,378),(90,678,-171),(-405,-90,-570)),0,5,10⟩
/-- Rotation entry 2571 in the panel certificates modulo 47. -/
noncomputable def e47x2571 : Entry := ⟨((-270,603,-246),(-315,-354,-522),(-570,-90,405)),0,5,23⟩
/-- Rotation entry 2572 in the panel certificates modulo 47. -/
noncomputable def e47x2572 : Entry := ⟨((-630,30,315),(315,126,618),(-30,693,-126)),0,5,25⟩
/-- Rotation entry 2573 in the panel certificates modulo 47. -/
noncomputable def e47x2573 : Entry := ⟨((-630,315,-30),(30,126,693),(-315,-618,126)),0,5,26⟩
/-- Rotation entry 2574 in the panel certificates modulo 47. -/
noncomputable def e47x2574 : Entry := ⟨((-645,162,-234),(270,165,-630),(-90,-666,-213)),0,5,43⟩
/-- Rotation entry 2575 in the panel certificates modulo 47. -/
noncomputable def e47x2575 : Entry := ⟨((-220,281,608),(580,400,25),(335,-508,356)),1,5,17⟩
/-- Rotation entry 2576 in the panel certificates modulo 47. -/
noncomputable def e47x2576 : Entry := ⟨((-280,520,385),(95,448,-536),(-640,-161,-248)),4,5,17⟩
/-- Rotation entry 2577 in the panel certificates modulo 47. -/
noncomputable def e47x2577 : Entry := ⟨((-620,113,-316),(160,-484,-487),(295,500,-400)),4,5,45⟩
/-- Rotation entry 2578 in the panel certificates modulo 47. -/
noncomputable def e47x2578 : Entry := ⟨((-295,-640,20),(-160,95,680),(-620,280,-185)),1,0,10⟩
/-- Rotation entry 2579 in the panel certificates modulo 47. -/
noncomputable def e47x2579 : Entry := ⟨((-455,140,-520),(460,455,-280),(-280,520,385)),4,0,17⟩
/-- Rotation entry 2580 in the panel certificates modulo 47. -/
noncomputable def e47x2580 : Entry := ⟨((-280,-385,-520),(-455,520,-140),(-460,-280,455)),1,0,18⟩
/-- Rotation entry 2581 in the panel certificates modulo 47. -/
noncomputable def e47x2581 : Entry := ⟨((-545,-440,-80),(-80,220,-665),(440,-505,-220)),1,0,46⟩
/-- Rotation entry 2582 in the panel certificates modulo 47. -/
noncomputable def e47x2582 : Entry := ⟨((-378,171,-570),(-171,-678,-90),(-570,90,405)),0,1,3⟩
/-- Rotation entry 2583 in the panel certificates modulo 47. -/
noncomputable def e47x2583 : Entry := ⟨((-30,-315,630),(-126,-618,-315),(-693,126,30)),0,1,31⟩
/-- Rotation entry 2584 in the panel certificates modulo 47. -/
noncomputable def e47x2584 : Entry := ⟨((-510,459,162),(405,270,510),(270,462,-459)),0,5,3⟩
/-- Rotation entry 2585 in the panel certificates modulo 47. -/
noncomputable def e47x2585 : Entry := ⟨((-405,-570,90),(570,-378,171),(-90,171,678)),0,5,12⟩
/-- Rotation entry 2586 in the panel certificates modulo 47. -/
noncomputable def e47x2586 : Entry := ⟨((-470,470,-235),(-470,-235,470),(235,470,470)),4,0,0⟩
/-- Rotation entry 2587 in the panel certificates modulo 47. -/
noncomputable def e47x2587 : Entry := ⟨((0,705,0),(564,0,-423),(-423,0,-564)),0,2,0⟩
/-- Rotation entry 2588 in the panel certificates modulo 47. -/
noncomputable def e47x2588 : Entry := ⟨((-270,645,-90),(-405,-90,570),(510,270,405)),0,0,4⟩
/-- Rotation entry 2589 in the panel certificates modulo 47. -/
noncomputable def e47x2589 : Entry := ⟨((90,645,-270),(-405,270,510),(570,90,405)),0,0,6⟩
/-- Rotation entry 2590 in the panel certificates modulo 47. -/
noncomputable def e47x2590 : Entry := ⟨((510,405,-270),(405,-570,-90),(-270,-90,-645)),0,0,8⟩
/-- Rotation entry 2591 in the panel certificates modulo 47. -/
noncomputable def e47x2591 : Entry := ⟨((405,570,-90),(510,-405,-270),(-270,90,-645)),0,0,12⟩
/-- Rotation entry 2592 in the panel certificates modulo 47. -/
noncomputable def e47x2592 : Entry := ⟨((90,405,570),(-270,-510,405),(645,-270,90)),0,0,13⟩
/-- Rotation entry 2593 in the panel certificates modulo 47. -/
noncomputable def e47x2593 : Entry := ⟨((570,405,90),(405,-510,-270),(-90,270,-645)),0,0,24⟩
/-- Rotation entry 2594 in the panel certificates modulo 47. -/
noncomputable def e47x2594 : Entry := ⟨((630,270,165),(315,-570,-270),(30,315,-630)),0,0,31⟩
/-- Rotation entry 2595 in the panel certificates modulo 47. -/
noncomputable def e47x2595 : Entry := ⟨((315,-30,630),(270,-630,-165),(570,315,-270)),0,0,39⟩
/-- Rotation entry 2596 in the panel certificates modulo 47. -/
noncomputable def e47x2596 : Entry := ⟨((20,620,-335),(-655,140,220),(260,305,580)),2,0,1⟩
/-- Rotation entry 2597 in the panel certificates modulo 47. -/
noncomputable def e47x2597 : Entry := ⟨((620,335,-20),(-140,220,-655),(-305,580,260)),2,0,3⟩
/-- Rotation entry 2598 in the panel certificates modulo 47. -/
noncomputable def e47x2598 : Entry := ⟨((655,220,140),(260,-580,-305),(-20,-335,620)),2,0,11⟩
/-- Rotation entry 2599 in the panel certificates modulo 47. -/
noncomputable def e47x2599 : Entry := ⟨((-220,140,655),(-335,-620,20),(580,-305,260)),2,0,17⟩
/-- Rotation entry 2600 in the panel certificates modulo 47. -/
noncomputable def e47x2600 : Entry := ⟨((580,-260,305),(-335,-20,620),(220,655,140)),2,0,18⟩
/-- Rotation entry 2601 in the panel certificates modulo 47. -/
noncomputable def e47x2601 : Entry := ⟨((400,-200,545),(-500,-455,200),(-295,500,400)),2,0,26⟩
/-- Rotation entry 2602 in the panel certificates modulo 47. -/
noncomputable def e47x2602 : Entry := ⟨((665,80,220),(220,-440,-505),(80,545,-440)),2,0,29⟩
/-- Rotation entry 2603 in the panel certificates modulo 47. -/
noncomputable def e47x2603 : Entry := ⟨((-95,640,-280),(-680,-20,185),(-160,-295,-620)),2,0,42⟩
/-- Rotation entry 2604 in the panel certificates modulo 47. -/
noncomputable def e47x2604 : Entry := ⟨((455,500,-200),(500,-295,400),(200,-400,-545)),2,0,43⟩
/-- Rotation entry 2605 in the panel certificates modulo 47. -/
noncomputable def e47x2605 : Entry := ⟨((295,400,500),(-500,-200,455),(400,-545,200)),2,0,47⟩
/-- Rotation entry 2606 in the panel certificates modulo 47. -/
noncomputable def e47x2606 : Entry := ⟨((90,570,-405),(-678,171,90),(171,378,570)),0,1,16⟩
/-- Rotation entry 2607 in the panel certificates modulo 47. -/
noncomputable def e47x2607 : Entry := ⟨((90,270,-645),(699,-18,90),(-18,651,270)),0,1,21⟩
/-- Rotation entry 2608 in the panel certificates modulo 47. -/
noncomputable def e47x2608 : Entry := ⟨((-117,294,630),(294,-558,315),(-630,-315,30)),0,1,27⟩
/-- Rotation entry 2609 in the panel certificates modulo 47. -/
noncomputable def e47x2609 : Entry := ⟨((315,270,570),(522,246,-405),(-354,603,-90)),0,1,37⟩
/-- Rotation entry 2610 in the panel certificates modulo 47. -/
noncomputable def e47x2610 : Entry := ⟨((315,570,-270),(-486,27,-510),(-402,414,405)),0,1,40⟩
/-- Rotation entry 2611 in the panel certificates modulo 47. -/
noncomputable def e47x2611 : Entry := ⟨((-27,570,-414),(-486,-315,-402),(-510,270,405)),0,3,5⟩
/-- Rotation entry 2612 in the panel certificates modulo 47. -/
noncomputable def e47x2612 : Entry := ⟨((459,510,-162),(-462,270,-459),(270,-405,-510)),0,3,16⟩
/-- Rotation entry 2613 in the panel certificates modulo 47. -/
noncomputable def e47x2613 : Entry := ⟨((666,165,162),(213,-630,-234),(90,270,-645)),0,3,21⟩
/-- Rotation entry 2614 in the panel certificates modulo 47. -/
noncomputable def e47x2614 : Entry := ⟨((-165,270,-630),(666,-90,-213),(162,645,234)),0,3,27⟩
/-- Rotation entry 2615 in the panel certificates modulo 47. -/
noncomputable def e47x2615 : Entry := ⟨((30,630,-315),(-693,-30,-126),(-126,315,618)),0,3,37⟩
/-- Rotation entry 2616 in the panel certificates modulo 47. -/
noncomputable def e47x2616 : Entry := ⟨((405,-90,570),(246,-603,-270),(522,354,-315)),0,4,5⟩
/-- Rotation entry 2617 in the panel certificates modulo 47. -/
noncomputable def e47x2617 : Entry := ⟨((-402,486,-315),(-414,27,570),(405,510,270)),0,4,21⟩
/-- Rotation entry 2618 in the panel certificates modulo 47. -/
noncomputable def e47x2618 : Entry := ⟨((645,90,270),(90,-699,18),(270,18,-651)),0,5,16⟩
/-- Rotation entry 2619 in the panel certificates modulo 47. -/
noncomputable def e47x2619 : Entry := ⟨((-570,405,90),(-315,-522,354),(270,246,603)),0,5,21⟩
/-- Rotation entry 2620 in the panel certificates modulo 47. -/
noncomputable def e47x2620 : Entry := ⟨((630,315,-30),(315,-618,126),(-30,126,693)),0,5,27⟩
/-- Rotation entry 2621 in the panel certificates modulo 47. -/
noncomputable def e47x2621 : Entry := ⟨((165,-342,594),(-630,165,270),(270,594,267)),0,5,37⟩
/-- Rotation entry 2622 in the panel certificates modulo 47. -/
noncomputable def e47x2622 : Entry := ⟨((-167,556,-400),(640,-20,-295),(244,433,500)),2,4,16⟩
/-- Rotation entry 2623 in the panel certificates modulo 47. -/
noncomputable def e47x2623 : Entry := ⟨((655,196,-172),(-140,-128,-679),(220,-665,80)),2,5,40⟩
/-- Rotation entry 2624 in the panel certificates modulo 47. -/
noncomputable def e47x2624 : Entry := ⟨((570,270,-315),(315,-630,30),(-270,-165,-630)),0,0,29⟩
/-- Rotation entry 2625 in the panel certificates modulo 47. -/
noncomputable def e47x2625 : Entry := ⟨((-171,378,570),(678,171,90),(-90,570,-405)),0,4,17⟩
/-- Rotation entry 2626 in the panel certificates modulo 47. -/
noncomputable def e47x2626 : Entry := ⟨((-234,162,-645),(630,-165,-270),(213,666,90)),0,4,37⟩
/-- Rotation entry 2627 in the panel certificates modulo 47. -/
noncomputable def e47x2627 : Entry := ⟨((90,699,-18),(270,-18,651),(-645,90,270)),0,5,17⟩
/-- Rotation entry 2628 in the panel certificates modulo 47. -/
noncomputable def e47x2628 : Entry := ⟨((30,126,693),(630,-315,30),(315,618,-126)),0,5,26⟩
/-- Rotation entry 2629 in the panel certificates modulo 47. -/
noncomputable def e47x2629 : Entry := ⟨((400,316,-487),(-500,-113,-484),(295,-620,-160)),2,5,37⟩
/-- Rotation entry 2630 in the panel certificates modulo 47. -/
noncomputable def e47x2630 : Entry := ⟨((-220,140,655),(-335,-620,20),(-580,305,-260)),2,0,17⟩
/-- Rotation entry 2631 in the panel certificates modulo 47. -/
noncomputable def e47x2631 : Entry := ⟨((520,280,-385),(455,-460,280),(140,455,520)),2,0,6⟩
/-- Rotation entry 2632 in the panel certificates modulo 47. -/
noncomputable def e47x2632 : Entry := ⟨((185,680,-20),(620,-160,295),(-280,95,640)),2,0,27⟩
/-- Rotation entry 2633 in the panel certificates modulo 47. -/
noncomputable def e47x2633 : Entry := ⟨((-678,171,90),(90,570,-405),(171,378,570)),0,1,16⟩
/-- Rotation entry 2634 in the panel certificates modulo 47. -/
noncomputable def e47x2634 : Entry := ⟨((558,315,-294),(-315,-30,-630),(-294,630,117)),0,3,32⟩
/-- Rotation entry 2635 in the panel certificates modulo 47. -/
noncomputable def e47x2635 : Entry := ⟨((-90,354,-603),(-570,315,270),(405,522,246)),0,5,32⟩
/-- Rotation entry 2636 in the panel certificates modulo 47. -/
noncomputable def e47x2636 : Entry := ⟨((-270,-267,594),(-630,270,-165),(165,594,342)),0,5,40⟩
/-- Rotation entry 2637 in the panel certificates modulo 47. -/
noncomputable def e47x2637 : Entry := ⟨((235,-470,470),(470,-235,-470),(470,470,235)),2,0,0⟩
/-- Rotation entry 2638 in the panel certificates modulo 47. -/
noncomputable def e47x2638 : Entry := ⟨((270,-315,570),(630,-30,-315),(165,630,270)),0,0,25⟩
/-- Rotation entry 2639 in the panel certificates modulo 47. -/
noncomputable def e47x2639 : Entry := ⟨((200,500,-455),(-400,-295,-500),(-545,400,200)),2,0,30⟩
/-- Rotation entry 2640 in the panel certificates modulo 47. -/
noncomputable def e47x2640 : Entry := ⟨((200,545,400),(-500,400,-295),(455,200,-500)),2,0,32⟩
/-- Rotation entry 2641 in the panel certificates modulo 47. -/
noncomputable def e47x2641 : Entry := ⟨((-95,640,-280),(-680,-20,185),(160,295,620)),2,0,42⟩
/-- Rotation entry 2642 in the panel certificates modulo 47. -/
noncomputable def e47x2642 : Entry := ⟨((-315,630,30),(-294,-117,-630),(558,294,-315)),0,1,43⟩
/-- Rotation entry 2643 in the panel certificates modulo 47. -/
noncomputable def e47x2643 : Entry := ⟨((666,-90,-213),(-165,270,-630),(162,645,234)),0,3,27⟩
/-- Rotation entry 2644 in the panel certificates modulo 47. -/
noncomputable def e47x2644 : Entry := ⟨((354,90,603),(-315,-570,270),(522,-405,-246)),0,3,40⟩
/-- Rotation entry 2645 in the panel certificates modulo 47. -/
noncomputable def e47x2645 : Entry := ⟨((267,594,270),(-594,342,-165),(-270,-165,630)),0,4,43⟩
/-- Rotation entry 2646 in the panel certificates modulo 47. -/
noncomputable def e47x2646 : Entry := ⟨((-700,80,25),(-25,-400,580),(80,575,400)),2,0,8⟩
/-- Rotation entry 2647 in the panel certificates modulo 47. -/
noncomputable def e47x2647 : Entry := ⟨((-270,405,510),(462,-270,459),(459,510,-162)),0,3,16⟩
/-- Rotation entry 2648 in the panel certificates modulo 47. -/
noncomputable def e47x2648 : Entry := ⟨((-234,630,-213),(162,-165,-666),(-645,-270,-90)),0,3,18⟩
/-- Rotation entry 2649 in the panel certificates modulo 47. -/
noncomputable def e47x2649 : Entry := ⟨((-270,-165,630),(-594,342,-165),(267,594,270)),0,4,43⟩
/-- Rotation entry 2650 in the panel certificates modulo 47. -/
noncomputable def e47x2650 : Entry := ⟨((-270,-18,651),(-645,-90,-270),(-90,699,-18)),0,5,16⟩
/-- Rotation entry 2651 in the panel certificates modulo 47. -/
noncomputable def e47x2651 : Entry := ⟨((570,-27,414),(270,-510,-405),(315,486,-402)),0,5,18⟩
/-- Rotation entry 2652 in the panel certificates modulo 47. -/
noncomputable def e47x2652 : Entry := ⟨((-335,-20,620),(332,-601,160),(524,368,295)),2,4,18⟩
/-- Rotation entry 2653 in the panel certificates modulo 47. -/
noncomputable def e47x2653 : Entry := ⟨((433,556,20),(500,-400,295),(-244,167,640)),2,4,32⟩
/-- Rotation entry 2654 in the panel certificates modulo 47. -/
noncomputable def e47x2654 : Entry := ⟨((520,7,476),(-455,-200,500),(-140,676,143)),2,5,32⟩
/-- Rotation entry 2655 in the panel certificates modulo 47. -/
noncomputable def e47x2655 : Entry := ⟨((517,94,470),(94,658,-235),(-470,235,470)),2,4,0⟩
/-- Rotation entry 2656 in the panel certificates modulo 47. -/
noncomputable def e47x2656 : Entry := ⟨((-235,-94,658),(-470,-470,-235),(470,-517,94)),2,5,0⟩
/-- Rotation entry 2657 in the panel certificates modulo 47. -/
noncomputable def e47x2657 : Entry := ⟨((500,-295,400),(455,500,-200),(-200,400,545)),2,0,43⟩
/-- Rotation entry 2658 in the panel certificates modulo 47. -/
noncomputable def e47x2658 : Entry := ⟨((94,235,658),(-470,-470,235),(517,-470,94)),1,3,0⟩
/-- Rotation entry 2659 in the panel certificates modulo 47. -/
noncomputable def e47x2659 : Entry := ⟨((520,385,280),(140,-520,455),(-455,280,460)),1,0,2⟩
/-- Rotation entry 2660 in the panel certificates modulo 47. -/
noncomputable def e47x2660 : Entry := ⟨((-700,-25,80),(-25,-580,-400),(-80,400,-575)),1,0,4⟩
/-- Rotation entry 2661 in the panel certificates modulo 47. -/
noncomputable def e47x2661 : Entry := ⟨((140,305,620),(655,-260,-20),(220,580,-335)),1,0,27⟩
/-- Rotation entry 2662 in the panel certificates modulo 47. -/
noncomputable def e47x2662 : Entry := ⟨((-200,400,-545),(500,-295,-400),(455,500,200)),1,0,29⟩
/-- Rotation entry 2663 in the panel certificates modulo 47. -/
noncomputable def e47x2663 : Entry := ⟨((-95,640,280),(680,20,185),(160,295,-620)),1,0,32⟩
/-- Rotation entry 2664 in the panel certificates modulo 47. -/
noncomputable def e47x2664 : Entry := ⟨((270,405,-510),(462,270,459),(-459,510,162)),0,3,14⟩
/-- Rotation entry 2665 in the panel certificates modulo 47. -/
noncomputable def e47x2665 : Entry := ⟨((522,405,-246),(354,-90,603),(-315,570,270)),0,3,31⟩
/-- Rotation entry 2666 in the panel certificates modulo 47. -/
noncomputable def e47x2666 : Entry := ⟨((-558,315,294),(-294,-630,117),(-315,30,-630)),0,3,39⟩
/-- Rotation entry 2667 in the panel certificates modulo 47. -/
noncomputable def e47x2667 : Entry := ⟨((-414,405,402),(-27,-510,486),(-570,-270,-315)),0,3,43⟩
/-- Rotation entry 2668 in the panel certificates modulo 47. -/
noncomputable def e47x2668 : Entry := ⟨((-160,95,680),(-295,-640,20),(620,-280,185)),1,0,10⟩
/-- Rotation entry 2669 in the panel certificates modulo 47. -/
noncomputable def e47x2669 : Entry := ⟨((-80,700,25),(400,25,580),(575,80,-400)),1,0,21⟩
/-- Rotation entry 2670 in the panel certificates modulo 47. -/
noncomputable def e47x2670 : Entry := ⟨((-335,580,220),(-620,-305,-140),(-20,-260,655)),1,0,40⟩
/-- Rotation entry 2671 in the panel certificates modulo 47. -/
noncomputable def e47x2671 : Entry := ⟨((-260,305,580),(655,140,220),(20,-620,335)),3,0,8⟩
/-- Rotation entry 2672 in the panel certificates modulo 47. -/
noncomputable def e47x2672 : Entry := ⟨((-655,220,140),(20,-335,620),(-260,-580,-305)),3,0,10⟩
/-- Rotation entry 2673 in the panel certificates modulo 47. -/
noncomputable def e47x2673 : Entry := ⟨((-280,520,-385),(-460,-455,-280),(455,-140,-520)),3,0,14⟩
/-- Rotation entry 2674 in the panel certificates modulo 47. -/
noncomputable def e47x2674 : Entry := ⟨((95,160,680),(280,620,-185),(-640,295,20)),3,0,18⟩
/-- Rotation entry 2675 in the panel certificates modulo 47. -/
noncomputable def e47x2675 : Entry := ⟨((295,500,400),(500,-455,200),(400,200,-545)),3,0,27⟩
/-- Rotation entry 2676 in the panel certificates modulo 47. -/
noncomputable def e47x2676 : Entry := ⟨((-680,185,-20),(-95,-280,640),(160,620,295)),3,0,29⟩
/-- Rotation entry 2677 in the panel certificates modulo 47. -/
noncomputable def e47x2677 : Entry := ⟨((-620,305,-140),(-335,-580,220),(-20,260,655)),3,0,31⟩
/-- Rotation entry 2678 in the panel certificates modulo 47. -/
noncomputable def e47x2678 : Entry := ⟨((402,414,-405),(-486,-27,-510),(-315,570,270)),0,4,31⟩
/-- Rotation entry 2679 in the panel certificates modulo 47. -/
noncomputable def e47x2679 : Entry := ⟨((-234,162,645),(-213,-666,90),(630,-165,270)),0,4,35⟩
/-- Rotation entry 2680 in the panel certificates modulo 47. -/
noncomputable def e47x2680 : Entry := ⟨((-27,486,510),(-570,-315,270),(414,-402,405)),0,4,39⟩
/-- Rotation entry 2681 in the panel certificates modulo 47. -/
noncomputable def e47x2681 : Entry := ⟨((-315,270,570),(522,-246,405),(-354,-603,90)),0,4,44⟩
/-- Rotation entry 2682 in the panel certificates modulo 47. -/
noncomputable def e47x2682 : Entry := ⟨((335,620,20),(172,-71,-680),(-596,328,-185)),1,4,14⟩
/-- Rotation entry 2683 in the panel certificates modulo 47. -/
noncomputable def e47x2683 : Entry := ⟨((71,172,680),(620,-335,20),(-328,-596,185)),3,4,6⟩
/-- Rotation entry 2684 in the panel certificates modulo 47. -/
noncomputable def e47x2684 : Entry := ⟨((-80,440,-545),(-223,-536,-400),(-664,127,200)),3,4,42⟩
/-- Rotation entry 2685 in the panel certificates modulo 47. -/
noncomputable def e47x2685 : Entry := ⟨((-246,270,603),(522,-315,354),(405,570,-90)),0,3,12⟩
/-- Rotation entry 2686 in the panel certificates modulo 47. -/
noncomputable def e47x2686 : Entry := ⟨((113,500,-484),(620,-295,-160),(316,400,487)),1,3,28⟩
/-- Rotation entry 2687 in the panel certificates modulo 47. -/
noncomputable def e47x2687 : Entry := ⟨((-171,-90,678),(378,570,171),(-570,405,-90)),0,3,2⟩
/-- Rotation entry 2688 in the panel certificates modulo 47. -/
noncomputable def e47x2688 : Entry := ⟨((-171,570,378),(678,90,171),(-90,-405,570)),0,3,15⟩
/-- Rotation entry 2689 in the panel certificates modulo 47. -/
noncomputable def e47x2689 : Entry := ⟨((-342,165,-594),(165,-630,-270),(-594,-270,267)),0,3,28⟩
/-- Rotation entry 2690 in the panel certificates modulo 47. -/
noncomputable def e47x2690 : Entry := ⟨((94,470,-517),(-235,-470,-470),(-658,235,94)),4,3,0⟩
/-- Rotation entry 2691 in the panel certificates modulo 47. -/
noncomputable def e47x2691 : Entry := ⟨((235,470,470),(94,-517,470),(658,-94,-235)),4,4,0⟩
/-- Rotation entry 2692 in the panel certificates modulo 47. -/
noncomputable def e47x2692 : Entry := ⟨((185,20,680),(620,-295,-160),(280,640,-95)),1,0,28⟩
/-- Rotation entry 2693 in the panel certificates modulo 47. -/
noncomputable def e47x2693 : Entry := ⟨((305,620,140),(-580,335,-220),(-260,-20,655)),1,0,39⟩
/-- Rotation entry 2694 in the panel certificates modulo 47. -/
noncomputable def e47x2694 : Entry := ⟨((80,545,440),(-220,440,-505),(665,80,-220)),1,0,43⟩
/-- Rotation entry 2695 in the panel certificates modulo 47. -/
noncomputable def e47x2695 : Entry := ⟨((462,270,459),(270,405,-510),(-459,510,162)),0,3,14⟩
/-- Rotation entry 2696 in the panel certificates modulo 47. -/
noncomputable def e47x2696 : Entry := ⟨((655,140,220),(260,-305,-580),(-20,620,-335)),3,0,8⟩
/-- Rotation entry 2697 in the panel certificates modulo 47. -/
noncomputable def e47x2697 : Entry := ⟨((200,400,545),(-500,-295,400),(455,-500,200)),3,0,38⟩
/-- Rotation entry 2698 in the panel certificates modulo 47. -/
noncomputable def e47x2698 : Entry := ⟨((200,-455,500),(-400,-500,-295),(-545,200,400)),3,0,40⟩
/-- Rotation entry 2699 in the panel certificates modulo 47. -/
noncomputable def e47x2699 : Entry := ⟨((665,220,80),(220,-505,-440),(80,-440,545)),3,0,42⟩
/-- Rotation entry 2700 in the panel certificates modulo 47. -/
noncomputable def e47x2700 : Entry := ⟨((90,-405,570),(-678,90,171),(171,570,378)),0,2,18⟩
/-- Rotation entry 2701 in the panel certificates modulo 47. -/
noncomputable def e47x2701 : Entry := ⟨((315,-270,570),(-486,-510,27),(-402,405,414)),0,2,30⟩
/-- Rotation entry 2702 in the panel certificates modulo 47. -/
noncomputable def e47x2702 : Entry := ⟨((-315,30,630),(-294,-630,-117),(558,-315,294)),0,2,33⟩
/-- Rotation entry 2703 in the panel certificates modulo 47. -/
noncomputable def e47x2703 : Entry := ⟨((315,570,270),(522,-405,246),(-354,-90,603)),0,2,34⟩
/-- Rotation entry 2704 in the panel certificates modulo 47. -/
noncomputable def e47x2704 : Entry := ⟨((-117,630,294),(294,315,-558),(-630,30,-315)),0,2,47⟩
/-- Rotation entry 2705 in the panel certificates modulo 47. -/
noncomputable def e47x2705 : Entry := ⟨((165,630,-270),(-594,270,267),(342,165,594)),0,3,47⟩
/-- Rotation entry 2706 in the panel certificates modulo 47. -/
noncomputable def e47x2706 : Entry := ⟨((666,162,165),(213,-234,-630),(90,-645,270)),0,4,3⟩
/-- Rotation entry 2707 in the panel certificates modulo 47. -/
noncomputable def e47x2707 : Entry := ⟨((459,-162,510),(-462,-459,270),(270,-510,-405)),0,4,18⟩
/-- Rotation entry 2708 in the panel certificates modulo 47. -/
noncomputable def e47x2708 : Entry := ⟨((354,603,90),(-315,270,-570),(-522,246,405)),0,4,30⟩
/-- Rotation entry 2709 in the panel certificates modulo 47. -/
noncomputable def e47x2709 : Entry := ⟨((30,-315,630),(-693,-126,-30),(-126,618,315)),0,4,34⟩
/-- Rotation entry 2710 in the panel certificates modulo 47. -/
noncomputable def e47x2710 : Entry := ⟨((-570,90,405),(-315,354,-522),(270,603,246)),0,6,3⟩
/-- Rotation entry 2711 in the panel certificates modulo 47. -/
noncomputable def e47x2711 : Entry := ⟨((645,270,90),(90,18,-699),(270,-651,18)),0,6,18⟩
/-- Rotation entry 2712 in the panel certificates modulo 47. -/
noncomputable def e47x2712 : Entry := ⟨((-270,594,-267),(-630,-165,270),(165,342,594)),0,6,30⟩
/-- Rotation entry 2713 in the panel certificates modulo 47. -/
noncomputable def e47x2713 : Entry := ⟨((165,594,-342),(-630,270,165),(270,267,594)),0,6,34⟩
/-- Rotation entry 2714 in the panel certificates modulo 47. -/
noncomputable def e47x2714 : Entry := ⟨((-30,693,126),(-630,30,-315),(315,126,-618)),0,6,47⟩
/-- Rotation entry 2715 in the panel certificates modulo 47. -/
noncomputable def e47x2715 : Entry := ⟨((-167,-400,556),(640,-295,-20),(244,500,433)),3,3,18⟩
/-- Rotation entry 2716 in the panel certificates modulo 47. -/
noncomputable def e47x2716 : Entry := ⟨((500,400,-295),(455,-200,500),(-200,545,400)),3,0,33⟩
/-- Rotation entry 2717 in the panel certificates modulo 47. -/
noncomputable def e47x2717 : Entry := ⟨((-234,-213,630),(162,-666,-165),(-645,-90,-270)),0,4,16⟩
/-- Rotation entry 2718 in the panel certificates modulo 47. -/
noncomputable def e47x2718 : Entry := ⟨((-270,510,405),(462,459,-270),(459,-162,510)),0,4,18⟩
/-- Rotation entry 2719 in the panel certificates modulo 47. -/
noncomputable def e47x2719 : Entry := ⟨((-270,630,-165),(-594,-165,342),(267,270,594)),0,3,33⟩
/-- Rotation entry 2720 in the panel certificates modulo 47. -/
noncomputable def e47x2720 : Entry := ⟨((570,414,-27),(270,-405,-510),(315,-402,486)),0,6,16⟩
/-- Rotation entry 2721 in the panel certificates modulo 47. -/
noncomputable def e47x2721 : Entry := ⟨((-270,651,-18),(-645,-270,-90),(-90,-18,699)),0,6,18⟩
/-- Rotation entry 2722 in the panel certificates modulo 47. -/
noncomputable def e47x2722 : Entry := ⟨((-335,620,-20),(332,160,-601),(524,295,368)),3,3,16⟩
/-- Rotation entry 2723 in the panel certificates modulo 47. -/
noncomputable def e47x2723 : Entry := ⟨((-193,640,224),(224,280,-607),(-640,-95,-280)),3,3,34⟩
/-- Rotation entry 2724 in the panel certificates modulo 47. -/
noncomputable def e47x2724 : Entry := ⟨((455,-200,500),(460,-196,-497),(280,647,4)),3,6,33⟩
/-- Rotation entry 2725 in the panel certificates modulo 47. -/
noncomputable def e47x2725 : Entry := ⟨((270,-165,630),(-570,270,315),(-315,-630,-30)),0,0,38⟩
/-- Rotation entry 2726 in the panel certificates modulo 47. -/
noncomputable def e47x2726 : Entry := ⟨((630,-270,165),(30,-315,-630),(315,570,-270)),0,0,40⟩
/-- Rotation entry 2727 in the panel certificates modulo 47. -/
noncomputable def e47x2727 : Entry := ⟨((-220,655,140),(-335,20,-620),(580,260,-305)),3,0,15⟩
/-- Rotation entry 2728 in the panel certificates modulo 47. -/
noncomputable def e47x2728 : Entry := ⟨((400,545,-200),(-500,200,-455),(-295,400,500)),3,0,46⟩
/-- Rotation entry 2729 in the panel certificates modulo 47. -/
noncomputable def e47x2729 : Entry := ⟨((90,-645,270),(699,90,-18),(-18,270,651)),0,2,3⟩
/-- Rotation entry 2730 in the panel certificates modulo 47. -/
noncomputable def e47x2730 : Entry := ⟨((405,570,-90),(246,-270,-603),(522,-315,354)),0,3,12⟩
/-- Rotation entry 2731 in the panel certificates modulo 47. -/
noncomputable def e47x2731 : Entry := ⟨((-27,-414,570),(-486,-402,-315),(-510,405,270)),0,4,12⟩
/-- Rotation entry 2732 in the panel certificates modulo 47. -/
noncomputable def e47x2732 : Entry := ⟨((655,-172,196),(-140,-679,-128),(220,80,-665)),3,6,30⟩
/-- Rotation entry 2733 in the panel certificates modulo 47. -/
noncomputable def e47x2733 : Entry := ⟨((405,-570,-90),(510,405,-270),(270,90,645)),0,0,8⟩
/-- Rotation entry 2734 in the panel certificates modulo 47. -/
noncomputable def e47x2734 : Entry := ⟨((315,-630,30),(570,270,-315),(270,165,630)),0,0,29⟩
/-- Rotation entry 2735 in the panel certificates modulo 47. -/
noncomputable def e47x2735 : Entry := ⟨((270,315,570),(165,-630,270),(630,30,-315)),0,0,46⟩
/-- Rotation entry 2736 in the panel certificates modulo 47. -/
noncomputable def e47x2736 : Entry := ⟨((630,-30,315),(165,630,-270),(270,-315,-570)),0,0,47⟩
/-- Rotation entry 2737 in the panel certificates modulo 47. -/
noncomputable def e47x2737 : Entry := ⟨((-220,655,140),(-335,20,-620),(-580,-260,305)),3,0,15⟩
/-- Rotation entry 2738 in the panel certificates modulo 47. -/
noncomputable def e47x2738 : Entry := ⟨((-90,-570,405),(-645,-90,-270),(270,-405,-510)),0,0,16⟩
/-- Rotation entry 2739 in the panel certificates modulo 47. -/
noncomputable def e47x2739 : Entry := ⟨((-234,-645,162),(630,-270,-165),(213,90,666)),0,3,34⟩
/-- Rotation entry 2740 in the panel certificates modulo 47. -/
noncomputable def e47x2740 : Entry := ⟨((90,-18,699),(270,651,-18),(-645,270,90)),0,6,15⟩
/-- Rotation entry 2741 in the panel certificates modulo 47. -/
noncomputable def e47x2741 : Entry := ⟨((30,693,126),(-630,-30,315),(315,-126,618)),0,6,46⟩
/-- Rotation entry 2742 in the panel certificates modulo 47. -/
noncomputable def e47x2742 : Entry := ⟨((185,-20,680),(620,295,-160),(-280,640,95)),3,0,47⟩
/-- Rotation entry 2743 in the panel certificates modulo 47. -/
noncomputable def e47x2743 : Entry := ⟨((618,-315,126),(315,630,30),(-126,30,693)),0,3,38⟩
/-- Rotation entry 2744 in the panel certificates modulo 47. -/
noncomputable def e47x2744 : Entry := ⟨((-570,90,405),(-315,354,-522),(-270,-603,-246)),0,6,3⟩
/-- Rotation entry 2745 in the panel certificates modulo 47. -/
noncomputable def e47x2745 : Entry := ⟨((558,-294,315),(-315,-630,-30),(-294,117,630)),0,4,38⟩
/-- Rotation entry 2746 in the panel certificates modulo 47. -/
noncomputable def e47x2746 : Entry := ⟨((-90,-603,354),(-570,270,315),(405,246,522)),0,6,38⟩
/-- Rotation entry 2747 in the panel certificates modulo 47. -/
noncomputable def e47x2747 : Entry := ⟨((520,-385,280),(455,280,-460),(140,520,455)),3,0,24⟩
/-- Rotation entry 2748 in the panel certificates modulo 47. -/
noncomputable def e47x2748 : Entry := ⟨((-90,570,405),(-645,90,-270),(-270,-405,510)),0,0,14⟩
/-- Rotation entry 2749 in the panel certificates modulo 47. -/
noncomputable def e47x2749 : Entry := ⟨((-80,25,700),(400,580,25),(575,-400,80)),1,0,3⟩
/-- Rotation entry 2750 in the panel certificates modulo 47. -/
noncomputable def e47x2750 : Entry := ⟨((-700,80,-25),(-25,-400,-580),(-80,-575,400)),1,0,9⟩
/-- Rotation entry 2751 in the panel certificates modulo 47. -/
noncomputable def e47x2751 : Entry := ⟨((385,280,520),(520,-455,-140),(280,460,-455)),1,0,11⟩
/-- Rotation entry 2752 in the panel certificates modulo 47. -/
noncomputable def e47x2752 : Entry := ⟨((-455,-140,520),(-280,-520,-385),(460,-455,280)),1,0,16⟩
/-- Rotation entry 2753 in the panel certificates modulo 47. -/
noncomputable def e47x2753 : Entry := ⟨((-680,160,-95),(-185,-620,280),(-20,295,640)),1,0,24⟩
/-- Rotation entry 2754 in the panel certificates modulo 47. -/
noncomputable def e47x2754 : Entry := ⟨((-200,-545,400),(500,-400,-295),(455,200,500)),1,0,42⟩
/-- Rotation entry 2755 in the panel certificates modulo 47. -/
noncomputable def e47x2755 : Entry := ⟨((140,620,305),(655,-20,-260),(220,-335,580)),1,0,47⟩
/-- Rotation entry 2756 in the panel certificates modulo 47. -/
noncomputable def e47x2756 : Entry := ⟨((-655,140,220),(20,620,-335),(-260,-305,-580)),2,0,1⟩
/-- Rotation entry 2757 in the panel certificates modulo 47. -/
noncomputable def e47x2757 : Entry := ⟨((-260,580,305),(655,220,140),(20,335,-620)),2,0,11⟩
/-- Rotation entry 2758 in the panel certificates modulo 47. -/
noncomputable def e47x2758 : Entry := ⟨((95,680,160),(280,-185,620),(-640,20,295)),2,0,16⟩
/-- Rotation entry 2759 in the panel certificates modulo 47. -/
noncomputable def e47x2759 : Entry := ⟨((-280,-385,520),(-460,-280,-455),(455,-520,-140)),2,0,20⟩
/-- Rotation entry 2760 in the panel certificates modulo 47. -/
noncomputable def e47x2760 : Entry := ⟨((-580,335,220),(-260,-20,-655),(305,620,-140)),2,0,33⟩
/-- Rotation entry 2761 in the panel certificates modulo 47. -/
noncomputable def e47x2761 : Entry := ⟨((545,200,400),(200,455,-500),(-400,500,295)),2,0,41⟩
/-- Rotation entry 2762 in the panel certificates modulo 47. -/
noncomputable def e47x2762 : Entry := ⟨((-680,-20,185),(-95,640,-280),(160,295,620)),2,0,42⟩
/-- Rotation entry 2763 in the panel certificates modulo 47. -/
noncomputable def e47x2763 : Entry := ⟨((-20,655,260),(-335,220,-580),(-620,-140,305)),2,0,44⟩
/-- Rotation entry 2764 in the panel certificates modulo 47. -/
noncomputable def e47x2764 : Entry := ⟨((295,400,500),(500,200,-455),(400,-545,200)),2,0,47⟩
/-- Rotation entry 2765 in the panel certificates modulo 47. -/
noncomputable def e47x2765 : Entry := ⟨((-459,270,462),(-510,-405,-270),(162,-510,459)),0,3,9⟩
/-- Rotation entry 2766 in the panel certificates modulo 47. -/
noncomputable def e47x2766 : Entry := ⟨((-27,510,486),(-570,270,-315),(414,405,-402)),0,3,36⟩
/-- Rotation entry 2767 in the panel certificates modulo 47. -/
noncomputable def e47x2767 : Entry := ⟨((-234,645,162),(-213,90,-666),(630,270,-165)),0,3,41⟩
/-- Rotation entry 2768 in the panel certificates modulo 47. -/
noncomputable def e47x2768 : Entry := ⟨((402,-405,414),(-486,-510,-27),(-315,270,570)),0,3,44⟩
/-- Rotation entry 2769 in the panel certificates modulo 47. -/
noncomputable def e47x2769 : Entry := ⟨((462,459,270),(270,-510,405),(-459,162,510)),0,4,20⟩
/-- Rotation entry 2770 in the panel certificates modulo 47. -/
noncomputable def e47x2770 : Entry := ⟨((-414,402,405),(-27,486,-510),(-570,-315,-270)),0,4,33⟩
/-- Rotation entry 2771 in the panel certificates modulo 47. -/
noncomputable def e47x2771 : Entry := ⟨((-558,294,315),(-294,117,-630),(-315,-630,30)),0,4,36⟩
/-- Rotation entry 2772 in the panel certificates modulo 47. -/
noncomputable def e47x2772 : Entry := ⟨((522,-246,405),(354,603,-90),(-315,270,570)),0,4,44⟩
/-- Rotation entry 2773 in the panel certificates modulo 47. -/
noncomputable def e47x2773 : Entry := ⟨((335,20,620),(172,-680,-71),(-596,-185,328)),1,3,20⟩
/-- Rotation entry 2774 in the panel certificates modulo 47. -/
noncomputable def e47x2774 : Entry := ⟨((71,680,172),(-328,185,-596),(620,20,-335)),2,3,24⟩
/-- Rotation entry 2775 in the panel certificates modulo 47. -/
noncomputable def e47x2775 : Entry := ⟨((-80,-545,440),(-223,-400,-536),(-664,200,127)),2,3,29⟩
/-- Rotation entry 2776 in the panel certificates modulo 47. -/
noncomputable def e47x2776 : Entry := ⟨((520,280,385),(140,455,-520),(-455,460,280)),1,0,23⟩
/-- Rotation entry 2777 in the panel certificates modulo 47. -/
noncomputable def e47x2777 : Entry := ⟨((80,440,545),(-220,-505,440),(665,-220,80)),1,0,33⟩
/-- Rotation entry 2778 in the panel certificates modulo 47. -/
noncomputable def e47x2778 : Entry := ⟨((305,140,620),(-580,-220,335),(-260,655,-20)),1,0,36⟩
/-- Rotation entry 2779 in the panel certificates modulo 47. -/
noncomputable def e47x2779 : Entry := ⟨((185,680,20),(620,-160,-295),(280,-95,640)),1,0,45⟩
/-- Rotation entry 2780 in the panel certificates modulo 47. -/
noncomputable def e47x2780 : Entry := ⟨((-246,603,270),(522,354,-315),(405,-90,570)),0,4,5⟩
/-- Rotation entry 2781 in the panel certificates modulo 47. -/
noncomputable def e47x2781 : Entry := ⟨((-484,-388,335),(505,-440,220),(88,391,580)),1,4,37⟩
/-- Rotation entry 2782 in the panel certificates modulo 47. -/
noncomputable def e47x2782 : Entry := ⟨((-220,80,665),(440,545,80),(-505,440,-220)),1,0,37⟩
/-- Rotation entry 2783 in the panel certificates modulo 47. -/
noncomputable def e47x2783 : Entry := ⟨((-171,678,-90),(378,171,570),(-570,-90,405)),0,4,23⟩
/-- Rotation entry 2784 in the panel certificates modulo 47. -/
noncomputable def e47x2784 : Entry := ⟨((235,470,470),(94,470,-517),(658,-235,-94)),4,3,0⟩
/-- Rotation entry 2785 in the panel certificates modulo 47. -/
noncomputable def e47x2785 : Entry := ⟨((94,-517,470),(-235,-470,-470),(-658,94,235)),4,4,0⟩
/-- Rotation entry 2786 in the panel certificates modulo 47. -/
noncomputable def e47x2786 : Entry := ⟨((-470,-235,470),(-470,470,-235),(-235,-470,-470)),4,0,0⟩
/-- Rotation entry 2787 in the panel certificates modulo 47. -/
noncomputable def e47x2787 : Entry := ⟨((545,200,-400),(-200,-455,-500),(400,-500,295)),1,0,31⟩
/-- Rotation entry 2788 in the panel certificates modulo 47. -/
noncomputable def e47x2788 : Entry := ⟨((95,-640,-280),(-160,-295,620),(680,20,185)),1,0,32⟩
/-- Rotation entry 2789 in the panel certificates modulo 47. -/
noncomputable def e47x2789 : Entry := ⟨((260,-655,20),(-305,-140,-620),(580,220,-335)),1,0,36⟩
/-- Rotation entry 2790 in the panel certificates modulo 47. -/
noncomputable def e47x2790 : Entry := ⟨((95,-280,-640),(-160,620,-295),(680,185,20)),1,0,38⟩
/-- Rotation entry 2791 in the panel certificates modulo 47. -/
noncomputable def e47x2791 : Entry := ⟨((260,20,-655),(-305,-620,-140),(580,-335,220)),1,0,39⟩
/-- Rotation entry 2792 in the panel certificates modulo 47. -/
noncomputable def e47x2792 : Entry := ⟨((545,-400,200),(-200,-500,-455),(400,295,-500)),1,0,44⟩
/-- Rotation entry 2793 in the panel certificates modulo 47. -/
noncomputable def e47x2793 : Entry := ⟨((405,-90,-570),(-90,678,-171),(570,171,378)),0,5,11⟩
/-- Rotation entry 2794 in the panel certificates modulo 47. -/
noncomputable def e47x2794 : Entry := ⟨((-680,-160,95),(-185,620,-280),(20,295,640)),4,0,21⟩
/-- Rotation entry 2795 in the panel certificates modulo 47. -/
noncomputable def e47x2795 : Entry := ⟨((-315,-570,270),(354,90,603),(-522,405,246)),0,3,40⟩
/-- Rotation entry 2796 in the panel certificates modulo 47. -/
noncomputable def e47x2796 : Entry := ⟨((-220,-505,440),(80,440,545),(-665,220,-80)),1,0,33⟩
/-- Rotation entry 2797 in the panel certificates modulo 47. -/
noncomputable def e47x2797 : Entry := ⟨((-580,335,-220),(305,620,140),(260,20,-655)),1,0,39⟩
/-- Rotation entry 2798 in the panel certificates modulo 47. -/
noncomputable def e47x2798 : Entry := ⟨((-220,440,-505),(80,545,440),(-665,-80,220)),1,0,43⟩
/-- Rotation entry 2799 in the panel certificates modulo 47. -/
noncomputable def e47x2799 : Entry := ⟨((-30,693,-126),(315,126,618),(-630,30,315)),0,5,25⟩
/-- Rotation entry 2800 in the panel certificates modulo 47. -/
noncomputable def e47x2800 : Entry := ⟨((-30,-126,693),(315,618,126),(-630,315,30)),0,6,48⟩
/-- Rotation entry 2801 in the panel certificates modulo 47. -/
noncomputable def e47x2801 : Entry := ⟨((-665,-128,196),(80,-679,-172),(220,-140,655)),1,5,14⟩
/-- Rotation entry 2802 in the panel certificates modulo 47. -/
noncomputable def e47x2802 : Entry := ⟨((-140,-143,676),(455,500,200),(-520,476,-7)),1,5,29⟩
/-- Rotation entry 2803 in the panel certificates modulo 47. -/
noncomputable def e47x2803 : Entry := ⟨((-545,400,-200),(440,536,-127),(-80,223,664)),1,5,44⟩
/-- Rotation entry 2804 in the panel certificates modulo 47. -/
noncomputable def e47x2804 : Entry := ⟨((-25,668,224),(80,-220,665),(-700,-49,68)),1,5,46⟩
/-- Rotation entry 2805 in the panel certificates modulo 47. -/
noncomputable def e47x2805 : Entry := ⟨((-665,196,-128),(80,-172,-679),(220,655,-140)),1,6,20⟩
/-- Rotation entry 2806 in the panel certificates modulo 47. -/
noncomputable def e47x2806 : Entry := ⟨((-25,224,668),(80,665,-220),(-700,68,-49)),1,6,26⟩
/-- Rotation entry 2807 in the panel certificates modulo 47. -/
noncomputable def e47x2807 : Entry := ⟨((-545,-200,400),(440,-127,536),(-80,664,223)),1,6,31⟩
/-- Rotation entry 2808 in the panel certificates modulo 47. -/
noncomputable def e47x2808 : Entry := ⟨((235,-470,-470),(470,-235,470),(-470,-470,235)),1,0,0⟩
/-- Rotation entry 2809 in the panel certificates modulo 47. -/
noncomputable def e47x2809 : Entry := ⟨((30,-315,-630),(630,-270,165),(-315,-570,270)),0,0,40⟩
/-- Rotation entry 2810 in the panel certificates modulo 47. -/
noncomputable def e47x2810 : Entry := ⟨((-80,-665,220),(-440,220,505),(-545,-80,-440)),1,0,26⟩
/-- Rotation entry 2811 in the panel certificates modulo 47. -/
noncomputable def e47x2811 : Entry := ⟨((-470,-94,517),(470,235,470),(-235,658,-94)),3,6,0⟩
/-- Rotation entry 2812 in the panel certificates modulo 47. -/
noncomputable def e47x2812 : Entry := ⟨((-470,517,-94),(470,470,235),(-235,-94,658)),2,5,0⟩
/-- Rotation entry 2813 in the panel certificates modulo 47. -/
noncomputable def e47x2813 : Entry := ⟨((-630,-270,-165),(234,-645,162),(-213,90,666)),0,2,31⟩
/-- Rotation entry 2814 in the panel certificates modulo 47. -/
noncomputable def e47x2814 : Entry := ⟨((90,405,-570),(-645,270,90),(270,510,405)),0,0,15⟩
/-- Rotation entry 2815 in the panel certificates modulo 47. -/
noncomputable def e47x2815 : Entry := ⟨((-80,700,-25),(400,25,-580),(-575,-80,-400)),2,0,2⟩
/-- Rotation entry 2816 in the panel certificates modulo 47. -/
noncomputable def e47x2816 : Entry := ⟨((-20,640,-295),(185,-280,-620),(680,95,160)),2,0,23⟩
/-- Rotation entry 2817 in the panel certificates modulo 47. -/
noncomputable def e47x2817 : Entry := ⟨((280,460,455),(385,280,-520),(-520,455,-140)),2,0,5⟩
/-- Rotation entry 2818 in the panel certificates modulo 47. -/
noncomputable def e47x2818 : Entry := ⟨((-280,455,460),(520,-140,455),(385,520,-280)),2,0,9⟩
/-- Rotation entry 2819 in the panel certificates modulo 47. -/
noncomputable def e47x2819 : Entry := ⟨((220,505,440),(-80,-440,545),(-665,220,80)),2,0,39⟩
/-- Rotation entry 2820 in the panel certificates modulo 47. -/
noncomputable def e47x2820 : Entry := ⟨((-90,678,-171),(405,-90,-570),(-570,-171,-378)),0,5,11⟩
/-- Rotation entry 2821 in the panel certificates modulo 47. -/
noncomputable def e47x2821 : Entry := ⟨((354,90,603),(-315,-570,270),(-522,405,246)),0,3,40⟩
/-- Rotation entry 2822 in the panel certificates modulo 47. -/
noncomputable def e47x2822 : Entry := ⟨((270,165,-630),(-645,162,-234),(90,666,213)),0,5,43⟩
/-- Rotation entry 2823 in the panel certificates modulo 47. -/
noncomputable def e47x2823 : Entry := ⟨((-470,235,470),(470,-94,517),(235,658,-94)),2,6,0⟩
/-- Rotation entry 2824 in the panel certificates modulo 47. -/
noncomputable def e47x2824 : Entry := ⟨((-405,570,90),(246,270,-603),(522,315,354)),0,3,8⟩
/-- Rotation entry 2825 in the panel certificates modulo 47. -/
noncomputable def e47x2825 : Entry := ⟨((234,645,-162),(-213,-90,-666),(630,-270,-165)),0,3,34⟩
/-- Rotation entry 2826 in the panel certificates modulo 47. -/
noncomputable def e47x2826 : Entry := ⟨((270,90,645),(-651,18,270),(-18,699,-90)),0,4,8⟩
/-- Rotation entry 2827 in the panel certificates modulo 47. -/
noncomputable def e47x2827 : Entry := ⟨((651,-18,270),(270,90,-645),(-18,699,90)),0,4,9⟩
/-- Rotation entry 2828 in the panel certificates modulo 47. -/
noncomputable def e47x2828 : Entry := ⟨((90,171,678),(405,-570,90),(-570,-378,171)),0,5,9⟩
/-- Rotation entry 2829 in the panel certificates modulo 47. -/
noncomputable def e47x2829 : Entry := ⟨((90,678,-171),(-570,171,378),(405,90,570)),0,5,10⟩
/-- Rotation entry 2830 in the panel certificates modulo 47. -/
noncomputable def e47x2830 : Entry := ⟨((630,294,117),(-30,315,-630),(-315,558,294)),0,5,34⟩
/-- Rotation entry 2831 in the panel certificates modulo 47. -/
noncomputable def e47x2831 : Entry := ⟨((-49,668,220),(-700,-25,-80),(68,224,-665)),2,1,10⟩
/-- Rotation entry 2832 in the panel certificates modulo 47. -/
noncomputable def e47x2832 : Entry := ⟨((377,536,-260),(136,-377,-580),(-580,260,-305)),2,1,18⟩
/-- Rotation entry 2833 in the panel certificates modulo 47. -/
noncomputable def e47x2833 : Entry := ⟨((-484,305,412),(-512,-260,-409),(25,580,-400)),2,3,10⟩
/-- Rotation entry 2834 in the panel certificates modulo 47. -/
noncomputable def e47x2834 : Entry := ⟨((-616,140,313),(263,-220,616),(220,655,140)),2,3,18⟩
/-- Rotation entry 2835 in the panel certificates modulo 47. -/
noncomputable def e47x2835 : Entry := ⟨((-160,620,295),(95,-280,640),(680,185,-20)),2,0,36⟩
/-- Rotation entry 2836 in the panel certificates modulo 47. -/
noncomputable def e47x2836 : Entry := ⟨((405,510,-270),(402,-486,-315),(-414,27,-570)),0,4,2⟩
/-- Rotation entry 2837 in the panel certificates modulo 47. -/
noncomputable def e47x2837 : Entry := ⟨((-90,570,-405),(-678,-171,-90),(171,-378,-570)),0,4,17⟩
/-- Rotation entry 2838 in the panel certificates modulo 47. -/
noncomputable def e47x2838 : Entry := ⟨((354,603,-90),(522,-246,405),(315,-270,-570)),0,4,44⟩
/-- Rotation entry 2839 in the panel certificates modulo 47. -/
noncomputable def e47x2839 : Entry := ⟨((-594,267,-270),(-165,270,630),(342,594,-165)),0,4,45⟩
/-- Rotation entry 2840 in the panel certificates modulo 47. -/
noncomputable def e47x2840 : Entry := ⟨((-405,510,-270),(-270,-459,-462),(510,162,-459)),0,5,7⟩
/-- Rotation entry 2841 in the panel certificates modulo 47. -/
noncomputable def e47x2841 : Entry := ⟨((-315,354,522),(570,-90,405),(270,603,-246)),0,5,22⟩
/-- Rotation entry 2842 in the panel certificates modulo 47. -/
noncomputable def e47x2842 : Entry := ⟨((-510,486,-27),(-405,-402,414),(270,315,570)),0,5,46⟩
/-- Rotation entry 2843 in the panel certificates modulo 47. -/
noncomputable def e47x2843 : Entry := ⟨((-405,402,-414),(270,-315,-570),(510,486,-27)),0,5,47⟩
/-- Rotation entry 2844 in the panel certificates modulo 47. -/
noncomputable def e47x2844 : Entry := ⟨((545,440,-80),(304,-272,575),(-328,479,400)),2,4,28⟩
/-- Rotation entry 2845 in the panel certificates modulo 47. -/
noncomputable def e47x2845 : Entry := ⟨((127,664,200),(536,-223,400),(440,80,-545)),2,4,40⟩
/-- Rotation entry 2846 in the panel certificates modulo 47. -/
noncomputable def e47x2846 : Entry := ⟨((-505,440,220),(440,263,484),(220,484,-463)),2,5,35⟩
/-- Rotation entry 2847 in the panel certificates modulo 47. -/
noncomputable def e47x2847 : Entry := ⟨((220,655,-140),(580,-260,-305),(335,20,620)),1,0,20⟩
/-- Rotation entry 2848 in the panel certificates modulo 47. -/
noncomputable def e47x2848 : Entry := ⟨((-213,630,234),(666,165,162),(-90,-270,645)),0,3,21⟩
/-- Rotation entry 2849 in the panel certificates modulo 47. -/
noncomputable def e47x2849 : Entry := ⟨((294,315,558),(-117,630,-294),(-630,30,315)),0,3,25⟩
/-- Rotation entry 2850 in the panel certificates modulo 47. -/
noncomputable def e47x2850 : Entry := ⟨((165,270,630),(162,-645,234),(-666,-90,213)),0,3,48⟩
/-- Rotation entry 2851 in the panel certificates modulo 47. -/
noncomputable def e47x2851 : Entry := ⟨((-162,666,-165),(645,90,-270),(-234,-213,-630)),0,4,19⟩
/-- Rotation entry 2852 in the panel certificates modulo 47. -/
noncomputable def e47x2852 : Entry := ⟨((244,640,-167),(433,-20,556),(-500,295,400)),1,3,29⟩
/-- Rotation entry 2853 in the panel certificates modulo 47. -/
noncomputable def e47x2853 : Entry := ⟨((-484,335,-388),(505,220,-440),(88,580,391)),1,3,34⟩
/-- Rotation entry 2854 in the panel certificates modulo 47. -/
noncomputable def e47x2854 : Entry := ⟨((0,-564,423),(-705,0,0),(0,-423,-564)),0,5,0⟩
/-- Rotation entry 2855 in the panel certificates modulo 47. -/
noncomputable def e47x2855 : Entry := ⟨((470,-470,235),(-517,-470,94),(94,-235,-658)),4,2,0⟩
/-- Rotation entry 2856 in the panel certificates modulo 47. -/
noncomputable def e47x2856 : Entry := ⟨((-235,-470,-470),(94,470,-517),(658,-235,-94)),4,3,0⟩
/-- Rotation entry 2857 in the panel certificates modulo 47. -/
noncomputable def e47x2857 : Entry := ⟨((-405,-90,-570),(510,270,-405),(270,-645,-90)),0,0,10⟩
/-- Rotation entry 2858 in the panel certificates modulo 47. -/
noncomputable def e47x2858 : Entry := ⟨((90,-570,405),(-645,90,270),(-270,-405,-510)),0,0,17⟩
/-- Rotation entry 2859 in the panel certificates modulo 47. -/
noncomputable def e47x2859 : Entry := ⟨((405,-510,-270),(570,405,90),(90,-270,645)),0,0,24⟩
/-- Rotation entry 2860 in the panel certificates modulo 47. -/
noncomputable def e47x2860 : Entry := ⟨((315,-570,-270),(630,270,165),(-30,-315,630)),0,0,31⟩
/-- Rotation entry 2861 in the panel certificates modulo 47. -/
noncomputable def e47x2861 : Entry := ⟨((-580,-260,-305),(-335,20,620),(220,-655,140)),4,0,13⟩
/-- Rotation entry 2862 in the panel certificates modulo 47. -/
noncomputable def e47x2862 : Entry := ⟨((95,-680,160),(280,185,620),(640,20,-295)),4,0,14⟩
/-- Rotation entry 2863 in the panel certificates modulo 47. -/
noncomputable def e47x2863 : Entry := ⟨((280,-385,-520),(460,-280,455),(455,520,-140)),4,0,15⟩
/-- Rotation entry 2864 in the panel certificates modulo 47. -/
noncomputable def e47x2864 : Entry := ⟨((-580,-305,-260),(-335,620,20),(220,140,-655)),4,0,19⟩
/-- Rotation entry 2865 in the panel certificates modulo 47. -/
noncomputable def e47x2865 : Entry := ⟨((95,160,-680),(280,620,185),(640,-295,20)),4,0,20⟩
/-- Rotation entry 2866 in the panel certificates modulo 47. -/
noncomputable def e47x2866 : Entry := ⟨((305,-140,-620),(580,-220,335),(-260,-655,20)),4,0,29⟩
/-- Rotation entry 2867 in the panel certificates modulo 47. -/
noncomputable def e47x2867 : Entry := ⟨((-160,295,-620),(-680,20,185),(-95,-640,-280)),4,0,33⟩
/-- Rotation entry 2868 in the panel certificates modulo 47. -/
noncomputable def e47x2868 : Entry := ⟨((-160,-620,295),(-680,185,20),(-95,-280,-640)),4,0,43⟩
/-- Rotation entry 2869 in the panel certificates modulo 47. -/
noncomputable def e47x2869 : Entry := ⟨((-510,-270,-405),(-459,462,270),(-162,-459,510)),0,4,4⟩
/-- Rotation entry 2870 in the panel certificates modulo 47. -/
noncomputable def e47x2870 : Entry := ⟨((18,-699,-90),(-651,18,-270),(-270,-90,645)),0,4,9⟩
/-- Rotation entry 2871 in the panel certificates modulo 47. -/
noncomputable def e47x2871 : Entry := ⟨((-117,-294,-630),(-630,315,-30),(294,558,-315)),0,4,26⟩
/-- Rotation entry 2872 in the panel certificates modulo 47. -/
noncomputable def e47x2872 : Entry := ⟨((-213,-666,-90),(234,-162,645),(-630,165,270)),0,4,37⟩
/-- Rotation entry 2873 in the panel certificates modulo 47. -/
noncomputable def e47x2873 : Entry := ⟨((-315,-630,-30),(-558,294,-315),(294,-117,-630)),0,4,38⟩
/-- Rotation entry 2874 in the panel certificates modulo 47. -/
noncomputable def e47x2874 : Entry := ⟨((30,-315,-630),(-126,618,-315),(-693,-126,30)),0,4,40⟩
/-- Rotation entry 2875 in the panel certificates modulo 47. -/
noncomputable def e47x2875 : Entry := ⟨((-270,-630,165),(-90,213,666),(-645,234,-162)),0,6,32⟩
/-- Rotation entry 2876 in the panel certificates modulo 47. -/
noncomputable def e47x2876 : Entry := ⟨((-270,-267,-594),(-630,270,165),(-165,-594,342)),0,6,34⟩
/-- Rotation entry 2877 in the panel certificates modulo 47. -/
noncomputable def e47x2877 : Entry := ⟨((-405,-522,246),(-570,315,-270),(90,-354,-603)),0,6,42⟩
/-- Rotation entry 2878 in the panel certificates modulo 47. -/
noncomputable def e47x2878 : Entry := ⟨((25,-700,80),(-28,79,700),(-704,-28,-25)),4,4,18⟩
/-- Rotation entry 2879 in the panel certificates modulo 47. -/
noncomputable def e47x2879 : Entry := ⟨((-580,220,335),(-260,-655,-20),(305,-140,620)),3,0,43⟩
/-- Rotation entry 2880 in the panel certificates modulo 47. -/
noncomputable def e47x2880 : Entry := ⟨((27,-510,486),(570,-270,-315),(414,405,402)),0,2,38⟩
/-- Rotation entry 2881 in the panel certificates modulo 47. -/
noncomputable def e47x2881 : Entry := ⟨((-213,-90,666),(-234,-645,-162),(630,-270,165)),0,2,40⟩
/-- Rotation entry 2882 in the panel certificates modulo 47. -/
noncomputable def e47x2882 : Entry := ⟨((651,270,-18),(270,-645,90),(-18,90,699)),0,3,4⟩
/-- Rotation entry 2883 in the panel certificates modulo 47. -/
noncomputable def e47x2883 : Entry := ⟨((270,645,90),(-651,270,18),(-18,-90,699)),0,3,11⟩
/-- Rotation entry 2884 in the panel certificates modulo 47. -/
noncomputable def e47x2884 : Entry := ⟨((-405,90,570),(246,-603,270),(522,354,315)),0,4,11⟩
/-- Rotation entry 2885 in the panel certificates modulo 47. -/
noncomputable def e47x2885 : Entry := ⟨((234,-162,645),(-213,-666,-90),(630,-165,-270)),0,4,37⟩
/-- Rotation entry 2886 in the panel certificates modulo 47. -/
noncomputable def e47x2886 : Entry := ⟨((90,-171,678),(-570,378,171),(405,570,90)),0,6,1⟩
/-- Rotation entry 2887 in the panel certificates modulo 47. -/
noncomputable def e47x2887 : Entry := ⟨((90,678,171),(405,90,-570),(-570,171,-378)),0,6,4⟩
/-- Rotation entry 2888 in the panel certificates modulo 47. -/
noncomputable def e47x2888 : Entry := ⟨((630,117,294),(-30,-630,315),(-315,294,558)),0,6,37⟩
/-- Rotation entry 2889 in the panel certificates modulo 47. -/
noncomputable def e47x2889 : Entry := ⟨((-49,220,668),(-700,-80,-25),(68,-665,224)),3,2,1⟩
/-- Rotation entry 2890 in the panel certificates modulo 47. -/
noncomputable def e47x2890 : Entry := ⟨((377,-260,536),(136,-580,-377),(-580,-305,260)),3,2,16⟩
/-- Rotation entry 2891 in the panel certificates modulo 47. -/
noncomputable def e47x2891 : Entry := ⟨((-113,500,484),(-316,400,-487),(-620,-295,160)),3,3,47⟩
/-- Rotation entry 2892 in the panel certificates modulo 47. -/
noncomputable def e47x2892 : Entry := ⟨((-20,-295,640),(185,-620,-280),(680,160,95)),3,0,2⟩
/-- Rotation entry 2893 in the panel certificates modulo 47. -/
noncomputable def e47x2893 : Entry := ⟨((-280,460,455),(520,455,-140),(385,-280,520)),3,0,4⟩
/-- Rotation entry 2894 in the panel certificates modulo 47. -/
noncomputable def e47x2894 : Entry := ⟨((630,-30,315),(315,126,-618),(-30,693,126)),0,6,47⟩
/-- Rotation entry 2895 in the panel certificates modulo 47. -/
noncomputable def e47x2895 : Entry := ⟨((280,455,460),(385,-520,280),(-520,-140,455)),3,0,12⟩
/-- Rotation entry 2896 in the panel certificates modulo 47. -/
noncomputable def e47x2896 : Entry := ⟨((220,440,505),(-80,545,-440),(-665,80,220)),3,0,36⟩
/-- Rotation entry 2897 in the panel certificates modulo 47. -/
noncomputable def e47x2897 : Entry := ⟨((-90,-171,678),(405,-570,-90),(-570,-378,-171)),0,6,8⟩
/-- Rotation entry 2898 in the panel certificates modulo 47. -/
noncomputable def e47x2898 : Entry := ⟨((486,-315,402),(-27,-570,-414),(510,270,-405)),0,3,10⟩
/-- Rotation entry 2899 in the panel certificates modulo 47. -/
noncomputable def e47x2899 : Entry := ⟨((-90,-405,570),(-678,-90,-171),(171,-570,-378)),0,3,15⟩
/-- Rotation entry 2900 in the panel certificates modulo 47. -/
noncomputable def e47x2900 : Entry := ⟨((-90,405,570),(-678,90,-171),(-171,-570,378)),0,3,20⟩
/-- Rotation entry 2901 in the panel certificates modulo 47. -/
noncomputable def e47x2901 : Entry := ⟨((405,-270,510),(402,-315,-486),(-414,-570,27)),0,3,23⟩
/-- Rotation entry 2902 in the panel certificates modulo 47. -/
noncomputable def e47x2902 : Entry := ⟨((-594,-270,267),(-165,630,270),(342,-165,594)),0,3,28⟩
/-- Rotation entry 2903 in the panel certificates modulo 47. -/
noncomputable def e47x2903 : Entry := ⟨((354,-90,603),(522,405,-246),(315,-570,-270)),0,3,31⟩
/-- Rotation entry 2904 in the panel certificates modulo 47. -/
noncomputable def e47x2904 : Entry := ⟨((-315,-270,570),(-402,-405,-414),(486,-510,27)),0,3,35⟩
/-- Rotation entry 2905 in the panel certificates modulo 47. -/
noncomputable def e47x2905 : Entry := ⟨((-510,-27,486),(-405,414,-402),(270,570,315)),0,6,26⟩
/-- Rotation entry 2906 in the panel certificates modulo 47. -/
noncomputable def e47x2906 : Entry := ⟨((-405,-414,402),(270,-570,-315),(510,-27,486)),0,6,27⟩
/-- Rotation entry 2907 in the panel certificates modulo 47. -/
noncomputable def e47x2907 : Entry := ⟨((127,200,664),(536,400,-223),(440,-545,80)),3,3,30⟩
/-- Rotation entry 2908 in the panel certificates modulo 47. -/
noncomputable def e47x2908 : Entry := ⟨((545,-80,440),(304,575,-272),(-328,400,479)),3,3,45⟩
/-- Rotation entry 2909 in the panel certificates modulo 47. -/
noncomputable def e47x2909 : Entry := ⟨((-505,220,440),(440,484,263),(220,-463,484)),3,6,41⟩
/-- Rotation entry 2910 in the panel certificates modulo 47. -/
noncomputable def e47x2910 : Entry := ⟨((220,-140,655),(580,-305,-260),(335,620,20)),1,0,14⟩
/-- Rotation entry 2911 in the panel certificates modulo 47. -/
noncomputable def e47x2911 : Entry := ⟨((-162,-165,666),(645,-270,90),(-234,-630,-213)),0,3,13⟩
/-- Rotation entry 2912 in the panel certificates modulo 47. -/
noncomputable def e47x2912 : Entry := ⟨((-27,-510,486),(570,270,315),(-414,405,402)),0,3,43⟩
/-- Rotation entry 2913 in the panel certificates modulo 47. -/
noncomputable def e47x2913 : Entry := ⟨((-213,234,630),(666,162,165),(-90,645,-270)),0,4,3⟩
/-- Rotation entry 2914 in the panel certificates modulo 47. -/
noncomputable def e47x2914 : Entry := ⟨((-536,400,223),(-127,200,-664),(-440,-545,-80)),1,3,37⟩
/-- Rotation entry 2915 in the panel certificates modulo 47. -/
noncomputable def e47x2915 : Entry := ⟨((244,-167,640),(433,556,-20),(-500,400,295)),1,4,42⟩
/-- Rotation entry 2916 in the panel certificates modulo 47. -/
noncomputable def e47x2916 : Entry := ⟨((470,235,-470),(-517,94,-470),(94,-658,-235)),4,1,0⟩
/-- Rotation entry 2917 in the panel certificates modulo 47. -/
noncomputable def e47x2917 : Entry := ⟨((270,-570,-315),(-630,-315,30),(165,-270,630)),0,0,27⟩
/-- Rotation entry 2918 in the panel certificates modulo 47. -/
noncomputable def e47x2918 : Entry := ⟨((280,-520,-385),(460,455,-280),(455,-140,520)),4,0,17⟩
/-- Rotation entry 2919 in the panel certificates modulo 47. -/
noncomputable def e47x2919 : Entry := ⟨((270,-645,90),(651,270,-18),(18,-90,-699)),0,3,4⟩
/-- Rotation entry 2920 in the panel certificates modulo 47. -/
noncomputable def e47x2920 : Entry := ⟨((-510,-405,-270),(-459,270,462),(-162,510,-459)),0,3,9⟩
/-- Rotation entry 2921 in the panel certificates modulo 47. -/
noncomputable def e47x2921 : Entry := ⟨((30,-630,-315),(-126,-315,618),(-693,30,-126)),0,3,30⟩
/-- Rotation entry 2922 in the panel certificates modulo 47. -/
noncomputable def e47x2922 : Entry := ⟨((-315,-30,-630),(-558,-315,294),(294,-630,-117)),0,3,32⟩
/-- Rotation entry 2923 in the panel certificates modulo 47. -/
noncomputable def e47x2923 : Entry := ⟨((-213,-90,-666),(234,645,-162),(-630,270,165)),0,3,34⟩
/-- Rotation entry 2924 in the panel certificates modulo 47. -/
noncomputable def e47x2924 : Entry := ⟨((-117,-630,-294),(-630,-30,315),(294,-315,558)),0,3,46⟩
/-- Rotation entry 2925 in the panel certificates modulo 47. -/
noncomputable def e47x2925 : Entry := ⟨((-405,246,-522),(-570,-270,315),(90,-603,-354)),0,5,29⟩
/-- Rotation entry 2926 in the panel certificates modulo 47. -/
noncomputable def e47x2926 : Entry := ⟨((-270,-594,-267),(-630,165,270),(-165,342,-594)),0,5,37⟩
/-- Rotation entry 2927 in the panel certificates modulo 47. -/
noncomputable def e47x2927 : Entry := ⟨((25,80,-700),(-28,700,79),(-704,-25,-28)),4,3,16⟩
/-- Rotation entry 2928 in the panel certificates modulo 47. -/
noncomputable def e47x2928 : Entry := ⟨((705,0,0),(0,0,705),(0,705,0)),0,0,0⟩
/-- Rotation entry 2929 in the panel certificates modulo 47. -/
noncomputable def e47x2929 : Entry := ⟨((470,235,470),(-470,470,235),(-235,-470,470)),3,0,0⟩
/-- Rotation entry 2930 in the panel certificates modulo 47. -/
noncomputable def e47x2930 : Entry := ⟨((423,564,0),(-564,423,0),(0,0,-705)),0,1,0⟩
/-- Rotation entry 2931 in the panel certificates modulo 47. -/
noncomputable def e47x2931 : Entry := ⟨((423,0,-564),(0,-705,0),(564,0,423)),0,3,0⟩
/-- Rotation entry 2932 in the panel certificates modulo 47. -/
noncomputable def e47x2932 : Entry := ⟨((564,423,0),(0,0,-705),(423,-564,0)),0,4,0⟩
/-- Rotation entry 2933 in the panel certificates modulo 47. -/
noncomputable def e47x2933 : Entry := ⟨((0,-423,564),(-705,0,0),(0,564,423)),0,6,0⟩
/-- Rotation entry 2934 in the panel certificates modulo 47. -/
noncomputable def e47x2934 : Entry := ⟨((-94,235,658),(-470,470,-235),(517,470,-94)),4,2,0⟩
/-- Rotation entry 2935 in the panel certificates modulo 47. -/
noncomputable def e47x2935 : Entry := ⟨((-270,90,645),(-510,405,-270),(405,570,90)),0,0,1⟩
/-- Rotation entry 2936 in the panel certificates modulo 47. -/
noncomputable def e47x2936 : Entry := ⟨((510,-270,-405),(-270,-645,90),(405,-90,570)),0,0,5⟩
/-- Rotation entry 2937 in the panel certificates modulo 47. -/
noncomputable def e47x2937 : Entry := ⟨((-405,270,510),(90,645,-270),(570,90,405)),0,0,6⟩
/-- Rotation entry 2938 in the panel certificates modulo 47. -/
noncomputable def e47x2938 : Entry := ⟨((570,405,-90),(90,-270,-645),(405,-510,270)),0,0,7⟩
/-- Rotation entry 2939 in the panel certificates modulo 47. -/
noncomputable def e47x2939 : Entry := ⟨((510,-270,405),(-405,90,570),(270,645,90)),0,0,11⟩
/-- Rotation entry 2940 in the panel certificates modulo 47. -/
noncomputable def e47x2940 : Entry := ⟨((-90,-405,570),(-645,270,90),(270,510,405)),0,0,15⟩
/-- Rotation entry 2941 in the panel certificates modulo 47. -/
noncomputable def e47x2941 : Entry := ⟨((645,-90,-270),(-270,-405,-510),(90,-570,405)),0,0,17⟩
/-- Rotation entry 2942 in the panel certificates modulo 47. -/
noncomputable def e47x2942 : Entry := ⟨((90,-405,570),(-645,-270,-90),(-270,510,405)),0,0,18⟩
/-- Rotation entry 2943 in the panel certificates modulo 47. -/
noncomputable def e47x2943 : Entry := ⟨((645,90,-270),(-270,405,-510),(-90,-570,-405)),0,0,19⟩
/-- Rotation entry 2944 in the panel certificates modulo 47. -/
noncomputable def e47x2944 : Entry := ⟨((570,-90,405),(-405,-270,510),(-90,645,270)),0,0,22⟩
/-- Rotation entry 2945 in the panel certificates modulo 47. -/
noncomputable def e47x2945 : Entry := ⟨((405,-270,510),(-570,-90,405),(90,645,270)),0,0,23⟩
/-- Rotation entry 2946 in the panel certificates modulo 47. -/
noncomputable def e47x2946 : Entry := ⟨((570,405,90),(-90,270,-645),(405,-510,-270)),0,0,24⟩
/-- Rotation entry 2947 in the panel certificates modulo 47. -/
noncomputable def e47x2947 : Entry := ⟨((165,630,270),(-270,315,-570),(630,-30,-315)),0,0,25⟩
/-- Rotation entry 2948 in the panel certificates modulo 47. -/
noncomputable def e47x2948 : Entry := ⟨((270,570,315),(-630,315,-30),(165,270,-630)),0,0,26⟩
/-- Rotation entry 2949 in the panel certificates modulo 47. -/
noncomputable def e47x2949 : Entry := ⟨((270,165,630),(315,-630,30),(-570,-270,315)),0,0,29⟩
/-- Rotation entry 2950 in the panel certificates modulo 47. -/
noncomputable def e47x2950 : Entry := ⟨((630,270,165),(-315,570,270),(30,315,-630)),0,0,31⟩
/-- Rotation entry 2951 in the panel certificates modulo 47. -/
noncomputable def e47x2951 : Entry := ⟨((165,630,-270),(270,-315,-570),(630,-30,315)),0,0,47⟩
/-- Rotation entry 2952 in the panel certificates modulo 47. -/
noncomputable def e47x2952 : Entry := ⟨((80,-400,575),(-700,-25,80),(25,580,400)),1,0,4⟩
/-- Rotation entry 2953 in the panel certificates modulo 47. -/
noncomputable def e47x2953 : Entry := ⟨((385,520,280),(-280,455,-460),(520,-140,-455)),1,0,8⟩
/-- Rotation entry 2954 in the panel certificates modulo 47. -/
noncomputable def e47x2954 : Entry := ⟨((25,400,580),(-80,-575,400),(700,-80,25)),1,0,9⟩
/-- Rotation entry 2955 in the panel certificates modulo 47. -/
noncomputable def e47x2955 : Entry := ⟨((640,295,-20),(-280,620,185),(95,-160,680)),1,0,13⟩
/-- Rotation entry 2956 in the panel certificates modulo 47. -/
noncomputable def e47x2956 : Entry := ⟨((400,25,580),(-575,-80,400),(-80,700,25)),1,0,21⟩
/-- Rotation entry 2957 in the panel certificates modulo 47. -/
noncomputable def e47x2957 : Entry := ⟨((655,-260,-20),(-220,-580,335),(140,305,620)),1,0,27⟩
/-- Rotation entry 2958 in the panel certificates modulo 47. -/
noncomputable def e47x2958 : Entry := ⟨((280,640,-95),(-185,-20,-680),(620,-295,-160)),1,0,28⟩
/-- Rotation entry 2959 in the panel certificates modulo 47. -/
noncomputable def e47x2959 : Entry := ⟨((580,220,-335),(-305,-140,-620),(260,-655,20)),1,0,36⟩
/-- Rotation entry 2960 in the panel certificates modulo 47. -/
noncomputable def e47x2960 : Entry := ⟨((505,-440,220),(-440,-545,-80),(220,-80,-665)),1,0,37⟩
/-- Rotation entry 2961 in the panel certificates modulo 47. -/
noncomputable def e47x2961 : Entry := ⟨((455,200,500),(-500,400,295),(200,545,-400)),1,0,42⟩
/-- Rotation entry 2962 in the panel certificates modulo 47. -/
noncomputable def e47x2962 : Entry := ⟨((665,80,-220),(-80,-545,-440),(220,-440,505)),1,0,43⟩
/-- Rotation entry 2963 in the panel certificates modulo 47. -/
noncomputable def e47x2963 : Entry := ⟨((18,-90,699),(-651,-270,-18),(270,-645,-90)),0,2,10⟩
/-- Rotation entry 2964 in the panel certificates modulo 47. -/
noncomputable def e47x2964 : Entry := ⟨((645,270,-90),(-162,165,-666),(234,-630,-213)),0,2,20⟩
/-- Rotation entry 2965 in the panel certificates modulo 47. -/
noncomputable def e47x2965 : Entry := ⟨((558,-315,294),(-294,-630,-117),(315,-30,-630)),0,2,33⟩
/-- Rotation entry 2966 in the panel certificates modulo 47. -/
noncomputable def e47x2966 : Entry := ⟨((-267,-270,594),(-270,630,165),(594,165,342)),0,2,39⟩
/-- Rotation entry 2967 in the panel certificates modulo 47. -/
noncomputable def e47x2967 : Entry := ⟨((162,645,-234),(165,-270,-630),(666,-90,213)),0,2,45⟩
/-- Rotation entry 2968 in the panel certificates modulo 47. -/
noncomputable def e47x2968 : Entry := ⟨((508,-335,-356),(-400,-580,-25),(281,-220,608)),1,2,3⟩
/-- Rotation entry 2969 in the panel certificates modulo 47. -/
noncomputable def e47x2969 : Entry := ⟨((440,80,545),(-272,-575,304),(479,-400,-328)),1,2,34⟩
/-- Rotation entry 2970 in the panel certificates modulo 47. -/
noncomputable def e47x2970 : Entry := ⟨((356,-25,608),(-508,-400,281),(335,-580,-220)),1,2,40⟩
/-- Rotation entry 2971 in the panel certificates modulo 47. -/
noncomputable def e47x2971 : Entry := ⟨((94,-658,-235),(-470,-235,470),(517,-94,470)),4,1,0⟩
/-- Rotation entry 2972 in the panel certificates modulo 47. -/
noncomputable def e47x2972 : Entry := ⟨((405,270,510),(570,-90,-405),(90,-645,270)),0,0,3⟩
/-- Rotation entry 2973 in the panel certificates modulo 47. -/
noncomputable def e47x2973 : Entry := ⟨((510,270,405),(405,90,-570),(270,-645,90)),0,0,4⟩
/-- Rotation entry 2974 in the panel certificates modulo 47. -/
noncomputable def e47x2974 : Entry := ⟨((405,90,570),(510,270,-405),(270,-645,-90)),0,0,10⟩
/-- Rotation entry 2975 in the panel certificates modulo 47. -/
noncomputable def e47x2975 : Entry := ⟨((30,-315,630),(315,570,270),(630,-270,-165)),0,0,34⟩
/-- Rotation entry 2976 in the panel certificates modulo 47. -/
noncomputable def e47x2976 : Entry := ⟨((630,-165,270),(30,630,315),(315,270,-570)),0,0,35⟩
/-- Rotation entry 2977 in the panel certificates modulo 47. -/
noncomputable def e47x2977 : Entry := ⟨((315,-570,270),(-30,-315,-630),(-630,-270,165)),0,0,41⟩
/-- Rotation entry 2978 in the panel certificates modulo 47. -/
noncomputable def e47x2978 : Entry := ⟨((-315,-30,630),(270,630,165),(570,-315,270)),0,0,42⟩
/-- Rotation entry 2979 in the panel certificates modulo 47. -/
noncomputable def e47x2979 : Entry := ⟨((315,-630,-30),(270,165,-630),(-570,-270,-315)),0,0,43⟩
/-- Rotation entry 2980 in the panel certificates modulo 47. -/
noncomputable def e47x2980 : Entry := ⟨((460,-455,280),(-455,-140,520),(280,520,385)),1,0,16⟩
/-- Rotation entry 2981 in the panel certificates modulo 47. -/
noncomputable def e47x2981 : Entry := ⟨((-160,-295,620),(-680,-20,-185),(-95,640,280)),1,0,32⟩
/-- Rotation entry 2982 in the panel certificates modulo 47. -/
noncomputable def e47x2982 : Entry := ⟨((620,305,140),(-335,580,220),(-20,-260,655)),1,0,40⟩
/-- Rotation entry 2983 in the panel certificates modulo 47. -/
noncomputable def e47x2983 : Entry := ⟨((655,-20,-260),(-220,335,-580),(-140,-620,-305)),1,0,47⟩
/-- Rotation entry 2984 in the panel certificates modulo 47. -/
noncomputable def e47x2984 : Entry := ⟨((580,260,305),(-220,655,-140),(-335,20,620)),4,0,13⟩
/-- Rotation entry 2985 in the panel certificates modulo 47. -/
noncomputable def e47x2985 : Entry := ⟨((280,-640,95),(-620,-295,-160),(-185,20,680)),4,0,25⟩
/-- Rotation entry 2986 in the panel certificates modulo 47. -/
noncomputable def e47x2986 : Entry := ⟨((665,220,-80),(-220,505,-440),(80,-440,-545)),4,0,32⟩
/-- Rotation entry 2987 in the panel certificates modulo 47. -/
noncomputable def e47x2987 : Entry := ⟨((455,-500,-200),(200,400,-545),(500,295,400)),4,0,36⟩
/-- Rotation entry 2988 in the panel certificates modulo 47. -/
noncomputable def e47x2988 : Entry := ⟨((295,-160,620),(-20,680,185),(640,95,-280)),4,0,40⟩
/-- Rotation entry 2989 in the panel certificates modulo 47. -/
noncomputable def e47x2989 : Entry := ⟨((-80,-220,665),(-440,-505,-220),(-545,440,80)),4,0,47⟩
/-- Rotation entry 2990 in the panel certificates modulo 47. -/
noncomputable def e47x2990 : Entry := ⟨((-90,405,570),(354,522,-315),(603,-246,270)),0,1,20⟩
/-- Rotation entry 2991 in the panel certificates modulo 47. -/
noncomputable def e47x2991 : Entry := ⟨((603,354,-90),(246,-522,-405),(270,-315,570)),0,1,25⟩
/-- Rotation entry 2992 in the panel certificates modulo 47. -/
noncomputable def e47x2992 : Entry := ⟨((246,-270,603),(-405,-570,-90),(-522,315,354)),0,2,1⟩
/-- Rotation entry 2993 in the panel certificates modulo 47. -/
noncomputable def e47x2993 : Entry := ⟨((354,315,522),(-603,270,246),(90,570,-405)),0,2,16⟩
/-- Rotation entry 2994 in the panel certificates modulo 47. -/
noncomputable def e47x2994 : Entry := ⟨((-165,-270,630),(-666,-90,-213),(162,-645,-234)),0,2,26⟩
/-- Rotation entry 2995 in the panel certificates modulo 47. -/
noncomputable def e47x2995 : Entry := ⟨((165,-666,162),(-630,-213,-234),(-270,90,645)),0,5,1⟩
/-- Rotation entry 2996 in the panel certificates modulo 47. -/
noncomputable def e47x2996 : Entry := ⟨((405,-570,90),(570,378,-171),(90,171,678)),0,5,9⟩
/-- Rotation entry 2997 in the panel certificates modulo 47. -/
noncomputable def e47x2997 : Entry := ⟨((405,570,-90),(90,-171,-678),(570,-378,171)),0,5,12⟩
/-- Rotation entry 2998 in the panel certificates modulo 47. -/
noncomputable def e47x2998 : Entry := ⟨((645,270,-90),(-270,651,18),(90,18,699)),0,5,20⟩
/-- Rotation entry 2999 in the panel certificates modulo 47. -/
noncomputable def e47x2999 : Entry := ⟨((630,-315,30),(315,618,-126),(-30,-126,-693)),0,5,26⟩
/-- Rotation entry 3000 in the panel certificates modulo 47. -/
noncomputable def e47x3000 : Entry := ⟨((165,-342,594),(270,594,267),(-630,165,270)),0,5,37⟩
/-- Rotation entry 3001 in the panel certificates modulo 47. -/
noncomputable def e47x3001 : Entry := ⟨((405,414,402),(-270,570,-315),(510,-27,-486)),0,5,45⟩
/-- Rotation entry 3002 in the panel certificates modulo 47. -/
noncomputable def e47x3002 : Entry := ⟨((400,-545,-200),(-223,80,-664),(536,440,-127)),1,2,25⟩
/-- Rotation entry 3003 in the panel certificates modulo 47. -/
noncomputable def e47x3003 : Entry := ⟨((536,-260,-377),(377,580,136),(260,-305,580)),4,2,9⟩
/-- Rotation entry 3004 in the panel certificates modulo 47. -/
noncomputable def e47x3004 : Entry := ⟨((79,-700,-28),(28,-25,704),(700,80,-25)),4,2,12⟩
/-- Rotation entry 3005 in the panel certificates modulo 47. -/
noncomputable def e47x3005 : Entry := ⟨((-235,470,470),(94,517,-470),(658,94,235)),1,1,0⟩
/-- Rotation entry 3006 in the panel certificates modulo 47. -/
noncomputable def e47x3006 : Entry := ⟨((315,-270,-570),(30,-630,315),(630,165,270)),0,0,44⟩
/-- Rotation entry 3007 in the panel certificates modulo 47. -/
noncomputable def e47x3007 : Entry := ⟨((680,-185,-20),(-95,-280,-640),(-160,-620,295)),4,0,43⟩
/-- Rotation entry 3008 in the panel certificates modulo 47. -/
noncomputable def e47x3008 : Entry := ⟨((90,-645,270),(18,-270,-651),(699,90,-18)),0,2,3⟩
/-- Rotation entry 3009 in the panel certificates modulo 47. -/
noncomputable def e47x3009 : Entry := ⟨((165,-342,594),(-270,-594,-267),(-630,165,270)),0,5,37⟩
/-- Rotation entry 3010 in the panel certificates modulo 47. -/
noncomputable def e47x3010 : Entry := ⟨((484,-500,-113),(-487,-400,-316),(160,295,-620)),1,2,32⟩
/-- Rotation entry 3011 in the panel certificates modulo 47. -/
noncomputable def e47x3011 : Entry := ⟨((580,-400,-25),(-220,-281,-608),(-335,-508,356)),4,5,16⟩
/-- Rotation entry 3012 in the panel certificates modulo 47. -/
noncomputable def e47x3012 : Entry := ⟨((235,-470,-470),(94,-470,517),(658,235,94)),1,2,0⟩
/-- Rotation entry 3013 in the panel certificates modulo 47. -/
noncomputable def e47x3013 : Entry := ⟨((470,470,-235),(-235,-94,-658),(470,-517,-94)),1,6,0⟩
/-- Rotation entry 3014 in the panel certificates modulo 47. -/
noncomputable def e47x3014 : Entry := ⟨((270,-570,-315),(165,-270,630),(630,315,-30)),0,0,27⟩
/-- Rotation entry 3015 in the panel certificates modulo 47. -/
noncomputable def e47x3015 : Entry := ⟨((305,-260,580),(140,655,220),(620,-20,-335)),4,0,2⟩
/-- Rotation entry 3016 in the panel certificates modulo 47. -/
noncomputable def e47x3016 : Entry := ⟨((655,140,-220),(-20,620,335),(-260,305,-580)),4,0,9⟩
/-- Rotation entry 3017 in the panel certificates modulo 47. -/
noncomputable def e47x3017 : Entry := ⟨((260,-20,655),(-305,620,140),(580,335,-220)),4,0,42⟩
/-- Rotation entry 3018 in the panel certificates modulo 47. -/
noncomputable def e47x3018 : Entry := ⟨((522,-315,-354),(-405,-570,-90),(-246,270,-603)),0,2,1⟩
/-- Rotation entry 3019 in the panel certificates modulo 47. -/
noncomputable def e47x3019 : Entry := ⟨((162,165,666),(234,630,-213),(645,-270,-90)),0,2,15⟩
/-- Rotation entry 3020 in the panel certificates modulo 47. -/
noncomputable def e47x3020 : Entry := ⟨((510,-162,459),(-405,-510,270),(270,-459,-462)),0,5,2⟩
/-- Rotation entry 3021 in the panel certificates modulo 47. -/
noncomputable def e47x3021 : Entry := ⟨((270,510,405),(-315,486,-402),(570,27,-414)),0,5,15⟩
/-- Rotation entry 3022 in the panel certificates modulo 47. -/
noncomputable def e47x3022 : Entry := ⟨((270,18,-651),(90,-699,18),(645,90,270)),0,5,16⟩
/-- Rotation entry 3023 in the panel certificates modulo 47. -/
noncomputable def e47x3023 : Entry := ⟨((405,570,90),(-90,171,-678),(570,-378,-171)),0,6,1⟩
/-- Rotation entry 3024 in the panel certificates modulo 47. -/
noncomputable def e47x3024 : Entry := ⟨((315,-354,522),(-270,-603,-246),(-570,90,405)),0,6,3⟩
/-- Rotation entry 3025 in the panel certificates modulo 47. -/
noncomputable def e47x3025 : Entry := ⟨((570,414,-27),(-270,405,510),(-315,402,-486)),0,6,16⟩
/-- Rotation entry 3026 in the panel certificates modulo 47. -/
noncomputable def e47x3026 : Entry := ⟨((570,-27,-414),(-315,-486,-402),(-270,510,-405)),0,6,20⟩
/-- Rotation entry 3027 in the panel certificates modulo 47. -/
noncomputable def e47x3027 : Entry := ⟨((315,-618,-126),(-630,-315,-30),(30,-126,693)),0,6,45⟩
/-- Rotation entry 3028 in the panel certificates modulo 47. -/
noncomputable def e47x3028 : Entry := ⟨((400,-577,-64),(-200,-64,-673),(-545,-400,200)),4,6,37⟩
/-- Rotation entry 3029 in the panel certificates modulo 47. -/
noncomputable def e47x3029 : Entry := ⟨((90,-570,-405),(-270,-405,510),(645,-90,270)),0,0,14⟩
/-- Rotation entry 3030 in the panel certificates modulo 47. -/
noncomputable def e47x3030 : Entry := ⟨((570,-270,315),(-270,165,630),(315,630,-30)),0,0,36⟩
/-- Rotation entry 3031 in the panel certificates modulo 47. -/
noncomputable def e47x3031 : Entry := ⟨((315,-30,630),(570,315,-270),(270,-630,-165)),0,0,39⟩
/-- Rotation entry 3032 in the panel certificates modulo 47. -/
noncomputable def e47x3032 : Entry := ⟨((455,-280,-460),(520,385,280),(140,-520,455)),1,0,2⟩
/-- Rotation entry 3033 in the panel certificates modulo 47. -/
noncomputable def e47x3033 : Entry := ⟨((-220,-335,580),(140,-620,-305),(655,20,260)),4,0,46⟩
/-- Rotation entry 3034 in the panel certificates modulo 47. -/
noncomputable def e47x3034 : Entry := ⟨((378,-171,570),(-570,90,405),(171,678,90)),0,1,3⟩
/-- Rotation entry 3035 in the panel certificates modulo 47. -/
noncomputable def e47x3035 : Entry := ⟨((414,402,405),(27,486,-510),(-570,315,270)),0,1,32⟩
/-- Rotation entry 3036 in the panel certificates modulo 47. -/
noncomputable def e47x3036 : Entry := ⟨((270,-165,630),(-594,-342,165),(267,-594,-270)),0,1,38⟩
/-- Rotation entry 3037 in the panel certificates modulo 47. -/
noncomputable def e47x3037 : Entry := ⟨((666,90,213),(-165,-270,630),(-162,645,234)),0,2,26⟩
/-- Rotation entry 3038 in the panel certificates modulo 47. -/
noncomputable def e47x3038 : Entry := ⟨((315,618,-126),(30,126,693),(630,-315,30)),0,5,26⟩
/-- Rotation entry 3039 in the panel certificates modulo 47. -/
noncomputable def e47x3039 : Entry := ⟨((510,486,-27),(-270,315,570),(405,-402,414)),0,5,47⟩
/-- Rotation entry 3040 in the panel certificates modulo 47. -/
noncomputable def e47x3040 : Entry := ⟨((497,460,196),(-500,455,200),(4,-280,647)),4,2,45⟩
/-- Rotation entry 3041 in the panel certificates modulo 47. -/
noncomputable def e47x3041 : Entry := ⟨((517,-470,94),(-94,-235,-658),(-470,-470,235)),1,3,0⟩
/-- Rotation entry 3042 in the panel certificates modulo 47. -/
noncomputable def e47x3042 : Entry := ⟨((658,-235,-94),(-235,-470,-470),(-94,-470,517)),4,3,0⟩
/-- Rotation entry 3043 in the panel certificates modulo 47. -/
noncomputable def e47x3043 : Entry := ⟨((-270,-645,90),(510,-270,-405),(405,-90,570)),0,0,5⟩
/-- Rotation entry 3044 in the panel certificates modulo 47. -/
noncomputable def e47x3044 : Entry := ⟨((-270,-630,165),(-570,315,270),(315,30,630)),0,0,32⟩
/-- Rotation entry 3045 in the panel certificates modulo 47. -/
noncomputable def e47x3045 : Entry := ⟨((315,270,570),(630,-165,-270),(-30,-630,315)),0,0,37⟩
/-- Rotation entry 3046 in the panel certificates modulo 47. -/
noncomputable def e47x3046 : Entry := ⟨((-80,-575,400),(-700,80,-25),(25,400,580)),1,0,9⟩
/-- Rotation entry 3047 in the panel certificates modulo 47. -/
noncomputable def e47x3047 : Entry := ⟨((545,-400,200),(400,295,-500),(200,500,455)),1,0,44⟩
/-- Rotation entry 3048 in the panel certificates modulo 47. -/
noncomputable def e47x3048 : Entry := ⟨((80,-575,400),(-25,400,580),(-700,-80,25)),4,0,12⟩
/-- Rotation entry 3049 in the panel certificates modulo 47. -/
noncomputable def e47x3049 : Entry := ⟨((640,-295,20),(280,620,185),(-95,-160,680)),4,0,20⟩
/-- Rotation entry 3050 in the panel certificates modulo 47. -/
noncomputable def e47x3050 : Entry := ⟨((440,-545,-80),(505,440,-220),(220,80,665)),4,0,44⟩
/-- Rotation entry 3051 in the panel certificates modulo 47. -/
noncomputable def e47x3051 : Entry := ⟨((-90,-570,405),(-678,171,90),(171,378,570)),0,1,16⟩
/-- Rotation entry 3052 in the panel certificates modulo 47. -/
noncomputable def e47x3052 : Entry := ⟨((603,-270,-246),(354,315,522),(-90,-570,405)),0,2,16⟩
/-- Rotation entry 3053 in the panel certificates modulo 47. -/
noncomputable def e47x3053 : Entry := ⟨((315,-270,570),(486,510,-27),(-402,405,414)),0,2,30⟩
/-- Rotation entry 3054 in the panel certificates modulo 47. -/
noncomputable def e47x3054 : Entry := ⟨((570,-270,-315),(414,405,402),(27,-510,486)),0,2,38⟩
/-- Rotation entry 3055 in the panel certificates modulo 47. -/
noncomputable def e47x3055 : Entry := ⟨((30,-630,-315),(-315,-294,558),(630,-117,294)),0,5,30⟩
/-- Rotation entry 3056 in the panel certificates modulo 47. -/
noncomputable def e47x3056 : Entry := ⟨((136,-377,580),(-377,-536,-260),(-580,260,305)),1,1,20⟩
/-- Rotation entry 3057 in the panel certificates modulo 47. -/
noncomputable def e47x3057 : Entry := ⟨((-356,-608,25),(-335,220,580),(508,-281,400)),1,1,30⟩
/-- Rotation entry 3058 in the panel certificates modulo 47. -/
noncomputable def e47x3058 : Entry := ⟨((640,-161,-248),(-280,-520,-385),(95,-448,536)),1,5,16⟩
/-- Rotation entry 3059 in the panel certificates modulo 47. -/
noncomputable def e47x3059 : Entry := ⟨((-185,-328,596),(-680,71,-172),(20,-620,-335)),4,5,9⟩
/-- Rotation entry 3060 in the panel certificates modulo 47. -/
noncomputable def e47x3060 : Entry := ⟨((0,0,705),(705,0,0),(0,-705,0)),0,0,0⟩
/-- Rotation entry 3061 in the panel certificates modulo 47. -/
noncomputable def e47x3061 : Entry := ⟨((-470,-235,-470),(235,470,-470),(-470,470,235)),3,0,0⟩
/-- Rotation entry 3062 in the panel certificates modulo 47. -/
noncomputable def e47x3062 : Entry := ⟨((-705,0,0),(0,-423,564),(0,-564,-423)),0,6,0⟩
/-- Rotation entry 3063 in the panel certificates modulo 47. -/
noncomputable def e47x3063 : Entry := ⟨((-235,470,470),(-94,-517,470),(658,94,235)),1,1,0⟩
/-- Rotation entry 3064 in the panel certificates modulo 47. -/
noncomputable def e47x3064 : Entry := ⟨((-517,-94,470),(470,-235,470),(-94,-658,-235)),1,4,0⟩
/-- Rotation entry 3065 in the panel certificates modulo 47. -/
noncomputable def e47x3065 : Entry := ⟨((-470,-235,470),(94,-658,-235),(-517,94,-470)),4,1,0⟩
/-- Rotation entry 3066 in the panel certificates modulo 47. -/
noncomputable def e47x3066 : Entry := ⟨((-235,658,94),(470,235,-470),(470,94,517)),4,5,0⟩
/-- Rotation entry 3067 in the panel certificates modulo 47. -/
noncomputable def e47x3067 : Entry := ⟨((-570,405,-90),(-90,-270,-645),(405,510,-270)),0,0,2⟩
/-- Rotation entry 3068 in the panel certificates modulo 47. -/
noncomputable def e47x3068 : Entry := ⟨((-405,570,90),(510,405,-270),(270,90,645)),0,0,8⟩
/-- Rotation entry 3069 in the panel certificates modulo 47. -/
noncomputable def e47x3069 : Entry := ⟨((-270,-90,645),(-510,-405,-270),(-405,570,-90)),0,0,9⟩
/-- Rotation entry 3070 in the panel certificates modulo 47. -/
noncomputable def e47x3070 : Entry := ⟨((-405,90,570),(510,-270,405),(-270,-645,-90)),0,0,11⟩
/-- Rotation entry 3071 in the panel certificates modulo 47. -/
noncomputable def e47x3071 : Entry := ⟨((-645,270,-90),(-90,-405,-570),(270,510,-405)),0,0,13⟩
/-- Rotation entry 3072 in the panel certificates modulo 47. -/
noncomputable def e47x3072 : Entry := ⟨((-645,270,90),(-90,-405,570),(-270,-510,-405)),0,0,15⟩
/-- Rotation entry 3073 in the panel certificates modulo 47. -/
noncomputable def e47x3073 : Entry := ⟨((-645,-90,-270),(90,570,-405),(-270,405,510)),0,0,16⟩
/-- Rotation entry 3074 in the panel certificates modulo 47. -/
noncomputable def e47x3074 : Entry := ⟨((-270,405,-510),(645,90,-270),(90,570,405)),0,0,19⟩
/-- Rotation entry 3075 in the panel certificates modulo 47. -/
noncomputable def e47x3075 : Entry := ⟨((-570,-90,405),(405,-270,510),(-90,-645,-270)),0,0,23⟩
/-- Rotation entry 3076 in the panel certificates modulo 47. -/
noncomputable def e47x3076 : Entry := ⟨((-90,270,-645),(570,405,90),(-405,510,270)),0,0,24⟩
/-- Rotation entry 3077 in the panel certificates modulo 47. -/
noncomputable def e47x3077 : Entry := ⟨((-270,315,-570),(165,630,270),(-630,30,315)),0,0,25⟩
/-- Rotation entry 3078 in the panel certificates modulo 47. -/
noncomputable def e47x3078 : Entry := ⟨((-315,570,270),(630,270,165),(-30,-315,630)),0,0,31⟩
/-- Rotation entry 3079 in the panel certificates modulo 47. -/
noncomputable def e47x3079 : Entry := ⟨((-570,315,270),(-270,-630,165),(-315,-30,-630)),0,0,32⟩
/-- Rotation entry 3080 in the panel certificates modulo 47. -/
noncomputable def e47x3080 : Entry := ⟨((315,570,270),(30,-315,630),(-630,270,165)),0,0,34⟩
/-- Rotation entry 3081 in the panel certificates modulo 47. -/
noncomputable def e47x3081 : Entry := ⟨((30,630,315),(630,-165,270),(-315,-270,570)),0,0,35⟩
/-- Rotation entry 3082 in the panel certificates modulo 47. -/
noncomputable def e47x3082 : Entry := ⟨((-270,165,630),(570,-270,315),(-315,-630,30)),0,0,36⟩
/-- Rotation entry 3083 in the panel certificates modulo 47. -/
noncomputable def e47x3083 : Entry := ⟨((-630,315,30),(-165,-270,-630),(270,570,-315)),0,0,48⟩
/-- Rotation entry 3084 in the panel certificates modulo 47. -/
noncomputable def e47x3084 : Entry := ⟨((-620,-20,-335),(140,-655,-220),(-305,-260,580)),1,0,7⟩
/-- Rotation entry 3085 in the panel certificates modulo 47. -/
noncomputable def e47x3085 : Entry := ⟨((-655,140,-220),(-20,-620,-335),(260,305,-580)),1,0,12⟩
/-- Rotation entry 3086 in the panel certificates modulo 47. -/
noncomputable def e47x3086 : Entry := ⟨((-580,305,260),(220,-140,655),(335,620,20)),1,0,14⟩
/-- Rotation entry 3087 in the panel certificates modulo 47. -/
noncomputable def e47x3087 : Entry := ⟨((-20,655,-260),(335,-220,-580),(-620,-140,-305)),1,0,30⟩
/-- Rotation entry 3088 in the panel certificates modulo 47. -/
noncomputable def e47x3088 : Entry := ⟨((-455,-200,-500),(-200,-545,400),(-500,400,295)),1,0,42⟩
/-- Rotation entry 3089 in the panel certificates modulo 47. -/
noncomputable def e47x3089 : Entry := ⟨((-440,505,220),(545,440,80),(-80,220,-665)),1,0,46⟩
/-- Rotation entry 3090 in the panel certificates modulo 47. -/
noncomputable def e47x3090 : Entry := ⟨((-700,-80,25),(25,-400,-580),(-80,575,-400)),4,0,12⟩
/-- Rotation entry 3091 in the panel certificates modulo 47. -/
noncomputable def e47x3091 : Entry := ⟨((-95,680,-160),(640,20,-295),(280,185,620)),4,0,14⟩
/-- Rotation entry 3092 in the panel certificates modulo 47. -/
noncomputable def e47x3092 : Entry := ⟨((-280,520,385),(455,-140,520),(-460,-455,280)),4,0,17⟩
/-- Rotation entry 3093 in the panel certificates modulo 47. -/
noncomputable def e47x3093 : Entry := ⟨((-580,220,-335),(305,-140,-620),(260,655,-20)),4,0,29⟩
/-- Rotation entry 3094 in the panel certificates modulo 47. -/
noncomputable def e47x3094 : Entry := ⟨((-305,620,140),(260,-20,655),(-580,-335,220)),4,0,42⟩
/-- Rotation entry 3095 in the panel certificates modulo 47. -/
noncomputable def e47x3095 : Entry := ⟨((-440,545,80),(505,440,-220),(220,80,665)),4,0,44⟩
/-- Rotation entry 3096 in the panel certificates modulo 47. -/
noncomputable def e47x3096 : Entry := ⟨((-402,315,-486),(-414,-570,-27),(-405,270,510)),0,2,6⟩
/-- Rotation entry 3097 in the panel certificates modulo 47. -/
noncomputable def e47x3097 : Entry := ⟨((-570,-405,90),(-171,90,-678),(-378,570,171)),0,2,7⟩
/-- Rotation entry 3098 in the panel certificates modulo 47. -/
noncomputable def e47x3098 : Entry := ⟨((-234,630,213),(162,-165,666),(645,270,-90)),0,2,20⟩
/-- Rotation entry 3099 in the panel certificates modulo 47. -/
noncomputable def e47x3099 : Entry := ⟨((-414,405,-402),(570,270,-315),(-27,-510,-486)),0,2,29⟩
/-- Rotation entry 3100 in the panel certificates modulo 47. -/
noncomputable def e47x3100 : Entry := ⟨((-402,-405,414),(315,270,570),(-486,510,27)),0,2,37⟩
/-- Rotation entry 3101 in the panel certificates modulo 47. -/
noncomputable def e47x3101 : Entry := ⟨((-165,270,630),(162,645,-234),(-666,90,-213)),0,2,45⟩
/-- Rotation entry 3102 in the panel certificates modulo 47. -/
noncomputable def e47x3102 : Entry := ⟨((-342,165,594),(594,270,267),(165,-630,270)),0,2,46⟩
/-- Rotation entry 3103 in the panel certificates modulo 47. -/
noncomputable def e47x3103 : Entry := ⟨((-570,-90,-405),(171,-678,-90),(-378,-171,570)),0,4,6⟩
/-- Rotation entry 3104 in the panel certificates modulo 47. -/
noncomputable def e47x3104 : Entry := ⟨((-459,462,-270),(510,270,-405),(-162,-459,-510)),0,4,10⟩
/-- Rotation entry 3105 in the panel certificates modulo 47. -/
noncomputable def e47x3105 : Entry := ⟨((-459,162,510),(462,459,270),(270,-510,405)),0,4,20⟩
/-- Rotation entry 3106 in the panel certificates modulo 47. -/
noncomputable def e47x3106 : Entry := ⟨((-630,165,270),(234,-162,645),(-213,-666,-90)),0,4,37⟩
/-- Rotation entry 3107 in the panel certificates modulo 47. -/
noncomputable def e47x3107 : Entry := ⟨((-294,117,630),(-315,-630,-30),(-558,294,-315)),0,4,38⟩
/-- Rotation entry 3108 in the panel certificates modulo 47. -/
noncomputable def e47x3108 : Entry := ⟨((-594,342,-165),(-267,-594,-270),(270,165,-630)),0,4,43⟩
/-- Rotation entry 3109 in the panel certificates modulo 47. -/
noncomputable def e47x3109 : Entry := ⟨((-165,270,630),(-342,-594,165),(-594,267,-270)),0,4,45⟩
/-- Rotation entry 3110 in the panel certificates modulo 47. -/
noncomputable def e47x3110 : Entry := ⟨((-165,162,666),(630,-234,213),(-270,-645,90)),0,5,5⟩
/-- Rotation entry 3111 in the panel certificates modulo 47. -/
noncomputable def e47x3111 : Entry := ⟨((-270,462,-459),(405,-270,-510),(510,459,162)),0,5,6⟩
/-- Rotation entry 3112 in the panel certificates modulo 47. -/
noncomputable def e47x3112 : Entry := ⟨((-270,651,18),(645,270,-90),(-90,-18,-699)),0,5,20⟩
/-- Rotation entry 3113 in the panel certificates modulo 47. -/
noncomputable def e47x3113 : Entry := ⟨((-90,603,354),(570,270,-315),(405,-246,522)),0,5,29⟩
/-- Rotation entry 3114 in the panel certificates modulo 47. -/
noncomputable def e47x3114 : Entry := ⟨((-645,-234,-162),(-90,-213,666),(-270,630,165)),0,5,39⟩
/-- Rotation entry 3115 in the panel certificates modulo 47. -/
noncomputable def e47x3115 : Entry := ⟨((-270,-165,630),(90,666,213),(-645,162,-234)),0,5,43⟩
/-- Rotation entry 3116 in the panel certificates modulo 47. -/
noncomputable def e47x3116 : Entry := ⟨((-630,-165,-270),(165,342,-594),(-270,594,267)),0,5,44⟩
/-- Rotation entry 3117 in the panel certificates modulo 47. -/
noncomputable def e47x3117 : Entry := ⟨((-270,570,-315),(405,414,402),(-510,27,486)),0,5,45⟩
/-- Rotation entry 3118 in the panel certificates modulo 47. -/
noncomputable def e47x3118 : Entry := ⟨((-270,315,570),(510,486,-27),(405,-402,414)),0,5,47⟩
/-- Rotation entry 3119 in the panel certificates modulo 47. -/
noncomputable def e47x3119 : Entry := ⟨((-536,385,-248),(95,-280,-640),(448,520,-161)),1,2,38⟩
/-- Rotation entry 3120 in the panel certificates modulo 47. -/
noncomputable def e47x3120 : Entry := ⟨((-400,-295,500),(556,-20,433),(-167,640,244)),1,2,44⟩
/-- Rotation entry 3121 in the panel certificates modulo 47. -/
noncomputable def e47x3121 : Entry := ⟨((-140,679,-128),(220,-80,-665),(655,172,196)),1,5,37⟩
/-- Rotation entry 3122 in the panel certificates modulo 47. -/
noncomputable def e47x3122 : Entry := ⟨((-640,224,-193),(-280,-607,224),(95,-280,-640)),1,5,38⟩
/-- Rotation entry 3123 in the panel certificates modulo 47. -/
noncomputable def e47x3123 : Entry := ⟨((-665,80,-220),(224,25,-668),(68,700,49)),4,2,38⟩
/-- Rotation entry 3124 in the panel certificates modulo 47. -/
noncomputable def e47x3124 : Entry := ⟨((-140,620,305),(217,-256,620),(656,217,-140)),4,4,46⟩
/-- Rotation entry 3125 in the panel certificates modulo 47. -/
noncomputable def e47x3125 : Entry := ⟨((-564,423,0),(423,564,0),(0,0,705)),0,1,0⟩
/-- Rotation entry 3126 in the panel certificates modulo 47. -/
noncomputable def e47x3126 : Entry := ⟨((0,0,-705),(564,423,0),(-423,564,0)),0,4,0⟩
/-- Rotation entry 3127 in the panel certificates modulo 47. -/
noncomputable def e47x3127 : Entry := ⟨((-510,405,-270),(-270,90,645),(-405,-570,-90)),0,0,1⟩
/-- Rotation entry 3128 in the panel certificates modulo 47. -/
noncomputable def e47x3128 : Entry := ⟨((-90,-270,-645),(-570,405,-90),(-405,-510,270)),0,0,2⟩
/-- Rotation entry 3129 in the panel certificates modulo 47. -/
noncomputable def e47x3129 : Entry := ⟨((-270,-645,90),(510,-270,-405),(-405,90,-570)),0,0,5⟩
/-- Rotation entry 3130 in the panel certificates modulo 47. -/
noncomputable def e47x3130 : Entry := ⟨((90,-270,-645),(570,405,-90),(-405,510,-270)),0,0,7⟩
/-- Rotation entry 3131 in the panel certificates modulo 47. -/
noncomputable def e47x3131 : Entry := ⟨((-510,-405,-270),(-270,-90,645),(405,-570,90)),0,0,9⟩
/-- Rotation entry 3132 in the panel certificates modulo 47. -/
noncomputable def e47x3132 : Entry := ⟨((-270,-405,-510),(645,-90,-270),(-90,570,-405)),0,0,17⟩
/-- Rotation entry 3133 in the panel certificates modulo 47. -/
noncomputable def e47x3133 : Entry := ⟨((-645,-270,-90),(90,-405,570),(270,-510,-405)),0,0,18⟩
/-- Rotation entry 3134 in the panel certificates modulo 47. -/
noncomputable def e47x3134 : Entry := ⟨((-405,-270,510),(570,-90,405),(90,-645,-270)),0,0,22⟩
/-- Rotation entry 3135 in the panel certificates modulo 47. -/
noncomputable def e47x3135 : Entry := ⟨((-570,-315,-270),(270,-630,165),(315,-30,-630)),0,0,33⟩
/-- Rotation entry 3136 in the panel certificates modulo 47. -/
noncomputable def e47x3136 : Entry := ⟨((30,-630,315),(315,-270,-570),(-630,-165,-270)),0,0,44⟩
/-- Rotation entry 3137 in the panel certificates modulo 47. -/
noncomputable def e47x3137 : Entry := ⟨((270,-315,-570),(165,630,-270),(-630,30,-315)),0,0,47⟩
/-- Rotation entry 3138 in the panel certificates modulo 47. -/
noncomputable def e47x3138 : Entry := ⟨((-700,-25,80),(80,-400,575),(-25,-580,-400)),1,0,4⟩
/-- Rotation entry 3139 in the panel certificates modulo 47. -/
noncomputable def e47x3139 : Entry := ⟨((-185,280,-620),(680,95,-160),(20,-640,-295)),1,0,6⟩
/-- Rotation entry 3140 in the panel certificates modulo 47. -/
noncomputable def e47x3140 : Entry := ⟨((280,-185,-620),(95,680,-160),(-640,20,-295)),1,0,19⟩
/-- Rotation entry 3141 in the panel certificates modulo 47. -/
noncomputable def e47x3141 : Entry := ⟨((-140,-305,-620),(220,580,-335),(655,-260,-20)),1,0,27⟩
/-- Rotation entry 3142 in the panel certificates modulo 47. -/
noncomputable def e47x3142 : Entry := ⟨((-185,-20,-680),(280,640,-95),(-620,295,160)),1,0,28⟩
/-- Rotation entry 3143 in the panel certificates modulo 47. -/
noncomputable def e47x3143 : Entry := ⟨((-440,-80,-545),(220,-665,-80),(505,220,-440)),1,0,34⟩
/-- Rotation entry 3144 in the panel certificates modulo 47. -/
noncomputable def e47x3144 : Entry := ⟨((-500,400,295),(455,200,500),(-200,-545,400)),1,0,42⟩
/-- Rotation entry 3145 in the panel certificates modulo 47. -/
noncomputable def e47x3145 : Entry := ⟨((-80,-545,-440),(665,80,-220),(-220,440,-505)),1,0,43⟩
/-- Rotation entry 3146 in the panel certificates modulo 47. -/
noncomputable def e47x3146 : Entry := ⟨((-545,-440,-80),(-440,505,220),(80,-220,665)),1,0,46⟩
/-- Rotation entry 3147 in the panel certificates modulo 47. -/
noncomputable def e47x3147 : Entry := ⟨((-455,460,-280),(140,455,520),(-520,-280,385)),2,0,6⟩
/-- Rotation entry 3148 in the panel certificates modulo 47. -/
noncomputable def e47x3148 : Entry := ⟨((-460,455,280),(-280,-520,385),(-455,-140,-520)),2,0,19⟩
/-- Rotation entry 3149 in the panel certificates modulo 47. -/
noncomputable def e47x3149 : Entry := ⟨((-185,-680,20),(620,-160,295),(280,-95,-640)),2,0,27⟩
/-- Rotation entry 3150 in the panel certificates modulo 47. -/
noncomputable def e47x3150 : Entry := ⟨((-20,-260,-655),(-335,580,-220),(-620,-305,140)),2,0,34⟩
/-- Rotation entry 3151 in the panel certificates modulo 47. -/
noncomputable def e47x3151 : Entry := ⟨((-455,-500,200),(-200,400,545),(500,-295,400)),2,0,43⟩
/-- Rotation entry 3152 in the panel certificates modulo 47. -/
noncomputable def e47x3152 : Entry := ⟨((-620,295,-160),(280,640,95),(-185,-20,680)),2,0,46⟩
/-- Rotation entry 3153 in the panel certificates modulo 47. -/
noncomputable def e47x3153 : Entry := ⟨((-162,165,-666),(645,270,-90),(-234,630,213)),0,2,20⟩
/-- Rotation entry 3154 in the panel certificates modulo 47. -/
noncomputable def e47x3154 : Entry := ⟨((-213,-630,-234),(666,-165,-162),(-90,270,-645)),0,2,24⟩
/-- Rotation entry 3155 in the panel certificates modulo 47. -/
noncomputable def e47x3155 : Entry := ⟨((-213,90,666),(234,-645,162),(-630,-270,-165)),0,2,31⟩
/-- Rotation entry 3156 in the panel certificates modulo 47. -/
noncomputable def e47x3156 : Entry := ⟨((-630,270,-165),(213,90,-666),(-234,-645,-162)),0,2,40⟩
/-- Rotation entry 3157 in the panel certificates modulo 47. -/
noncomputable def e47x3157 : Entry := ⟨((-315,-30,630),(-294,630,-117),(-558,-315,-294)),0,2,42⟩
/-- Rotation entry 3158 in the panel certificates modulo 47. -/
noncomputable def e47x3158 : Entry := ⟨((165,-270,-630),(162,645,-234),(-666,90,-213)),0,2,45⟩
/-- Rotation entry 3159 in the panel certificates modulo 47. -/
noncomputable def e47x3159 : Entry := ⟨((-645,270,-90),(90,-18,-699),(-270,-651,-18)),0,5,13⟩
/-- Rotation entry 3160 in the panel certificates modulo 47. -/
noncomputable def e47x3160 : Entry := ⟨((-315,-558,-294),(630,-294,-117),(-30,-315,630)),0,5,31⟩
/-- Rotation entry 3161 in the panel certificates modulo 47. -/
noncomputable def e47x3161 : Entry := ⟨((-165,-594,-342),(630,-270,165),(270,267,-594)),0,5,40⟩
/-- Rotation entry 3162 in the panel certificates modulo 47. -/
noncomputable def e47x3162 : Entry := ⟨((-400,-409,-412),(580,-260,-305),(-25,512,-484)),1,5,20⟩
/-- Rotation entry 3163 in the panel certificates modulo 47. -/
noncomputable def e47x3163 : Entry := ⟨((-570,270,315),(315,630,30),(270,-165,630)),0,0,38⟩
/-- Rotation entry 3164 in the panel certificates modulo 47. -/
noncomputable def e47x3164 : Entry := ⟨((-220,-580,335),(655,-260,-20),(-140,-305,-620)),1,0,27⟩
/-- Rotation entry 3165 in the panel certificates modulo 47. -/
noncomputable def e47x3165 : Entry := ⟨((-545,-200,400),(-200,-455,-500),(-400,500,-295)),1,0,31⟩
/-- Rotation entry 3166 in the panel certificates modulo 47. -/
noncomputable def e47x3166 : Entry := ⟨((-200,-500,-455),(545,-400,200),(400,295,-500)),1,0,44⟩
/-- Rotation entry 3167 in the panel certificates modulo 47. -/
noncomputable def e47x3167 : Entry := ⟨((-213,630,-234),(90,270,645),(-666,-165,162)),0,2,2⟩
/-- Rotation entry 3168 in the panel certificates modulo 47. -/
noncomputable def e47x3168 : Entry := ⟨((-414,570,-27),(402,315,486),(405,270,-510)),0,2,22⟩
/-- Rotation entry 3169 in the panel certificates modulo 47. -/
noncomputable def e47x3169 : Entry := ⟨((-455,-332,424),(460,49,532),(-280,620,185)),1,5,13⟩
/-- Rotation entry 3170 in the panel certificates modulo 47. -/
noncomputable def e47x3170 : Entry := ⟨((0,-423,-564),(0,-564,423),(705,0,0)),0,5,0⟩
/-- Rotation entry 3171 in the panel certificates modulo 47. -/
noncomputable def e47x3171 : Entry := ⟨((30,-315,-630),(-630,270,-165),(-315,-570,270)),0,0,40⟩
/-- Rotation entry 3172 in the panel certificates modulo 47. -/
noncomputable def e47x3172 : Entry := ⟨((-30,-315,-630),(315,-570,270),(630,270,-165)),0,0,41⟩
/-- Rotation entry 3173 in the panel certificates modulo 47. -/
noncomputable def e47x3173 : Entry := ⟨((165,-630,270),(630,30,-315),(-270,-315,-570)),0,0,46⟩
/-- Rotation entry 3174 in the panel certificates modulo 47. -/
noncomputable def e47x3174 : Entry := ⟨((-165,-270,-630),(-630,315,30),(-270,-570,315)),0,0,48⟩
/-- Rotation entry 3175 in the panel certificates modulo 47. -/
noncomputable def e47x3175 : Entry := ⟨((-305,-140,-620),(580,220,-335),(-260,655,-20)),1,0,36⟩
/-- Rotation entry 3176 in the panel certificates modulo 47. -/
noncomputable def e47x3176 : Entry := ⟨((315,-558,-294),(30,-315,630),(-630,-294,-117)),0,5,34⟩
/-- Rotation entry 3177 in the panel certificates modulo 47. -/
noncomputable def e47x3177 : Entry := ⟨((-270,165,-630),(645,162,-234),(90,-666,-213)),0,5,38⟩
/-- Rotation entry 3178 in the panel certificates modulo 47. -/
noncomputable def e47x3178 : Entry := ⟨((-270,-630,-165),(90,-213,666),(645,-234,-162)),0,5,42⟩
/-- Rotation entry 3179 in the panel certificates modulo 47. -/
noncomputable def e47x3179 : Entry := ⟨((-658,235,-94),(94,470,517),(-235,-470,470)),3,2,0⟩
/-- Rotation entry 3180 in the panel certificates modulo 47. -/
noncomputable def e47x3180 : Entry := ⟨((-470,-517,94),(470,-470,-235),(-235,94,-658)),3,5,0⟩
/-- Rotation entry 3181 in the panel certificates modulo 47. -/
noncomputable def e47x3181 : Entry := ⟨((90,645,-270),(-405,270,510),(-570,-90,-405)),0,0,6⟩
/-- Rotation entry 3182 in the panel certificates modulo 47. -/
noncomputable def e47x3182 : Entry := ⟨((280,-95,-640),(-185,-680,20),(-620,160,-295)),2,0,27⟩
/-- Rotation entry 3183 in the panel certificates modulo 47. -/
noncomputable def e47x3183 : Entry := ⟨((-160,-295,-620),(95,-640,280),(680,20,-185)),2,0,42⟩
/-- Rotation entry 3184 in the panel certificates modulo 47. -/
noncomputable def e47x3184 : Entry := ⟨((-630,-270,-165),(-213,90,666),(-234,645,-162)),0,2,31⟩
/-- Rotation entry 3185 in the panel certificates modulo 47. -/
noncomputable def e47x3185 : Entry := ⟨((18,-270,-651),(90,-645,270),(-699,-90,18)),0,2,3⟩
/-- Rotation entry 3186 in the panel certificates modulo 47. -/
noncomputable def e47x3186 : Entry := ⟨((-30,-630,-315),(693,30,-126),(-126,315,-618)),0,2,35⟩
/-- Rotation entry 3187 in the panel certificates modulo 47. -/
noncomputable def e47x3187 : Entry := ⟨((-234,-645,-162),(-213,-90,666),(630,-270,165)),0,2,40⟩
/-- Rotation entry 3188 in the panel certificates modulo 47. -/
noncomputable def e47x3188 : Entry := ⟨((-564,0,423),(0,705,0),(423,0,564)),0,2,0⟩
/-- Rotation entry 3189 in the panel certificates modulo 47. -/
noncomputable def e47x3189 : Entry := ⟨((0,-564,423),(0,-423,-564),(-705,0,0)),0,5,0⟩
/-- Rotation entry 3190 in the panel certificates modulo 47. -/
noncomputable def e47x3190 : Entry := ⟨((-645,-270,90),(-270,510,-405),(-90,405,570)),0,0,20⟩
/-- Rotation entry 3191 in the panel certificates modulo 47. -/
noncomputable def e47x3191 : Entry := ⟨((-270,-315,570),(630,30,315),(165,-630,-270)),0,0,28⟩
/-- Rotation entry 3192 in the panel certificates modulo 47. -/
noncomputable def e47x3192 : Entry := ⟨((-630,-165,270),(-30,630,315),(315,-270,570)),0,0,30⟩
/-- Rotation entry 3193 in the panel certificates modulo 47. -/
noncomputable def e47x3193 : Entry := ⟨((-680,-185,20),(-95,280,-640),(-160,620,295)),2,0,36⟩
/-- Rotation entry 3194 in the panel certificates modulo 47. -/
noncomputable def e47x3194 : Entry := ⟨((-651,-18,270),(18,699,90),(270,-90,645)),0,1,12⟩
/-- Rotation entry 3195 in the panel certificates modulo 47. -/
noncomputable def e47x3195 : Entry := ⟨((-27,-486,-510),(414,402,-405),(570,-315,270)),0,1,42⟩
/-- Rotation entry 3196 in the panel certificates modulo 47. -/
noncomputable def e47x3196 : Entry := ⟨((-27,-414,570),(510,-405,-270),(-486,-402,-315)),0,4,12⟩
/-- Rotation entry 3197 in the panel certificates modulo 47. -/
noncomputable def e47x3197 : Entry := ⟨((-90,-405,-570),(603,246,-270),(354,-522,315)),0,4,13⟩
/-- Rotation entry 3198 in the panel certificates modulo 47. -/
noncomputable def e47x3198 : Entry := ⟨((-645,-90,270),(-162,666,-165),(234,213,630)),0,4,19⟩
/-- Rotation entry 3199 in the panel certificates modulo 47. -/
noncomputable def e47x3199 : Entry := ⟨((-486,-27,-510),(402,414,-405),(-315,570,270)),0,4,31⟩
/-- Rotation entry 3200 in the panel certificates modulo 47. -/
noncomputable def e47x3200 : Entry := ⟨((52,-689,140),(-536,52,455),(-455,-140,-520)),2,1,19⟩
/-- Rotation entry 3201 in the panel certificates modulo 47. -/
noncomputable def e47x3201 : Entry := ⟨((-295,-160,-620),(-368,601,20),(-524,-332,335)),2,1,31⟩
/-- Rotation entry 3202 in the panel certificates modulo 47. -/
noncomputable def e47x3202 : Entry := ⟨((-532,-49,460),(-424,332,-455),(-185,-620,-280)),2,4,7⟩
/-- Rotation entry 3203 in the panel certificates modulo 47. -/
noncomputable def e47x3203 : Entry := ⟨((-470,235,-470),(-470,-470,235),(235,-470,-470)),1,0,0⟩
/-- Rotation entry 3204 in the panel certificates modulo 47. -/
noncomputable def e47x3204 : Entry := ⟨((0,705,0),(-564,0,423),(-423,0,-564)),0,2,0⟩
/-- Rotation entry 3205 in the panel certificates modulo 47. -/
noncomputable def e47x3205 : Entry := ⟨((-630,315,-30),(270,570,315),(-165,-270,630)),0,0,26⟩
/-- Rotation entry 3206 in the panel certificates modulo 47. -/
noncomputable def e47x3206 : Entry := ⟨((270,630,165),(-315,-30,630),(-570,315,-270)),0,0,42⟩
/-- Rotation entry 3207 in the panel certificates modulo 47. -/
noncomputable def e47x3207 : Entry := ⟨((140,655,220),(305,-260,580),(-620,20,335)),4,0,2⟩
/-- Rotation entry 3208 in the panel certificates modulo 47. -/
noncomputable def e47x3208 : Entry := ⟨((-260,305,-580),(20,-620,-335),(-655,-140,220)),4,0,9⟩
/-- Rotation entry 3209 in the panel certificates modulo 47. -/
noncomputable def e47x3209 : Entry := ⟨((-160,-95,-680),(620,280,-185),(-295,640,-20)),4,0,11⟩
/-- Rotation entry 3210 in the panel certificates modulo 47. -/
noncomputable def e47x3210 : Entry := ⟨((-620,140,305),(-335,-220,-580),(20,655,-260)),4,0,35⟩
/-- Rotation entry 3211 in the panel certificates modulo 47. -/
noncomputable def e47x3211 : Entry := ⟨((200,400,-545),(455,-500,-200),(-500,-295,-400)),4,0,36⟩
/-- Rotation entry 3212 in the panel certificates modulo 47. -/
noncomputable def e47x3212 : Entry := ⟨((-459,-510,162),(270,-405,-510),(-462,270,-459)),0,3,16⟩
/-- Rotation entry 3213 in the panel certificates modulo 47. -/
noncomputable def e47x3213 : Entry := ⟨((-414,405,402),(-27,-510,486),(570,270,315)),0,3,43⟩
/-- Rotation entry 3214 in the panel certificates modulo 47. -/
noncomputable def e47x3214 : Entry := ⟨((-414,-405,402),(27,-510,-486),(-570,270,-315)),0,3,36⟩
/-- Rotation entry 3215 in the panel certificates modulo 47. -/
noncomputable def e47x3215 : Entry := ⟨((-569,140,392),(308,-305,556),(280,620,185)),4,3,20⟩
/-- Rotation entry 3216 in the panel certificates modulo 47. -/
noncomputable def e47x3216 : Entry := ⟨((80,220,-665),(172,-655,-196),(-679,-140,-128)),4,3,47⟩
/-- Rotation entry 3217 in the panel certificates modulo 47. -/
noncomputable def e47x3217 : Entry := ⟨((-235,-470,-470),(658,-235,-94),(94,470,-517)),4,3,0⟩
/-- Rotation entry 3218 in the panel certificates modulo 47. -/
noncomputable def e47x3218 : Entry := ⟨((270,90,-645),(-510,-405,-270),(-405,570,-90)),0,0,9⟩
/-- Rotation entry 3219 in the panel certificates modulo 47. -/
noncomputable def e47x3219 : Entry := ⟨((-680,95,-160),(-185,-280,620),(-20,-640,-295)),4,0,3⟩
/-- Rotation entry 3220 in the panel certificates modulo 47. -/
noncomputable def e47x3220 : Entry := ⟨((-220,655,-140),(580,260,305),(335,-20,-620)),4,0,13⟩
/-- Rotation entry 3221 in the panel certificates modulo 47. -/
noncomputable def e47x3221 : Entry := ⟨((-20,680,185),(295,-160,620),(-640,-95,280)),4,0,40⟩
/-- Rotation entry 3222 in the panel certificates modulo 47. -/
noncomputable def e47x3222 : Entry := ⟨((-95,-280,-640),(680,-185,-20),(160,620,-295)),4,0,43⟩
/-- Rotation entry 3223 in the panel certificates modulo 47. -/
noncomputable def e47x3223 : Entry := ⟨((-270,459,462),(-405,-510,270),(-510,162,-459)),0,5,2⟩
/-- Rotation entry 3224 in the panel certificates modulo 47. -/
noncomputable def e47x3224 : Entry := ⟨((-270,315,570),(510,486,-27),(-405,402,-414)),0,5,47⟩
/-- Rotation entry 3225 in the panel certificates modulo 47. -/
noncomputable def e47x3225 : Entry := ⟨((25,80,-700),(400,575,80),(580,-400,-25)),4,0,16⟩
/-- Rotation entry 3226 in the panel certificates modulo 47. -/
noncomputable def e47x3226 : Entry := ⟨((-505,220,-440),(440,-80,-545),(-220,-665,-80)),4,0,31⟩
/-- Rotation entry 3227 in the panel certificates modulo 47. -/
noncomputable def e47x3227 : Entry := ⟨((-700,25,-80),(-25,580,400),(-80,-400,575)),4,0,5⟩
/-- Rotation entry 3228 in the panel certificates modulo 47. -/
noncomputable def e47x3228 : Entry := ⟨((-140,-220,-655),(620,-335,-20),(-305,-580,260)),4,0,23⟩
/-- Rotation entry 3229 in the panel certificates modulo 47. -/
noncomputable def e47x3229 : Entry := ⟨((-620,140,305),(335,220,580),(20,655,-260)),4,0,35⟩
/-- Rotation entry 3230 in the panel certificates modulo 47. -/
noncomputable def e47x3230 : Entry := ⟨((-220,-281,-608),(580,-400,-25),(335,508,-356)),4,5,16⟩
/-- Rotation entry 3231 in the panel certificates modulo 47. -/
noncomputable def e47x3231 : Entry := ⟨((470,235,-470),(-235,658,94),(-470,-94,-517)),4,5,0⟩
/-- Rotation entry 3232 in the panel certificates modulo 47. -/
noncomputable def e47x3232 : Entry := ⟨((-270,-405,510),(90,-570,-405),(-645,90,-270)),0,0,14⟩
/-- Rotation entry 3233 in the panel certificates modulo 47. -/
noncomputable def e47x3233 : Entry := ⟨((-165,-162,-666),(270,-645,90),(630,234,-213)),0,5,4⟩
/-- Rotation entry 3234 in the panel certificates modulo 47. -/
noncomputable def e47x3234 : Entry := ⟨((-630,-294,-117),(-315,558,294),(30,-315,630)),0,5,34⟩
/-- Rotation entry 3235 in the panel certificates modulo 47. -/
noncomputable def e47x3235 : Entry := ⟨((-470,470,-235),(-94,235,658),(-517,-470,94)),4,2,0⟩
/-- Rotation entry 3236 in the panel certificates modulo 47. -/
noncomputable def e47x3236 : Entry := ⟨((-405,-570,90),(-270,90,-645),(-510,405,270)),0,0,12⟩
/-- Rotation entry 3237 in the panel certificates modulo 47. -/
noncomputable def e47x3237 : Entry := ⟨((-620,-20,-335),(-305,-260,580),(140,-655,-220)),1,0,7⟩
/-- Rotation entry 3238 in the panel certificates modulo 47. -/
noncomputable def e47x3238 : Entry := ⟨((-455,-140,520),(460,-455,280),(-280,-520,-385)),1,0,16⟩
/-- Rotation entry 3239 in the panel certificates modulo 47. -/
noncomputable def e47x3239 : Entry := ⟨((-140,220,655),(305,-580,260),(-620,-335,-20)),1,0,22⟩
/-- Rotation entry 3240 in the panel certificates modulo 47. -/
noncomputable def e47x3240 : Entry := ⟨((-440,-545,-80),(505,-440,220),(-220,80,665)),1,0,37⟩
/-- Rotation entry 3241 in the panel certificates modulo 47. -/
noncomputable def e47x3241 : Entry := ⟨((-220,335,-580),(655,-20,-260),(140,620,305)),1,0,47⟩
/-- Rotation entry 3242 in the panel certificates modulo 47. -/
noncomputable def e47x3242 : Entry := ⟨((-580,400,25),(25,80,-700),(400,575,80)),4,0,16⟩
/-- Rotation entry 3243 in the panel certificates modulo 47. -/
noncomputable def e47x3243 : Entry := ⟨((-455,-460,-280),(-140,455,-520),(-520,280,385)),4,0,22⟩
/-- Rotation entry 3244 in the panel certificates modulo 47. -/
noncomputable def e47x3244 : Entry := ⟨((-510,405,-270),(-162,-510,-459),(-459,-270,462)),0,3,1⟩
/-- Rotation entry 3245 in the panel certificates modulo 47. -/
noncomputable def e47x3245 : Entry := ⟨((-486,-315,-402),(-27,570,-414),(-510,270,405)),0,3,5⟩
/-- Rotation entry 3246 in the panel certificates modulo 47. -/
noncomputable def e47x3246 : Entry := ⟨((-213,-630,234),(-90,270,645),(-666,165,-162)),0,3,7⟩
/-- Rotation entry 3247 in the panel certificates modulo 47. -/
noncomputable def e47x3247 : Entry := ⟨((-315,270,570),(486,510,27),(-402,405,-414)),0,3,44⟩
/-- Rotation entry 3248 in the panel certificates modulo 47. -/
noncomputable def e47x3248 : Entry := ⟨((-603,-90,354),(246,405,522),(270,-570,315)),0,3,45⟩
/-- Rotation entry 3249 in the panel certificates modulo 47. -/
noncomputable def e47x3249 : Entry := ⟨((270,645,-90),(165,-162,-666),(-630,234,-213)),0,5,5⟩
/-- Rotation entry 3250 in the panel certificates modulo 47. -/
noncomputable def e47x3250 : Entry := ⟨((-260,580,-305),(-409,-400,-412),(-512,25,484)),1,2,5⟩
/-- Rotation entry 3251 in the panel certificates modulo 47. -/
noncomputable def e47x3251 : Entry := ⟨((-280,620,185),(640,295,-20),(-95,160,-680)),1,0,13⟩
/-- Rotation entry 3252 in the panel certificates modulo 47. -/
noncomputable def e47x3252 : Entry := ⟨((-335,580,220),(620,305,140),(20,260,-655)),1,0,40⟩
/-- Rotation entry 3253 in the panel certificates modulo 47. -/
noncomputable def e47x3253 : Entry := ⟨((-270,570,315),(-246,-405,522),(-603,-90,-354)),0,2,27⟩
/-- Rotation entry 3254 in the panel certificates modulo 47. -/
noncomputable def e47x3254 : Entry := ⟨((-405,-270,-510),(402,315,-486),(-414,570,27)),0,3,3⟩
/-- Rotation entry 3255 in the panel certificates modulo 47. -/
noncomputable def e47x3255 : Entry := ⟨((-171,-570,378),(-90,405,570),(-678,90,-171)),0,3,20⟩
/-- Rotation entry 3256 in the panel certificates modulo 47. -/
noncomputable def e47x3256 : Entry := ⟨((-699,-90,-18),(-90,645,270),(18,-270,651)),0,3,22⟩
/-- Rotation entry 3257 in the panel certificates modulo 47. -/
noncomputable def e47x3257 : Entry := ⟨((-570,90,-405),(-270,-603,246),(315,-354,-522)),0,5,22⟩
/-- Rotation entry 3258 in the panel certificates modulo 47. -/
noncomputable def e47x3258 : Entry := ⟨((-630,-315,30),(30,-126,-693),(-315,618,-126)),0,5,27⟩
/-- Rotation entry 3259 in the panel certificates modulo 47. -/
noncomputable def e47x3259 : Entry := ⟨((-630,-30,-315),(30,693,-126),(315,-126,-618)),0,5,28⟩
/-- Rotation entry 3260 in the panel certificates modulo 47. -/
noncomputable def e47x3260 : Entry := ⟨((-630,-165,-270),(270,-594,-267),(-165,-342,594)),0,5,44⟩
/-- Rotation entry 3261 in the panel certificates modulo 47. -/
noncomputable def e47x3261 : Entry := ⟨((-689,-140,52),(140,-520,455),(52,-455,-536)),1,3,2⟩
/-- Rotation entry 3262 in the panel certificates modulo 47. -/
noncomputable def e47x3262 : Entry := ⟨((260,-104,-647),(20,697,-104),(-655,-20,-260)),4,5,46⟩
/-- Rotation entry 3263 in the panel certificates modulo 47. -/
noncomputable def e47x3263 : Entry := ⟨((-630,270,-165),(30,-315,-630),(315,570,-270)),0,0,40⟩
/-- Rotation entry 3264 in the panel certificates modulo 47. -/
noncomputable def e47x3264 : Entry := ⟨((-700,80,-25),(-80,-575,400),(-25,-400,-580)),1,0,9⟩
/-- Rotation entry 3265 in the panel certificates modulo 47. -/
noncomputable def e47x3265 : Entry := ⟨((220,580,-335),(-140,-305,-620),(-655,260,20)),1,0,27⟩
/-- Rotation entry 3266 in the panel certificates modulo 47. -/
noncomputable def e47x3266 : Entry := ⟨((171,90,-678),(-378,-570,-171),(-570,405,-90)),0,3,2⟩
/-- Rotation entry 3267 in the panel certificates modulo 47. -/
noncomputable def e47x3267 : Entry := ⟨((-18,270,-651),(90,-645,-270),(-699,-90,-18)),0,3,22⟩
/-- Rotation entry 3268 in the panel certificates modulo 47. -/
noncomputable def e47x3268 : Entry := ⟨((-630,-213,-234),(165,-666,162),(270,-90,-645)),0,5,1⟩
/-- Rotation entry 3269 in the panel certificates modulo 47. -/
noncomputable def e47x3269 : Entry := ⟨((-510,459,162),(270,462,-459),(405,270,510)),0,5,3⟩
/-- Rotation entry 3270 in the panel certificates modulo 47. -/
noncomputable def e47x3270 : Entry := ⟨((-280,-520,-385),(640,-161,-248),(-95,448,-536)),1,5,16⟩
/-- Rotation entry 3271 in the panel certificates modulo 47. -/
noncomputable def e47x3271 : Entry := ⟨((-584,-385,-88),(88,-280,641),(385,-520,-280)),4,3,1⟩
/-- Rotation entry 3272 in the panel certificates modulo 47. -/
noncomputable def e47x3272 : Entry := ⟨((470,470,235),(235,-470,470),(-470,235,470)),2,0,0⟩
/-- Rotation entry 3273 in the panel certificates modulo 47. -/
noncomputable def e47x3273 : Entry := ⟨((235,470,470),(470,-470,235),(-470,-235,470)),4,0,0⟩
/-- Rotation entry 3274 in the panel certificates modulo 47. -/
noncomputable def e47x3274 : Entry := ⟨((630,30,315),(-270,-315,570),(-165,630,270)),0,0,28⟩
/-- Rotation entry 3275 in the panel certificates modulo 47. -/
noncomputable def e47x3275 : Entry := ⟨((630,315,30),(270,-570,315),(-165,270,630)),0,0,45⟩
/-- Rotation entry 3276 in the panel certificates modulo 47. -/
noncomputable def e47x3276 : Entry := ⟨((295,640,-20),(620,-280,185),(-160,95,680)),1,0,10⟩
/-- Rotation entry 3277 in the panel certificates modulo 47. -/
noncomputable def e47x3277 : Entry := ⟨((-400,80,575),(-25,-700,80),(580,25,400)),1,0,15⟩
/-- Rotation entry 3278 in the panel certificates modulo 47. -/
noncomputable def e47x3278 : Entry := ⟨((200,455,500),(400,-500,295),(545,200,-400)),1,0,31⟩
/-- Rotation entry 3279 in the panel certificates modulo 47. -/
noncomputable def e47x3279 : Entry := ⟨((-440,505,220),(-545,-440,-80),(-80,220,-665)),1,0,46⟩
/-- Rotation entry 3280 in the panel certificates modulo 47. -/
noncomputable def e47x3280 : Entry := ⟨((-90,18,699),(-270,-651,-18),(-645,270,-90)),0,5,13⟩
/-- Rotation entry 3281 in the panel certificates modulo 47. -/
noncomputable def e47x3281 : Entry := ⟨((-315,558,294),(-630,-294,-117),(-30,315,-630)),0,5,34⟩
/-- Rotation entry 3282 in the panel certificates modulo 47. -/
noncomputable def e47x3282 : Entry := ⟨((-335,508,-356),(-580,-400,-25),(-220,281,608)),1,5,17⟩
/-- Rotation entry 3283 in the panel certificates modulo 47. -/
noncomputable def e47x3283 : Entry := ⟨((80,440,545),(-575,-272,304),(-400,479,-328)),1,5,33⟩
/-- Rotation entry 3284 in the panel certificates modulo 47. -/
noncomputable def e47x3284 : Entry := ⟨((-25,356,608),(-400,-508,281),(-580,335,-220)),1,5,39⟩
/-- Rotation entry 3285 in the panel certificates modulo 47. -/
noncomputable def e47x3285 : Entry := ⟨((570,315,-270),(315,-30,630),(-270,630,165)),0,0,39⟩
/-- Rotation entry 3286 in the panel certificates modulo 47. -/
noncomputable def e47x3286 : Entry := ⟨((-305,-260,580),(-620,-20,-335),(-140,655,220)),1,0,7⟩
/-- Rotation entry 3287 in the panel certificates modulo 47. -/
noncomputable def e47x3287 : Entry := ⟨((-575,-80,400),(80,-700,-25),(400,25,580)),1,0,21⟩
/-- Rotation entry 3288 in the panel certificates modulo 47. -/
noncomputable def e47x3288 : Entry := ⟨((400,-25,580),(-575,80,400),(80,700,-25)),3,0,7⟩
/-- Rotation entry 3289 in the panel certificates modulo 47. -/
noncomputable def e47x3289 : Entry := ⟨((260,580,305),(655,-220,-140),(20,-335,620)),3,0,10⟩
/-- Rotation entry 3290 in the panel certificates modulo 47. -/
noncomputable def e47x3290 : Entry := ⟨((270,645,-90),(651,-270,18),(18,90,699)),0,2,5⟩
/-- Rotation entry 3291 in the panel certificates modulo 47. -/
noncomputable def e47x3291 : Entry := ⟨((-570,405,90),(378,570,-171),(171,90,678)),0,2,21⟩
/-- Rotation entry 3292 in the panel certificates modulo 47. -/
noncomputable def e47x3292 : Entry := ⟨((414,405,402),(570,-270,-315),(-27,510,-486)),0,2,38⟩
/-- Rotation entry 3293 in the panel certificates modulo 47. -/
noncomputable def e47x3293 : Entry := ⟨((-315,570,-270),(354,-90,-603),(522,405,246)),0,2,41⟩
/-- Rotation entry 3294 in the panel certificates modulo 47. -/
noncomputable def e47x3294 : Entry := ⟨((-645,90,270),(-270,18,-651),(90,699,-18)),0,5,17⟩
/-- Rotation entry 3295 in the panel certificates modulo 47. -/
noncomputable def e47x3295 : Entry := ⟨((-270,246,603),(-570,-405,-90),(315,-522,354)),0,5,24⟩
/-- Rotation entry 3296 in the panel certificates modulo 47. -/
noncomputable def e47x3296 : Entry := ⟨((280,607,-224),(95,-280,-640),(-640,224,-193)),1,5,38⟩
/-- Rotation entry 3297 in the panel certificates modulo 47. -/
noncomputable def e47x3297 : Entry := ⟨((-400,580,-25),(-281,-220,-608),(-508,-335,356)),3,2,23⟩
/-- Rotation entry 3298 in the panel certificates modulo 47. -/
noncomputable def e47x3298 : Entry := ⟨((305,620,140),(580,-335,220),(-260,-20,655)),1,0,39⟩
/-- Rotation entry 3299 in the panel certificates modulo 47. -/
noncomputable def e47x3299 : Entry := ⟨((-500,455,-200),(400,200,-545),(295,500,400)),3,0,27⟩
/-- Rotation entry 3300 in the panel certificates modulo 47. -/
noncomputable def e47x3300 : Entry := ⟨((-640,280,95),(-295,-620,-160),(20,-185,680)),3,0,44⟩
/-- Rotation entry 3301 in the panel certificates modulo 47. -/
noncomputable def e47x3301 : Entry := ⟨((405,-90,570),(522,354,-315),(-246,603,270)),0,4,5⟩
/-- Rotation entry 3302 in the panel certificates modulo 47. -/
noncomputable def e47x3302 : Entry := ⟨((-315,270,570),(-354,-603,90),(-522,246,-405)),0,4,44⟩
/-- Rotation entry 3303 in the panel certificates modulo 47. -/
noncomputable def e47x3303 : Entry := ⟨((-270,-165,630),(-90,-666,-213),(-645,162,-234)),0,5,43⟩
/-- Rotation entry 3304 in the panel certificates modulo 47. -/
noncomputable def e47x3304 : Entry := ⟨((270,315,570),(-405,-402,414),(-510,486,-27)),0,5,46⟩
/-- Rotation entry 3305 in the panel certificates modulo 47. -/
noncomputable def e47x3305 : Entry := ⟨((-700,79,-28),(-25,28,704),(80,700,-25)),3,5,7⟩
/-- Rotation entry 3306 in the panel certificates modulo 47. -/
noncomputable def e47x3306 : Entry := ⟨((-260,536,-377),(580,377,136),(-305,260,580)),3,5,21⟩
/-- Rotation entry 3307 in the panel certificates modulo 47. -/
noncomputable def e47x3307 : Entry := ⟨((470,470,-235),(-94,-235,-658),(-517,470,-94)),1,3,0⟩
/-- Rotation entry 3308 in the panel certificates modulo 47. -/
noncomputable def e47x3308 : Entry := ⟨((510,270,-405),(405,90,570),(-270,645,90)),0,0,10⟩
/-- Rotation entry 3309 in the panel certificates modulo 47. -/
noncomputable def e47x3309 : Entry := ⟨((-260,305,580),(655,140,220),(-20,620,-335)),3,0,8⟩
/-- Rotation entry 3310 in the panel certificates modulo 47. -/
noncomputable def e47x3310 : Entry := ⟨((510,270,405),(486,-315,-402),(27,570,-414)),0,2,4⟩
/-- Rotation entry 3311 in the panel certificates modulo 47. -/
noncomputable def e47x3311 : Entry := ⟨((-162,510,459),(-510,-405,270),(-459,270,-462)),0,2,8⟩
/-- Rotation entry 3312 in the panel certificates modulo 47. -/
noncomputable def e47x3312 : Entry := ⟨((18,270,-651),(-699,90,18),(90,645,270)),0,2,23⟩
/-- Rotation entry 3313 in the panel certificates modulo 47. -/
noncomputable def e47x3313 : Entry := ⟨((-27,510,-486),(-414,-405,-402),(570,-270,-315)),0,2,38⟩
/-- Rotation entry 3314 in the panel certificates modulo 47. -/
noncomputable def e47x3314 : Entry := ⟨((-27,570,-414),(-486,-315,-402),(510,-270,-405)),0,3,5⟩
/-- Rotation entry 3315 in the panel certificates modulo 47. -/
noncomputable def e47x3315 : Entry := ⟨((-354,315,522),(-603,-270,-246),(90,-570,405)),0,3,17⟩
/-- Rotation entry 3316 in the panel certificates modulo 47. -/
noncomputable def e47x3316 : Entry := ⟨((-618,315,-126),(-315,-630,-30),(-126,30,693)),0,3,38⟩
/-- Rotation entry 3317 in the panel certificates modulo 47. -/
noncomputable def e47x3317 : Entry := ⟨((-315,522,-354),(-570,-405,-90),(270,-246,-603)),0,5,24⟩
/-- Rotation entry 3318 in the panel certificates modulo 47. -/
noncomputable def e47x3318 : Entry := ⟨((-577,400,-64),(-64,-200,-673),(-400,-545,200)),3,3,46⟩
/-- Rotation entry 3319 in the panel certificates modulo 47. -/
noncomputable def e47x3319 : Entry := ⟨((-280,455,-460),(385,520,280),(-520,140,455)),1,0,8⟩
/-- Rotation entry 3320 in the panel certificates modulo 47. -/
noncomputable def e47x3320 : Entry := ⟨((440,545,80),(505,-440,220),(-220,80,665)),1,0,37⟩
/-- Rotation entry 3321 in the panel certificates modulo 47. -/
noncomputable def e47x3321 : Entry := ⟨((-335,-220,580),(-620,140,-305),(20,655,260)),3,0,37⟩
/-- Rotation entry 3322 in the panel certificates modulo 47. -/
noncomputable def e47x3322 : Entry := ⟨((486,510,-27),(315,-270,570),(-402,405,414)),0,2,30⟩
/-- Rotation entry 3323 in the panel certificates modulo 47. -/
noncomputable def e47x3323 : Entry := ⟨((126,315,618),(693,-30,-126),(30,-630,315)),0,2,44⟩
/-- Rotation entry 3324 in the panel certificates modulo 47. -/
noncomputable def e47x3324 : Entry := ⟨((-171,378,570),(90,-570,405),(678,171,90)),0,4,17⟩
/-- Rotation entry 3325 in the panel certificates modulo 47. -/
noncomputable def e47x3325 : Entry := ⟨((402,414,405),(486,27,-510),(315,-570,270)),0,4,41⟩
/-- Rotation entry 3326 in the panel certificates modulo 47. -/
noncomputable def e47x3326 : Entry := ⟨((90,666,213),(-270,-165,630),(645,-162,234)),0,5,43⟩
/-- Rotation entry 3327 in the panel certificates modulo 47. -/
noncomputable def e47x3327 : Entry := ⟨((460,497,196),(455,-500,200),(-280,4,647)),3,5,38⟩
/-- Rotation entry 3328 in the panel certificates modulo 47. -/
noncomputable def e47x3328 : Entry := ⟨((-400,545,200),(295,400,-500),(500,200,455)),1,0,25⟩
/-- Rotation entry 3329 in the panel certificates modulo 47. -/
noncomputable def e47x3329 : Entry := ⟨((-295,640,20),(620,280,185),(-160,-95,680)),3,0,5⟩
/-- Rotation entry 3330 in the panel certificates modulo 47. -/
noncomputable def e47x3330 : Entry := ⟨((-575,80,400),(400,-25,580),(-80,-700,25)),3,0,7⟩
/-- Rotation entry 3331 in the panel certificates modulo 47. -/
noncomputable def e47x3331 : Entry := ⟨((-545,440,-80),(440,505,-220),(80,220,665)),3,0,25⟩
/-- Rotation entry 3332 in the panel certificates modulo 47. -/
noncomputable def e47x3332 : Entry := ⟨((-80,665,220),(-545,80,-440),(440,220,-505)),3,0,45⟩
/-- Rotation entry 3333 in the panel certificates modulo 47. -/
noncomputable def e47x3333 : Entry := ⟨((-270,603,-246),(315,354,522),(-570,-90,405)),0,5,23⟩
/-- Rotation entry 3334 in the panel certificates modulo 47. -/
noncomputable def e47x3334 : Entry := ⟨((-315,-294,558),(30,-630,-315),(-630,117,-294)),0,5,30⟩
/-- Rotation entry 3335 in the panel certificates modulo 47. -/
noncomputable def e47x3335 : Entry := ⟨((-161,640,-248),(-520,-280,-385),(-448,95,536)),1,2,23⟩
/-- Rotation entry 3336 in the panel certificates modulo 47. -/
noncomputable def e47x3336 : Entry := ⟨((-377,136,580),(-536,-377,-260),(260,-580,305)),1,4,5⟩
/-- Rotation entry 3337 in the panel certificates modulo 47. -/
noncomputable def e47x3337 : Entry := ⟨((-608,-356,25),(220,-335,580),(-281,508,400)),1,4,47⟩
/-- Rotation entry 3338 in the panel certificates modulo 47. -/
noncomputable def e47x3338 : Entry := ⟨((-328,-185,596),(71,-680,-172),(-620,20,-335)),3,2,21⟩
/-- Rotation entry 3339 in the panel certificates modulo 47. -/
noncomputable def e47x3339 : Entry := ⟨((235,-470,470),(470,470,235),(470,-235,-470)),2,0,0⟩
/-- Rotation entry 3340 in the panel certificates modulo 47. -/
noncomputable def e47x3340 : Entry := ⟨((470,-235,470),(-517,-94,470),(94,658,235)),1,4,0⟩
/-- Rotation entry 3341 in the panel certificates modulo 47. -/
noncomputable def e47x3341 : Entry := ⟨((575,-400,80),(400,580,25),(80,-25,-700)),1,0,3⟩
/-- Rotation entry 3342 in the panel certificates modulo 47. -/
noncomputable def e47x3342 : Entry := ⟨((140,-655,-220),(-620,-20,-335),(305,260,-580)),1,0,7⟩
/-- Rotation entry 3343 in the panel certificates modulo 47. -/
noncomputable def e47x3343 : Entry := ⟨((-20,-620,-335),(-655,140,-220),(-260,-305,580)),1,0,12⟩
/-- Rotation entry 3344 in the panel certificates modulo 47. -/
noncomputable def e47x3344 : Entry := ⟨((305,-580,260),(-140,220,655),(620,335,20)),1,0,22⟩
/-- Rotation entry 3345 in the panel certificates modulo 47. -/
noncomputable def e47x3345 : Entry := ⟨((-185,-620,280),(-680,160,-95),(-20,295,640)),1,0,24⟩
/-- Rotation entry 3346 in the panel certificates modulo 47. -/
noncomputable def e47x3346 : Entry := ⟨((-200,-455,-500),(-545,-200,400),(400,-500,295)),1,0,31⟩
/-- Rotation entry 3347 in the panel certificates modulo 47. -/
noncomputable def e47x3347 : Entry := ⟨((505,-440,220),(440,545,80),(220,-80,-665)),1,0,37⟩
/-- Rotation entry 3348 in the panel certificates modulo 47. -/
noncomputable def e47x3348 : Entry := ⟨((520,-280,385),(455,460,-280),(140,-455,-520)),3,0,3⟩
/-- Rotation entry 3349 in the panel certificates modulo 47. -/
noncomputable def e47x3349 : Entry := ⟨((580,-25,400),(400,80,-575),(25,-700,-80)),3,0,20⟩
/-- Rotation entry 3350 in the panel certificates modulo 47. -/
noncomputable def e47x3350 : Entry := ⟨((520,-385,280),(-455,-280,460),(140,520,455)),3,0,24⟩
/-- Rotation entry 3351 in the panel certificates modulo 47. -/
noncomputable def e47x3351 : Entry := ⟨((620,-305,140),(-20,260,655),(-335,-580,220)),3,0,31⟩
/-- Rotation entry 3352 in the panel certificates modulo 47. -/
noncomputable def e47x3352 : Entry := ⟨((620,295,-160),(-185,20,-680),(280,-640,-95)),3,0,47⟩
/-- Rotation entry 3353 in the panel certificates modulo 47. -/
noncomputable def e47x3353 : Entry := ⟨((162,-459,510),(459,462,270),(-510,270,405)),0,1,5⟩
/-- Rotation entry 3354 in the panel certificates modulo 47. -/
noncomputable def e47x3354 : Entry := ⟨((462,-459,-270),(270,510,-405),(-459,-162,-510)),0,1,13⟩
/-- Rotation entry 3355 in the panel certificates modulo 47. -/
noncomputable def e47x3355 : Entry := ⟨((-90,-570,-405),(-678,171,-90),(-171,-378,570)),0,1,19⟩
/-- Rotation entry 3356 in the panel certificates modulo 47. -/
noncomputable def e47x3356 : Entry := ⟨((-315,-570,270),(-402,414,405),(486,-27,510)),0,1,40⟩
/-- Rotation entry 3357 in the panel certificates modulo 47. -/
noncomputable def e47x3357 : Entry := ⟨((165,-630,270),(-162,234,645),(-666,-213,-90)),0,1,46⟩
/-- Rotation entry 3358 in the panel certificates modulo 47. -/
noncomputable def e47x3358 : Entry := ⟨((651,-270,18),(270,645,-90),(-18,-90,-699)),0,2,5⟩
/-- Rotation entry 3359 in the panel certificates modulo 47. -/
noncomputable def e47x3359 : Entry := ⟨((462,-270,-459),(-270,405,-510),(459,510,162)),0,2,19⟩
/-- Rotation entry 3360 in the panel certificates modulo 47. -/
noncomputable def e47x3360 : Entry := ⟨((603,-90,354),(270,570,-315),(-246,405,522)),0,2,48⟩
/-- Rotation entry 3361 in the panel certificates modulo 47. -/
noncomputable def e47x3361 : Entry := ⟨((630,-234,213),(-165,162,666),(270,645,-90)),0,5,5⟩
/-- Rotation entry 3362 in the panel certificates modulo 47. -/
noncomputable def e47x3362 : Entry := ⟨((-405,-570,90),(90,-171,-678),(570,-378,171)),0,5,12⟩
/-- Rotation entry 3363 in the panel certificates modulo 47. -/
noncomputable def e47x3363 : Entry := ⟨((-270,-651,-18),(-90,18,699),(645,-270,90)),0,5,13⟩
/-- Rotation entry 3364 in the panel certificates modulo 47. -/
noncomputable def e47x3364 : Entry := ⟨((315,-402,-486),(-570,-414,-27),(270,-405,510)),0,5,19⟩
/-- Rotation entry 3365 in the panel certificates modulo 47. -/
noncomputable def e47x3365 : Entry := ⟨((270,-651,-18),(-90,-18,-699),(-645,-270,90)),0,5,20⟩
/-- Rotation entry 3366 in the panel certificates modulo 47. -/
noncomputable def e47x3366 : Entry := ⟨((270,-165,630),(645,162,-234),(90,-666,-213)),0,5,38⟩
/-- Rotation entry 3367 in the panel certificates modulo 47. -/
noncomputable def e47x3367 : Entry := ⟨((-405,-402,414),(270,315,570),(510,-486,27)),0,5,46⟩
/-- Rotation entry 3368 in the panel certificates modulo 47. -/
noncomputable def e47x3368 : Entry := ⟨((405,-414,-402),(270,570,-315),(-510,-27,-486)),0,5,48⟩
/-- Rotation entry 3369 in the panel certificates modulo 47. -/
noncomputable def e47x3369 : Entry := ⟨((224,-640,-193),(-607,-280,224),(-280,95,-640)),1,2,45⟩
/-- Rotation entry 3370 in the panel certificates modulo 47. -/
noncomputable def e47x3370 : Entry := ⟨((679,-140,-128),(-80,220,-665),(172,655,196)),1,2,46⟩
/-- Rotation entry 3371 in the panel certificates modulo 47. -/
noncomputable def e47x3371 : Entry := ⟨((-295,-400,500),(20,-556,-433),(640,-167,244)),1,5,25⟩
/-- Rotation entry 3372 in the panel certificates modulo 47. -/
noncomputable def e47x3372 : Entry := ⟨((385,-536,-248),(-280,95,-640),(520,448,-161)),1,5,45⟩
/-- Rotation entry 3373 in the panel certificates modulo 47. -/
noncomputable def e47x3373 : Entry := ⟨((620,-140,305),(-256,217,620),(217,656,-140)),3,1,37⟩
/-- Rotation entry 3374 in the panel certificates modulo 47. -/
noncomputable def e47x3374 : Entry := ⟨((80,-665,-220),(25,224,-668),(700,68,49)),3,5,45⟩
/-- Rotation entry 3375 in the panel certificates modulo 47. -/
noncomputable def e47x3375 : Entry := ⟨((-90,-405,-570),(-645,270,-90),(-270,-510,405)),0,0,13⟩
/-- Rotation entry 3376 in the panel certificates modulo 47. -/
noncomputable def e47x3376 : Entry := ⟨((315,-630,30),(270,165,630),(570,270,-315)),0,0,29⟩
/-- Rotation entry 3377 in the panel certificates modulo 47. -/
noncomputable def e47x3377 : Entry := ⟨((270,-630,165),(-570,-315,-270),(-315,30,630)),0,0,33⟩
/-- Rotation entry 3378 in the panel certificates modulo 47. -/
noncomputable def e47x3378 : Entry := ⟨((630,-165,-270),(315,270,570),(30,630,-315)),0,0,37⟩
/-- Rotation entry 3379 in the panel certificates modulo 47. -/
noncomputable def e47x3379 : Entry := ⟨((655,140,220),(-260,305,580),(20,-620,335)),3,0,8⟩
/-- Rotation entry 3380 in the panel certificates modulo 47. -/
noncomputable def e47x3380 : Entry := ⟨((580,260,-305),(-335,20,-620),(220,-655,-140)),3,0,15⟩
/-- Rotation entry 3381 in the panel certificates modulo 47. -/
noncomputable def e47x3381 : Entry := ⟨((25,-700,-80),(580,-25,400),(-400,-80,575)),3,0,20⟩
/-- Rotation entry 3382 in the panel certificates modulo 47. -/
noncomputable def e47x3382 : Entry := ⟨((305,-260,-580),(-620,20,-335),(-140,-655,220)),3,0,21⟩
/-- Rotation entry 3383 in the panel certificates modulo 47. -/
noncomputable def e47x3383 : Entry := ⟨((400,200,-545),(-500,455,-200),(-295,-500,-400)),3,0,27⟩
/-- Rotation entry 3384 in the panel certificates modulo 47. -/
noncomputable def e47x3384 : Entry := ⟨((140,-620,305),(-220,-335,-580),(655,20,-260)),3,0,28⟩
/-- Rotation entry 3385 in the panel certificates modulo 47. -/
noncomputable def e47x3385 : Entry := ⟨((-510,-459,162),(-405,270,-510),(270,-462,-459)),0,6,23⟩
/-- Rotation entry 3386 in the panel certificates modulo 47. -/
noncomputable def e47x3386 : Entry := ⟨((405,-414,402),(-510,-27,486),(270,570,315)),0,6,26⟩
/-- Rotation entry 3387 in the panel certificates modulo 47. -/
noncomputable def e47x3387 : Entry := ⟨((-165,-342,-594),(-270,594,-267),(-630,-165,270)),0,6,30⟩
/-- Rotation entry 3388 in the panel certificates modulo 47. -/
noncomputable def e47x3388 : Entry := ⟨((570,-270,-315),(90,603,-354),(-405,-246,-522)),0,6,38⟩
/-- Rotation entry 3389 in the panel certificates modulo 47. -/
noncomputable def e47x3389 : Entry := ⟨((-30,-693,-126),(-630,-30,315),(315,-126,618)),0,6,46⟩
/-- Rotation entry 3390 in the panel certificates modulo 47. -/
noncomputable def e47x3390 : Entry := ⟨((140,-569,392),(-305,308,556),(620,280,185)),3,6,5⟩
/-- Rotation entry 3391 in the panel certificates modulo 47. -/
noncomputable def e47x3391 : Entry := ⟨((220,80,-665),(-655,172,-196),(-140,-679,-128)),3,6,30⟩
/-- Rotation entry 3392 in the panel certificates modulo 47. -/
noncomputable def e47x3392 : Entry := ⟨((90,270,-645),(-405,-510,-270),(570,-405,-90)),0,0,21⟩
/-- Rotation entry 3393 in the panel certificates modulo 47. -/
noncomputable def e47x3393 : Entry := ⟨((655,-220,-140),(260,580,305),(-20,335,-620)),3,0,10⟩
/-- Rotation entry 3394 in the panel certificates modulo 47. -/
noncomputable def e47x3394 : Entry := ⟨((-280,-95,-640),(-185,680,-20),(620,160,-295)),3,0,26⟩
/-- Rotation entry 3395 in the panel certificates modulo 47. -/
noncomputable def e47x3395 : Entry := ⟨((665,-80,-220),(80,-545,440),(-220,-440,-505)),3,0,36⟩
/-- Rotation entry 3396 in the panel certificates modulo 47. -/
noncomputable def e47x3396 : Entry := ⟨((680,-20,185),(-160,295,620),(-95,-640,280)),3,0,39⟩
/-- Rotation entry 3397 in the panel certificates modulo 47. -/
noncomputable def e47x3397 : Entry := ⟨((459,-270,462),(-510,-405,270),(162,-510,-459)),0,2,8⟩
/-- Rotation entry 3398 in the panel certificates modulo 47. -/
noncomputable def e47x3398 : Entry := ⟨((315,-270,570),(486,510,-27),(402,-405,-414)),0,2,30⟩
/-- Rotation entry 3399 in the panel certificates modulo 47. -/
noncomputable def e47x3399 : Entry := ⟨((-414,-405,-402),(-27,510,-486),(-570,270,315)),0,2,38⟩
/-- Rotation entry 3400 in the panel certificates modulo 47. -/
noncomputable def e47x3400 : Entry := ⟨((405,90,-570),(510,270,405),(-270,645,-90)),0,0,4⟩
/-- Rotation entry 3401 in the panel certificates modulo 47. -/
noncomputable def e47x3401 : Entry := ⟨((270,-570,315),(630,315,30),(165,-270,-630)),0,0,45⟩
/-- Rotation entry 3402 in the panel certificates modulo 47. -/
noncomputable def e47x3402 : Entry := ⟨((-220,-140,-655),(-335,620,-20),(-580,-305,260)),3,0,16⟩
/-- Rotation entry 3403 in the panel certificates modulo 47. -/
noncomputable def e47x3403 : Entry := ⟨((80,25,-700),(575,400,80),(-400,580,-25)),3,0,23⟩
/-- Rotation entry 3404 in the panel certificates modulo 47. -/
noncomputable def e47x3404 : Entry := ⟨((140,-620,305),(220,335,580),(655,20,-260)),3,0,28⟩
/-- Rotation entry 3405 in the panel certificates modulo 47. -/
noncomputable def e47x3405 : Entry := ⟨((185,-680,20),(620,160,-295),(-280,-95,-640)),3,0,26⟩
/-- Rotation entry 3406 in the panel certificates modulo 47. -/
noncomputable def e47x3406 : Entry := ⟨((-665,-220,-80),(-80,440,-545),(220,-505,-440)),3,0,42⟩
/-- Rotation entry 3407 in the panel certificates modulo 47. -/
noncomputable def e47x3407 : Entry := ⟨((-594,-165,-342),(-270,630,165),(267,270,-594)),0,2,39⟩
/-- Rotation entry 3408 in the panel certificates modulo 47. -/
noncomputable def e47x3408 : Entry := ⟨((-281,-220,-608),(-400,580,-25),(508,335,-356)),3,2,23⟩
/-- Rotation entry 3409 in the panel certificates modulo 47. -/
noncomputable def e47x3409 : Entry := ⟨((235,470,-470),(-470,-235,-470),(470,-470,-235)),3,0,0⟩
/-- Rotation entry 3410 in the panel certificates modulo 47. -/
noncomputable def e47x3410 : Entry := ⟨((470,-470,235),(235,470,470),(470,235,-470)),4,0,0⟩
/-- Rotation entry 3411 in the panel certificates modulo 47. -/
noncomputable def e47x3411 : Entry := ⟨((-162,-165,-666),(-645,270,90),(234,630,-213)),0,2,15⟩
/-- Rotation entry 3412 in the panel certificates modulo 47. -/
noncomputable def e47x3412 : Entry := ⟨((220,-140,655),(-580,305,260),(-335,-620,-20)),1,0,14⟩
/-- Rotation entry 3413 in the panel certificates modulo 47. -/
noncomputable def e47x3413 : Entry := ⟨((-25,-700,80),(-400,80,575),(-580,-25,-400)),1,0,15⟩
/-- Rotation entry 3414 in the panel certificates modulo 47. -/
noncomputable def e47x3414 : Entry := ⟨((-140,-455,520),(-455,460,280),(-520,-280,-385)),1,0,23⟩
/-- Rotation entry 3415 in the panel certificates modulo 47. -/
noncomputable def e47x3415 : Entry := ⟨((335,-220,-580),(-20,655,-260),(620,140,305)),1,0,30⟩
/-- Rotation entry 3416 in the panel certificates modulo 47. -/
noncomputable def e47x3416 : Entry := ⟨((-460,-455,-280),(455,-140,-520),(280,-520,385)),3,0,14⟩
/-- Rotation entry 3417 in the panel certificates modulo 47. -/
noncomputable def e47x3417 : Entry := ⟨((400,-580,25),(80,25,-700),(575,400,80)),3,0,23⟩
/-- Rotation entry 3418 in the panel certificates modulo 47. -/
noncomputable def e47x3418 : Entry := ⟨((165,-162,-666),(270,645,-90),(630,-234,213)),0,5,5⟩
/-- Rotation entry 3419 in the panel certificates modulo 47. -/
noncomputable def e47x3419 : Entry := ⟨((-630,-213,234),(270,-90,645),(165,-666,-162)),0,6,12⟩
/-- Rotation entry 3420 in the panel certificates modulo 47. -/
noncomputable def e47x3420 : Entry := ⟨((-315,-486,-402),(570,-27,-414),(270,-510,405)),0,6,20⟩
/-- Rotation entry 3421 in the panel certificates modulo 47. -/
noncomputable def e47x3421 : Entry := ⟨((405,-510,-270),(-510,-162,-459),(-270,-459,462)),0,6,24⟩
/-- Rotation entry 3422 in the panel certificates modulo 47. -/
noncomputable def e47x3422 : Entry := ⟨((270,-315,570),(510,486,27),(405,-402,-414)),0,6,25⟩
/-- Rotation entry 3423 in the panel certificates modulo 47. -/
noncomputable def e47x3423 : Entry := ⟨((-90,-603,354),(405,246,522),(-570,270,315)),0,6,38⟩
/-- Rotation entry 3424 in the panel certificates modulo 47. -/
noncomputable def e47x3424 : Entry := ⟨((580,-260,-305),(-400,-409,-412),(25,-512,484)),1,5,20⟩
/-- Rotation entry 3425 in the panel certificates modulo 47. -/
noncomputable def e47x3425 : Entry := ⟨((620,-280,185),(295,640,-20),(160,-95,-680)),1,0,10⟩
/-- Rotation entry 3426 in the panel certificates modulo 47. -/
noncomputable def e47x3426 : Entry := ⟨((80,-700,-25),(-575,-80,400),(-400,-25,-580)),1,0,21⟩
/-- Rotation entry 3427 in the panel certificates modulo 47. -/
noncomputable def e47x3427 : Entry := ⟨((90,-570,-405),(-603,-270,246),(-354,315,-522)),0,2,14⟩
/-- Rotation entry 3428 in the panel certificates modulo 47. -/
noncomputable def e47x3428 : Entry := ⟨((459,-510,162),(462,270,-459),(270,405,510)),0,2,17⟩
/-- Rotation entry 3429 in the panel certificates modulo 47. -/
noncomputable def e47x3429 : Entry := ⟨((-165,-630,-270),(-594,270,-267),(-342,-165,594)),0,2,25⟩
/-- Rotation entry 3430 in the panel certificates modulo 47. -/
noncomputable def e47x3430 : Entry := ⟨((90,171,-678),(-570,-378,-171),(405,-570,-90)),0,6,8⟩
/-- Rotation entry 3431 in the panel certificates modulo 47. -/
noncomputable def e47x3431 : Entry := ⟨((270,-18,-651),(-645,90,-270),(-90,-699,-18)),0,6,14⟩
/-- Rotation entry 3432 in the panel certificates modulo 47. -/
noncomputable def e47x3432 : Entry := ⟨((-270,-405,-510),(315,402,-486),(570,-414,27)),0,6,17⟩
/-- Rotation entry 3433 in the panel certificates modulo 47. -/
noncomputable def e47x3433 : Entry := ⟨((-520,-280,-385),(-161,640,-248),(448,-95,-536)),1,2,23⟩
/-- Rotation entry 3434 in the panel certificates modulo 47. -/
noncomputable def e47x3434 : Entry := ⟨((-545,-80,-440),(80,665,-220),(440,-220,-505)),1,0,26⟩
/-- Rotation entry 3435 in the panel certificates modulo 47. -/
noncomputable def e47x3435 : Entry := ⟨((-80,-440,-545),(-665,220,-80),(220,505,-440)),1,0,33⟩
/-- Rotation entry 3436 in the panel certificates modulo 47. -/
noncomputable def e47x3436 : Entry := ⟨((-20,-185,-680),(640,280,-95),(295,-620,160)),1,0,35⟩
/-- Rotation entry 3437 in the panel certificates modulo 47. -/
noncomputable def e47x3437 : Entry := ⟨((580,-335,220),(305,620,140),(260,20,-655)),1,0,39⟩
/-- Rotation entry 3438 in the panel certificates modulo 47. -/
noncomputable def e47x3438 : Entry := ⟨((-200,-545,400),(-455,-200,-500),(500,-400,-295)),1,0,42⟩
/-- Rotation entry 3439 in the panel certificates modulo 47. -/
noncomputable def e47x3439 : Entry := ⟨((-95,-640,280),(-680,20,-185),(-160,295,620)),3,0,39⟩
/-- Rotation entry 3440 in the panel certificates modulo 47. -/
noncomputable def e47x3440 : Entry := ⟨((630,-213,-234),(270,90,645),(-165,-666,162)),0,5,8⟩
/-- Rotation entry 3441 in the panel certificates modulo 47. -/
noncomputable def e47x3441 : Entry := ⟨((570,-414,-27),(315,402,486),(270,405,-510)),0,5,14⟩
/-- Rotation entry 3442 in the panel certificates modulo 47. -/
noncomputable def e47x3442 : Entry := ⟨((-270,18,-651),(-645,90,270),(-90,-699,18)),0,5,17⟩
/-- Rotation entry 3443 in the panel certificates modulo 47. -/
noncomputable def e47x3443 : Entry := ⟨((570,-270,315),(-405,-246,522),(-90,-603,-354)),0,5,36⟩
/-- Rotation entry 3444 in the panel certificates modulo 47. -/
noncomputable def e47x3444 : Entry := ⟨((-90,-699,-18),(645,-90,270),(-270,18,651)),0,6,14⟩
/-- Rotation entry 3445 in the panel certificates modulo 47. -/
noncomputable def e47x3445 : Entry := ⟨((-140,-689,52),(-520,140,455),(-455,52,-536)),1,6,8⟩
/-- Rotation entry 3446 in the panel certificates modulo 47. -/
noncomputable def e47x3446 : Entry := ⟨((-104,260,-647),(697,20,-104),(-20,-655,-260)),3,2,37⟩
/-- Rotation entry 3447 in the panel certificates modulo 47. -/
noncomputable def e47x3447 : Entry := ⟨((-405,-510,-270),(90,270,-645),(-570,405,90)),0,0,21⟩
/-- Rotation entry 3448 in the panel certificates modulo 47. -/
noncomputable def e47x3448 : Entry := ⟨((-470,-470,235),(-470,235,-470),(-235,470,470)),1,0,0⟩
/-- Rotation entry 3449 in the panel certificates modulo 47. -/
noncomputable def e47x3449 : Entry := ⟨((-500,-200,-455),(-400,545,200),(295,400,-500)),1,0,25⟩
/-- Rotation entry 3450 in the panel certificates modulo 47. -/
noncomputable def e47x3450 : Entry := ⟨((400,-500,295),(200,455,500),(-545,-200,400)),1,0,31⟩
/-- Rotation entry 3451 in the panel certificates modulo 47. -/
noncomputable def e47x3451 : Entry := ⟨((-580,-220,335),(-260,655,-20),(-305,-140,-620)),1,0,36⟩
/-- Rotation entry 3452 in the panel certificates modulo 47. -/
noncomputable def e47x3452 : Entry := ⟨((-510,-405,270),(-162,510,459),(459,-270,462)),0,2,8⟩
/-- Rotation entry 3453 in the panel certificates modulo 47. -/
noncomputable def e47x3453 : Entry := ⟨((270,-630,-165),(90,213,-666),(-645,-234,-162)),0,5,39⟩
/-- Rotation entry 3454 in the panel certificates modulo 47. -/
noncomputable def e47x3454 : Entry := ⟨((-409,-400,-412),(-260,580,-305),(512,-25,-484)),1,2,5⟩
/-- Rotation entry 3455 in the panel certificates modulo 47. -/
noncomputable def e47x3455 : Entry := ⟨((-332,-455,424),(49,460,532),(620,-280,185)),1,2,10⟩
/-- Rotation entry 3456 in the panel certificates modulo 47. -/
noncomputable def e47x3456 : Entry := ⟨((517,-470,-94),(94,235,-658),(-470,-470,-235)),2,2,0⟩
/-- Rotation entry 3457 in the panel certificates modulo 47. -/
noncomputable def e47x3457 : Entry := ⟨((-260,-305,-580),(655,-140,-220),(20,620,-335)),2,0,1⟩
/-- Rotation entry 3458 in the panel certificates modulo 47. -/
noncomputable def e47x3458 : Entry := ⟨((-700,-25,-80),(-25,-580,400),(80,-400,-575)),2,0,10⟩
/-- Rotation entry 3459 in the panel certificates modulo 47. -/
noncomputable def e47x3459 : Entry := ⟨((-640,-295,-20),(-95,160,680),(280,-620,185)),2,0,15⟩
/-- Rotation entry 3460 in the panel certificates modulo 47. -/
noncomputable def e47x3460 : Entry := ⟨((460,-455,-280),(455,140,520),(-280,-520,385)),2,0,19⟩
/-- Rotation entry 3461 in the panel certificates modulo 47. -/
noncomputable def e47x3461 : Entry := ⟨((-680,-185,20),(-160,620,295),(-95,280,-640)),2,0,36⟩
/-- Rotation entry 3462 in the panel certificates modulo 47. -/
noncomputable def e47x3462 : Entry := ⟨((295,-620,-160),(640,280,95),(-20,-185,680)),2,0,37⟩
/-- Rotation entry 3463 in the panel certificates modulo 47. -/
noncomputable def e47x3463 : Entry := ⟨((260,-655,-20),(305,140,-620),(-580,-220,-335)),2,0,38⟩
/-- Rotation entry 3464 in the panel certificates modulo 47. -/
noncomputable def e47x3464 : Entry := ⟨((-558,-315,-294),(-294,630,-117),(-315,-30,630)),0,2,42⟩
/-- Rotation entry 3465 in the panel certificates modulo 47. -/
noncomputable def e47x3465 : Entry := ⟨((-630,-213,-234),(-165,666,-162),(270,-90,-645)),0,5,1⟩
/-- Rotation entry 3466 in the panel certificates modulo 47. -/
noncomputable def e47x3466 : Entry := ⟨((-30,-315,630),(630,-294,-117),(-315,-558,-294)),0,5,31⟩
/-- Rotation entry 3467 in the panel certificates modulo 47. -/
noncomputable def e47x3467 : Entry := ⟨((90,-213,666),(-645,234,162),(-270,-630,-165)),0,5,42⟩
/-- Rotation entry 3468 in the panel certificates modulo 47. -/
noncomputable def e47x3468 : Entry := ⟨((160,-680,-95),(-319,-160,608),(608,95,344)),1,2,1⟩
/-- Rotation entry 3469 in the panel certificates modulo 47. -/
noncomputable def e47x3469 : Entry := ⟨((-517,-470,94),(-470,470,-235),(94,-235,-658)),4,2,0⟩
/-- Rotation entry 3470 in the panel certificates modulo 47. -/
noncomputable def e47x3470 : Entry := ⟨((235,-658,-94),(470,94,517),(-470,-235,470)),4,5,0⟩
/-- Rotation entry 3471 in the panel certificates modulo 47. -/
noncomputable def e47x3471 : Entry := ⟨((-140,-620,305),(655,-20,260),(220,-335,-580)),2,0,25⟩
/-- Rotation entry 3472 in the panel certificates modulo 47. -/
noncomputable def e47x3472 : Entry := ⟨((-295,-160,-620),(-640,95,280),(20,680,-185)),2,0,31⟩
/-- Rotation entry 3473 in the panel certificates modulo 47. -/
noncomputable def e47x3473 : Entry := ⟨((-95,280,-640),(-680,-185,20),(160,-620,-295)),2,0,36⟩
/-- Rotation entry 3474 in the panel certificates modulo 47. -/
noncomputable def e47x3474 : Entry := ⟨((630,117,-294),(-315,294,-558),(-30,-630,-315)),0,5,35⟩
/-- Rotation entry 3475 in the panel certificates modulo 47. -/
noncomputable def e47x3475 : Entry := ⟨((-80,25,-700),(400,580,-25),(-575,400,80)),2,0,22⟩
/-- Rotation entry 3476 in the panel certificates modulo 47. -/
noncomputable def e47x3476 : Entry := ⟨((-558,315,-294),(-315,30,630),(-294,-630,-117)),0,2,33⟩
/-- Rotation entry 3477 in the panel certificates modulo 47. -/
noncomputable def e47x3477 : Entry := ⟨((280,-455,-460),(385,520,-280),(-520,140,-455)),2,0,9⟩
/-- Rotation entry 3478 in the panel certificates modulo 47. -/
noncomputable def e47x3478 : Entry := ⟨((-655,-220,-140),(20,335,-620),(-260,580,305)),2,0,11⟩
/-- Rotation entry 3479 in the panel certificates modulo 47. -/
noncomputable def e47x3479 : Entry := ⟨((-405,-90,-570),(246,603,-270),(-522,354,315)),0,1,10⟩
/-- Rotation entry 3480 in the panel certificates modulo 47. -/
noncomputable def e47x3480 : Entry := ⟨((-18,-651,270),(699,18,90),(-90,270,645)),0,4,7⟩
/-- Rotation entry 3481 in the panel certificates modulo 47. -/
noncomputable def e47x3481 : Entry := ⟨((-49,-532,460),(332,-424,-455),(-620,-185,-280)),2,1,12⟩
/-- Rotation entry 3482 in the panel certificates modulo 47. -/
noncomputable def e47x3482 : Entry := ⟨((-689,52,140),(52,-536,455),(-140,-455,-520)),2,4,6⟩
/-- Rotation entry 3483 in the panel certificates modulo 47. -/
noncomputable def e47x3483 : Entry := ⟨((-160,-295,-620),(601,-368,20),(-332,-524,335)),2,4,42⟩
/-- Rotation entry 3484 in the panel certificates modulo 47. -/
noncomputable def e47x3484 : Entry := ⟨((165,-270,630),(270,-570,-315),(-630,-315,30)),0,0,27⟩
/-- Rotation entry 3485 in the panel certificates modulo 47. -/
noncomputable def e47x3485 : Entry := ⟨((630,30,-315),(165,-630,270),(270,315,570)),0,0,46⟩
/-- Rotation entry 3486 in the panel certificates modulo 47. -/
noncomputable def e47x3486 : Entry := ⟨((505,220,440),(220,-665,80),(-440,-80,545)),2,0,40⟩
/-- Rotation entry 3487 in the panel certificates modulo 47. -/
noncomputable def e47x3487 : Entry := ⟨((-400,500,295),(200,455,-500),(545,200,400)),2,0,41⟩
/-- Rotation entry 3488 in the panel certificates modulo 47. -/
noncomputable def e47x3488 : Entry := ⟨((-213,90,666),(-630,-270,-165),(234,-645,162)),0,2,31⟩
/-- Rotation entry 3489 in the panel certificates modulo 47. -/
noncomputable def e47x3489 : Entry := ⟨((-315,30,630),(-558,315,-294),(294,630,117)),0,2,33⟩
/-- Rotation entry 3490 in the panel certificates modulo 47. -/
noncomputable def e47x3490 : Entry := ⟨((-90,-354,603),(-405,522,246),(570,315,270)),0,5,33⟩
/-- Rotation entry 3491 in the panel certificates modulo 47. -/
noncomputable def e47x3491 : Entry := ⟨((30,-315,630),(315,-558,-294),(630,294,117)),0,5,34⟩
/-- Rotation entry 3492 in the panel certificates modulo 47. -/
noncomputable def e47x3492 : Entry := ⟨((90,-213,666),(-270,-630,-165),(-645,234,162)),0,5,42⟩
/-- Rotation entry 3493 in the panel certificates modulo 47. -/
noncomputable def e47x3493 : Entry := ⟨((-335,580,220),(508,400,-281),(356,-25,608)),1,2,40⟩
/-- Rotation entry 3494 in the panel certificates modulo 47. -/
noncomputable def e47x3494 : Entry := ⟨((-200,673,64),(-545,-200,400),(400,64,577)),1,5,31⟩
/-- Rotation entry 3495 in the panel certificates modulo 47. -/
noncomputable def e47x3495 : Entry := ⟨((510,405,-270),(-405,570,90),(-270,-90,-645)),0,0,8⟩
/-- Rotation entry 3496 in the panel certificates modulo 47. -/
noncomputable def e47x3496 : Entry := ⟨((90,570,-405),(-645,-90,-270),(270,-405,-510)),0,0,16⟩
/-- Rotation entry 3497 in the panel certificates modulo 47. -/
noncomputable def e47x3497 : Entry := ⟨((-270,510,-405),(-645,-270,90),(90,-405,-570)),0,0,20⟩
/-- Rotation entry 3498 in the panel certificates modulo 47. -/
noncomputable def e47x3498 : Entry := ⟨((20,335,-620),(-655,-220,-140),(260,-580,-305)),2,0,11⟩
/-- Rotation entry 3499 in the panel certificates modulo 47. -/
noncomputable def e47x3499 : Entry := ⟨((-220,-655,-140),(-335,-20,620),(580,-260,305)),2,0,18⟩
/-- Rotation entry 3500 in the panel certificates modulo 47. -/
noncomputable def e47x3500 : Entry := ⟨((665,-220,-80),(220,505,440),(80,440,-545)),2,0,39⟩
/-- Rotation entry 3501 in the panel certificates modulo 47. -/
noncomputable def e47x3501 : Entry := ⟨((-165,-666,-162),(-270,-90,645),(-630,213,-234)),0,6,9⟩
/-- Rotation entry 3502 in the panel certificates modulo 47. -/
noncomputable def e47x3502 : Entry := ⟨((-405,270,-510),(-510,-459,162),(270,-462,-459)),0,6,23⟩
/-- Rotation entry 3503 in the panel certificates modulo 47. -/
noncomputable def e47x3503 : Entry := ⟨((270,315,-570),(405,402,414),(-510,486,27)),0,6,28⟩
/-- Rotation entry 3504 in the panel certificates modulo 47. -/
noncomputable def e47x3504 : Entry := ⟨((-630,165,-270),(270,594,-267),(165,-342,-594)),0,6,35⟩
/-- Rotation entry 3505 in the panel certificates modulo 47. -/
noncomputable def e47x3505 : Entry := ⟨((-90,603,-354),(-570,-270,-315),(405,-246,-522)),0,6,43⟩
/-- Rotation entry 3506 in the panel certificates modulo 47. -/
noncomputable def e47x3506 : Entry := ⟨((-455,-460,-280),(-520,280,385),(-140,455,-520)),4,0,22⟩
/-- Rotation entry 3507 in the panel certificates modulo 47. -/
noncomputable def e47x3507 : Entry := ⟨((-295,400,-500),(-400,-545,-200),(500,-200,-455)),4,0,28⟩
/-- Rotation entry 3508 in the panel certificates modulo 47. -/
noncomputable def e47x3508 : Entry := ⟨((-335,-220,-580),(-620,140,305),(-20,-655,260)),4,0,35⟩
/-- Rotation entry 3509 in the panel certificates modulo 47. -/
noncomputable def e47x3509 : Entry := ⟨((80,-545,-440),(665,-80,220),(-220,-440,505)),4,0,38⟩
/-- Rotation entry 3510 in the panel certificates modulo 47. -/
noncomputable def e47x3510 : Entry := ⟨((-200,545,-400),(-500,-400,-295),(455,-200,-500)),4,0,39⟩
/-- Rotation entry 3511 in the panel certificates modulo 47. -/
noncomputable def e47x3511 : Entry := ⟨((580,335,-220),(260,-20,655),(305,-620,-140)),4,0,42⟩
/-- Rotation entry 3512 in the panel certificates modulo 47. -/
noncomputable def e47x3512 : Entry := ⟨((500,-455,-200),(400,200,545),(295,500,-400)),4,0,45⟩
/-- Rotation entry 3513 in the panel certificates modulo 47. -/
noncomputable def e47x3513 : Entry := ⟨((140,-620,-305),(655,20,260),(220,335,-580)),4,0,46⟩
/-- Rotation entry 3514 in the panel certificates modulo 47. -/
noncomputable def e47x3514 : Entry := ⟨((545,-440,-80),(-80,-220,665),(-440,-505,-220)),4,0,47⟩
/-- Rotation entry 3515 in the panel certificates modulo 47. -/
noncomputable def e47x3515 : Entry := ⟨((-570,315,-270),(405,522,-246),(90,-354,-603)),0,6,42⟩
/-- Rotation entry 3516 in the panel certificates modulo 47. -/
noncomputable def e47x3516 : Entry := ⟨((-315,126,-618),(-630,-30,315),(30,693,126)),0,6,46⟩
/-- Rotation entry 3517 in the panel certificates modulo 47. -/
noncomputable def e47x3517 : Entry := ⟨((570,-414,27),(270,405,510),(315,402,-486)),0,6,17⟩
/-- Rotation entry 3518 in the panel certificates modulo 47. -/
noncomputable def e47x3518 : Entry := ⟨((-470,-517,-94),(-235,94,658),(470,-470,235)),4,6,0⟩
/-- Rotation entry 3519 in the panel certificates modulo 47. -/
noncomputable def e47x3519 : Entry := ⟨((-235,-658,94),(-470,235,470),(470,-94,517)),2,6,0⟩
/-- Rotation entry 3520 in the panel certificates modulo 47. -/
noncomputable def e47x3520 : Entry := ⟨((570,-90,-405),(405,270,510),(-90,645,-270)),0,0,3⟩
/-- Rotation entry 3521 in the panel certificates modulo 47. -/
noncomputable def e47x3521 : Entry := ⟨((-270,90,-645),(-405,-570,90),(510,-405,-270)),0,0,12⟩
/-- Rotation entry 3522 in the panel certificates modulo 47. -/
noncomputable def e47x3522 : Entry := ⟨((315,630,30),(-570,270,315),(-270,165,-630)),0,0,38⟩
/-- Rotation entry 3523 in the panel certificates modulo 47. -/
noncomputable def e47x3523 : Entry := ⟨((270,165,-630),(315,-630,-30),(570,270,315)),0,0,43⟩
/-- Rotation entry 3524 in the panel certificates modulo 47. -/
noncomputable def e47x3524 : Entry := ⟨((-655,-220,-140),(-20,-335,620),(-260,580,305)),2,0,11⟩
/-- Rotation entry 3525 in the panel certificates modulo 47. -/
noncomputable def e47x3525 : Entry := ⟨((200,500,-455),(545,-400,-200),(400,295,500)),2,0,30⟩
/-- Rotation entry 3526 in the panel certificates modulo 47. -/
noncomputable def e47x3526 : Entry := ⟨((-20,655,260),(-620,-140,305),(-335,220,-580)),2,0,44⟩
/-- Rotation entry 3527 in the panel certificates modulo 47. -/
noncomputable def e47x3527 : Entry := ⟨((-655,260,-20),(-220,-580,-335),(140,305,-620)),2,0,45⟩
/-- Rotation entry 3528 in the panel certificates modulo 47. -/
noncomputable def e47x3528 : Entry := ⟨((-666,-165,-162),(-90,-270,645),(213,-630,-234)),0,3,21⟩
/-- Rotation entry 3529 in the panel certificates modulo 47. -/
noncomputable def e47x3529 : Entry := ⟨((165,-630,-270),(594,270,-267),(-342,165,-594)),0,3,28⟩
/-- Rotation entry 3530 in the panel certificates modulo 47. -/
noncomputable def e47x3530 : Entry := ⟨((315,270,-570),(402,405,414),(486,-510,27)),0,3,35⟩
/-- Rotation entry 3531 in the panel certificates modulo 47. -/
noncomputable def e47x3531 : Entry := ⟨((305,140,-620),(260,-655,-20),(580,220,335)),2,0,38⟩
/-- Rotation entry 3532 in the panel certificates modulo 47. -/
noncomputable def e47x3532 : Entry := ⟨((-505,-440,-220),(-220,-80,665),(-440,545,-80)),3,0,30⟩
/-- Rotation entry 3533 in the panel certificates modulo 47. -/
noncomputable def e47x3533 : Entry := ⟨((335,580,-220),(-20,260,655),(-620,305,-140)),3,0,31⟩
/-- Rotation entry 3534 in the panel certificates modulo 47. -/
noncomputable def e47x3534 : Entry := ⟨((-545,-400,-200),(400,-295,-500),(-200,500,-455)),3,0,35⟩
/-- Rotation entry 3535 in the panel certificates modulo 47. -/
noncomputable def e47x3535 : Entry := ⟨((-620,140,-305),(-335,-220,580),(-20,-655,-260)),3,0,37⟩
/-- Rotation entry 3536 in the panel certificates modulo 47. -/
noncomputable def e47x3536 : Entry := ⟨((545,-200,-400),(-400,-500,-295),(-200,455,-500)),3,0,40⟩
/-- Rotation entry 3537 in the panel certificates modulo 47. -/
noncomputable def e47x3537 : Entry := ⟨((-545,80,-440),(-80,665,220),(-440,-220,505)),3,0,45⟩
/-- Rotation entry 3538 in the panel certificates modulo 47. -/
noncomputable def e47x3538 : Entry := ⟨((-693,30,-126),(-30,630,315),(126,315,-618)),0,3,30⟩
/-- Rotation entry 3539 in the panel certificates modulo 47. -/
noncomputable def e47x3539 : Entry := ⟨((315,-570,-270),(522,405,-246),(-354,90,-603)),0,3,31⟩
/-- Rotation entry 3540 in the panel certificates modulo 47. -/
noncomputable def e47x3540 : Entry := ⟨((-20,295,-640),(680,-160,-95),(185,620,280)),2,0,7⟩
/-- Rotation entry 3541 in the panel certificates modulo 47. -/
noncomputable def e47x3541 : Entry := ⟨((-400,25,-580),(-80,-700,25),(-575,80,400)),3,0,7⟩
/-- Rotation entry 3542 in the panel certificates modulo 47. -/
noncomputable def e47x3542 : Entry := ⟨((-385,520,-280),(520,140,-455),(-280,-455,-460)),3,0,12⟩
/-- Rotation entry 3543 in the panel certificates modulo 47. -/
noncomputable def e47x3543 : Entry := ⟨((-680,20,-185),(-95,-640,280),(160,-295,-620)),3,0,39⟩
/-- Rotation entry 3544 in the panel certificates modulo 47. -/
noncomputable def e47x3544 : Entry := ⟨((520,-385,-280),(140,520,-455),(-455,-280,-460)),4,0,7⟩
/-- Rotation entry 3545 in the panel certificates modulo 47. -/
noncomputable def e47x3545 : Entry := ⟨((25,-400,-580),(-700,-80,25),(80,-575,400)),4,0,12⟩
/-- Rotation entry 3546 in the panel certificates modulo 47. -/
noncomputable def e47x3546 : Entry := ⟨((20,-680,-185),(-640,-95,280),(-295,160,-620)),4,0,40⟩
/-- Rotation entry 3547 in the panel certificates modulo 47. -/
noncomputable def e47x3547 : Entry := ⟨((165,-630,-270),(342,-165,594),(-594,-270,267)),0,3,28⟩
/-- Rotation entry 3548 in the panel certificates modulo 47. -/
noncomputable def e47x3548 : Entry := ⟨((-315,-630,-30),(-618,315,-126),(126,-30,-693)),0,3,38⟩
/-- Rotation entry 3549 in the panel certificates modulo 47. -/
noncomputable def e47x3549 : Entry := ⟨((-315,30,-630),(294,630,-117),(-558,315,294)),0,3,39⟩
/-- Rotation entry 3550 in the panel certificates modulo 47. -/
noncomputable def e47x3550 : Entry := ⟨((-630,165,-270),(-165,342,594),(-270,-594,267)),0,6,35⟩
/-- Rotation entry 3551 in the panel certificates modulo 47. -/
noncomputable def e47x3551 : Entry := ⟨((-405,522,-246),(570,315,-270),(-90,-354,-603)),0,6,39⟩
/-- Rotation entry 3552 in the panel certificates modulo 47. -/
noncomputable def e47x3552 : Entry := ⟨((-630,-315,-30),(315,-618,-126),(-30,126,-693)),0,6,45⟩
/-- Rotation entry 3553 in the panel certificates modulo 47. -/
noncomputable def e47x3553 : Entry := ⟨((680,95,-160),(-185,280,-620),(-20,640,295)),1,0,6⟩
/-- Rotation entry 3554 in the panel certificates modulo 47. -/
noncomputable def e47x3554 : Entry := ⟨((630,-270,165),(-165,-594,-342),(-270,-267,594)),0,5,40⟩
/-- Rotation entry 3555 in the panel certificates modulo 47. -/
noncomputable def e47x3555 : Entry := ⟨((620,280,-185),(-160,-95,-680),(295,-640,20)),4,0,11⟩
/-- Rotation entry 3556 in the panel certificates modulo 47. -/
noncomputable def e47x3556 : Entry := ⟨((280,185,620),(-640,-20,295),(95,-680,160)),4,0,14⟩
/-- Rotation entry 3557 in the panel certificates modulo 47. -/
noncomputable def e47x3557 : Entry := ⟨((440,220,505),(-545,80,440),(80,-665,220)),4,0,27⟩
/-- Rotation entry 3558 in the panel certificates modulo 47. -/
noncomputable def e47x3558 : Entry := ⟨((335,220,580),(-620,140,305),(-20,-655,260)),4,0,35⟩
/-- Rotation entry 3559 in the panel certificates modulo 47. -/
noncomputable def e47x3559 : Entry := ⟨((510,-270,405),(162,-459,-510),(459,462,-270)),0,1,11⟩
/-- Rotation entry 3560 in the panel certificates modulo 47. -/
noncomputable def e47x3560 : Entry := ⟨((162,-234,645),(-666,-213,90),(165,-630,-270)),0,1,28⟩
/-- Rotation entry 3561 in the panel certificates modulo 47. -/
noncomputable def e47x3561 : Entry := ⟨((570,-315,-270),(-27,-486,510),(414,402,405)),0,1,32⟩
/-- Rotation entry 3562 in the panel certificates modulo 47. -/
noncomputable def e47x3562 : Entry := ⟨((354,-603,-90),(-315,-270,570),(522,246,405)),0,1,35⟩
/-- Rotation entry 3563 in the panel certificates modulo 47. -/
noncomputable def e47x3563 : Entry := ⟨((618,-126,-315),(126,693,-30),(315,-30,630)),0,1,39⟩
/-- Rotation entry 3564 in the panel certificates modulo 47. -/
noncomputable def e47x3564 : Entry := ⟨((-246,-405,522),(270,-570,-315),(603,90,354)),0,2,27⟩
/-- Rotation entry 3565 in the panel certificates modulo 47. -/
noncomputable def e47x3565 : Entry := ⟨((693,30,-126),(-30,-630,-315),(126,-315,618)),0,2,35⟩
/-- Rotation entry 3566 in the panel certificates modulo 47. -/
noncomputable def e47x3566 : Entry := ⟨((570,-171,-378),(90,678,-171),(405,90,570)),0,5,10⟩
/-- Rotation entry 3567 in the panel certificates modulo 47. -/
noncomputable def e47x3567 : Entry := ⟨((-80,-665,220),(-172,-196,-655),(679,-128,-140)),1,1,26⟩
/-- Rotation entry 3568 in the panel certificates modulo 47. -/
noncomputable def e47x3568 : Entry := ⟨((545,80,440),(-200,664,127),(-400,-223,536)),1,5,26⟩
/-- Rotation entry 3569 in the panel certificates modulo 47. -/
noncomputable def e47x3569 : Entry := ⟨((620,-295,-160),(-335,-524,-332),(-20,-368,601)),1,5,28⟩
/-- Rotation entry 3570 in the panel certificates modulo 47. -/
noncomputable def e47x3570 : Entry := ⟨((608,25,-356),(-220,580,-335),(281,400,508)),4,2,26⟩
/-- Rotation entry 3571 in the panel certificates modulo 47. -/
noncomputable def e47x3571 : Entry := ⟨((90,270,645),(-213,630,-234),(666,165,-162)),0,2,2⟩
/-- Rotation entry 3572 in the panel certificates modulo 47. -/
noncomputable def e47x3572 : Entry := ⟨((270,594,267),(165,-342,594),(630,-165,-270)),0,5,37⟩
/-- Rotation entry 3573 in the panel certificates modulo 47. -/
noncomputable def e47x3573 : Entry := ⟨((270,90,-645),(-165,-666,-162),(630,-213,234)),0,6,9⟩
/-- Rotation entry 3574 in the panel certificates modulo 47. -/
noncomputable def e47x3574 : Entry := ⟨((-680,-20,-185),(-160,-295,620),(95,-640,-280)),1,0,32⟩
/-- Rotation entry 3575 in the panel certificates modulo 47. -/
noncomputable def e47x3575 : Entry := ⟨((-220,505,-440),(665,220,-80),(-80,440,545)),4,0,32⟩
/-- Rotation entry 3576 in the panel certificates modulo 47. -/
noncomputable def e47x3576 : Entry := ⟨((-680,185,20),(160,620,-295),(-95,-280,-640)),4,0,43⟩
/-- Rotation entry 3577 in the panel certificates modulo 47. -/
noncomputable def e47x3577 : Entry := ⟨((27,414,570),(510,-405,270),(-486,-402,315)),0,4,1⟩
/-- Rotation entry 3578 in the panel certificates modulo 47. -/
noncomputable def e47x3578 : Entry := ⟨((-575,-80,400),(400,25,580),(80,-700,-25)),1,0,21⟩
/-- Rotation entry 3579 in the panel certificates modulo 47. -/
noncomputable def e47x3579 : Entry := ⟨((-680,-160,95),(185,-620,280),(20,295,640)),4,0,21⟩
/-- Rotation entry 3580 in the panel certificates modulo 47. -/
noncomputable def e47x3580 : Entry := ⟨((-294,-117,630),(-558,-294,-315),(-315,630,-30)),0,1,29⟩
/-- Rotation entry 3581 in the panel certificates modulo 47. -/
noncomputable def e47x3581 : Entry := ⟨((-594,-342,165),(270,-165,630),(-267,594,270)),0,1,38⟩
/-- Rotation entry 3582 in the panel certificates modulo 47. -/
noncomputable def e47x3582 : Entry := ⟨((-315,630,30),(558,294,-315),(294,117,630)),0,1,43⟩
/-- Rotation entry 3583 in the panel certificates modulo 47. -/
noncomputable def e47x3583 : Entry := ⟨((200,500,455),(196,-497,460),(-647,4,280)),1,1,44⟩
/-- Rotation entry 3584 in the panel certificates modulo 47. -/
noncomputable def e47x3584 : Entry := ⟨((0,-705,0),(423,0,-564),(-564,0,-423)),0,3,0⟩
/-- Rotation entry 3585 in the panel certificates modulo 47. -/
noncomputable def e47x3585 : Entry := ⟨((-520,-385,-280),(-140,520,-455),(-455,280,460)),1,0,2⟩
/-- Rotation entry 3586 in the panel certificates modulo 47. -/
noncomputable def e47x3586 : Entry := ⟨((-575,400,-80),(80,-25,-700),(-400,-580,-25)),1,0,3⟩
/-- Rotation entry 3587 in the panel certificates modulo 47. -/
noncomputable def e47x3587 : Entry := ⟨((-270,405,-510),(462,-270,-459),(-459,-510,-162)),0,2,19⟩
/-- Rotation entry 3588 in the panel certificates modulo 47. -/
noncomputable def e47x3588 : Entry := ⟨((-594,165,-342),(267,-270,-594),(270,630,-165)),0,2,32⟩
/-- Rotation entry 3589 in the panel certificates modulo 47. -/
noncomputable def e47x3589 : Entry := ⟨((-655,20,260),(-92,640,-281),(244,295,592)),1,2,47⟩
/-- Rotation entry 3590 in the panel certificates modulo 47. -/
noncomputable def e47x3590 : Entry := ⟨((-20,-680,-185),(-295,-160,620),(-640,95,-280)),1,0,41⟩
/-- Rotation entry 3591 in the panel certificates modulo 47. -/
noncomputable def e47x3591 : Entry := ⟨((400,-200,-545),(295,-500,400),(-500,-455,-200)),1,0,48⟩
/-- Rotation entry 3592 in the panel certificates modulo 47. -/
noncomputable def e47x3592 : Entry := ⟨((-20,-620,-335),(-260,-305,580),(-655,140,-220)),1,0,12⟩
/-- Rotation entry 3593 in the panel certificates modulo 47. -/
noncomputable def e47x3593 : Entry := ⟨((-460,-280,455),(280,385,520),(-455,520,-140)),1,0,18⟩
/-- Rotation entry 3594 in the panel certificates modulo 47. -/
noncomputable def e47x3594 : Entry := ⟨((-185,-620,280),(680,-160,95),(-20,295,640)),1,0,24⟩
/-- Rotation entry 3595 in the panel certificates modulo 47. -/
noncomputable def e47x3595 : Entry := ⟨((-620,-305,-140),(20,260,-655),(-335,580,220)),1,0,40⟩
/-- Rotation entry 3596 in the panel certificates modulo 47. -/
noncomputable def e47x3596 : Entry := ⟨((-27,-486,510),(570,-315,-270),(-414,-402,-405)),0,1,32⟩
/-- Rotation entry 3597 in the panel certificates modulo 47. -/
noncomputable def e47x3597 : Entry := ⟨((-315,-570,270),(-402,414,405),(-486,27,-510)),0,1,40⟩
/-- Rotation entry 3598 in the panel certificates modulo 47. -/
noncomputable def e47x3598 : Entry := ⟨((-618,-126,315),(315,30,630),(-126,693,30)),0,4,32⟩
/-- Rotation entry 3599 in the panel certificates modulo 47. -/
noncomputable def e47x3599 : Entry := ⟨((-487,-400,-316),(160,295,-620),(-484,500,113)),1,2,32⟩
/-- Rotation entry 3600 in the panel certificates modulo 47. -/
noncomputable def e47x3600 : Entry := ⟨((-640,-295,20),(-95,160,-680),(-280,620,185)),1,0,13⟩
/-- Rotation entry 3601 in the panel certificates modulo 47. -/
noncomputable def e47x3601 : Entry := ⟨((-580,305,260),(335,620,20),(220,-140,655)),1,0,14⟩
/-- Rotation entry 3602 in the panel certificates modulo 47. -/
noncomputable def e47x3602 : Entry := ⟨((-603,270,246),(354,315,522),(-90,-570,405)),0,2,16⟩
/-- Rotation entry 3603 in the panel certificates modulo 47. -/
noncomputable def e47x3603 : Entry := ⟨((-666,-90,-213),(-165,-270,630),(-162,645,234)),0,2,26⟩
/-- Rotation entry 3604 in the panel certificates modulo 47. -/
noncomputable def e47x3604 : Entry := ⟨((-126,30,-693),(-315,-630,30),(-618,315,126)),0,2,36⟩
/-- Rotation entry 3605 in the panel certificates modulo 47. -/
noncomputable def e47x3605 : Entry := ⟨((-486,510,27),(402,405,-414),(315,270,570)),0,2,37⟩
/-- Rotation entry 3606 in the panel certificates modulo 47. -/
noncomputable def e47x3606 : Entry := ⟨((-594,-270,-267),(-342,165,594),(-165,630,-270)),0,2,46⟩
/-- Rotation entry 3607 in the panel certificates modulo 47. -/
noncomputable def e47x3607 : Entry := ⟨((-246,405,522),(-270,-570,315),(-603,90,-354)),0,2,48⟩
/-- Rotation entry 3608 in the panel certificates modulo 47. -/
noncomputable def e47x3608 : Entry := ⟨((-603,90,354),(-270,-570,-315),(-246,405,-522)),0,3,26⟩
/-- Rotation entry 3609 in the panel certificates modulo 47. -/
noncomputable def e47x3609 : Entry := ⟨((-315,630,-30),(-126,-30,693),(-618,-315,-126)),0,3,29⟩
/-- Rotation entry 3610 in the panel certificates modulo 47. -/
noncomputable def e47x3610 : Entry := ⟨((-486,510,-27),(315,270,-570),(402,405,414)),0,3,35⟩
/-- Rotation entry 3611 in the panel certificates modulo 47. -/
noncomputable def e47x3611 : Entry := ⟨((-162,645,-234),(666,90,-213),(165,270,630)),0,3,48⟩
/-- Rotation entry 3612 in the panel certificates modulo 47. -/
noncomputable def e47x3612 : Entry := ⟨((-315,294,-558),(630,117,-294),(30,630,315)),0,5,35⟩
/-- Rotation entry 3613 in the panel certificates modulo 47. -/
noncomputable def e47x3613 : Entry := ⟨((-570,270,-315),(-405,-246,522),(-90,-603,-354)),0,5,36⟩
/-- Rotation entry 3614 in the panel certificates modulo 47. -/
noncomputable def e47x3614 : Entry := ⟨((-641,280,88),(280,520,385),(-88,-385,584)),1,3,16⟩
/-- Rotation entry 3615 in the panel certificates modulo 47. -/
noncomputable def e47x3615 : Entry := ⟨((-689,140,-52),(-52,-455,-536),(140,520,-455)),4,2,7⟩
/-- Rotation entry 3616 in the panel certificates modulo 47. -/
noncomputable def e47x3616 : Entry := ⟨((-28,700,79),(704,25,28),(-25,-80,700)),4,3,16⟩
/-- Rotation entry 3617 in the panel certificates modulo 47. -/
noncomputable def e47x3617 : Entry := ⟨((-655,-20,-260),(244,-295,-592),(92,640,-281)),4,3,46⟩
/-- Rotation entry 3618 in the panel certificates modulo 47. -/
noncomputable def e47x3618 : Entry := ⟨((-94,-235,-658),(517,-470,94),(470,470,-235)),1,3,0⟩
/-- Rotation entry 3619 in the panel certificates modulo 47. -/
noncomputable def e47x3619 : Entry := ⟨((-20,-335,-620),(260,-580,305),(-655,-220,140)),1,0,5⟩
/-- Rotation entry 3620 in the panel certificates modulo 47. -/
noncomputable def e47x3620 : Entry := ⟨((-270,267,-594),(165,-594,-342),(-630,-270,165)),0,5,41⟩
/-- Rotation entry 3621 in the panel certificates modulo 47. -/
noncomputable def e47x3621 : Entry := ⟨((-620,-295,-160),(280,-640,95),(185,-20,-680)),4,0,25⟩
/-- Rotation entry 3622 in the panel certificates modulo 47. -/
noncomputable def e47x3622 : Entry := ⟨((-545,200,-400),(-400,-500,295),(-200,455,500)),4,0,34⟩
/-- Rotation entry 3623 in the panel certificates modulo 47. -/
noncomputable def e47x3623 : Entry := ⟨((-651,270,18),(270,645,90),(-18,-90,699)),0,3,11⟩
/-- Rotation entry 3624 in the panel certificates modulo 47. -/
noncomputable def e47x3624 : Entry := ⟨((-680,95,-160),(185,280,-620),(-20,-640,-295)),4,0,3⟩
/-- Rotation entry 3625 in the panel certificates modulo 47. -/
noncomputable def e47x3625 : Entry := ⟨((-280,385,520),(-455,-520,140),(-460,280,-455)),4,0,15⟩
/-- Rotation entry 3626 in the panel certificates modulo 47. -/
noncomputable def e47x3626 : Entry := ⟨((-295,400,-500),(-400,-545,-200),(-500,200,455)),4,0,28⟩
/-- Rotation entry 3627 in the panel certificates modulo 47. -/
noncomputable def e47x3627 : Entry := ⟨((-270,645,-90),(-18,90,699),(-651,-270,18)),0,3,4⟩
/-- Rotation entry 3628 in the panel certificates modulo 47. -/
noncomputable def e47x3628 : Entry := ⟨((-510,-270,-405),(162,459,-510),(-459,462,270)),0,4,4⟩
/-- Rotation entry 3629 in the panel certificates modulo 47. -/
noncomputable def e47x3629 : Entry := ⟨((-30,315,-630),(-126,618,315),(-693,-126,-30)),0,4,34⟩
/-- Rotation entry 3630 in the panel certificates modulo 47. -/
noncomputable def e47x3630 : Entry := ⟨((-270,-315,-570),(246,522,-405),(-603,354,90)),0,4,46⟩
/-- Rotation entry 3631 in the panel certificates modulo 47. -/
noncomputable def e47x3631 : Entry := ⟨((-405,510,-270),(270,459,462),(-510,-162,459)),0,5,7⟩
/-- Rotation entry 3632 in the panel certificates modulo 47. -/
noncomputable def e47x3632 : Entry := ⟨((-315,486,-402),(270,510,405),(-570,-27,414)),0,5,15⟩
/-- Rotation entry 3633 in the panel certificates modulo 47. -/
noncomputable def e47x3633 : Entry := ⟨((-196,460,-497),(647,280,4),(-200,455,500)),4,3,34⟩
/-- Rotation entry 3634 in the panel certificates modulo 47. -/
noncomputable def e47x3634 : Entry := ⟨((95,680,-160),(280,-185,-620),(640,-20,295)),1,0,19⟩
/-- Rotation entry 3635 in the panel certificates modulo 47. -/
noncomputable def e47x3635 : Entry := ⟨((-171,570,-378),(678,90,-171),(90,405,570)),0,2,13⟩
/-- Rotation entry 3636 in the panel certificates modulo 47. -/
noncomputable def e47x3636 : Entry := ⟨((-270,630,165),(-594,-165,-342),(-267,-270,594)),0,2,39⟩
/-- Rotation entry 3637 in the panel certificates modulo 47. -/
noncomputable def e47x3637 : Entry := ⟨((25,-80,700),(-28,-700,-79),(-704,25,28)),1,2,17⟩
/-- Rotation entry 3638 in the panel certificates modulo 47. -/
noncomputable def e47x3638 : Entry := ⟨((280,620,-185),(-95,-160,-680),(-640,295,20)),3,0,18⟩
/-- Rotation entry 3639 in the panel certificates modulo 47. -/
noncomputable def e47x3639 : Entry := ⟨((185,280,620),(-20,-640,295),(-680,95,160)),3,0,22⟩
/-- Rotation entry 3640 in the panel certificates modulo 47. -/
noncomputable def e47x3640 : Entry := ⟨((220,335,580),(140,-620,305),(-655,-20,260)),3,0,28⟩
/-- Rotation entry 3641 in the panel certificates modulo 47. -/
noncomputable def e47x3641 : Entry := ⟨((220,440,505),(80,-545,440),(-665,80,220)),3,0,36⟩
/-- Rotation entry 3642 in the panel certificates modulo 47. -/
noncomputable def e47x3642 : Entry := ⟨((-213,-90,666),(-234,-645,-162),(-630,270,-165)),0,2,40⟩
/-- Rotation entry 3643 in the panel certificates modulo 47. -/
noncomputable def e47x3643 : Entry := ⟨((-270,510,405),(-459,162,-510),(462,459,-270)),0,4,18⟩
/-- Rotation entry 3644 in the panel certificates modulo 47. -/
noncomputable def e47x3644 : Entry := ⟨((-603,354,-90),(-270,-315,570),(246,522,405)),0,4,28⟩
/-- Rotation entry 3645 in the panel certificates modulo 47. -/
noncomputable def e47x3645 : Entry := ⟨((-234,162,645),(-213,-666,90),(-630,165,-270)),0,4,35⟩
/-- Rotation entry 3646 in the panel certificates modulo 47. -/
noncomputable def e47x3646 : Entry := ⟨((-126,618,-315),(693,126,-30),(-30,315,630)),0,4,40⟩
/-- Rotation entry 3647 in the panel certificates modulo 47. -/
noncomputable def e47x3647 : Entry := ⟨((-315,570,-270),(-486,-27,510),(402,414,405)),0,4,41⟩
/-- Rotation entry 3648 in the panel certificates modulo 47. -/
noncomputable def e47x3648 : Entry := ⟨((-295,620,-160),(-524,-335,-332),(-368,-20,601)),1,2,35⟩
/-- Rotation entry 3649 in the panel certificates modulo 47. -/
noncomputable def e47x3649 : Entry := ⟨((88,505,484),(391,-440,388),(580,220,-335)),1,2,36⟩
/-- Rotation entry 3650 in the panel certificates modulo 47. -/
noncomputable def e47x3650 : Entry := ⟨((80,545,440),(664,-200,127),(-223,-400,536)),1,2,43⟩
/-- Rotation entry 3651 in the panel certificates modulo 47. -/
noncomputable def e47x3651 : Entry := ⟨((-400,295,500),(-556,-20,-433),(167,640,-244)),3,2,35⟩
/-- Rotation entry 3652 in the panel certificates modulo 47. -/
noncomputable def e47x3652 : Entry := ⟨((-30,630,315),(-630,-165,270),(-315,270,-570)),0,0,30⟩
/-- Rotation entry 3653 in the panel certificates modulo 47. -/
noncomputable def e47x3653 : Entry := ⟨((594,270,267),(-342,165,594),(-165,630,-270)),0,2,46⟩
/-- Rotation entry 3654 in the panel certificates modulo 47. -/
noncomputable def e47x3654 : Entry := ⟨((-90,270,645),(-213,-630,234),(666,-165,162)),0,3,7⟩
/-- Rotation entry 3655 in the panel certificates modulo 47. -/
noncomputable def e47x3655 : Entry := ⟨((405,510,270),(414,-27,-570),(402,-486,315)),0,4,21⟩
/-- Rotation entry 3656 in the panel certificates modulo 47. -/
noncomputable def e47x3656 : Entry := ⟨((-80,-575,400),(25,400,580),(-700,80,-25)),1,0,9⟩
/-- Rotation entry 3657 in the panel certificates modulo 47. -/
noncomputable def e47x3657 : Entry := ⟨((-160,-680,95),(-620,185,280),(295,20,640)),3,0,9⟩
/-- Rotation entry 3658 in the panel certificates modulo 47. -/
noncomputable def e47x3658 : Entry := ⟨((-315,-630,-30),(-294,117,630),(558,-294,315)),0,4,38⟩
/-- Rotation entry 3659 in the panel certificates modulo 47. -/
noncomputable def e47x3659 : Entry := ⟨((-117,-294,630),(-294,-558,-315),(630,-315,-30)),0,4,48⟩
/-- Rotation entry 3660 in the panel certificates modulo 47. -/
noncomputable def e47x3660 : Entry := ⟨((500,200,455),(-497,196,460),(4,-647,280)),1,4,25⟩
/-- Rotation entry 3661 in the panel certificates modulo 47. -/
noncomputable def e47x3661 : Entry := ⟨((505,-220,-440),(220,665,-80),(440,-80,545)),3,0,41⟩
/-- Rotation entry 3662 in the panel certificates modulo 47. -/
noncomputable def e47x3662 : Entry := ⟨((-459,-462,-270),(-510,270,405),(162,-459,510)),0,1,5⟩
/-- Rotation entry 3663 in the panel certificates modulo 47. -/
noncomputable def e47x3663 : Entry := ⟨((-630,-165,270),(-234,-162,-645),(213,-666,90)),0,1,30⟩
/-- Rotation entry 3664 in the panel certificates modulo 47. -/
noncomputable def e47x3664 : Entry := ⟨((-315,-270,-570),(522,246,-405),(354,-603,90)),0,1,37⟩
/-- Rotation entry 3665 in the panel certificates modulo 47. -/
noncomputable def e47x3665 : Entry := ⟨((162,-165,666),(-234,630,213),(-645,-270,90)),0,2,20⟩
/-- Rotation entry 3666 in the panel certificates modulo 47. -/
noncomputable def e47x3666 : Entry := ⟨((-295,-640,20),(160,-95,-680),(620,-280,185)),1,0,10⟩
/-- Rotation entry 3667 in the panel certificates modulo 47. -/
noncomputable def e47x3667 : Entry := ⟨((270,-570,-315),(-246,-405,522),(-603,-90,-354)),0,2,27⟩
/-- Rotation entry 3668 in the panel certificates modulo 47. -/
noncomputable def e47x3668 : Entry := ⟨((294,-315,-558),(117,630,-294),(630,30,315)),0,2,28⟩
/-- Rotation entry 3669 in the panel certificates modulo 47. -/
noncomputable def e47x3669 : Entry := ⟨((-27,-510,-486),(-570,-270,315),(414,-405,402)),0,2,29⟩
/-- Rotation entry 3670 in the panel certificates modulo 47. -/
noncomputable def e47x3670 : Entry := ⟨((-270,-570,315),(-246,405,522),(603,-90,354)),0,2,48⟩
/-- Rotation entry 3671 in the panel certificates modulo 47. -/
noncomputable def e47x3671 : Entry := ⟨((270,-603,246),(315,354,522),(-570,-90,405)),0,5,23⟩
/-- Rotation entry 3672 in the panel certificates modulo 47. -/
noncomputable def e47x3672 : Entry := ⟨((30,-126,-693),(-630,-315,30),(315,-618,126)),0,5,27⟩
/-- Rotation entry 3673 in the panel certificates modulo 47. -/
noncomputable def e47x3673 : Entry := ⟨((405,-246,522),(-570,-270,315),(90,-603,-354)),0,5,29⟩
/-- Rotation entry 3674 in the panel certificates modulo 47. -/
noncomputable def e47x3674 : Entry := ⟨((-270,-594,-267),(165,-342,594),(630,-165,-270)),0,5,37⟩
/-- Rotation entry 3675 in the panel certificates modulo 47. -/
noncomputable def e47x3675 : Entry := ⟨((-90,-666,-213),(-270,-165,630),(645,-162,234)),0,5,43⟩
/-- Rotation entry 3676 in the panel certificates modulo 47. -/
noncomputable def e47x3676 : Entry := ⟨((510,-486,27),(405,402,-414),(270,315,570)),0,5,46⟩
/-- Rotation entry 3677 in the panel certificates modulo 47. -/
noncomputable def e47x3677 : Entry := ⟨((270,-510,405),(-570,27,414),(315,486,402)),0,6,20⟩
/-- Rotation entry 3678 in the panel certificates modulo 47. -/
noncomputable def e47x3678 : Entry := ⟨((510,-486,-27),(270,315,-570),(405,402,414)),0,6,28⟩
/-- Rotation entry 3679 in the panel certificates modulo 47. -/
noncomputable def e47x3679 : Entry := ⟨((90,-603,354),(-570,-270,-315),(405,-246,-522)),0,6,43⟩
/-- Rotation entry 3680 in the panel certificates modulo 47. -/
noncomputable def e47x3680 : Entry := ⟨((280,-641,88),(520,280,385),(-385,-88,584)),1,6,23⟩
/-- Rotation entry 3681 in the panel certificates modulo 47. -/
noncomputable def e47x3681 : Entry := ⟨((385,-520,280),(584,385,-88),(-88,280,641)),3,2,12⟩
/-- Rotation entry 3682 in the panel certificates modulo 47. -/
noncomputable def e47x3682 : Entry := ⟨((140,-689,-52),(-455,-52,-536),(520,140,-455)),3,5,12⟩
/-- Rotation entry 3683 in the panel certificates modulo 47. -/
noncomputable def e47x3683 : Entry := ⟨((700,-28,79),(25,704,28),(-80,-25,700)),3,6,23⟩
/-- Rotation entry 3684 in the panel certificates modulo 47. -/
noncomputable def e47x3684 : Entry := ⟨((200,-545,-400),(-500,-400,295),(455,-200,500)),3,0,33⟩
/-- Rotation entry 3685 in the panel certificates modulo 47. -/
noncomputable def e47x3685 : Entry := ⟨((220,-505,-440),(-80,440,-545),(-665,-220,-80)),3,0,42⟩
/-- Rotation entry 3686 in the panel certificates modulo 47. -/
noncomputable def e47x3686 : Entry := ⟨((267,-270,-594),(-594,165,-342),(-270,-630,165)),0,2,32⟩
/-- Rotation entry 3687 in the panel certificates modulo 47. -/
noncomputable def e47x3687 : Entry := ⟨((-235,-94,-658),(-470,517,94),(470,470,-235)),1,6,0⟩
/-- Rotation entry 3688 in the panel certificates modulo 47. -/
noncomputable def e47x3688 : Entry := ⟨((-335,-20,-620),(-580,260,305),(-220,-655,140)),1,0,20⟩
/-- Rotation entry 3689 in the panel certificates modulo 47. -/
noncomputable def e47x3689 : Entry := ⟨((459,-510,162),(-462,-270,459),(270,405,510)),0,2,17⟩
/-- Rotation entry 3690 in the panel certificates modulo 47. -/
noncomputable def e47x3690 : Entry := ⟨((270,-651,18),(645,270,90),(-90,-18,699)),0,6,18⟩
/-- Rotation entry 3691 in the panel certificates modulo 47. -/
noncomputable def e47x3691 : Entry := ⟨((400,-575,-80),(-25,80,-700),(-580,-400,-25)),1,0,17⟩
/-- Rotation entry 3692 in the panel certificates modulo 47. -/
noncomputable def e47x3692 : Entry := ⟨((385,-280,520),(-520,-455,140),(280,-460,-455)),3,0,4⟩
/-- Rotation entry 3693 in the panel certificates modulo 47. -/
noncomputable def e47x3693 : Entry := ⟨((95,-680,-160),(280,185,-620),(-640,-20,-295)),3,0,17⟩
/-- Rotation entry 3694 in the panel certificates modulo 47. -/
noncomputable def e47x3694 : Entry := ⟨((-545,-400,-200),(400,-295,-500),(200,-500,455)),3,0,35⟩
/-- Rotation entry 3695 in the panel certificates modulo 47. -/
noncomputable def e47x3695 : Entry := ⟨((80,-545,440),(220,440,505),(665,-80,-220)),3,0,36⟩
/-- Rotation entry 3696 in the panel certificates modulo 47. -/
noncomputable def e47x3696 : Entry := ⟨((315,-30,-630),(618,-126,315),(-126,-693,-30)),0,1,33⟩
/-- Rotation entry 3697 in the panel certificates modulo 47. -/
noncomputable def e47x3697 : Entry := ⟨((486,-315,-402),(510,270,405),(-27,-570,414)),0,2,4⟩
/-- Rotation entry 3698 in the panel certificates modulo 47. -/
noncomputable def e47x3698 : Entry := ⟨((510,-405,-270),(459,270,462),(-162,-510,459)),0,2,12⟩
/-- Rotation entry 3699 in the panel certificates modulo 47. -/
noncomputable def e47x3699 : Entry := ⟨((270,-405,510),(462,-270,-459),(-459,-510,-162)),0,2,19⟩
/-- Rotation entry 3700 in the panel certificates modulo 47. -/
noncomputable def e47x3700 : Entry := ⟨((645,-270,-90),(90,-18,699),(-270,-651,18)),0,6,15⟩
/-- Rotation entry 3701 in the panel certificates modulo 47. -/
noncomputable def e47x3701 : Entry := ⟨((460,-196,-497),(280,647,4),(455,-200,500)),3,6,33⟩
/-- Rotation entry 3702 in the panel certificates modulo 47. -/
noncomputable def e47x3702 : Entry := ⟨((-385,-520,-280),(520,-140,-455),(280,-455,460)),1,0,8⟩
/-- Rotation entry 3703 in the panel certificates modulo 47. -/
noncomputable def e47x3703 : Entry := ⟨((-414,-570,-27),(-402,315,-486),(405,-270,-510)),0,2,6⟩
/-- Rotation entry 3704 in the panel certificates modulo 47. -/
noncomputable def e47x3704 : Entry := ⟨((270,-645,-90),(-18,90,-699),(-651,-270,-18)),0,2,10⟩
/-- Rotation entry 3705 in the panel certificates modulo 47. -/
noncomputable def e47x3705 : Entry := ⟨((354,-90,-603),(-315,570,-270),(-522,-405,-246)),0,2,41⟩
/-- Rotation entry 3706 in the panel certificates modulo 47. -/
noncomputable def e47x3706 : Entry := ⟨((234,-645,162),(-213,90,666),(630,270,165)),0,2,31⟩
/-- Rotation entry 3707 in the panel certificates modulo 47. -/
noncomputable def e47x3707 : Entry := ⟨((-200,400,-545),(-500,295,400),(-455,-500,-200)),1,0,29⟩
/-- Rotation entry 3708 in the panel certificates modulo 47. -/
noncomputable def e47x3708 : Entry := ⟨((-620,-185,280),(-160,680,95),(295,-20,640)),1,0,1⟩
/-- Rotation entry 3709 in the panel certificates modulo 47. -/
noncomputable def e47x3709 : Entry := ⟨((-280,-460,455),(385,280,520),(520,-455,-140)),1,0,11⟩
/-- Rotation entry 3710 in the panel certificates modulo 47. -/
noncomputable def e47x3710 : Entry := ⟨((-305,-620,-140),(260,20,-655),(580,-335,220)),1,0,39⟩
/-- Rotation entry 3711 in the panel certificates modulo 47. -/
noncomputable def e47x3711 : Entry := ⟨((-126,-618,315),(30,315,630),(693,-126,30)),0,1,41⟩
/-- Rotation entry 3712 in the panel certificates modulo 47. -/
noncomputable def e47x3712 : Entry := ⟨((-570,-315,270),(414,-402,405),(27,-486,-510)),0,4,39⟩
/-- Rotation entry 3713 in the panel certificates modulo 47. -/
noncomputable def e47x3713 : Entry := ⟨((-486,-27,510),(-315,570,-270),(-402,-414,-405)),0,4,41⟩
/-- Rotation entry 3714 in the panel certificates modulo 47. -/
noncomputable def e47x3714 : Entry := ⟨((405,-270,-510),(-270,462,-459),(-510,-459,-162)),0,5,6⟩
/-- Rotation entry 3715 in the panel certificates modulo 47. -/
noncomputable def e47x3715 : Entry := ⟨((-20,-680,-185),(148,-185,664),(689,20,-148)),1,2,41⟩
/-- Rotation entry 3716 in the panel certificates modulo 47. -/
noncomputable def e47x3716 : Entry := ⟨((80,575,400),(25,400,-580),(700,-80,-25)),2,0,8⟩
/-- Rotation entry 3717 in the panel certificates modulo 47. -/
noncomputable def e47x3717 : Entry := ⟨((260,-580,305),(-20,-335,-620),(655,220,-140)),1,0,5⟩
/-- Rotation entry 3718 in the panel certificates modulo 47. -/
noncomputable def e47x3718 : Entry := ⟨((-580,260,305),(-335,-20,-620),(220,655,-140)),1,0,20⟩
/-- Rotation entry 3719 in the panel certificates modulo 47. -/
noncomputable def e47x3719 : Entry := ⟨((94,517,470),(-235,470,-470),(658,94,-235)),2,1,0⟩
/-- Rotation entry 3720 in the panel certificates modulo 47. -/
noncomputable def e47x3720 : Entry := ⟨((-235,-470,470),(-658,94,-235),(-94,517,470)),3,4,0⟩
/-- Rotation entry 3721 in the panel certificates modulo 47. -/
noncomputable def e47x3721 : Entry := ⟨((-470,-235,470),(94,-658,-235),(517,-94,470)),4,1,0⟩
/-- Rotation entry 3722 in the panel certificates modulo 47. -/
noncomputable def e47x3722 : Entry := ⟨((522,-405,-246),(315,570,-270),(-354,-90,-603)),0,3,40⟩
end Sun273568.Panels
