/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Panels

/-! # Panel Moves79 -/

@[expose] public section

namespace Sun273568.Panels


/-- The ds79 data for the panel moves79 construction. -/
def ds79 : List Vec :=
  [(1, 75, 46), (1, 37, 17), (1, 62, 37), (1, 46, 4), (1, 33, 75), (1, 17, 42), (1, 42, 62), (1,
    4, 33), (1, 47, 70), (1, 59, 51), (1, 28, 59), (1, 70, 32), (1, 9, 47), (1, 51, 20), (1, 20,
    28), (1, 32, 9), (1, 67, 48), (1, 65, 44), (1, 35, 65), (1, 48, 12), (1, 31, 67), (1, 44,
    14), (1, 14, 35), (1, 12, 31), (1, 14, 44), (1, 12, 48), (1, 31, 12), (1, 44, 65), (1, 35,
    14), (1, 48, 67), (1, 67, 31), (1, 65, 35), (1, 20, 51), (1, 32, 70), (1, 9, 32), (1, 51,
    59), (1, 28, 20), (1, 70, 47), (1, 47, 9), (1, 59, 28), (1, 42, 17), (1, 4, 46), (1, 33, 4),
    (1, 17, 37), (1, 62, 42), (1, 46, 75), (1, 75, 33), (1, 37, 62), (1, 23, 55), (1, 55, 56),
    (1, 24, 23), (1, 56, 24), (1, 24, 56), (1, 56, 55), (1, 23, 24), (1, 55, 23), (1, 43, 58),
    (1, 11, 73), (1, 6, 11), (1, 58, 36), (1, 21, 43), (1, 73, 68), (1, 68, 6), (1, 36, 21), (1,
    36, 58), (1, 58, 43), (1, 21, 36), (1, 43, 21), (1, 15, 13), (1, 66, 64), (1, 15, 66), (1,
    13, 64), (1, 66, 15), (1, 64, 13), (1, 13, 15), (1, 64, 66), (1, 11, 6), (1, 6, 68), (1, 73,
    11), (1, 68, 73)]
/-- Rotation entry 0 in the panel certificates modulo 79. -/
noncomputable def e79x0 : Entry := ⟨((1185,0,0),(0,0,-1185),(0,1185,0)),0,0,0⟩
/-- Rotation entry 1 in the panel certificates modulo 79. -/
noncomputable def e79x1 : Entry := ⟨((0,0,-1185),(-1185,0,0),(0,-1185,0)),0,0,0⟩
/-- Rotation entry 2 in the panel certificates modulo 79. -/
noncomputable def e79x2 : Entry := ⟨((790,-395,790),(-395,790,790),(790,790,-395)),1,0,0⟩
/-- Rotation entry 3 in the panel certificates modulo 79. -/
noncomputable def e79x3 : Entry := ⟨((790,-790,-395),(395,790,-790),(790,395,790)),3,0,0⟩
/-- Rotation entry 4 in the panel certificates modulo 79. -/
noncomputable def e79x4 : Entry := ⟨((395,790,790),(-790,-395,790),(790,-790,395)),4,0,0⟩
/-- Rotation entry 5 in the panel certificates modulo 79. -/
noncomputable def e79x5 : Entry := ⟨((711,948,0),(-948,711,0),(0,0,1185)),0,1,0⟩
/-- Rotation entry 6 in the panel certificates modulo 79. -/
noncomputable def e79x6 : Entry := ⟨((711,0,948),(0,-1185,0),(948,0,-711)),0,2,0⟩
/-- Rotation entry 7 in the panel certificates modulo 79. -/
noncomputable def e79x7 : Entry := ⟨((948,711,0),(-711,948,0),(0,0,-1185)),0,4,0⟩
/-- Rotation entry 8 in the panel certificates modulo 79. -/
noncomputable def e79x8 : Entry := ⟨((1185,0,0),(0,-711,-948),(0,-948,711)),0,5,0⟩
/-- Rotation entry 9 in the panel certificates modulo 79. -/
noncomputable def e79x9 : Entry := ⟨((395,-790,790),(158,-790,-869),(1106,395,-158)),2,3,0⟩
/-- Rotation entry 10 in the panel certificates modulo 79. -/
noncomputable def e79x10 : Entry := ⟨((395,1106,-158),(-790,395,790),(-790,158,-869)),2,6,0⟩
/-- Rotation entry 11 in the panel certificates modulo 79. -/
noncomputable def e79x11 : Entry := ⟨((790,-790,-395),(790,395,790),(395,790,-790)),3,0,0⟩
/-- Rotation entry 12 in the panel certificates modulo 79. -/
noncomputable def e79x12 : Entry := ⟨((0,-948,-711),(0,-711,948),(1185,0,0)),0,6,0⟩
/-- Rotation entry 13 in the panel certificates modulo 79. -/
noncomputable def e79x13 : Entry := ⟨((158,790,-869),(-1106,395,158),(395,790,790)),4,3,0⟩
/-- Rotation entry 14 in the panel certificates modulo 79. -/
noncomputable def e79x14 : Entry := ⟨((-395,790,-790),(-790,-790,-395),(790,-395,-790)),2,0,0⟩
/-- Rotation entry 15 in the panel certificates modulo 79. -/
noncomputable def e79x15 : Entry := ⟨((790,-790,395),(-790,-869,-158),(395,-158,-1106)),4,6,0⟩
/-- Rotation entry 16 in the panel certificates modulo 79. -/
noncomputable def e79x16 : Entry := ⟨((-1185,0,0),(0,0,-1185),(0,1185,0)),0,0,0⟩
/-- Rotation entry 17 in the panel certificates modulo 79. -/
noncomputable def e79x17 : Entry := ⟨((0,0,-1185),(1185,0,0),(0,-1185,0)),0,0,0⟩
/-- Rotation entry 18 in the panel certificates modulo 79. -/
noncomputable def e79x18 : Entry := ⟨((-395,790,790),(790,-395,790),(-790,-790,395)),1,0,0⟩
/-- Rotation entry 19 in the panel certificates modulo 79. -/
noncomputable def e79x19 : Entry := ⟨((-790,-790,-395),(-395,790,-790),(-790,395,790)),2,0,0⟩
/-- Rotation entry 20 in the panel certificates modulo 79. -/
noncomputable def e79x20 : Entry := ⟨((-790,-395,790),(395,790,790),(-790,790,-395)),4,0,0⟩
/-- Rotation entry 21 in the panel certificates modulo 79. -/
noncomputable def e79x21 : Entry := ⟨((-948,711,0),(711,948,0),(0,0,-1185)),0,1,0⟩
/-- Rotation entry 22 in the panel certificates modulo 79. -/
noncomputable def e79x22 : Entry := ⟨((-711,0,948),(0,-1185,0),(-948,0,-711)),0,3,0⟩
/-- Rotation entry 23 in the panel certificates modulo 79. -/
noncomputable def e79x23 : Entry := ⟨((-711,948,0),(948,711,0),(0,0,1185)),0,4,0⟩
/-- Rotation entry 24 in the panel certificates modulo 79. -/
noncomputable def e79x24 : Entry := ⟨((-1185,0,0),(0,-711,-948),(0,-948,711)),0,5,0⟩
/-- Rotation entry 25 in the panel certificates modulo 79. -/
noncomputable def e79x25 : Entry := ⟨((-395,-790,790),(-158,-790,-869),(-1106,395,-158)),3,2,0⟩
/-- Rotation entry 26 in the panel certificates modulo 79. -/
noncomputable def e79x26 : Entry := ⟨((-395,1106,-158),(790,395,790),(790,158,-869)),3,6,0⟩
/-- Rotation entry 27 in the panel certificates modulo 79. -/
noncomputable def e79x27 : Entry := ⟨((-790,-790,-395),(-790,395,790),(-395,790,-790)),2,0,0⟩
/-- Rotation entry 28 in the panel certificates modulo 79. -/
noncomputable def e79x28 : Entry := ⟨((0,-948,-711),(0,-711,948),(-1185,0,0)),0,6,0⟩
/-- Rotation entry 29 in the panel certificates modulo 79. -/
noncomputable def e79x29 : Entry := ⟨((-158,790,-869),(1106,395,158),(-395,790,790)),1,2,0⟩
/-- Rotation entry 30 in the panel certificates modulo 79. -/
noncomputable def e79x30 : Entry := ⟨((395,790,-790),(790,-790,-395),(-790,-395,-790)),3,0,0⟩
/-- Rotation entry 31 in the panel certificates modulo 79. -/
noncomputable def e79x31 : Entry := ⟨((-790,-790,395),(790,-869,-158),(-395,-158,-1106)),1,6,0⟩
/-- Rotation entry 32 in the panel certificates modulo 79. -/
noncomputable def e79x32 : Entry := ⟨((790,790,-395),(395,-790,-790),(-790,395,-790)),1,0,0⟩
/-- Rotation entry 33 in the panel certificates modulo 79. -/
noncomputable def e79x33 : Entry := ⟨((-790,790,-395),(-395,-790,-790),(790,395,-790)),4,0,0⟩
/-- Rotation entry 34 in the panel certificates modulo 79. -/
noncomputable def e79x34 : Entry := ⟨((395,-790,-790),(790,790,-395),(790,-395,790)),1,0,0⟩
/-- Rotation entry 35 in the panel certificates modulo 79. -/
noncomputable def e79x35 : Entry := ⟨((0,-1185,0),(-711,0,948),(948,0,711)),0,3,0⟩
/-- Rotation entry 36 in the panel certificates modulo 79. -/
noncomputable def e79x36 : Entry := ⟨((948,711,0),(0,0,1185),(711,-948,0)),0,4,0⟩
/-- Rotation entry 37 in the panel certificates modulo 79. -/
noncomputable def e79x37 : Entry := ⟨((-869,-790,158),(-158,395,1106),(790,-790,395)),4,2,0⟩
/-- Rotation entry 38 in the panel certificates modulo 79. -/
noncomputable def e79x38 : Entry := ⟨((990,-405,510),(315,1110,270),(570,90,-1035)),0,0,1⟩
/-- Rotation entry 39 in the panel certificates modulo 79. -/
noncomputable def e79x39 : Entry := ⟨((-315,-990,570),(-1110,405,90),(-270,-510,-1035)),0,0,2⟩
/-- Rotation entry 40 in the panel certificates modulo 79. -/
noncomputable def e79x40 : Entry := ⟨((270,-1035,510),(315,570,990),(1110,90,-405)),0,0,3⟩
/-- Rotation entry 41 in the panel certificates modulo 79. -/
noncomputable def e79x41 : Entry := ⟨((315,-270,1110),(570,1035,90),(990,-510,-405)),0,0,5⟩
/-- Rotation entry 42 in the panel certificates modulo 79. -/
noncomputable def e79x42 : Entry := ⟨((-270,-1035,510),(-315,570,990),(-1110,90,-405)),0,0,6⟩
/-- Rotation entry 43 in the panel certificates modulo 79. -/
noncomputable def e79x43 : Entry := ⟨((570,-90,1035),(990,405,-510),(315,-1110,-270)),0,0,8⟩
/-- Rotation entry 44 in the panel certificates modulo 79. -/
noncomputable def e79x44 : Entry := ⟨((405,-1110,-90),(510,270,-1035),(990,315,570)),0,0,9⟩
/-- Rotation entry 45 in the panel certificates modulo 79. -/
noncomputable def e79x45 : Entry := ⟨((1110,270,315),(-405,510,990),(90,-1035,570)),0,0,11⟩
/-- Rotation entry 46 in the panel certificates modulo 79. -/
noncomputable def e79x46 : Entry := ⟨((990,-570,315),(510,1035,270),(405,90,-1110)),0,0,13⟩
/-- Rotation entry 47 in the panel certificates modulo 79. -/
noncomputable def e79x47 : Entry := ⟨((-90,-1035,570),(-1110,270,315),(-405,-510,-990)),0,0,14⟩
/-- Rotation entry 48 in the panel certificates modulo 79. -/
noncomputable def e79x48 : Entry := ⟨((90,-570,-1035),(405,990,-510),(1110,-315,270)),0,0,15⟩
/-- Rotation entry 49 in the panel certificates modulo 79. -/
noncomputable def e79x49 : Entry := ⟨((-405,-1110,-90),(-510,270,-1035),(-990,315,570)),0,0,16⟩
/-- Rotation entry 50 in the panel certificates modulo 79. -/
noncomputable def e79x50 : Entry := ⟨((-510,-990,405),(-1035,570,90),(270,315,1110)),0,0,17⟩
/-- Rotation entry 51 in the panel certificates modulo 79. -/
noncomputable def e79x51 : Entry := ⟨((90,-405,1110),(570,990,315),(1035,-510,-270)),0,0,19⟩
/-- Rotation entry 52 in the panel certificates modulo 79. -/
noncomputable def e79x52 : Entry := ⟨((-270,-1110,315),(-510,405,990),(-1035,90,-570)),0,0,20⟩
/-- Rotation entry 53 in the panel certificates modulo 79. -/
noncomputable def e79x53 : Entry := ⟨((-90,-405,1110),(-570,990,315),(1035,510,270)),0,0,22⟩
/-- Rotation entry 54 in the panel certificates modulo 79. -/
noncomputable def e79x54 : Entry := ⟨((1035,270,-510),(-90,1110,405),(570,-315,990)),0,0,23⟩
/-- Rotation entry 55 in the panel certificates modulo 79. -/
noncomputable def e79x55 : Entry := ⟨((510,-990,405),(1035,570,90),(-270,315,1110)),0,0,24⟩
/-- Rotation entry 56 in the panel certificates modulo 79. -/
noncomputable def e79x56 : Entry := ⟨((570,-315,-990),(-90,1110,-405),(1035,270,510)),0,0,25⟩
/-- Rotation entry 57 in the panel certificates modulo 79. -/
noncomputable def e79x57 : Entry := ⟨((510,-990,-405),(1035,570,-90),(270,-315,1110)),0,0,26⟩
/-- Rotation entry 58 in the panel certificates modulo 79. -/
noncomputable def e79x58 : Entry := ⟨((-510,-405,990),(1035,90,570),(270,-1110,-315)),0,0,27⟩
/-- Rotation entry 59 in the panel certificates modulo 79. -/
noncomputable def e79x59 : Entry := ⟨((-1035,-510,270),(90,405,1110),(570,-990,315)),0,0,28⟩
/-- Rotation entry 60 in the panel certificates modulo 79. -/
noncomputable def e79x60 : Entry := ⟨((1035,-510,270),(-90,405,1110),(-570,-990,315)),0,0,29⟩
/-- Rotation entry 61 in the panel certificates modulo 79. -/
noncomputable def e79x61 : Entry := ⟨((510,-405,990),(-1035,90,570),(-270,-1110,-315)),0,0,30⟩
/-- Rotation entry 62 in the panel certificates modulo 79. -/
noncomputable def e79x62 : Entry := ⟨((-510,-990,-405),(-1035,570,-90),(-270,-315,1110)),0,0,31⟩
/-- Rotation entry 63 in the panel certificates modulo 79. -/
noncomputable def e79x63 : Entry := ⟨((1035,-270,-510),(90,1110,-405),(570,315,990)),0,0,32⟩
/-- Rotation entry 64 in the panel certificates modulo 79. -/
noncomputable def e79x64 : Entry := ⟨((1110,-315,-270),(405,990,510),(-90,570,-1035)),0,0,33⟩
/-- Rotation entry 65 in the panel certificates modulo 79. -/
noncomputable def e79x65 : Entry := ⟨((-405,-1110,90),(-990,315,-570),(-510,270,1035)),0,0,34⟩
/-- Rotation entry 66 in the panel certificates modulo 79. -/
noncomputable def e79x66 : Entry := ⟨((-90,-1035,-570),(405,510,-990),(1110,-270,315)),0,0,36⟩
/-- Rotation entry 67 in the panel certificates modulo 79. -/
noncomputable def e79x67 : Entry := ⟨((90,-1035,-570),(-405,510,-990),(-1110,-270,315)),0,0,37⟩
/-- Rotation entry 68 in the panel certificates modulo 79. -/
noncomputable def e79x68 : Entry := ⟨((510,-1035,270),(-990,-570,-315),(405,-90,-1110)),0,0,38⟩
/-- Rotation entry 69 in the panel certificates modulo 79. -/
noncomputable def e79x69 : Entry := ⟨((405,-1110,90),(-510,-270,-1035),(-990,-315,570)),0,0,39⟩
/-- Rotation entry 70 in the panel certificates modulo 79. -/
noncomputable def e79x70 : Entry := ⟨((1110,315,270),(90,570,-1035),(405,-990,-510)),0,0,40⟩
/-- Rotation entry 71 in the panel certificates modulo 79. -/
noncomputable def e79x71 : Entry := ⟨((315,-990,-570),(1110,405,-90),(-270,510,-1035)),0,0,41⟩
/-- Rotation entry 72 in the panel certificates modulo 79. -/
noncomputable def e79x72 : Entry := ⟨((315,-1110,270),(-990,-405,-510),(570,-90,-1035)),0,0,42⟩
/-- Rotation entry 73 in the panel certificates modulo 79. -/
noncomputable def e79x73 : Entry := ⟨((990,-510,405),(315,-270,-1110),(-570,-1035,90)),0,0,43⟩
/-- Rotation entry 74 in the panel certificates modulo 79. -/
noncomputable def e79x74 : Entry := ⟨((315,-570,990),(-1110,90,405),(270,1035,510)),0,0,44⟩
/-- Rotation entry 75 in the panel certificates modulo 79. -/
noncomputable def e79x75 : Entry := ⟨((1110,90,405),(-315,-570,990),(270,-1035,-510)),0,0,45⟩
/-- Rotation entry 76 in the panel certificates modulo 79. -/
noncomputable def e79x76 : Entry := ⟨((-990,-510,405),(-315,-270,-1110),(570,-1035,90)),0,0,46⟩
/-- Rotation entry 77 in the panel certificates modulo 79. -/
noncomputable def e79x77 : Entry := ⟨((-315,-990,-570),(-1110,405,-90),(270,510,-1035)),0,0,48⟩
/-- Rotation entry 78 in the panel certificates modulo 79. -/
noncomputable def e79x78 : Entry := ⟨((315,-1050,-450),(-1050,-450,315),(-450,315,-1050)),0,0,49⟩
/-- Rotation entry 79 in the panel certificates modulo 79. -/
noncomputable def e79x79 : Entry := ⟨((315,-450,1050),(-1050,315,450),(450,1050,315)),0,0,50⟩
/-- Rotation entry 80 in the panel certificates modulo 79. -/
noncomputable def e79x80 : Entry := ⟨((1050,315,450),(-315,-450,1050),(450,-1050,-315)),0,0,51⟩
/-- Rotation entry 81 in the panel certificates modulo 79. -/
noncomputable def e79x81 : Entry := ⟨((-315,-1050,-450),(-1050,450,-315),(450,315,-1050)),0,0,52⟩
/-- Rotation entry 82 in the panel certificates modulo 79. -/
noncomputable def e79x82 : Entry := ⟨((1050,450,315),(-450,315,1050),(315,-1050,450)),0,0,55⟩
/-- Rotation entry 83 in the panel certificates modulo 79. -/
noncomputable def e79x83 : Entry := ⟨((1050,-315,450),(315,-450,-1050),(-450,-1050,315)),0,0,56⟩
/-- Rotation entry 84 in the panel certificates modulo 79. -/
noncomputable def e79x84 : Entry := ⟨((990,-90,-645),(165,1170,90),(630,-165,990)),0,0,57⟩
/-- Rotation entry 85 in the panel certificates modulo 79. -/
noncomputable def e79x85 : Entry := ⟨((-165,-630,990),(-90,-990,-645),(1170,-165,90)),0,0,58⟩
/-- Rotation entry 86 in the panel certificates modulo 79. -/
noncomputable def e79x86 : Entry := ⟨((-165,-990,-630),(-90,645,-990),(-1170,90,165)),0,0,59⟩
/-- Rotation entry 87 in the panel certificates modulo 79. -/
noncomputable def e79x87 : Entry := ⟨((990,-645,90),(-165,-90,1170),(630,990,165)),0,0,60⟩
/-- Rotation entry 88 in the panel certificates modulo 79. -/
noncomputable def e79x88 : Entry := ⟨((165,-90,1170),(-990,-645,90),(630,-990,-165)),0,0,61⟩
/-- Rotation entry 89 in the panel certificates modulo 79. -/
noncomputable def e79x89 : Entry := ⟨((165,-990,-630),(90,645,-990),(1170,90,165)),0,0,62⟩
/-- Rotation entry 90 in the panel certificates modulo 79. -/
noncomputable def e79x90 : Entry := ⟨((990,-645,-90),(630,990,-165),(165,90,1170)),0,0,66⟩
/-- Rotation entry 91 in the panel certificates modulo 79. -/
noncomputable def e79x91 : Entry := ⟨((630,-990,165),(-990,-645,-90),(165,-90,-1170)),0,0,67⟩
/-- Rotation entry 92 in the panel certificates modulo 79. -/
noncomputable def e79x92 : Entry := ⟨((630,-165,-990),(165,1170,-90),(990,-90,645)),0,0,68⟩
/-- Rotation entry 93 in the panel certificates modulo 79. -/
noncomputable def e79x93 : Entry := ⟨((645,-990,90),(990,630,-165),(90,165,1170)),0,0,69⟩
/-- Rotation entry 94 in the panel certificates modulo 79. -/
noncomputable def e79x94 : Entry := ⟨((90,-1170,-165),(-645,90,-990),(-990,-165,630)),0,0,70⟩
/-- Rotation entry 95 in the panel certificates modulo 79. -/
noncomputable def e79x95 : Entry := ⟨((-90,-165,1170),(-990,-630,-165),(645,-990,-90)),0,0,71⟩
/-- Rotation entry 96 in the panel certificates modulo 79. -/
noncomputable def e79x96 : Entry := ⟨((-90,-1170,165),(645,90,990),(-990,165,630)),0,0,72⟩
/-- Rotation entry 97 in the panel certificates modulo 79. -/
noncomputable def e79x97 : Entry := ⟨((90,-1170,165),(-645,90,990),(990,165,630)),0,0,73⟩
/-- Rotation entry 98 in the panel certificates modulo 79. -/
noncomputable def e79x98 : Entry := ⟨((990,-630,-165),(90,-165,1170),(645,990,90)),0,0,74⟩
/-- Rotation entry 99 in the panel certificates modulo 79. -/
noncomputable def e79x99 : Entry := ⟨((-90,-1170,-165),(645,90,-990),(990,-165,630)),0,0,75⟩
/-- Rotation entry 100 in the panel certificates modulo 79. -/
noncomputable def e79x100 : Entry := ⟨((-645,-990,90),(-990,630,-165),(-90,165,1170)),0,0,76⟩
/-- Rotation entry 101 in the panel certificates modulo 79. -/
noncomputable def e79x101 : Entry := ⟨((165,-630,-990),(-90,990,-645),(1170,165,90)),0,0,80⟩
/-- Rotation entry 102 in the panel certificates modulo 79. -/
noncomputable def e79x102 : Entry := ⟨((400,-185,1100),(1025,-400,-440),(-440,-1100,-25)),2,0,7⟩
/-- Rotation entry 103 in the panel certificates modulo 79. -/
noncomputable def e79x103 : Entry := ⟨((-40,-385,1120),(665,920,340),(980,-640,-185)),2,0,10⟩
/-- Rotation entry 104 in the panel certificates modulo 79. -/
noncomputable def e79x104 : Entry := ⟨((1040,-340,-455),(95,1040,-560),(560,455,940)),2,0,18⟩
/-- Rotation entry 105 in the panel certificates modulo 79. -/
noncomputable def e79x105 : Entry := ⟨((440,-580,-935),(-865,440,-680),(-680,-935,260)),2,0,21⟩
/-- Rotation entry 106 in the panel certificates modulo 79. -/
noncomputable def e79x106 : Entry := ⟨((760,-665,620),(865,280,-760),(280,940,665)),2,0,35⟩
/-- Rotation entry 107 in the panel certificates modulo 79. -/
noncomputable def e79x107 : Entry := ⟨((-505,-1060,160),(-860,295,-760),(640,-440,-895)),2,0,53⟩
/-- Rotation entry 108 in the panel certificates modulo 79. -/
noncomputable def e79x108 : Entry := ⟨((920,-640,385),(665,980,40),(-340,185,1120)),2,0,63⟩
/-- Rotation entry 109 in the panel certificates modulo 79. -/
noncomputable def e79x109 : Entry := ⟨((560,-775,700),(1025,560,-200),(200,-700,-935)),2,0,64⟩
/-- Rotation entry 110 in the panel certificates modulo 79. -/
noncomputable def e79x110 : Entry := ⟨((-895,-760,160),(440,-295,1060),(640,-860,-505)),2,0,77⟩
/-- Rotation entry 111 in the panel certificates modulo 79. -/
noncomputable def e79x111 : Entry := ⟨((920,-385,640),(340,1120,185),(665,-40,-980)),2,0,79⟩
/-- Rotation entry 112 in the panel certificates modulo 79. -/
noncomputable def e79x112 : Entry := ⟨((935,-440,580),(680,865,-440),(260,-680,-935)),4,0,4⟩
/-- Rotation entry 113 in the panel certificates modulo 79. -/
noncomputable def e79x113 : Entry := ⟨((760,-865,-280),(665,280,940),(620,760,-665)),4,0,7⟩
/-- Rotation entry 114 in the panel certificates modulo 79. -/
noncomputable def e79x114 : Entry := ⟨((865,-280,-760),(760,665,620),(280,-940,665)),4,0,12⟩
/-- Rotation entry 115 in the panel certificates modulo 79. -/
noncomputable def e79x115 : Entry := ⟨((440,-1025,400),(1100,400,-185),(25,440,1100)),4,0,18⟩
/-- Rotation entry 116 in the panel certificates modulo 79. -/
noncomputable def e79x116 : Entry := ⟨((-505,-1040,-260),(260,160,-1145),(1040,-545,160)),4,0,21⟩
/-- Rotation entry 117 in the panel certificates modulo 79. -/
noncomputable def e79x117 : Entry := ⟨((500,-815,700),(-175,700,940),(-1060,-500,175)),4,0,47⟩
/-- Rotation entry 118 in the panel certificates modulo 79. -/
noncomputable def e79x118 : Entry := ⟨((-260,-1105,-340),(-1105,340,-260),(340,260,-1105)),4,0,53⟩
/-- Rotation entry 119 in the panel certificates modulo 79. -/
noncomputable def e79x119 : Entry := ⟨((505,-160,-1060),(-860,-760,-295),(640,-895,440)),4,0,54⟩
/-- Rotation entry 120 in the panel certificates modulo 79. -/
noncomputable def e79x120 : Entry := ⟨((980,-665,40),(185,340,1120),(-640,-920,385)),4,0,64⟩
/-- Rotation entry 121 in the panel certificates modulo 79. -/
noncomputable def e79x121 : Entry := ⟨((-340,-785,820),(20,-860,-815),(1135,-220,260)),4,0,65⟩
/-- Rotation entry 122 in the panel certificates modulo 79. -/
noncomputable def e79x122 : Entry := ⟨((-340,-185,1120),(920,640,385),(665,-980,40)),4,0,77⟩
/-- Rotation entry 123 in the panel certificates modulo 79. -/
noncomputable def e79x123 : Entry := ⟨((-138,-1134,-315),(315,270,-1110),(-1134,213,-270)),0,1,4⟩
/-- Rotation entry 124 in the panel certificates modulo 79. -/
noncomputable def e79x124 : Entry := ⟨((-342,-981,570),(-1131,342,-90),(-90,-570,-1035)),0,1,10⟩
/-- Rotation entry 125 in the panel certificates modulo 79. -/
noncomputable def e79x125 : Entry := ⟨((651,-882,450),(18,549,1050),(-990,-570,315)),0,1,12⟩
/-- Rotation entry 126 in the panel certificates modulo 79. -/
noncomputable def e79x126 : Entry := ⟨((486,-1077,-90),(-1002,-486,405),(-405,-90,-1110)),0,1,35⟩
/-- Rotation entry 127 in the panel certificates modulo 79. -/
noncomputable def e79x127 : Entry := ⟨((-594,-942,-405),(-990,405,510),(267,-594,990)),0,1,47⟩
/-- Rotation entry 128 in the panel certificates modulo 79. -/
noncomputable def e79x128 : Entry := ⟨((1050,-450,-315),(549,882,570),(-18,651,-990)),0,1,54⟩
/-- Rotation entry 129 in the panel certificates modulo 79. -/
noncomputable def e79x129 : Entry := ⟨((165,-630,990),(-882,-726,-315),(774,-693,-570)),0,1,63⟩
/-- Rotation entry 130 in the panel certificates modulo 79. -/
noncomputable def e79x130 : Entry := ⟨((726,-882,-315),(693,774,-570),(630,165,990)),0,1,65⟩
/-- Rotation entry 131 in the panel certificates modulo 79. -/
noncomputable def e79x131 : Entry := ⟨((1170,-90,165),(171,78,-1170),(-78,-1179,-90)),0,1,78⟩
/-- Rotation entry 132 in the panel certificates modulo 79. -/
noncomputable def e79x132 : Entry := ⟨((-981,-570,342),(-342,-90,-1131),(570,-1035,-90)),0,2,4⟩
/-- Rotation entry 133 in the panel certificates modulo 79. -/
noncomputable def e79x133 : Entry := ⟨((651,-990,18),(-882,-570,549),(-450,-315,-1050)),0,2,54⟩
/-- Rotation entry 134 in the panel certificates modulo 79. -/
noncomputable def e79x134 : Entry := ⟨((630,165,990),(462,990,-459),(891,-630,-462)),0,2,65⟩
/-- Rotation entry 135 in the panel certificates modulo 79. -/
noncomputable def e79x135 : Entry := ⟨((-315,-270,1110),(450,1029,378),(1050,-522,171)),0,6,4⟩
/-- Rotation entry 136 in the panel certificates modulo 79. -/
noncomputable def e79x136 : Entry := ⟨((270,-1134,-213),(1110,315,-270),(-315,138,-1134)),0,6,10⟩
/-- Rotation entry 137 in the panel certificates modulo 79. -/
noncomputable def e79x137 : Entry := ⟨((510,-1035,-270),(-1035,-402,-414),(270,414,-1077)),0,6,12⟩
/-- Rotation entry 138 in the panel certificates modulo 79. -/
noncomputable def e79x138 : Entry := ⟨((990,-405,-510),(645,738,666),(90,-834,837)),0,6,47⟩
/-- Rotation entry 139 in the panel certificates modulo 79. -/
noncomputable def e79x139 : Entry := ⟨((990,-462,-459),(630,891,462),(-165,630,-990)),0,6,63⟩
/-- Rotation entry 140 in the panel certificates modulo 79. -/
noncomputable def e79x140 : Entry := ⟨((90,-645,-990),(-570,846,-603),(-1035,-522,246)),0,6,78⟩
/-- Rotation entry 141 in the panel certificates modulo 79. -/
noncomputable def e79x141 : Entry := ⟨((-90,-645,-990),(570,846,-603),(1035,-522,246)),0,6,79⟩
/-- Rotation entry 142 in the panel certificates modulo 79. -/
noncomputable def e79x142 : Entry := ⟨((-455,-1040,-340),(-1012,260,559),(416,-505,988)),2,2,12⟩
/-- Rotation entry 143 in the panel certificates modulo 79. -/
noncomputable def e79x143 : Entry := ⟨((1064,-385,352),(-385,-40,1120),(352,1120,161)),2,2,47⟩
/-- Rotation entry 144 in the panel certificates modulo 79. -/
noncomputable def e79x144 : Entry := ⟨((-400,-991,-512),(1025,-112,-584),(440,-640,895)),2,6,54⟩
/-- Rotation entry 145 in the panel certificates modulo 79. -/
noncomputable def e79x145 : Entry := ⟨((-790,-395,790),(-158,1106,395),(869,-158,790)),4,1,0⟩
/-- Rotation entry 146 in the panel certificates modulo 79. -/
noncomputable def e79x146 : Entry := ⟨((-405,-90,1110),(-510,-1035,-270),(990,-570,315)),0,0,13⟩
/-- Rotation entry 147 in the panel certificates modulo 79. -/
noncomputable def e79x147 : Entry := ⟨((270,315,1110),(-510,-990,405),(1035,-570,-90)),0,0,17⟩
/-- Rotation entry 148 in the panel certificates modulo 79. -/
noncomputable def e79x148 : Entry := ⟨((-570,-315,990),(-1035,270,-510),(-90,-1110,-405)),0,0,18⟩
/-- Rotation entry 149 in the panel certificates modulo 79. -/
noncomputable def e79x149 : Entry := ⟨((405,-1110,90),(990,315,-570),(510,270,1035)),0,0,39⟩
/-- Rotation entry 150 in the panel certificates modulo 79. -/
noncomputable def e79x150 : Entry := ⟨((-315,-450,1050),(-450,1050,315),(1050,315,450)),0,0,51⟩
/-- Rotation entry 151 in the panel certificates modulo 79. -/
noncomputable def e79x151 : Entry := ⟨((-1050,-315,450),(-315,-450,-1050),(450,-1050,315)),0,0,53⟩
/-- Rotation entry 152 in the panel certificates modulo 79. -/
noncomputable def e79x152 : Entry := ⟨((630,165,990),(-165,1170,-90),(-990,-90,645)),0,0,65⟩
/-- Rotation entry 153 in the panel certificates modulo 79. -/
noncomputable def e79x153 : Entry := ⟨((-385,-1120,40),(920,-340,-665),(640,-185,980)),2,0,4⟩
/-- Rotation entry 154 in the panel certificates modulo 79. -/
noncomputable def e79x154 : Entry := ⟨((260,-1135,220),(-820,-340,-785),(815,20,-860)),2,0,74⟩
/-- Rotation entry 155 in the panel certificates modulo 79. -/
noncomputable def e79x155 : Entry := ⟨((665,280,940),(-760,865,280),(-620,-760,665)),4,0,7⟩
/-- Rotation entry 156 in the panel certificates modulo 79. -/
noncomputable def e79x156 : Entry := ⟨((640,-505,860),(895,-160,-760),(440,1060,295)),4,0,78⟩
/-- Rotation entry 157 in the panel certificates modulo 79. -/
noncomputable def e79x157 : Entry := ⟨((1179,-78,90),(90,1170,-165),(78,-171,-1170)),0,1,72⟩
/-- Rotation entry 158 in the panel certificates modulo 79. -/
noncomputable def e79x158 : Entry := ⟨((-459,-990,-462),(-990,165,630),(462,-630,891)),0,2,72⟩
/-- Rotation entry 159 in the panel certificates modulo 79. -/
noncomputable def e79x159 : Entry := ⟨((882,315,726),(774,-570,-693),(-165,-990,630)),0,2,78⟩
/-- Rotation entry 160 in the panel certificates modulo 79. -/
noncomputable def e79x160 : Entry := ⟨((-942,-594,-405),(-594,267,990),(405,-990,510)),0,4,10⟩
/-- Rotation entry 161 in the panel certificates modulo 79. -/
noncomputable def e79x161 : Entry := ⟨((1002,-486,-405),(-405,90,-1110),(-486,-1077,90)),0,4,12⟩
/-- Rotation entry 162 in the panel certificates modulo 79. -/
noncomputable def e79x162 : Entry := ⟨((-651,-882,-450),(-990,570,315),(18,-549,1050)),0,4,35⟩
/-- Rotation entry 163 in the panel certificates modulo 79. -/
noncomputable def e79x163 : Entry := ⟨((-981,-342,570),(570,90,1035),(342,-1131,-90)),0,4,47⟩
/-- Rotation entry 164 in the panel certificates modulo 79. -/
noncomputable def e79x164 : Entry := ⟨((1050,-450,-315),(-171,378,-1110),(522,1029,270)),0,4,54⟩
/-- Rotation entry 165 in the panel certificates modulo 79. -/
noncomputable def e79x165 : Entry := ⟨((27,414,1110),(1170,165,-90),(186,-1098,405)),0,4,63⟩
/-- Rotation entry 166 in the panel certificates modulo 79. -/
noncomputable def e79x166 : Entry := ⟨((-666,-837,510),(-645,-90,-990),(738,-834,-405)),0,4,72⟩
/-- Rotation entry 167 in the panel certificates modulo 79. -/
noncomputable def e79x167 : Entry := ⟨((-645,-990,-90),(-846,603,-570),(522,-246,-1035)),0,4,74⟩
/-- Rotation entry 168 in the panel certificates modulo 79. -/
noncomputable def e79x168 : Entry := ⟨((-630,-891,-462),(990,-462,-459),(165,-630,990)),0,6,63⟩
/-- Rotation entry 169 in the panel certificates modulo 79. -/
noncomputable def e79x169 : Entry := ⟨((-570,-774,-693),(990,-165,-630),(315,-882,726)),0,6,72⟩
/-- Rotation entry 170 in the panel certificates modulo 79. -/
noncomputable def e79x170 : Entry := ⟨((90,-165,1170),(-1110,-414,27),(405,-1098,-186)),0,6,74⟩
/-- Rotation entry 171 in the panel certificates modulo 79. -/
noncomputable def e79x171 : Entry := ⟨((-315,-270,1110),(-570,1035,90),(-990,-510,-405)),0,0,4⟩
/-- Rotation entry 172 in the panel certificates modulo 79. -/
noncomputable def e79x172 : Entry := ⟨((570,-315,990),(1035,270,-510),(90,-1110,-405)),0,0,23⟩
/-- Rotation entry 173 in the panel certificates modulo 79. -/
noncomputable def e79x173 : Entry := ⟨((1170,-165,90),(165,630,-990),(-90,-990,-645)),0,0,58⟩
/-- Rotation entry 174 in the panel certificates modulo 79. -/
noncomputable def e79x174 : Entry := ⟨((990,-645,90),(-165,-90,1170),(-630,-990,-165)),0,0,60⟩
/-- Rotation entry 175 in the panel certificates modulo 79. -/
noncomputable def e79x175 : Entry := ⟨((-90,-1170,165),(990,-165,-630),(-645,-90,-990)),0,0,72⟩
/-- Rotation entry 176 in the panel certificates modulo 79. -/
noncomputable def e79x176 : Entry := ⟨((90,-1170,165),(-990,-165,-630),(645,-90,-990)),0,0,73⟩
/-- Rotation entry 177 in the panel certificates modulo 79. -/
noncomputable def e79x177 : Entry := ⟨((-700,-175,940),(815,500,700),(500,-1060,175)),2,0,15⟩
/-- Rotation entry 178 in the panel certificates modulo 79. -/
noncomputable def e79x178 : Entry := ⟨((25,-440,1100),(-1100,400,185),(-440,-1025,-400)),2,0,25⟩
/-- Rotation entry 179 in the panel certificates modulo 79. -/
noncomputable def e79x179 : Entry := ⟨((640,-920,-385),(-185,340,-1120),(-980,-665,-40)),2,0,68⟩
/-- Rotation entry 180 in the panel certificates modulo 79. -/
noncomputable def e79x180 : Entry := ⟨((785,-340,820),(220,1135,260),(860,20,-815)),2,0,80⟩
/-- Rotation entry 181 in the panel certificates modulo 79. -/
noncomputable def e79x181 : Entry := ⟨((560,-455,940),(1040,340,-455),(95,-1040,-560)),4,0,25⟩
/-- Rotation entry 182 in the panel certificates modulo 79. -/
noncomputable def e79x182 : Entry := ⟨((-200,-700,935),(-1025,560,200),(-560,-775,-700)),4,0,68⟩
/-- Rotation entry 183 in the panel certificates modulo 79. -/
noncomputable def e79x183 : Entry := ⟨((-165,-1170,-90),(414,27,-1110),(-1098,186,-405)),0,1,57⟩
/-- Rotation entry 184 in the panel certificates modulo 79. -/
noncomputable def e79x184 : Entry := ⟨((462,-990,-459),(-630,165,-990),(891,630,-462)),0,2,57⟩
/-- Rotation entry 185 in the panel certificates modulo 79. -/
noncomputable def e79x185 : Entry := ⟨((405,-990,510),(594,-267,-990),(942,594,405)),0,4,10⟩
/-- Rotation entry 186 in the panel certificates modulo 79. -/
noncomputable def e79x186 : Entry := ⟨((630,-165,990),(-693,774,570),(-726,-882,315)),0,4,57⟩
/-- Rotation entry 187 in the panel certificates modulo 79. -/
noncomputable def e79x187 : Entry := ⟨((165,-1170,90),(-1098,-186,-405),(-414,27,1110)),0,4,65⟩
/-- Rotation entry 188 in the panel certificates modulo 79. -/
noncomputable def e79x188 : Entry := ⟨((1170,165,90),(-186,1098,405),(-27,-414,1110)),0,4,80⟩
/-- Rotation entry 189 in the panel certificates modulo 79. -/
noncomputable def e79x189 : Entry := ⟨((-270,-1134,-213),(-1110,315,-270),(315,138,-1134)),0,6,15⟩
/-- Rotation entry 190 in the panel certificates modulo 79. -/
noncomputable def e79x190 : Entry := ⟨((510,-837,666),(990,90,-645),(405,834,738)),0,6,65⟩
/-- Rotation entry 191 in the panel certificates modulo 79. -/
noncomputable def e79x191 : Entry := ⟨((1035,-246,-522),(570,603,846),(90,-990,645)),0,6,80⟩
/-- Rotation entry 192 in the panel certificates modulo 79. -/
noncomputable def e79x192 : Entry := ⟨((-385,-40,1120),(-1064,385,-352),(-352,-1120,-161)),2,2,47⟩
/-- Rotation entry 193 in the panel certificates modulo 79. -/
noncomputable def e79x193 : Entry := ⟨((665,-556,808),(-340,785,820),(920,692,-281)),2,6,57⟩
/-- Rotation entry 194 in the panel certificates modulo 79. -/
noncomputable def e79x194 : Entry := ⟨((-580,-935,-440),(-1012,616,25),(-209,-388,1100)),4,4,15⟩
/-- Rotation entry 195 in the panel certificates modulo 79. -/
noncomputable def e79x195 : Entry := ⟨((-200,-1168,-1),(-560,95,1040),(-1025,176,-568)),4,6,35⟩
/-- Rotation entry 196 in the panel certificates modulo 79. -/
noncomputable def e79x196 : Entry := ⟨((-395,-790,-790),(-790,790,-395),(-790,-395,790)),4,0,0⟩
/-- Rotation entry 197 in the panel certificates modulo 79. -/
noncomputable def e79x197 : Entry := ⟨((270,-1110,315),(510,405,990),(1035,90,-570)),0,0,21⟩
/-- Rotation entry 198 in the panel certificates modulo 79. -/
noncomputable def e79x198 : Entry := ⟨((-1035,-570,90),(270,-315,1110),(510,-990,-405)),0,0,26⟩
/-- Rotation entry 199 in the panel certificates modulo 79. -/
noncomputable def e79x199 : Entry := ⟨((1035,-570,90),(-270,-315,1110),(-510,-990,-405)),0,0,31⟩
/-- Rotation entry 200 in the panel certificates modulo 79. -/
noncomputable def e79x200 : Entry := ⟨((1100,-25,-440),(185,1100,400),(400,-440,1025)),2,0,38⟩
/-- Rotation entry 201 in the panel certificates modulo 79. -/
noncomputable def e79x201 : Entry := ⟨((295,-860,-760),(1060,505,-160),(-440,640,-895)),2,0,54⟩
/-- Rotation entry 202 in the panel certificates modulo 79. -/
noncomputable def e79x202 : Entry := ⟨((260,-340,1105),(340,1105,260),(-1105,260,340)),2,0,55⟩
/-- Rotation entry 203 in the panel certificates modulo 79. -/
noncomputable def e79x203 : Entry := ⟨((603,-846,-570),(990,645,90),(246,-522,1035)),0,1,67⟩
/-- Rotation entry 204 in the panel certificates modulo 79. -/
noncomputable def e79x204 : Entry := ⟨((-726,-315,882),(693,570,774),(630,-990,165)),0,2,67⟩
/-- Rotation entry 205 in the panel certificates modulo 79. -/
noncomputable def e79x205 : Entry := ⟨((-846,-522,645),(603,246,990),(570,-1035,-90)),0,4,4⟩
/-- Rotation entry 206 in the panel certificates modulo 79. -/
noncomputable def e79x206 : Entry := ⟨((90,-645,-990),(-837,666,-510),(834,738,-405)),0,4,78⟩
/-- Rotation entry 207 in the panel certificates modulo 79. -/
noncomputable def e79x207 : Entry := ⟨((510,-666,-837),(-405,738,-834),(990,645,90)),0,6,67⟩
/-- Rotation entry 208 in the panel certificates modulo 79. -/
noncomputable def e79x208 : Entry := ⟨((-431,-980,-508),(-860,640,-505),(-692,-185,944)),2,2,65⟩
/-- Rotation entry 209 in the panel certificates modulo 79. -/
noncomputable def e79x209 : Entry := ⟨((700,-935,200),(956,680,-167),(-17,-260,-1156)),2,2,78⟩
/-- Rotation entry 210 in the panel certificates modulo 79. -/
noncomputable def e79x210 : Entry := ⟨((-790,395,790),(-790,-790,-395),(395,-790,790)),2,0,0⟩
/-- Rotation entry 211 in the panel certificates modulo 79. -/
noncomputable def e79x211 : Entry := ⟨((790,395,790),(790,-790,-395),(-395,-790,790)),3,0,0⟩
/-- Rotation entry 212 in the panel certificates modulo 79. -/
noncomputable def e79x212 : Entry := ⟨((0,0,1185),(-948,711,0),(711,948,0)),0,1,0⟩
/-- Rotation entry 213 in the panel certificates modulo 79. -/
noncomputable def e79x213 : Entry := ⟨((0,0,1185),(948,711,0),(-711,948,0)),0,4,0⟩
/-- Rotation entry 214 in the panel certificates modulo 79. -/
noncomputable def e79x214 : Entry := ⟨((0,-711,948),(0,-948,-711),(-1185,0,0)),0,6,0⟩
/-- Rotation entry 215 in the panel certificates modulo 79. -/
noncomputable def e79x215 : Entry := ⟨((-158,-1106,395),(790,-395,-790),(-869,-158,-790)),2,4,0⟩
/-- Rotation entry 216 in the panel certificates modulo 79. -/
noncomputable def e79x216 : Entry := ⟨((315,-990,570),(1110,405,90),(270,-510,-1035)),0,0,7⟩
/-- Rotation entry 217 in the panel certificates modulo 79. -/
noncomputable def e79x217 : Entry := ⟨((270,-315,1110),(-1035,-570,90),(-510,990,405)),0,0,26⟩
/-- Rotation entry 218 in the panel certificates modulo 79. -/
noncomputable def e79x218 : Entry := ⟨((1110,-405,90),(270,510,-1035),(-315,-990,-570)),0,0,48⟩
/-- Rotation entry 219 in the panel certificates modulo 79. -/
noncomputable def e79x219 : Entry := ⟨((315,-1050,-450),(1050,450,-315),(-450,315,-1050)),0,0,49⟩
/-- Rotation entry 220 in the panel certificates modulo 79. -/
noncomputable def e79x220 : Entry := ⟨((165,630,990),(-1170,165,90),(-90,-990,645)),0,0,77⟩
/-- Rotation entry 221 in the panel certificates modulo 79. -/
noncomputable def e79x221 : Entry := ⟨((90,645,990),(1170,90,-165),(165,-990,630)),0,0,79⟩
/-- Rotation entry 222 in the panel certificates modulo 79. -/
noncomputable def e79x222 : Entry := ⟨((-165,630,990),(1170,165,90),(90,-990,645)),0,0,80⟩
/-- Rotation entry 223 in the panel certificates modulo 79. -/
noncomputable def e79x223 : Entry := ⟨((-560,-95,1040),(-940,560,-455),(-455,-1040,-340)),2,0,12⟩
/-- Rotation entry 224 in the panel certificates modulo 79. -/
noncomputable def e79x224 : Entry := ⟨((-560,-200,1025),(-700,935,-200),(-775,-700,-560)),2,0,78⟩
/-- Rotation entry 225 in the panel certificates modulo 79. -/
noncomputable def e79x225 : Entry := ⟨((665,-920,340),(980,640,-185),(-40,385,1120)),4,0,33⟩
/-- Rotation entry 226 in the panel certificates modulo 79. -/
noncomputable def e79x226 : Entry := ⟨((1110,-315,-270),(171,1050,-522),(378,450,1029)),0,2,33⟩
/-- Rotation entry 227 in the panel certificates modulo 79. -/
noncomputable def e79x227 : Entry := ⟨((-414,-1035,-402),(1077,-270,-414),(270,-510,1035)),0,2,41⟩
/-- Rotation entry 228 in the panel certificates modulo 79. -/
noncomputable def e79x228 : Entry := ⟨((-846,-645,522),(-603,990,246),(-570,-90,-1035)),0,2,47⟩
/-- Rotation entry 229 in the panel certificates modulo 79. -/
noncomputable def e79x229 : Entry := ⟨((726,-315,-882),(630,990,165),(693,-570,774)),0,2,60⟩
/-- Rotation entry 230 in the panel certificates modulo 79. -/
noncomputable def e79x230 : Entry := ⟨((342,-981,570),(1131,342,-90),(90,-570,-1035)),0,4,15⟩
/-- Rotation entry 231 in the panel certificates modulo 79. -/
noncomputable def e79x231 : Entry := ⟨((270,-510,1035),(-699,-918,-270),(-918,549,510)),0,4,41⟩
/-- Rotation entry 232 in the panel certificates modulo 79. -/
noncomputable def e79x232 : Entry := ⟨((-603,-846,570),(-246,-522,-1035),(-990,645,-90)),0,4,60⟩
/-- Rotation entry 233 in the panel certificates modulo 79. -/
noncomputable def e79x233 : Entry := ⟨((90,-486,-1077),(-1110,-405,90),(405,-1002,486)),0,6,41⟩
/-- Rotation entry 234 in the panel certificates modulo 79. -/
noncomputable def e79x234 : Entry := ⟨((90,-1179,-78),(-1170,-78,-171),(165,90,-1170)),0,6,60⟩
/-- Rotation entry 235 in the panel certificates modulo 79. -/
noncomputable def e79x235 : Entry := ⟨((160,-1145,260),(-505,-304,-1028),(1060,28,-529)),2,6,33⟩
/-- Rotation entry 236 in the panel certificates modulo 79. -/
noncomputable def e79x236 : Entry := ⟨((-315,-570,990),(1110,90,405),(-270,1035,510)),0,0,45⟩
/-- Rotation entry 237 in the panel certificates modulo 79. -/
noncomputable def e79x237 : Entry := ⟨((315,270,1110),(-570,1035,-90),(990,510,-405)),0,0,46⟩
/-- Rotation entry 238 in the panel certificates modulo 79. -/
noncomputable def e79x238 : Entry := ⟨((-315,-1110,270),(990,-405,-510),(-570,-90,-1035)),0,0,47⟩
/-- Rotation entry 239 in the panel certificates modulo 79. -/
noncomputable def e79x239 : Entry := ⟨((-315,-450,1050),(1050,315,450),(-450,1050,315)),0,0,51⟩
/-- Rotation entry 240 in the panel certificates modulo 79. -/
noncomputable def e79x240 : Entry := ⟨((-990,-645,-90),(-630,990,-165),(-165,90,1170)),0,0,67⟩
/-- Rotation entry 241 in the panel certificates modulo 79. -/
noncomputable def e79x241 : Entry := ⟨((-630,165,990),(165,1170,-90),(990,-90,645)),0,0,68⟩
/-- Rotation entry 242 in the panel certificates modulo 79. -/
noncomputable def e79x242 : Entry := ⟨((90,-165,1170),(990,-630,-165),(-645,-990,-90)),0,0,74⟩
/-- Rotation entry 243 in the panel certificates modulo 79. -/
noncomputable def e79x243 : Entry := ⟨((-90,645,990),(-1170,90,-165),(-165,-990,630)),0,0,78⟩
/-- Rotation entry 244 in the panel certificates modulo 79. -/
noncomputable def e79x244 : Entry := ⟨((-165,-1170,-90),(1170,-171,78),(-90,-78,1179)),0,6,57⟩
/-- Rotation entry 245 in the panel certificates modulo 79. -/
noncomputable def e79x245 : Entry := ⟨((90,-1035,570),(1110,270,315),(405,-510,-990)),0,0,11⟩
/-- Rotation entry 246 in the panel certificates modulo 79. -/
noncomputable def e79x246 : Entry := ⟨((510,405,990),(-270,1110,-315),(-1035,-90,570)),0,0,21⟩
/-- Rotation entry 247 in the panel certificates modulo 79. -/
noncomputable def e79x247 : Entry := ⟨((990,-570,-315),(-510,-1035,270),(405,90,1110)),0,0,35⟩
/-- Rotation entry 248 in the panel certificates modulo 79. -/
noncomputable def e79x248 : Entry := ⟨((1110,-315,270),(-270,-1134,-213),(-315,-138,1134)),0,6,15⟩
/-- Rotation entry 249 in the panel certificates modulo 79. -/
noncomputable def e79x249 : Entry := ⟨((-920,-76,743),(-665,620,-760),(-340,-1007,-524)),4,6,32⟩
/-- Rotation entry 250 in the panel certificates modulo 79. -/
noncomputable def e79x250 : Entry := ⟨((-990,-405,510),(-315,1110,270),(-570,90,-1035)),0,0,8⟩
/-- Rotation entry 251 in the panel certificates modulo 79. -/
noncomputable def e79x251 : Entry := ⟨((-990,-570,315),(-510,1035,270),(-405,90,-1110)),0,0,12⟩
/-- Rotation entry 252 in the panel certificates modulo 79. -/
noncomputable def e79x252 : Entry := ⟨((-510,-1035,270),(990,-570,-315),(-405,-90,-1110)),0,0,35⟩
/-- Rotation entry 253 in the panel certificates modulo 79. -/
noncomputable def e79x253 : Entry := ⟨((-1110,-405,90),(-270,510,-1035),(315,-990,-570)),0,0,41⟩
/-- Rotation entry 254 in the panel certificates modulo 79. -/
noncomputable def e79x254 : Entry := ⟨((-700,175,940),(-815,500,-700),(-500,-1060,-175)),4,0,40⟩
/-- Rotation entry 255 in the panel certificates modulo 79. -/
noncomputable def e79x255 : Entry := ⟨((0,-1185,0),(711,0,948),(-948,0,711)),0,2,0⟩
/-- Rotation entry 256 in the panel certificates modulo 79. -/
noncomputable def e79x256 : Entry := ⟨((0,-711,948),(0,-948,-711),(1185,0,0)),0,6,0⟩
/-- Rotation entry 257 in the panel certificates modulo 79. -/
noncomputable def e79x257 : Entry := ⟨((869,-790,158),(158,395,1106),(-790,-790,395)),1,3,0⟩
/-- Rotation entry 258 in the panel certificates modulo 79. -/
noncomputable def e79x258 : Entry := ⟨((405,-90,1110),(510,-1035,-270),(-990,-570,315)),0,0,12⟩
/-- Rotation entry 259 in the panel certificates modulo 79. -/
noncomputable def e79x259 : Entry := ⟨((-510,405,990),(270,1110,-315),(1035,-90,570)),0,0,20⟩
/-- Rotation entry 260 in the panel certificates modulo 79. -/
noncomputable def e79x260 : Entry := ⟨((-270,-315,1110),(1035,-570,90),(510,990,405)),0,0,31⟩
/-- Rotation entry 261 in the panel certificates modulo 79. -/
noncomputable def e79x261 : Entry := ⟨((-315,270,1110),(570,1035,-90),(-990,510,-405)),0,0,43⟩
/-- Rotation entry 262 in the panel certificates modulo 79. -/
noncomputable def e79x262 : Entry := ⟨((-1050,450,315),(450,315,1050),(-315,-1050,450)),0,0,54⟩
/-- Rotation entry 263 in the panel certificates modulo 79. -/
noncomputable def e79x263 : Entry := ⟨((-165,-90,1170),(990,-645,90),(-630,-990,-165)),0,0,60⟩
/-- Rotation entry 264 in the panel certificates modulo 79. -/
noncomputable def e79x264 : Entry := ⟨((-990,-645,90),(165,-90,1170),(630,-990,-165)),0,0,61⟩
/-- Rotation entry 265 in the panel certificates modulo 79. -/
noncomputable def e79x265 : Entry := ⟨((-1170,-165,90),(-165,630,-990),(90,-990,-645)),0,0,63⟩
/-- Rotation entry 266 in the panel certificates modulo 79. -/
noncomputable def e79x266 : Entry := ⟨((-560,-455,940),(-1040,340,-455),(-95,-1040,-560)),1,0,32⟩
/-- Rotation entry 267 in the panel certificates modulo 79. -/
noncomputable def e79x267 : Entry := ⟨((700,175,940),(815,500,-700),(500,-1060,-175)),1,0,33⟩
/-- Rotation entry 268 in the panel certificates modulo 79. -/
noncomputable def e79x268 : Entry := ⟨((-665,-920,340),(-980,640,-185),(40,385,1120)),1,0,40⟩
/-- Rotation entry 269 in the panel certificates modulo 79. -/
noncomputable def e79x269 : Entry := ⟨((-980,-665,40),(-185,340,1120),(640,-920,385)),1,0,57⟩
/-- Rotation entry 270 in the panel certificates modulo 79. -/
noncomputable def e79x270 : Entry := ⟨((-1110,-315,270),(270,-1134,-213),(315,-138,1134)),0,6,10⟩
/-- Rotation entry 271 in the panel certificates modulo 79. -/
noncomputable def e79x271 : Entry := ⟨((630,-891,-462),(-990,-462,-459),(-165,-630,990)),0,6,58⟩
/-- Rotation entry 272 in the panel certificates modulo 79. -/
noncomputable def e79x272 : Entry := ⟨((165,-1170,-90),(-1170,-171,78),(90,-78,1179)),0,6,64⟩
/-- Rotation entry 273 in the panel certificates modulo 79. -/
noncomputable def e79x273 : Entry := ⟨((920,-76,743),(665,620,-760),(340,-1007,-524)),1,6,25⟩
/-- Rotation entry 274 in the panel certificates modulo 79. -/
noncomputable def e79x274 : Entry := ⟨((-570,-90,1035),(-990,405,-510),(-315,-1110,-270)),0,0,1⟩
/-- Rotation entry 275 in the panel certificates modulo 79. -/
noncomputable def e79x275 : Entry := ⟨((-270,315,1110),(510,-990,405),(-1035,-570,-90)),0,0,24⟩
/-- Rotation entry 276 in the panel certificates modulo 79. -/
noncomputable def e79x276 : Entry := ⟨((-1110,315,270),(-90,570,-1035),(-405,-990,-510)),0,0,33⟩
/-- Rotation entry 277 in the panel certificates modulo 79. -/
noncomputable def e79x277 : Entry := ⟨((-990,-570,-315),(510,-1035,270),(-405,90,1110)),0,0,38⟩
/-- Rotation entry 278 in the panel certificates modulo 79. -/
noncomputable def e79x278 : Entry := ⟨((-865,-280,-760),(-760,665,620),(-280,-940,665)),1,0,13⟩
/-- Rotation entry 279 in the panel certificates modulo 79. -/
noncomputable def e79x279 : Entry := ⟨((-90,-486,-1077),(1110,-405,90),(-405,-1002,486)),0,6,48⟩
/-- Rotation entry 280 in the panel certificates modulo 79. -/
noncomputable def e79x280 : Entry := ⟨((-1110,270,315),(405,510,990),(-90,-1035,570)),0,0,14⟩
/-- Rotation entry 281 in the panel certificates modulo 79. -/
noncomputable def e79x281 : Entry := ⟨((-1035,-270,-510),(-90,1110,-405),(-570,315,990)),0,0,25⟩
/-- Rotation entry 282 in the panel certificates modulo 79. -/
noncomputable def e79x282 : Entry := ⟨((505,-1040,-260),(-260,160,-1145),(-1040,-545,160)),1,0,20⟩
/-- Rotation entry 283 in the panel certificates modulo 79. -/
noncomputable def e79x283 : Entry := ⟨((200,-1168,-1),(560,95,1040),(1025,176,-568)),1,6,38⟩
/-- Rotation entry 284 in the panel certificates modulo 79. -/
noncomputable def e79x284 : Entry := ⟨((158,-1106,395),(-790,-395,-790),(869,-158,-790)),3,1,0⟩
/-- Rotation entry 285 in the panel certificates modulo 79. -/
noncomputable def e79x285 : Entry := ⟨((-1110,90,405),(315,-570,990),(-270,-1035,-510)),0,0,44⟩
/-- Rotation entry 286 in the panel certificates modulo 79. -/
noncomputable def e79x286 : Entry := ⟨((315,-450,1050),(450,1050,315),(-1050,315,450)),0,0,50⟩
/-- Rotation entry 287 in the panel certificates modulo 79. -/
noncomputable def e79x287 : Entry := ⟨((165,-630,990),(90,-990,-645),(-1170,-165,90)),0,0,63⟩
/-- Rotation entry 288 in the panel certificates modulo 79. -/
noncomputable def e79x288 : Entry := ⟨((-990,-90,-645),(-165,1170,90),(-630,-165,990)),0,0,64⟩
/-- Rotation entry 289 in the panel certificates modulo 79. -/
noncomputable def e79x289 : Entry := ⟨((-630,-990,165),(990,-645,-90),(-165,-90,-1170)),0,0,66⟩
/-- Rotation entry 290 in the panel certificates modulo 79. -/
noncomputable def e79x290 : Entry := ⟨((-500,-815,700),(175,700,940),(1060,-500,175)),1,0,42⟩
/-- Rotation entry 291 in the panel certificates modulo 79. -/
noncomputable def e79x291 : Entry := ⟨((-505,-160,-1060),(860,-760,-295),(-640,-895,440)),1,0,55⟩
/-- Rotation entry 292 in the panel certificates modulo 79. -/
noncomputable def e79x292 : Entry := ⟨((200,-700,935),(1025,560,200),(560,-775,-700)),1,0,65⟩
/-- Rotation entry 293 in the panel certificates modulo 79. -/
noncomputable def e79x293 : Entry := ⟨((-640,-505,860),(-895,-160,-760),(-440,1060,295)),1,0,79⟩
/-- Rotation entry 294 in the panel certificates modulo 79. -/
noncomputable def e79x294 : Entry := ⟨((700,-175,940),(-815,500,700),(-500,-1060,175)),3,0,10⟩
/-- Rotation entry 295 in the panel certificates modulo 79. -/
noncomputable def e79x295 : Entry := ⟨((560,-95,1040),(940,560,-455),(455,-1040,-340)),3,0,13⟩
/-- Rotation entry 296 in the panel certificates modulo 79. -/
noncomputable def e79x296 : Entry := ⟨((40,-385,1120),(-665,920,340),(-980,-640,-185)),3,0,15⟩
/-- Rotation entry 297 in the panel certificates modulo 79. -/
noncomputable def e79x297 : Entry := ⟨((-440,-580,-935),(865,440,-680),(680,-935,260)),3,0,20⟩
/-- Rotation entry 298 in the panel certificates modulo 79. -/
noncomputable def e79x298 : Entry := ⟨((-25,-440,1100),(1100,400,185),(440,-1025,-400)),3,0,32⟩
/-- Rotation entry 299 in the panel certificates modulo 79. -/
noncomputable def e79x299 : Entry := ⟨((-760,-665,620),(-865,280,-760),(-280,940,665)),3,0,38⟩
/-- Rotation entry 300 in the panel certificates modulo 79. -/
noncomputable def e79x300 : Entry := ⟨((-560,-775,700),(-1025,560,-200),(-200,-700,-935)),3,0,57⟩
/-- Rotation entry 301 in the panel certificates modulo 79. -/
noncomputable def e79x301 : Entry := ⟨((-920,-640,385),(-665,980,40),(340,185,1120)),3,0,58⟩
/-- Rotation entry 302 in the panel certificates modulo 79. -/
noncomputable def e79x302 : Entry := ⟨((-640,-920,-385),(185,340,-1120),(980,-665,-40)),3,0,65⟩
/-- Rotation entry 303 in the panel certificates modulo 79. -/
noncomputable def e79x303 : Entry := ⟨((-260,-1135,220),(820,-340,-785),(-815,20,-860)),3,0,71⟩
/-- Rotation entry 304 in the panel certificates modulo 79. -/
noncomputable def e79x304 : Entry := ⟨((560,-200,1025),(700,935,-200),(775,-700,-560)),3,0,79⟩
/-- Rotation entry 305 in the panel certificates modulo 79. -/
noncomputable def e79x305 : Entry := ⟨((-405,-990,510),(-594,-267,-990),(-942,594,405)),0,1,15⟩
/-- Rotation entry 306 in the panel certificates modulo 79. -/
noncomputable def e79x306 : Entry := ⟨((651,-882,-450),(990,570,315),(-18,-549,1050)),0,1,38⟩
/-- Rotation entry 307 in the panel certificates modulo 79. -/
noncomputable def e79x307 : Entry := ⟨((-270,-510,1035),(699,-918,-270),(918,549,510)),0,1,48⟩
/-- Rotation entry 308 in the panel certificates modulo 79. -/
noncomputable def e79x308 : Entry := ⟨((-27,414,1110),(-1170,165,-90),(-186,-1098,405)),0,1,58⟩
/-- Rotation entry 309 in the panel certificates modulo 79. -/
noncomputable def e79x309 : Entry := ⟨((603,-846,570),(246,-522,-1035),(990,645,-90)),0,1,61⟩
/-- Rotation entry 310 in the panel certificates modulo 79. -/
noncomputable def e79x310 : Entry := ⟨((-1110,-315,-270),(-171,1050,-522),(-378,450,1029)),0,3,40⟩
/-- Rotation entry 311 in the panel certificates modulo 79. -/
noncomputable def e79x311 : Entry := ⟨((846,-645,522),(603,990,246),(570,-90,-1035)),0,3,42⟩
/-- Rotation entry 312 in the panel certificates modulo 79. -/
noncomputable def e79x312 : Entry := ⟨((414,-1035,-402),(-1077,-270,-414),(-270,-510,1035)),0,3,48⟩
/-- Rotation entry 313 in the panel certificates modulo 79. -/
noncomputable def e79x313 : Entry := ⟨((-726,-315,-882),(-630,990,165),(-693,-570,774)),0,3,61⟩
/-- Rotation entry 314 in the panel certificates modulo 79. -/
noncomputable def e79x314 : Entry := ⟨((-990,-405,-510),(-645,738,666),(-90,-834,837)),0,6,42⟩
/-- Rotation entry 315 in the panel certificates modulo 79. -/
noncomputable def e79x315 : Entry := ⟨((-90,-1179,-78),(1170,-78,-171),(-165,90,-1170)),0,6,61⟩
/-- Rotation entry 316 in the panel certificates modulo 79. -/
noncomputable def e79x316 : Entry := ⟨((-90,-165,1170),(1110,-414,27),(-405,-1098,-186)),0,6,71⟩
/-- Rotation entry 317 in the panel certificates modulo 79. -/
noncomputable def e79x317 : Entry := ⟨((-160,-1145,260),(505,-304,-1028),(-1060,28,-529)),3,6,40⟩
/-- Rotation entry 318 in the panel certificates modulo 79. -/
noncomputable def e79x318 : Entry := ⟨((-90,-570,-1035),(-405,990,-510),(-1110,-315,270)),0,0,10⟩
/-- Rotation entry 319 in the panel certificates modulo 79. -/
noncomputable def e79x319 : Entry := ⟨((-1110,-315,-270),(-405,990,510),(90,570,-1035)),0,0,40⟩
/-- Rotation entry 320 in the panel certificates modulo 79. -/
noncomputable def e79x320 : Entry := ⟨((-315,-1050,-450),(1050,-450,315),(450,315,-1050)),0,0,52⟩
/-- Rotation entry 321 in the panel certificates modulo 79. -/
noncomputable def e79x321 : Entry := ⟨((-990,-645,90),(165,-90,1170),(-630,990,165)),0,0,61⟩
/-- Rotation entry 322 in the panel certificates modulo 79. -/
noncomputable def e79x322 : Entry := ⟨((-990,-630,-165),(-90,-165,1170),(-645,990,90)),0,0,71⟩
/-- Rotation entry 323 in the panel certificates modulo 79. -/
noncomputable def e79x323 : Entry := ⟨((-165,-630,-990),(90,990,-645),(-1170,165,90)),0,0,77⟩
/-- Rotation entry 324 in the panel certificates modulo 79. -/
noncomputable def e79x324 : Entry := ⟨((-400,-185,1100),(-1025,-400,-440),(440,-1100,-25)),3,0,2⟩
/-- Rotation entry 325 in the panel certificates modulo 79. -/
noncomputable def e79x325 : Entry := ⟨((-1100,-25,-440),(-185,1100,400),(-400,-440,1025)),3,0,35⟩
/-- Rotation entry 326 in the panel certificates modulo 79. -/
noncomputable def e79x326 : Entry := ⟨((-260,-340,1105),(-340,1105,260),(1105,260,340)),3,0,54⟩
/-- Rotation entry 327 in the panel certificates modulo 79. -/
noncomputable def e79x327 : Entry := ⟨((-295,-860,-760),(-1060,505,-160),(440,640,-895)),3,0,55⟩
/-- Rotation entry 328 in the panel certificates modulo 79. -/
noncomputable def e79x328 : Entry := ⟨((-920,-385,640),(-340,1120,185),(-665,-40,-980)),3,0,78⟩
/-- Rotation entry 329 in the panel certificates modulo 79. -/
noncomputable def e79x329 : Entry := ⟨((895,-760,160),(-440,-295,1060),(-640,-860,-505)),3,0,80⟩
/-- Rotation entry 330 in the panel certificates modulo 79. -/
noncomputable def e79x330 : Entry := ⟨((846,-522,645),(-603,246,990),(-570,-1035,-90)),0,1,5⟩
/-- Rotation entry 331 in the panel certificates modulo 79. -/
noncomputable def e79x331 : Entry := ⟨((-1002,-486,-405),(405,90,-1110),(486,-1077,90)),0,1,13⟩
/-- Rotation entry 332 in the panel certificates modulo 79. -/
noncomputable def e79x332 : Entry := ⟨((981,-342,570),(-570,90,1035),(-342,-1131,-90)),0,1,42⟩
/-- Rotation entry 333 in the panel certificates modulo 79. -/
noncomputable def e79x333 : Entry := ⟨((-165,-1170,90),(1098,-186,-405),(414,27,1110)),0,1,68⟩
/-- Rotation entry 334 in the panel certificates modulo 79. -/
noncomputable def e79x334 : Entry := ⟨((-90,-645,-990),(837,666,-510),(-834,738,-405)),0,1,79⟩
/-- Rotation entry 335 in the panel certificates modulo 79. -/
noncomputable def e79x335 : Entry := ⟨((981,-570,342),(342,-90,-1131),(-570,-1035,-90)),0,3,5⟩
/-- Rotation entry 336 in the panel certificates modulo 79. -/
noncomputable def e79x336 : Entry := ⟨((726,-315,882),(-693,570,774),(-630,-990,165)),0,3,66⟩
/-- Rotation entry 337 in the panel certificates modulo 79. -/
noncomputable def e79x337 : Entry := ⟨((138,-1134,-315),(-315,270,-1110),(1134,213,-270)),0,4,5⟩
/-- Rotation entry 338 in the panel certificates modulo 79. -/
noncomputable def e79x338 : Entry := ⟨((-651,-882,450),(-18,549,1050),(990,-570,315)),0,4,13⟩
/-- Rotation entry 339 in the panel certificates modulo 79. -/
noncomputable def e79x339 : Entry := ⟨((594,-942,-405),(990,405,510),(267,594,-990)),0,4,42⟩
/-- Rotation entry 340 in the panel certificates modulo 79. -/
noncomputable def e79x340 : Entry := ⟨((-603,-846,-570),(-990,645,90),(-246,-522,1035)),0,4,66⟩
/-- Rotation entry 341 in the panel certificates modulo 79. -/
noncomputable def e79x341 : Entry := ⟨((-726,-882,-315),(-693,774,-570),(-630,165,990)),0,4,68⟩
/-- Rotation entry 342 in the panel certificates modulo 79. -/
noncomputable def e79x342 : Entry := ⟨((315,-270,1110),(-450,1029,378),(-1050,-522,171)),0,6,5⟩
/-- Rotation entry 343 in the panel certificates modulo 79. -/
noncomputable def e79x343 : Entry := ⟨((-510,-1035,-270),(1035,-402,-414),(-270,414,-1077)),0,6,13⟩
/-- Rotation entry 344 in the panel certificates modulo 79. -/
noncomputable def e79x344 : Entry := ⟨((-510,-666,-837),(405,738,-834),(-990,645,90)),0,6,66⟩
/-- Rotation entry 345 in the panel certificates modulo 79. -/
noncomputable def e79x345 : Entry := ⟨((-510,-837,666),(-990,90,-645),(-405,834,738)),0,6,68⟩
/-- Rotation entry 346 in the panel certificates modulo 79. -/
noncomputable def e79x346 : Entry := ⟨((455,-1040,-340),(1012,260,559),(-416,-505,988)),3,3,13⟩
/-- Rotation entry 347 in the panel certificates modulo 79. -/
noncomputable def e79x347 : Entry := ⟨((431,-980,-508),(860,640,-505),(692,-185,944)),3,3,68⟩
/-- Rotation entry 348 in the panel certificates modulo 79. -/
noncomputable def e79x348 : Entry := ⟨((-700,-935,200),(-956,680,-167),(17,-260,-1156)),3,3,79⟩
/-- Rotation entry 349 in the panel certificates modulo 79. -/
noncomputable def e79x349 : Entry := ⟨((790,-395,790),(158,1106,395),(-869,-158,790)),1,4,0⟩
/-- Rotation entry 350 in the panel certificates modulo 79. -/
noncomputable def e79x350 : Entry := ⟨((-665,280,940),(760,865,280),(620,-760,665)),1,0,2⟩
/-- Rotation entry 351 in the panel certificates modulo 79. -/
noncomputable def e79x351 : Entry := ⟨((340,-785,820),(-20,-860,-815),(-1135,-220,260)),1,0,68⟩
/-- Rotation entry 352 in the panel certificates modulo 79. -/
noncomputable def e79x352 : Entry := ⟨((340,-185,1120),(-920,640,385),(-665,-980,40)),1,0,80⟩
/-- Rotation entry 353 in the panel certificates modulo 79. -/
noncomputable def e79x353 : Entry := ⟨((-785,-340,820),(-220,1135,260),(-860,20,-815)),3,0,77⟩
/-- Rotation entry 354 in the panel certificates modulo 79. -/
noncomputable def e79x354 : Entry := ⟨((-1050,-450,-315),(171,378,-1110),(-522,1029,270)),0,1,55⟩
/-- Rotation entry 355 in the panel certificates modulo 79. -/
noncomputable def e79x355 : Entry := ⟨((-630,-165,990),(693,774,570),(726,-882,315)),0,1,64⟩
/-- Rotation entry 356 in the panel certificates modulo 79. -/
noncomputable def e79x356 : Entry := ⟨((645,-990,-90),(846,603,-570),(-522,-246,-1035)),0,1,71⟩
/-- Rotation entry 357 in the panel certificates modulo 79. -/
noncomputable def e79x357 : Entry := ⟨((-1170,165,90),(186,1098,405),(27,-414,1110)),0,1,77⟩
/-- Rotation entry 358 in the panel certificates modulo 79. -/
noncomputable def e79x358 : Entry := ⟨((-462,-990,-459),(630,165,-990),(-891,630,-462)),0,3,64⟩
/-- Rotation entry 359 in the panel certificates modulo 79. -/
noncomputable def e79x359 : Entry := ⟨((-630,165,990),(-462,990,-459),(-891,-630,-462)),0,3,68⟩
/-- Rotation entry 360 in the panel certificates modulo 79. -/
noncomputable def e79x360 : Entry := ⟨((-882,315,726),(-774,-570,-693),(165,-990,630)),0,3,79⟩
/-- Rotation entry 361 in the panel certificates modulo 79. -/
noncomputable def e79x361 : Entry := ⟨((594,-942,-405),(990,405,510),(-267,-594,990)),0,4,42⟩
/-- Rotation entry 362 in the panel certificates modulo 79. -/
noncomputable def e79x362 : Entry := ⟨((-1050,-450,-315),(-549,882,570),(18,651,-990)),0,4,55⟩
/-- Rotation entry 363 in the panel certificates modulo 79. -/
noncomputable def e79x363 : Entry := ⟨((165,-1170,-90),(-414,27,-1110),(1098,186,-405)),0,4,64⟩
/-- Rotation entry 364 in the panel certificates modulo 79. -/
noncomputable def e79x364 : Entry := ⟨((-1035,-246,-522),(-570,603,846),(-90,-990,645)),0,6,77⟩
/-- Rotation entry 365 in the panel certificates modulo 79. -/
noncomputable def e79x365 : Entry := ⟨((580,-935,-440),(1012,616,25),(209,-388,1100)),1,1,10⟩
/-- Rotation entry 366 in the panel certificates modulo 79. -/
noncomputable def e79x366 : Entry := ⟨((385,-40,1120),(1064,385,-352),(352,-1120,-161)),3,3,42⟩
/-- Rotation entry 367 in the panel certificates modulo 79. -/
noncomputable def e79x367 : Entry := ⟨((400,-991,-512),(-1025,-112,-584),(-440,-640,895)),3,6,55⟩
/-- Rotation entry 368 in the panel certificates modulo 79. -/
noncomputable def e79x368 : Entry := ⟨((-665,-556,808),(340,785,820),(-920,692,-281)),3,6,64⟩
/-- Rotation entry 369 in the panel certificates modulo 79. -/
noncomputable def e79x369 : Entry := ⟨((-1035,270,-510),(90,1110,405),(-570,-315,990)),0,0,18⟩
/-- Rotation entry 370 in the panel certificates modulo 79. -/
noncomputable def e79x370 : Entry := ⟨((-570,-315,-990),(90,1110,-405),(-1035,270,510)),0,0,32⟩
/-- Rotation entry 371 in the panel certificates modulo 79. -/
noncomputable def e79x371 : Entry := ⟨((-630,-165,-990),(-165,1170,-90),(-990,-90,645)),0,0,65⟩
/-- Rotation entry 372 in the panel certificates modulo 79. -/
noncomputable def e79x372 : Entry := ⟨((-935,-440,580),(-680,865,-440),(-260,-680,-935)),1,0,5⟩
/-- Rotation entry 373 in the panel certificates modulo 79. -/
noncomputable def e79x373 : Entry := ⟨((385,-1120,40),(-920,-340,-665),(-640,-185,980)),3,0,5⟩
/-- Rotation entry 374 in the panel certificates modulo 79. -/
noncomputable def e79x374 : Entry := ⟨((942,-594,-405),(594,267,990),(-405,-990,510)),0,1,15⟩
/-- Rotation entry 375 in the panel certificates modulo 79. -/
noncomputable def e79x375 : Entry := ⟨((666,-837,510),(645,-90,-990),(-738,-834,-405)),0,1,73⟩
/-- Rotation entry 376 in the panel certificates modulo 79. -/
noncomputable def e79x376 : Entry := ⟨((-651,-990,18),(882,-570,549),(450,-315,-1050)),0,3,55⟩
/-- Rotation entry 377 in the panel certificates modulo 79. -/
noncomputable def e79x377 : Entry := ⟨((459,-990,-462),(990,165,630),(-462,-630,891)),0,3,73⟩
/-- Rotation entry 378 in the panel certificates modulo 79. -/
noncomputable def e79x378 : Entry := ⟨((-1179,-78,90),(-90,1170,-165),(-78,-171,-1170)),0,4,73⟩
/-- Rotation entry 379 in the panel certificates modulo 79. -/
noncomputable def e79x379 : Entry := ⟨((570,-774,-693),(-990,-165,-630),(-315,-882,726)),0,6,73⟩
/-- Rotation entry 380 in the panel certificates modulo 79. -/
noncomputable def e79x380 : Entry := ⟨((-948,711,0),(0,0,1185),(-711,-948,0)),0,1,0⟩
/-- Rotation entry 381 in the panel certificates modulo 79. -/
noncomputable def e79x381 : Entry := ⟨((90,-405,1110),(570,990,315),(-1035,510,270)),0,0,19⟩
/-- Rotation entry 382 in the panel certificates modulo 79. -/
noncomputable def e79x382 : Entry := ⟨((-90,-405,1110),(-570,990,315),(-1035,-510,-270)),0,0,22⟩
/-- Rotation entry 383 in the panel certificates modulo 79. -/
noncomputable def e79x383 : Entry := ⟨((-405,-1110,90),(510,-270,-1035),(990,-315,570)),0,0,34⟩
/-- Rotation entry 384 in the panel certificates modulo 79. -/
noncomputable def e79x384 : Entry := ⟨((-1050,315,450),(315,-450,1050),(-450,-1050,-315)),0,0,50⟩
/-- Rotation entry 385 in the panel certificates modulo 79. -/
noncomputable def e79x385 : Entry := ⟨((-760,-865,-280),(-665,280,940),(-620,760,-665)),1,0,2⟩
/-- Rotation entry 386 in the panel certificates modulo 79. -/
noncomputable def e79x386 : Entry := ⟨((-440,-1025,400),(-1100,400,-185),(-25,440,1100)),1,0,23⟩
/-- Rotation entry 387 in the panel certificates modulo 79. -/
noncomputable def e79x387 : Entry := ⟨((260,-1105,-340),(1105,340,-260),(-340,260,-1105)),1,0,56⟩
/-- Rotation entry 388 in the panel certificates modulo 79. -/
noncomputable def e79x388 : Entry := ⟨((-1040,-340,-455),(-95,1040,-560),(-560,455,940)),3,0,23⟩
/-- Rotation entry 389 in the panel certificates modulo 79. -/
noncomputable def e79x389 : Entry := ⟨((505,-1060,160),(860,295,-760),(-640,-440,-895)),3,0,56⟩
/-- Rotation entry 390 in the panel certificates modulo 79. -/
noncomputable def e79x390 : Entry := ⟨((-486,-1077,-90),(1002,-486,405),(405,-90,-1110)),0,4,38⟩
/-- Rotation entry 391 in the panel certificates modulo 79. -/
noncomputable def e79x391 : Entry := ⟨((-165,-630,990),(882,-726,-315),(-774,-693,-570)),0,4,58⟩
/-- Rotation entry 392 in the panel certificates modulo 79. -/
noncomputable def e79x392 : Entry := ⟨((-834,-738,405),(-837,666,-510),(-90,645,990)),0,4,78⟩
/-- Rotation entry 393 in the panel certificates modulo 79. -/
noncomputable def e79x393 : Entry := ⟨((-990,-462,-459),(-630,891,462),(165,630,-990)),0,6,58⟩
/-- Rotation entry 394 in the panel certificates modulo 79. -/
noncomputable def e79x394 : Entry := ⟨((-1064,-385,352),(385,-40,1120),(-352,1120,161)),3,3,42⟩
/-- Rotation entry 395 in the panel certificates modulo 79. -/
noncomputable def e79x395 : Entry := ⟨((-790,158,869),(-790,395,-790),(395,1106,158)),1,5,0⟩
/-- Rotation entry 396 in the panel certificates modulo 79. -/
noncomputable def e79x396 : Entry := ⟨((790,158,869),(790,395,-790),(-395,1106,158)),4,5,0⟩
/-- Rotation entry 397 in the panel certificates modulo 79. -/
noncomputable def e79x397 : Entry := ⟨((315,1110,270),(990,-405,510),(-570,-90,1035)),0,0,1⟩
/-- Rotation entry 398 in the panel certificates modulo 79. -/
noncomputable def e79x398 : Entry := ⟨((-1110,405,90),(-315,-990,570),(270,510,1035)),0,0,2⟩
/-- Rotation entry 399 in the panel certificates modulo 79. -/
noncomputable def e79x399 : Entry := ⟨((315,570,990),(270,-1035,510),(-1110,-90,405)),0,0,3⟩
/-- Rotation entry 400 in the panel certificates modulo 79. -/
noncomputable def e79x400 : Entry := ⟨((-570,1035,90),(-315,-270,1110),(990,510,405)),0,0,4⟩
/-- Rotation entry 401 in the panel certificates modulo 79. -/
noncomputable def e79x401 : Entry := ⟨((570,1035,90),(990,-510,-405),(-315,270,-1110)),0,0,5⟩
/-- Rotation entry 402 in the panel certificates modulo 79. -/
noncomputable def e79x402 : Entry := ⟨((-315,570,990),(-270,-1035,510),(1110,-90,405)),0,0,6⟩
/-- Rotation entry 403 in the panel certificates modulo 79. -/
noncomputable def e79x403 : Entry := ⟨((1110,405,90),(315,-990,570),(-270,510,1035)),0,0,7⟩
/-- Rotation entry 404 in the panel certificates modulo 79. -/
noncomputable def e79x404 : Entry := ⟨((-315,1110,270),(-990,-405,510),(570,-90,1035)),0,0,8⟩
/-- Rotation entry 405 in the panel certificates modulo 79. -/
noncomputable def e79x405 : Entry := ⟨((990,315,570),(-510,-270,1035),(-405,1110,90)),0,0,9⟩
/-- Rotation entry 406 in the panel certificates modulo 79. -/
noncomputable def e79x406 : Entry := ⟨((1110,270,315),(90,-1035,570),(-405,510,990)),0,0,11⟩
/-- Rotation entry 407 in the panel certificates modulo 79. -/
noncomputable def e79x407 : Entry := ⟨((-1110,270,315),(-90,-1035,570),(405,510,990)),0,0,14⟩
/-- Rotation entry 408 in the panel certificates modulo 79. -/
noncomputable def e79x408 : Entry := ⟨((-990,315,570),(510,-270,1035),(405,1110,90)),0,0,16⟩
/-- Rotation entry 409 in the panel certificates modulo 79. -/
noncomputable def e79x409 : Entry := ⟨((90,1110,405),(-1035,270,-510),(570,315,-990)),0,0,18⟩
/-- Rotation entry 410 in the panel certificates modulo 79. -/
noncomputable def e79x410 : Entry := ⟨((-510,405,990),(-270,-1110,315),(1035,-90,570)),0,0,20⟩
/-- Rotation entry 411 in the panel certificates modulo 79. -/
noncomputable def e79x411 : Entry := ⟨((510,405,990),(270,-1110,315),(-1035,-90,570)),0,0,21⟩
/-- Rotation entry 412 in the panel certificates modulo 79. -/
noncomputable def e79x412 : Entry := ⟨((-90,1110,405),(1035,270,-510),(-570,315,-990)),0,0,23⟩
/-- Rotation entry 413 in the panel certificates modulo 79. -/
noncomputable def e79x413 : Entry := ⟨((1035,90,570),(-510,-405,990),(-270,1110,315)),0,0,27⟩
/-- Rotation entry 414 in the panel certificates modulo 79. -/
noncomputable def e79x414 : Entry := ⟨((1035,510,-270),(-570,990,-315),(90,405,1110)),0,0,28⟩
/-- Rotation entry 415 in the panel certificates modulo 79. -/
noncomputable def e79x415 : Entry := ⟨((-1035,510,-270),(570,990,-315),(-90,405,1110)),0,0,29⟩
/-- Rotation entry 416 in the panel certificates modulo 79. -/
noncomputable def e79x416 : Entry := ⟨((-1035,90,570),(510,-405,990),(270,1110,315)),0,0,30⟩
/-- Rotation entry 417 in the panel certificates modulo 79. -/
noncomputable def e79x417 : Entry := ⟨((405,990,510),(1110,-315,-270),(90,-570,1035)),0,0,33⟩
/-- Rotation entry 418 in the panel certificates modulo 79. -/
noncomputable def e79x418 : Entry := ⟨((-990,570,315),(-405,-90,-1110),(-510,-1035,270)),0,0,35⟩
/-- Rotation entry 419 in the panel certificates modulo 79. -/
noncomputable def e79x419 : Entry := ⟨((990,570,315),(405,-90,-1110),(510,-1035,270)),0,0,38⟩
/-- Rotation entry 420 in the panel certificates modulo 79. -/
noncomputable def e79x420 : Entry := ⟨((-405,990,510),(-1110,-315,-270),(-90,-570,1035)),0,0,40⟩
/-- Rotation entry 421 in the panel certificates modulo 79. -/
noncomputable def e79x421 : Entry := ⟨((1110,405,-90),(315,-990,-570),(270,-510,1035)),0,0,41⟩
/-- Rotation entry 422 in the panel certificates modulo 79. -/
noncomputable def e79x422 : Entry := ⟨((-315,1110,-270),(570,-90,-1035),(990,405,510)),0,0,42⟩
/-- Rotation entry 423 in the panel certificates modulo 79. -/
noncomputable def e79x423 : Entry := ⟨((315,1110,-270),(-570,-90,-1035),(-990,405,510)),0,0,47⟩
/-- Rotation entry 424 in the panel certificates modulo 79. -/
noncomputable def e79x424 : Entry := ⟨((-1050,450,315),(-450,-315,-1050),(-315,-1050,450)),0,0,54⟩
/-- Rotation entry 425 in the panel certificates modulo 79. -/
noncomputable def e79x425 : Entry := ⟨((1050,450,315),(450,-315,-1050),(315,-1050,450)),0,0,55⟩
/-- Rotation entry 426 in the panel certificates modulo 79. -/
noncomputable def e79x426 : Entry := ⟨((165,1170,90),(990,-90,-645),(-630,165,-990)),0,0,57⟩
/-- Rotation entry 427 in the panel certificates modulo 79. -/
noncomputable def e79x427 : Entry := ⟨((-165,-90,1170),(990,-645,90),(630,990,165)),0,0,60⟩
/-- Rotation entry 428 in the panel certificates modulo 79. -/
noncomputable def e79x428 : Entry := ⟨((165,-90,1170),(-990,-645,90),(-630,990,165)),0,0,61⟩
/-- Rotation entry 429 in the panel certificates modulo 79. -/
noncomputable def e79x429 : Entry := ⟨((-165,1170,90),(-990,-90,-645),(630,165,-990)),0,0,64⟩
/-- Rotation entry 430 in the panel certificates modulo 79. -/
noncomputable def e79x430 : Entry := ⟨((-165,1170,-90),(-630,-165,-990),(990,90,-645)),0,0,65⟩
/-- Rotation entry 431 in the panel certificates modulo 79. -/
noncomputable def e79x431 : Entry := ⟨((630,990,-165),(990,-645,-90),(-165,-90,-1170)),0,0,66⟩
/-- Rotation entry 432 in the panel certificates modulo 79. -/
noncomputable def e79x432 : Entry := ⟨((-630,990,-165),(-990,-645,-90),(165,-90,-1170)),0,0,67⟩
/-- Rotation entry 433 in the panel certificates modulo 79. -/
noncomputable def e79x433 : Entry := ⟨((165,1170,-90),(630,-165,-990),(-990,90,-645)),0,0,68⟩
/-- Rotation entry 434 in the panel certificates modulo 79. -/
noncomputable def e79x434 : Entry := ⟨((90,165,1170),(-990,-630,165),(-645,990,-90)),0,0,69⟩
/-- Rotation entry 435 in the panel certificates modulo 79. -/
noncomputable def e79x435 : Entry := ⟨((-645,990,90),(990,630,165),(-90,-165,1170)),0,0,71⟩
/-- Rotation entry 436 in the panel certificates modulo 79. -/
noncomputable def e79x436 : Entry := ⟨((645,90,990),(-90,-1170,165),(990,-165,-630)),0,0,72⟩
/-- Rotation entry 437 in the panel certificates modulo 79. -/
noncomputable def e79x437 : Entry := ⟨((-645,90,990),(90,-1170,165),(-990,-165,-630)),0,0,73⟩
/-- Rotation entry 438 in the panel certificates modulo 79. -/
noncomputable def e79x438 : Entry := ⟨((645,990,90),(-990,630,165),(90,-165,1170)),0,0,74⟩
/-- Rotation entry 439 in the panel certificates modulo 79. -/
noncomputable def e79x439 : Entry := ⟨((-90,165,1170),(990,-630,165),(645,990,-90)),0,0,76⟩
/-- Rotation entry 440 in the panel certificates modulo 79. -/
noncomputable def e79x440 : Entry := ⟨((-90,645,990),(165,990,-630),(1170,-90,165)),0,0,78⟩
/-- Rotation entry 441 in the panel certificates modulo 79. -/
noncomputable def e79x441 : Entry := ⟨((90,645,990),(-165,990,-630),(-1170,-90,165)),0,0,79⟩
/-- Rotation entry 442 in the panel certificates modulo 79. -/
noncomputable def e79x442 : Entry := ⟨((-665,-620,760),(940,-665,280),(280,760,865)),1,0,25⟩
/-- Rotation entry 443 in the panel certificates modulo 79. -/
noncomputable def e79x443 : Entry := ⟨((1100,440,-25),(185,-400,1100),(-400,1025,440)),1,0,34⟩
/-- Rotation entry 444 in the panel certificates modulo 79. -/
noncomputable def e79x444 : Entry := ⟨((-580,440,935),(440,-865,680),(935,680,260)),1,0,36⟩
/-- Rotation entry 445 in the panel certificates modulo 79. -/
noncomputable def e79x445 : Entry := ⟨((-760,620,665),(-280,665,-940),(-865,-760,-280)),1,0,39⟩
/-- Rotation entry 446 in the panel certificates modulo 79. -/
noncomputable def e79x446 : Entry := ⟨((1040,560,95),(340,-455,-1040),(455,-940,560)),1,0,48⟩
/-- Rotation entry 447 in the panel certificates modulo 79. -/
noncomputable def e79x447 : Entry := ⟨((1060,160,505),(295,760,-860),(-440,895,640)),1,0,53⟩
/-- Rotation entry 448 in the panel certificates modulo 79. -/
noncomputable def e79x448 : Entry := ⟨((-700,935,200),(-560,-200,-1025),(-775,-700,560)),1,0,59⟩
/-- Rotation entry 449 in the panel certificates modulo 79. -/
noncomputable def e79x449 : Entry := ⟨((340,1120,-185),(920,-385,-640),(665,-40,980)),1,0,62⟩
/-- Rotation entry 450 in the panel certificates modulo 79. -/
noncomputable def e79x450 : Entry := ⟨((-40,665,980),(-385,920,-640),(-1120,-340,185)),1,0,75⟩
/-- Rotation entry 451 in the panel certificates modulo 79. -/
noncomputable def e79x451 : Entry := ⟨((665,-620,760),(-940,-665,280),(-280,760,865)),4,0,32⟩
/-- Rotation entry 452 in the panel certificates modulo 79. -/
noncomputable def e79x452 : Entry := ⟨((760,620,665),(280,665,-940),(865,-760,-280)),4,0,34⟩
/-- Rotation entry 453 in the panel certificates modulo 79. -/
noncomputable def e79x453 : Entry := ⟨((580,440,935),(-440,-865,680),(-935,680,260)),4,0,37⟩
/-- Rotation entry 454 in the panel certificates modulo 79. -/
noncomputable def e79x454 : Entry := ⟨((-1100,440,-25),(-185,-400,1100),(400,1025,440)),4,0,39⟩
/-- Rotation entry 455 in the panel certificates modulo 79. -/
noncomputable def e79x455 : Entry := ⟨((-1060,160,505),(-295,760,-860),(440,895,640)),4,0,56⟩
/-- Rotation entry 456 in the panel certificates modulo 79. -/
noncomputable def e79x456 : Entry := ⟨((-340,1120,-185),(-920,-385,-640),(-665,-40,980)),4,0,59⟩
/-- Rotation entry 457 in the panel certificates modulo 79. -/
noncomputable def e79x457 : Entry := ⟨((700,935,200),(560,-200,-1025),(775,-700,560)),4,0,62⟩
/-- Rotation entry 458 in the panel certificates modulo 79. -/
noncomputable def e79x458 : Entry := ⟨((40,665,980),(385,920,-640),(1120,-340,185)),4,0,70⟩
/-- Rotation entry 459 in the panel certificates modulo 79. -/
noncomputable def e79x459 : Entry := ⟨((270,918,-699),(-1035,510,270),(510,549,918)),0,6,19⟩
/-- Rotation entry 460 in the panel certificates modulo 79. -/
noncomputable def e79x460 : Entry := ⟨((-270,918,-699),(-1035,-510,-270),(-510,549,918)),0,6,22⟩
/-- Rotation entry 461 in the panel certificates modulo 79. -/
noncomputable def e79x461 : Entry := ⟨((165,414,1098),(1170,27,-186),(-90,1110,-405)),0,6,25⟩
/-- Rotation entry 462 in the panel certificates modulo 79. -/
noncomputable def e79x462 : Entry := ⟨((-165,414,1098),(-1170,27,-186),(90,1110,-405)),0,6,32⟩
/-- Rotation entry 463 in the panel certificates modulo 79. -/
noncomputable def e79x463 : Entry := ⟨((-645,-666,738),(990,-510,405),(90,837,834)),0,6,43⟩
/-- Rotation entry 464 in the panel certificates modulo 79. -/
noncomputable def e79x464 : Entry := ⟨((645,-666,738),(-990,-510,405),(-90,837,834)),0,6,46⟩
/-- Rotation entry 465 in the panel certificates modulo 79. -/
noncomputable def e79x465 : Entry := ⟨((-1110,405,-90),(405,1002,-486),(90,486,1077)),0,6,48⟩
/-- Rotation entry 466 in the panel certificates modulo 79. -/
noncomputable def e79x466 : Entry := ⟨((-315,1050,450),(-570,-549,882),(990,18,651)),0,6,49⟩
/-- Rotation entry 467 in the panel certificates modulo 79. -/
noncomputable def e79x467 : Entry := ⟨((-990,18,651),(570,-549,882),(315,1050,450)),0,6,52⟩
/-- Rotation entry 468 in the panel certificates modulo 79. -/
noncomputable def e79x468 : Entry := ⟨((-90,1170,165),(405,186,-1098),(-1110,-27,-414)),0,6,70⟩
/-- Rotation entry 469 in the panel certificates modulo 79. -/
noncomputable def e79x469 : Entry := ⟨((90,1170,165),(-405,186,-1098),(1110,-27,-414)),0,6,75⟩
/-- Rotation entry 470 in the panel certificates modulo 79. -/
noncomputable def e79x470 : Entry := ⟨((400,769,808),(-1025,592,-56),(440,680,-865)),1,6,10⟩
/-- Rotation entry 471 in the panel certificates modulo 79. -/
noncomputable def e79x471 : Entry := ⟨((340,559,988),(-455,1012,-416),(1040,260,-505)),1,6,15⟩
/-- Rotation entry 472 in the panel certificates modulo 79. -/
noncomputable def e79x472 : Entry := ⟨((1060,529,28),(160,-260,-1145),(-505,1028,-304)),1,6,37⟩
/-- Rotation entry 473 in the panel certificates modulo 79. -/
noncomputable def e79x473 : Entry := ⟨((-340,559,988),(455,1012,-416),(-1040,260,-505)),4,6,10⟩
/-- Rotation entry 474 in the panel certificates modulo 79. -/
noncomputable def e79x474 : Entry := ⟨((-1060,529,28),(-160,-260,-1145),(505,1028,-304)),4,6,36⟩
/-- Rotation entry 475 in the panel certificates modulo 79. -/
noncomputable def e79x475 : Entry := ⟨((-455,1088,116),(340,260,-1105),(-1040,-391,-412)),4,6,53⟩
/-- Rotation entry 476 in the panel certificates modulo 79. -/
noncomputable def e79x476 : Entry := ⟨((-315,-990,570),(-270,-510,-1035),(-1110,405,90)),0,0,2⟩
/-- Rotation entry 477 in the panel certificates modulo 79. -/
noncomputable def e79x477 : Entry := ⟨((315,570,990),(-270,1035,-510),(-1110,-90,405)),0,0,3⟩
/-- Rotation entry 478 in the panel certificates modulo 79. -/
noncomputable def e79x478 : Entry := ⟨((990,-510,-405),(570,1035,90),(315,-270,1110)),0,0,5⟩
/-- Rotation entry 479 in the panel certificates modulo 79. -/
noncomputable def e79x479 : Entry := ⟨((-315,570,990),(270,1035,-510),(1110,-90,405)),0,0,6⟩
/-- Rotation entry 480 in the panel certificates modulo 79. -/
noncomputable def e79x480 : Entry := ⟨((315,-990,570),(270,-510,-1035),(1110,405,90)),0,0,7⟩
/-- Rotation entry 481 in the panel certificates modulo 79. -/
noncomputable def e79x481 : Entry := ⟨((405,510,990),(-1110,270,315),(90,1035,-570)),0,0,14⟩
/-- Rotation entry 482 in the panel certificates modulo 79. -/
noncomputable def e79x482 : Entry := ⟨((510,-270,1035),(-990,315,570),(-405,-1110,-90)),0,0,16⟩
/-- Rotation entry 483 in the panel certificates modulo 79. -/
noncomputable def e79x483 : Entry := ⟨((1035,90,570),(270,-1110,-315),(510,405,-990)),0,0,27⟩
/-- Rotation entry 484 in the panel certificates modulo 79. -/
noncomputable def e79x484 : Entry := ⟨((90,405,1110),(-1035,-510,270),(-570,990,-315)),0,0,28⟩
/-- Rotation entry 485 in the panel certificates modulo 79. -/
noncomputable def e79x485 : Entry := ⟨((1110,-270,315),(-90,-1035,-570),(-405,-510,990)),0,0,36⟩
/-- Rotation entry 486 in the panel certificates modulo 79. -/
noncomputable def e79x486 : Entry := ⟨((270,1035,510),(-1110,90,405),(315,-570,990)),0,0,44⟩
/-- Rotation entry 487 in the panel certificates modulo 79. -/
noncomputable def e79x487 : Entry := ⟨((990,-405,-510),(-315,-1110,270),(570,90,1035)),0,0,47⟩
/-- Rotation entry 488 in the panel certificates modulo 79. -/
noncomputable def e79x488 : Entry := ⟨((-1050,-450,315),(315,-1050,-450),(450,-315,1050)),0,0,49⟩
/-- Rotation entry 489 in the panel certificates modulo 79. -/
noncomputable def e79x489 : Entry := ⟨((1050,-450,315),(-315,-1050,-450),(-450,-315,1050)),0,0,52⟩
/-- Rotation entry 490 in the panel certificates modulo 79. -/
noncomputable def e79x490 : Entry := ⟨((315,450,1050),(-450,1050,-315),(1050,315,-450)),0,0,53⟩
/-- Rotation entry 491 in the panel certificates modulo 79. -/
noncomputable def e79x491 : Entry := ⟨((450,315,1050),(-1050,450,315),(315,1050,-450)),0,0,54⟩
/-- Rotation entry 492 in the panel certificates modulo 79. -/
noncomputable def e79x492 : Entry := ⟨((-315,450,1050),(450,1050,-315),(-1050,315,-450)),0,0,56⟩
/-- Rotation entry 493 in the panel certificates modulo 79. -/
noncomputable def e79x493 : Entry := ⟨((165,1170,90),(990,-90,-645),(630,-165,990)),0,0,57⟩
/-- Rotation entry 494 in the panel certificates modulo 79. -/
noncomputable def e79x494 : Entry := ⟨((1170,90,165),(90,645,-990),(165,-990,-630)),0,0,62⟩
/-- Rotation entry 495 in the panel certificates modulo 79. -/
noncomputable def e79x495 : Entry := ⟨((90,-1170,-165),(990,165,-630),(645,-90,990)),0,0,70⟩
/-- Rotation entry 496 in the panel certificates modulo 79. -/
noncomputable def e79x496 : Entry := ⟨((455,-340,1040),(-940,455,560),(-560,-1040,-95)),1,0,9⟩
/-- Rotation entry 497 in the panel certificates modulo 79. -/
noncomputable def e79x497 : Entry := ⟨((940,175,700),(175,1060,-500),(700,-500,-815)),1,0,31⟩
/-- Rotation entry 498 in the panel certificates modulo 79. -/
noncomputable def e79x498 : Entry := ⟨((185,-400,1100),(-400,1025,440),(-1100,-440,25)),1,0,34⟩
/-- Rotation entry 499 in the panel certificates modulo 79. -/
noncomputable def e79x499 : Entry := ⟨((-160,260,1145),(545,1040,-160),(1040,-505,260)),1,0,37⟩
/-- Rotation entry 500 in the panel certificates modulo 79. -/
noncomputable def e79x500 : Entry := ⟨((-500,-815,700),(-175,-700,-940),(1060,-500,175)),1,0,42⟩
/-- Rotation entry 501 in the panel certificates modulo 79. -/
noncomputable def e79x501 : Entry := ⟨((-20,340,1135),(860,785,-220),(815,-820,260)),1,0,45⟩
/-- Rotation entry 502 in the panel certificates modulo 79. -/
noncomputable def e79x502 : Entry := ⟨((160,505,1060),(-895,-640,440),(-760,860,-295)),1,0,50⟩
/-- Rotation entry 503 in the panel certificates modulo 79. -/
noncomputable def e79x503 : Entry := ⟨((1060,-440,295),(-160,-895,-760),(-505,-640,860)),1,0,72⟩
/-- Rotation entry 504 in the panel certificates modulo 79. -/
noncomputable def e79x504 : Entry := ⟨((-820,-340,785),(-815,-20,-860),(-260,1135,220)),1,0,76⟩
/-- Rotation entry 505 in the panel certificates modulo 79. -/
noncomputable def e79x505 : Entry := ⟨((405,-990,510),(-738,-645,-666),(-834,90,837)),0,3,10⟩
/-- Rotation entry 506 in the panel certificates modulo 79. -/
noncomputable def e79x506 : Entry := ⟨((1110,-315,270),(171,1050,522),(-378,-450,1029)),0,3,15⟩
/-- Rotation entry 507 in the panel certificates modulo 79. -/
noncomputable def e79x507 : Entry := ⟨((693,-630,726),(-570,-990,-315),(-774,165,882)),0,3,19⟩
/-- Rotation entry 508 in the panel certificates modulo 79. -/
noncomputable def e79x508 : Entry := ⟨((774,-570,693),(882,315,-726),(-165,-990,-630)),0,3,59⟩
/-- Rotation entry 509 in the panel certificates modulo 79. -/
noncomputable def e79x509 : Entry := ⟨((-630,-165,990),(-462,-990,-459),(891,-630,462)),0,3,64⟩
/-- Rotation entry 510 in the panel certificates modulo 79. -/
noncomputable def e79x510 : Entry := ⟨((-165,90,1170),(414,1110,-27),(1098,-405,186)),0,3,67⟩
/-- Rotation entry 511 in the panel certificates modulo 79. -/
noncomputable def e79x511 : Entry := ⟨((337,340,1084),(-1100,-185,400),(-284,1120,-263)),1,3,29⟩
/-- Rotation entry 512 in the panel certificates modulo 79. -/
noncomputable def e79x512 : Entry := ⟨((-1110,-270,315),(90,-1035,-570),(405,-510,990)),0,0,37⟩
/-- Rotation entry 513 in the panel certificates modulo 79. -/
noncomputable def e79x513 : Entry := ⟨((-270,1035,510),(1110,90,405),(-315,-570,990)),0,0,45⟩
/-- Rotation entry 514 in the panel certificates modulo 79. -/
noncomputable def e79x514 : Entry := ⟨((-450,315,1050),(1050,450,315),(-315,1050,-450)),0,0,55⟩
/-- Rotation entry 515 in the panel certificates modulo 79. -/
noncomputable def e79x515 : Entry := ⟨((-1040,-455,340),(-95,-560,-1040),(560,-940,455)),1,0,19⟩
/-- Rotation entry 516 in the panel certificates modulo 79. -/
noncomputable def e79x516 : Entry := ⟨((440,-580,935),(865,-440,-680),(680,935,260)),1,0,27⟩
/-- Rotation entry 517 in the panel certificates modulo 79. -/
noncomputable def e79x517 : Entry := ⟨((-185,-980,640),(-1120,-40,-385),(-340,665,920)),1,0,30⟩
/-- Rotation entry 518 in the panel certificates modulo 79. -/
noncomputable def e79x518 : Entry := ⟨((935,-580,440),(-260,-935,-680),(-680,-440,865)),1,0,47⟩
/-- Rotation entry 519 in the panel certificates modulo 79. -/
noncomputable def e79x519 : Entry := ⟨((-340,455,1040),(1040,560,95),(-455,940,-560)),1,0,48⟩
/-- Rotation entry 520 in the panel certificates modulo 79. -/
noncomputable def e79x520 : Entry := ⟨((-895,-640,440),(-160,-505,-1060),(760,-860,295)),1,0,50⟩
/-- Rotation entry 521 in the panel certificates modulo 79. -/
noncomputable def e79x521 : Entry := ⟨((-185,340,1120),(-980,-665,40),(-640,920,-385)),1,0,57⟩
/-- Rotation entry 522 in the panel certificates modulo 79. -/
noncomputable def e79x522 : Entry := ⟨((-990,315,570),(18,1050,-549),(651,450,882)),0,3,16⟩
/-- Rotation entry 523 in the panel certificates modulo 79. -/
noncomputable def e79x523 : Entry := ⟨((27,-1110,414),(-1170,-90,-165),(186,-405,-1098)),0,3,62⟩
/-- Rotation entry 524 in the panel certificates modulo 79. -/
noncomputable def e79x524 : Entry := ⟨((-570,1035,90),(-990,-510,-405),(315,270,-1110)),0,0,4⟩
/-- Rotation entry 525 in the panel certificates modulo 79. -/
noncomputable def e79x525 : Entry := ⟨((570,1035,90),(315,-270,1110),(-990,510,405)),0,0,5⟩
/-- Rotation entry 526 in the panel certificates modulo 79. -/
noncomputable def e79x526 : Entry := ⟨((-1110,405,-90),(-315,-990,-570),(-270,-510,1035)),0,0,48⟩
/-- Rotation entry 527 in the panel certificates modulo 79. -/
noncomputable def e79x527 : Entry := ⟨((-1040,560,95),(-340,-455,-1040),(-455,-940,560)),4,0,41⟩
/-- Rotation entry 528 in the panel certificates modulo 79. -/
noncomputable def e79x528 : Entry := ⟨((270,918,-699),(1035,-510,-270),(510,549,918)),0,6,19⟩
/-- Rotation entry 529 in the panel certificates modulo 79. -/
noncomputable def e79x529 : Entry := ⟨((1110,405,-90),(-405,1002,-486),(-90,486,1077)),0,6,41⟩
/-- Rotation entry 530 in the panel certificates modulo 79. -/
noncomputable def e79x530 : Entry := ⟨((990,18,651),(-570,-549,882),(-315,1050,450)),0,6,49⟩
/-- Rotation entry 531 in the panel certificates modulo 79. -/
noncomputable def e79x531 : Entry := ⟨((315,1050,450),(570,-549,882),(-990,18,651)),0,6,52⟩
/-- Rotation entry 532 in the panel certificates modulo 79. -/
noncomputable def e79x532 : Entry := ⟨((455,1088,116),(-340,260,-1105),(1040,-391,-412)),1,6,56⟩
/-- Rotation entry 533 in the panel certificates modulo 79. -/
noncomputable def e79x533 : Entry := ⟨((-400,769,808),(1025,592,-56),(-440,680,-865)),4,6,15⟩
/-- Rotation entry 534 in the panel certificates modulo 79. -/
noncomputable def e79x534 : Entry := ⟨((-405,510,990),(1110,270,315),(-90,1035,-570)),0,0,11⟩
/-- Rotation entry 535 in the panel certificates modulo 79. -/
noncomputable def e79x535 : Entry := ⟨((-90,405,1110),(1035,-510,270),(570,990,-315)),0,0,29⟩
/-- Rotation entry 536 in the panel certificates modulo 79. -/
noncomputable def e79x536 : Entry := ⟨((-90,-1170,-165),(-990,165,-630),(-645,-90,990)),0,0,75⟩
/-- Rotation entry 537 in the panel certificates modulo 79. -/
noncomputable def e79x537 : Entry := ⟨((1040,-455,340),(95,-560,-1040),(-560,-940,455)),4,0,22⟩
/-- Rotation entry 538 in the panel certificates modulo 79. -/
noncomputable def e79x538 : Entry := ⟨((-940,175,700),(-175,1060,-500),(-700,-500,-815)),4,0,26⟩
/-- Rotation entry 539 in the panel certificates modulo 79. -/
noncomputable def e79x539 : Entry := ⟨((185,-980,640),(1120,-40,-385),(340,665,920)),4,0,27⟩
/-- Rotation entry 540 in the panel certificates modulo 79. -/
noncomputable def e79x540 : Entry := ⟨((-440,-580,935),(-865,-440,-680),(-680,935,260)),4,0,30⟩
/-- Rotation entry 541 in the panel certificates modulo 79. -/
noncomputable def e79x541 : Entry := ⟨((340,455,1040),(-1040,560,95),(455,940,-560)),4,0,41⟩
/-- Rotation entry 542 in the panel certificates modulo 79. -/
noncomputable def e79x542 : Entry := ⟨((-935,-580,440),(260,-935,-680),(680,-440,865)),4,0,42⟩
/-- Rotation entry 543 in the panel certificates modulo 79. -/
noncomputable def e79x543 : Entry := ⟨((895,-640,440),(160,-505,-1060),(-760,-860,295)),4,0,51⟩
/-- Rotation entry 544 in the panel certificates modulo 79. -/
noncomputable def e79x544 : Entry := ⟨((185,340,1120),(980,-665,40),(640,920,-385)),4,0,64⟩
/-- Rotation entry 545 in the panel certificates modulo 79. -/
noncomputable def e79x545 : Entry := ⟨((990,315,570),(-18,1050,-549),(-651,450,882)),0,2,9⟩
/-- Rotation entry 546 in the panel certificates modulo 79. -/
noncomputable def e79x546 : Entry := ⟨((-1110,-315,270),(-171,1050,522),(378,-450,1029)),0,2,10⟩
/-- Rotation entry 547 in the panel certificates modulo 79. -/
noncomputable def e79x547 : Entry := ⟨((-405,-990,510),(738,-645,-666),(834,90,837)),0,2,15⟩
/-- Rotation entry 548 in the panel certificates modulo 79. -/
noncomputable def e79x548 : Entry := ⟨((630,-165,990),(462,-990,-459),(-891,-630,462)),0,2,57⟩
/-- Rotation entry 549 in the panel certificates modulo 79. -/
noncomputable def e79x549 : Entry := ⟨((-27,-1110,414),(1170,-90,-165),(-186,-405,-1098)),0,2,59⟩
/-- Rotation entry 550 in the panel certificates modulo 79. -/
noncomputable def e79x550 : Entry := ⟨((-774,-570,693),(-882,315,-726),(165,-990,-630)),0,2,62⟩
/-- Rotation entry 551 in the panel certificates modulo 79. -/
noncomputable def e79x551 : Entry := ⟨((165,90,1170),(-414,1110,-27),(-1098,-405,186)),0,2,66⟩
/-- Rotation entry 552 in the panel certificates modulo 79. -/
noncomputable def e79x552 : Entry := ⟨((-337,340,1084),(1100,-185,400),(284,1120,-263)),4,2,28⟩
/-- Rotation entry 553 in the panel certificates modulo 79. -/
noncomputable def e79x553 : Entry := ⟨((-990,-510,-405),(-570,1035,90),(-315,-270,1110)),0,0,4⟩
/-- Rotation entry 554 in the panel certificates modulo 79. -/
noncomputable def e79x554 : Entry := ⟨((-510,-270,1035),(990,315,570),(405,-1110,-90)),0,0,9⟩
/-- Rotation entry 555 in the panel certificates modulo 79. -/
noncomputable def e79x555 : Entry := ⟨((-1035,90,570),(-270,-1110,-315),(-510,405,-990)),0,0,30⟩
/-- Rotation entry 556 in the panel certificates modulo 79. -/
noncomputable def e79x556 : Entry := ⟨((-990,-405,-510),(315,-1110,270),(-570,90,1035)),0,0,42⟩
/-- Rotation entry 557 in the panel certificates modulo 79. -/
noncomputable def e79x557 : Entry := ⟨((-1170,90,165),(-90,645,-990),(-165,-990,-630)),0,0,59⟩
/-- Rotation entry 558 in the panel certificates modulo 79. -/
noncomputable def e79x558 : Entry := ⟨((-165,1170,90),(-990,-90,-645),(-630,-165,990)),0,0,64⟩
/-- Rotation entry 559 in the panel certificates modulo 79. -/
noncomputable def e79x559 : Entry := ⟨((-455,-340,1040),(940,455,560),(560,-1040,-95)),4,0,16⟩
/-- Rotation entry 560 in the panel certificates modulo 79. -/
noncomputable def e79x560 : Entry := ⟨((160,260,1145),(-545,1040,-160),(-1040,-505,260)),4,0,36⟩
/-- Rotation entry 561 in the panel certificates modulo 79. -/
noncomputable def e79x561 : Entry := ⟨((-185,-400,1100),(400,1025,440),(1100,-440,25)),4,0,39⟩
/-- Rotation entry 562 in the panel certificates modulo 79. -/
noncomputable def e79x562 : Entry := ⟨((20,340,1135),(-860,785,-220),(-815,-820,260)),4,0,44⟩
/-- Rotation entry 563 in the panel certificates modulo 79. -/
noncomputable def e79x563 : Entry := ⟨((500,-815,700),(175,-700,-940),(-1060,-500,175)),4,0,47⟩
/-- Rotation entry 564 in the panel certificates modulo 79. -/
noncomputable def e79x564 : Entry := ⟨((-160,505,1060),(895,-640,440),(760,860,-295)),4,0,51⟩
/-- Rotation entry 565 in the panel certificates modulo 79. -/
noncomputable def e79x565 : Entry := ⟨((820,-340,785),(815,-20,-860),(260,1135,220)),4,0,69⟩
/-- Rotation entry 566 in the panel certificates modulo 79. -/
noncomputable def e79x566 : Entry := ⟨((-1060,-440,295),(160,-895,-760),(505,-640,860)),4,0,73⟩
/-- Rotation entry 567 in the panel certificates modulo 79. -/
noncomputable def e79x567 : Entry := ⟨((-693,-630,726),(570,-990,-315),(774,165,882)),0,2,22⟩
/-- Rotation entry 568 in the panel certificates modulo 79. -/
noncomputable def e79x568 : Entry := ⟨((948,0,-711),(0,1185,0),(-711,0,-948)),0,2,0⟩
/-- Rotation entry 569 in the panel certificates modulo 79. -/
noncomputable def e79x569 : Entry := ⟨((790,790,395),(-395,-158,1106),(790,-869,158)),2,5,0⟩
/-- Rotation entry 570 in the panel certificates modulo 79. -/
noncomputable def e79x570 : Entry := ⟨((869,-158,-790),(-790,-395,-790),(158,-1106,395)),3,1,0⟩
/-- Rotation entry 571 in the panel certificates modulo 79. -/
noncomputable def e79x571 : Entry := ⟨((790,395,-790),(790,158,869),(395,-1106,-158)),4,5,0⟩
/-- Rotation entry 572 in the panel certificates modulo 79. -/
noncomputable def e79x572 : Entry := ⟨((-948,0,-711),(0,1185,0),(711,0,-948)),0,3,0⟩
/-- Rotation entry 573 in the panel certificates modulo 79. -/
noncomputable def e79x573 : Entry := ⟨((-790,395,-790),(-790,158,869),(-395,-1106,-158)),1,5,0⟩
/-- Rotation entry 574 in the panel certificates modulo 79. -/
noncomputable def e79x574 : Entry := ⟨((-869,-158,-790),(790,-395,-790),(-158,-1106,395)),2,4,0⟩
/-- Rotation entry 575 in the panel certificates modulo 79. -/
noncomputable def e79x575 : Entry := ⟨((-790,790,395),(395,-158,1106),(-790,-869,158)),3,5,0⟩
/-- Rotation entry 576 in the panel certificates modulo 79. -/
noncomputable def e79x576 : Entry := ⟨((1110,90,405),(-270,1035,510),(315,570,-990)),0,0,45⟩
/-- Rotation entry 577 in the panel certificates modulo 79. -/
noncomputable def e79x577 : Entry := ⟨((-440,-1100,-25),(1025,-400,-440),(400,-185,1100)),2,0,7⟩
/-- Rotation entry 578 in the panel certificates modulo 79. -/
noncomputable def e79x578 : Entry := ⟨((340,-665,920),(-1120,-40,385),(-185,-980,-640)),2,0,20⟩
/-- Rotation entry 579 in the panel certificates modulo 79. -/
noncomputable def e79x579 : Entry := ⟨((700,-815,500),(-175,500,1060),(940,700,-175)),2,0,27⟩
/-- Rotation entry 580 in the panel certificates modulo 79. -/
noncomputable def e79x580 : Entry := ⟨((-280,-865,760),(-665,760,620),(940,280,665)),2,0,28⟩
/-- Rotation entry 581 in the panel certificates modulo 79. -/
noncomputable def e79x581 : Entry := ⟨((-40,-1120,385),(-980,-185,-640),(665,-340,-920)),2,0,37⟩
/-- Rotation entry 582 in the panel certificates modulo 79. -/
noncomputable def e79x582 : Entry := ⟨((860,-760,295),(505,160,-1060),(-640,-895,-440)),2,0,49⟩
/-- Rotation entry 583 in the panel certificates modulo 79. -/
noncomputable def e79x583 : Entry := ⟨((895,-440,-640),(760,295,860),(-160,-1060,505)),2,0,52⟩
/-- Rotation entry 584 in the panel certificates modulo 79. -/
noncomputable def e79x584 : Entry := ⟨((785,-820,340),(860,815,-20),(-220,260,1135)),2,0,59⟩
/-- Rotation entry 585 in the panel certificates modulo 79. -/
noncomputable def e79x585 : Entry := ⟨((-200,-1025,560),(-700,560,775),(935,200,700)),2,0,69⟩
/-- Rotation entry 586 in the panel certificates modulo 79. -/
noncomputable def e79x586 : Entry := ⟨((1110,-90,405),(414,165,-1098),(-27,-1170,-186)),0,2,6⟩
/-- Rotation entry 587 in the panel certificates modulo 79. -/
noncomputable def e79x587 : Entry := ⟨((-246,-990,-603),(-1035,-90,570),(522,-645,846)),0,2,21⟩
/-- Rotation entry 588 in the panel certificates modulo 79. -/
noncomputable def e79x588 : Entry := ⟨((693,-630,-726),(570,990,-315),(774,-165,882)),0,2,29⟩
/-- Rotation entry 589 in the panel certificates modulo 79. -/
noncomputable def e79x589 : Entry := ⟨((837,-90,-834),(510,990,405),(666,-645,738)),0,2,31⟩
/-- Rotation entry 590 in the panel certificates modulo 79. -/
noncomputable def e79x590 : Entry := ⟨((-246,-1035,522),(-603,570,846),(-990,-90,-645)),0,2,64⟩
/-- Rotation entry 591 in the panel certificates modulo 79. -/
noncomputable def e79x591 : Entry := ⟨((882,315,726),(165,990,-630),(-774,570,693)),0,2,78⟩
/-- Rotation entry 592 in the panel certificates modulo 79. -/
noncomputable def e79x592 : Entry := ⟨((270,-1035,510),(-414,402,1035),(-1077,-414,-270)),0,4,3⟩
/-- Rotation entry 593 in the panel certificates modulo 79. -/
noncomputable def e79x593 : Entry := ⟨((246,-603,990),(-1035,-570,-90),(522,-846,-645)),0,4,24⟩
/-- Rotation entry 594 in the panel certificates modulo 79. -/
noncomputable def e79x594 : Entry := ⟨((510,-990,405),(-270,315,1110),(1035,570,90)),0,0,24⟩
/-- Rotation entry 595 in the panel certificates modulo 79. -/
noncomputable def e79x595 : Entry := ⟨((760,-620,665),(-280,665,940),(865,760,-280)),2,0,9⟩
/-- Rotation entry 596 in the panel certificates modulo 79. -/
noncomputable def e79x596 : Entry := ⟨((865,-680,440),(680,260,-935),(440,935,580)),2,0,26⟩
/-- Rotation entry 597 in the panel certificates modulo 79. -/
noncomputable def e79x597 : Entry := ⟨((-260,-680,935),(-680,865,440),(935,440,580)),2,0,43⟩
/-- Rotation entry 598 in the panel certificates modulo 79. -/
noncomputable def e79x598 : Entry := ⟨((500,-700,-815),(-1060,-175,-500),(-175,-940,700)),2,0,46⟩
/-- Rotation entry 599 in the panel certificates modulo 79. -/
noncomputable def e79x599 : Entry := ⟨((-160,-505,1060),(-760,860,295),(895,640,440)),2,0,56⟩
/-- Rotation entry 600 in the panel certificates modulo 79. -/
noncomputable def e79x600 : Entry := ⟨((1060,295,440),(160,760,-895),(505,-860,-640)),2,0,76⟩
/-- Rotation entry 601 in the panel certificates modulo 79. -/
noncomputable def e79x601 : Entry := ⟨((640,-860,-505),(-440,295,-1060),(895,760,-160)),2,0,77⟩
/-- Rotation entry 602 in the panel certificates modulo 79. -/
noncomputable def e79x602 : Entry := ⟨((1025,-440,400),(-440,-25,1100),(400,1100,185)),4,0,3⟩
/-- Rotation entry 603 in the panel certificates modulo 79. -/
noncomputable def e79x603 : Entry := ⟨((260,-815,820),(220,860,785),(1135,20,-340)),4,0,9⟩
/-- Rotation entry 604 in the panel certificates modulo 79. -/
noncomputable def e79x604 : Entry := ⟨((175,-1060,500),(-940,175,700),(700,500,815)),4,0,26⟩
/-- Rotation entry 605 in the panel certificates modulo 79. -/
noncomputable def e79x605 : Entry := ⟨((185,-980,640),(340,665,920),(1120,-40,-385)),4,0,27⟩
/-- Rotation entry 606 in the panel certificates modulo 79. -/
noncomputable def e79x606 : Entry := ⟨((385,-1120,-40),(920,340,-665),(-640,-185,-980)),4,0,43⟩
/-- Rotation entry 607 in the panel certificates modulo 79. -/
noncomputable def e79x607 : Entry := ⟨((-160,-1040,-545),(-1145,260,-160),(260,505,-1040)),4,0,46⟩
/-- Rotation entry 608 in the panel certificates modulo 79. -/
noncomputable def e79x608 : Entry := ⟨((665,40,-980),(-920,-385,-640),(340,-1120,185)),4,0,59⟩
/-- Rotation entry 609 in the panel certificates modulo 79. -/
noncomputable def e79x609 : Entry := ⟨((-40,-980,-665),(-385,640,-920),(1120,185,-340)),4,0,76⟩
/-- Rotation entry 610 in the panel certificates modulo 79. -/
noncomputable def e79x610 : Entry := ⟨((882,-774,165),(726,693,-630),(315,570,990)),0,1,3⟩
/-- Rotation entry 611 in the panel certificates modulo 79. -/
noncomputable def e79x611 : Entry := ⟨((-27,-186,1170),(-1110,-405,-90),(414,-1098,-165)),0,1,7⟩
/-- Rotation entry 612 in the panel certificates modulo 79. -/
noncomputable def e79x612 : Entry := ⟨((1035,-270,510),(414,1077,-270),(402,-414,-1035)),0,1,18⟩
/-- Rotation entry 613 in the panel certificates modulo 79. -/
noncomputable def e79x613 : Entry := ⟨((-450,-1050,315),(-882,549,570),(-651,-18,-990)),0,1,56⟩
/-- Rotation entry 614 in the panel certificates modulo 79. -/
noncomputable def e79x614 : Entry := ⟨((645,-990,90),(846,603,570),(522,246,-1035)),0,1,69⟩
/-- Rotation entry 615 in the panel certificates modulo 79. -/
noncomputable def e79x615 : Entry := ⟨((834,-738,405),(837,666,-510),(90,645,990)),0,1,79⟩
/-- Rotation entry 616 in the panel certificates modulo 79. -/
noncomputable def e79x616 : Entry := ⟨((570,-1035,-90),(-846,-522,645),(-603,-246,-990)),0,4,4⟩
/-- Rotation entry 617 in the panel certificates modulo 79. -/
noncomputable def e79x617 : Entry := ⟨((-699,-918,270),(-270,510,1035),(918,-549,510)),0,4,7⟩
/-- Rotation entry 618 in the panel certificates modulo 79. -/
noncomputable def e79x618 : Entry := ⟨((1077,-486,90),(-90,-405,-1110),(486,1002,-405)),0,4,28⟩
/-- Rotation entry 619 in the panel certificates modulo 79. -/
noncomputable def e79x619 : Entry := ⟨((990,-570,-315),(-18,549,-1050),(651,882,450)),0,4,35⟩
/-- Rotation entry 620 in the panel certificates modulo 79. -/
noncomputable def e79x620 : Entry := ⟨((270,-510,1035),(-699,-918,-270),(918,-549,-510)),0,4,41⟩
/-- Rotation entry 621 in the panel certificates modulo 79. -/
noncomputable def e79x621 : Entry := ⟨((378,171,1110),(450,1050,-315),(1029,-522,-270)),0,4,56⟩
/-- Rotation entry 622 in the panel certificates modulo 79. -/
noncomputable def e79x622 : Entry := ⟨((1170,165,-90),(-186,1098,-405),(27,414,1110)),0,4,63⟩
/-- Rotation entry 623 in the panel certificates modulo 79. -/
noncomputable def e79x623 : Entry := ⟨((459,-462,990),(-462,891,630),(-990,-630,165)),0,4,69⟩
/-- Rotation entry 624 in the panel certificates modulo 79. -/
noncomputable def e79x624 : Entry := ⟨((1050,-549,-18),(450,882,-651),(-315,-570,-990)),0,6,3⟩
/-- Rotation entry 625 in the panel certificates modulo 79. -/
noncomputable def e79x625 : Entry := ⟨((270,-1134,-213),(-1110,-315,270),(-315,138,-1134)),0,6,10⟩
/-- Rotation entry 626 in the panel certificates modulo 79. -/
noncomputable def e79x626 : Entry := ⟨((570,-549,882),(315,1050,450),(990,-18,-651)),0,6,52⟩
/-- Rotation entry 627 in the panel certificates modulo 79. -/
noncomputable def e79x627 : Entry := ⟨((76,-1007,620),(-920,340,665),(-743,-524,-760)),2,1,4⟩
/-- Rotation entry 628 in the panel certificates modulo 79. -/
noncomputable def e79x628 : Entry := ⟨((200,-1025,-560),(-1121,-328,200),(328,-496,1025)),4,1,74⟩
/-- Rotation entry 629 in the panel certificates modulo 79. -/
noncomputable def e79x629 : Entry := ⟨((367,-556,980),(-1100,-400,185),(244,-967,-640)),4,4,18⟩
/-- Rotation entry 630 in the panel certificates modulo 79. -/
noncomputable def e79x630 : Entry := ⟨((-455,-560,-940),(-1040,-95,560),(340,-1040,455)),2,0,45⟩
/-- Rotation entry 631 in the panel certificates modulo 79. -/
noncomputable def e79x631 : Entry := ⟨((90,-570,1035),(-1131,-342,-90),(342,-981,-570)),0,4,33⟩
/-- Rotation entry 632 in the panel certificates modulo 79. -/
noncomputable def e79x632 : Entry := ⟨((270,-1035,-510),(1077,414,-270),(-414,402,-1035)),0,4,45⟩
/-- Rotation entry 633 in the panel certificates modulo 79. -/
noncomputable def e79x633 : Entry := ⟨((246,522,1035),(-990,645,-90),(-603,-846,570)),0,4,60⟩
/-- Rotation entry 634 in the panel certificates modulo 79. -/
noncomputable def e79x634 : Entry := ⟨((1077,90,486),(-486,405,1002),(-90,-1110,405)),0,2,32⟩
/-- Rotation entry 635 in the panel certificates modulo 79. -/
noncomputable def e79x635 : Entry := ⟨((570,315,990),(693,726,-630),(774,-882,-165)),0,4,32⟩
/-- Rotation entry 636 in the panel certificates modulo 79. -/
noncomputable def e79x636 : Entry := ⟨((-935,-260,680),(-580,935,-440),(-440,-680,-865)),2,0,40⟩
/-- Rotation entry 637 in the panel certificates modulo 79. -/
noncomputable def e79x637 : Entry := ⟨((-1060,-505,160),(-440,640,-895),(295,-860,-760)),2,0,54⟩
/-- Rotation entry 638 in the panel certificates modulo 79. -/
noncomputable def e79x638 : Entry := ⟨((260,-340,1105),(-1105,260,340),(340,1105,260)),2,0,55⟩
/-- Rotation entry 639 in the panel certificates modulo 79. -/
noncomputable def e79x639 : Entry := ⟨((-895,-440,640),(-760,295,-860),(-160,1060,505)),4,0,55⟩
/-- Rotation entry 640 in the panel certificates modulo 79. -/
noncomputable def e79x640 : Entry := ⟨((549,-1050,18),(-570,-315,-990),(882,450,-651)),0,3,32⟩
/-- Rotation entry 641 in the panel certificates modulo 79. -/
noncomputable def e79x641 : Entry := ⟨((405,90,1110),(-1098,-165,414),(186,-1170,27)),0,3,35⟩
/-- Rotation entry 642 in the panel certificates modulo 79. -/
noncomputable def e79x642 : Entry := ⟨((450,315,1050),(-1029,-270,522),(378,-1110,171)),0,3,54⟩
/-- Rotation entry 643 in the panel certificates modulo 79. -/
noncomputable def e79x643 : Entry := ⟨((246,-1035,522),(603,570,846),(990,-90,-645)),0,3,57⟩
/-- Rotation entry 644 in the panel certificates modulo 79. -/
noncomputable def e79x644 : Entry := ⟨((-837,-510,666),(-834,405,-738),(-90,990,645)),0,3,63⟩
/-- Rotation entry 645 in the panel certificates modulo 79. -/
noncomputable def e79x645 : Entry := ⟨((785,340,820),(-220,1135,-260),(-860,20,815)),4,0,58⟩
/-- Rotation entry 646 in the panel certificates modulo 79. -/
noncomputable def e79x646 : Entry := ⟨((315,-990,-570),(726,630,-693),(882,-165,774)),0,3,41⟩
/-- Rotation entry 647 in the panel certificates modulo 79. -/
noncomputable def e79x647 : Entry := ⟨((-165,-990,-630),(882,315,-726),(774,-570,693)),0,3,59⟩
/-- Rotation entry 648 in the panel certificates modulo 79. -/
noncomputable def e79x648 : Entry := ⟨((414,-1110,-27),(165,90,-1170),(1098,405,186)),0,3,60⟩
/-- Rotation entry 649 in the panel certificates modulo 79. -/
noncomputable def e79x649 : Entry := ⟨((-785,340,820),(220,1135,-260),(860,20,815)),1,0,63⟩
/-- Rotation entry 650 in the panel certificates modulo 79. -/
noncomputable def e79x650 : Entry := ⟨((-549,-1050,18),(570,-315,-990),(-882,450,-651)),0,2,25⟩
/-- Rotation entry 651 in the panel certificates modulo 79. -/
noncomputable def e79x651 : Entry := ⟨((-405,90,1110),(1098,-165,414),(-186,-1170,27)),0,2,38⟩
/-- Rotation entry 652 in the panel certificates modulo 79. -/
noncomputable def e79x652 : Entry := ⟨((-315,-990,-570),(-726,630,-693),(-882,-165,774)),0,2,48⟩
/-- Rotation entry 653 in the panel certificates modulo 79. -/
noncomputable def e79x653 : Entry := ⟨((-450,315,1050),(1029,-270,522),(-378,-1110,171)),0,2,55⟩
/-- Rotation entry 654 in the panel certificates modulo 79. -/
noncomputable def e79x654 : Entry := ⟨((837,-510,666),(834,405,-738),(90,990,645)),0,2,58⟩
/-- Rotation entry 655 in the panel certificates modulo 79. -/
noncomputable def e79x655 : Entry := ⟨((-414,-1110,-27),(-165,90,-1170),(-1098,405,186)),0,2,61⟩
/-- Rotation entry 656 in the panel certificates modulo 79. -/
noncomputable def e79x656 : Entry := ⟨((165,-990,-630),(-882,315,-726),(-774,-570,693)),0,2,62⟩
/-- Rotation entry 657 in the panel certificates modulo 79. -/
noncomputable def e79x657 : Entry := ⟨((895,-440,640),(760,295,-860),(160,1060,505)),1,0,54⟩
/-- Rotation entry 658 in the panel certificates modulo 79. -/
noncomputable def e79x658 : Entry := ⟨((935,-260,680),(580,935,-440),(440,-680,-865)),3,0,33⟩
/-- Rotation entry 659 in the panel certificates modulo 79. -/
noncomputable def e79x659 : Entry := ⟨((-260,-340,1105),(1105,260,340),(-340,1105,260)),3,0,54⟩
/-- Rotation entry 660 in the panel certificates modulo 79. -/
noncomputable def e79x660 : Entry := ⟨((1060,-505,160),(440,640,-895),(-295,-860,-760)),3,0,55⟩
/-- Rotation entry 661 in the panel certificates modulo 79. -/
noncomputable def e79x661 : Entry := ⟨((-570,315,990),(-693,726,-630),(-774,-882,-165)),0,1,25⟩
/-- Rotation entry 662 in the panel certificates modulo 79. -/
noncomputable def e79x662 : Entry := ⟨((-1077,90,486),(486,405,1002),(90,-1110,405)),0,3,25⟩
/-- Rotation entry 663 in the panel certificates modulo 79. -/
noncomputable def e79x663 : Entry := ⟨((455,-560,-940),(1040,-95,560),(-340,-1040,455)),3,0,44⟩
/-- Rotation entry 664 in the panel certificates modulo 79. -/
noncomputable def e79x664 : Entry := ⟨((-246,522,1035),(990,645,-90),(603,-846,570)),0,1,61⟩
/-- Rotation entry 665 in the panel certificates modulo 79. -/
noncomputable def e79x665 : Entry := ⟨((-90,-570,1035),(1131,-342,-90),(-342,-981,-570)),0,1,40⟩
/-- Rotation entry 666 in the panel certificates modulo 79. -/
noncomputable def e79x666 : Entry := ⟨((-270,-1035,-510),(-1077,414,-270),(414,402,-1035)),0,1,44⟩
/-- Rotation entry 667 in the panel certificates modulo 79. -/
noncomputable def e79x667 : Entry := ⟨((-1170,-90,165),(171,-78,1170),(78,-1179,-90)),0,4,79⟩
/-- Rotation entry 668 in the panel certificates modulo 79. -/
noncomputable def e79x668 : Entry := ⟨((-510,-990,405),(270,315,1110),(-1035,570,90)),0,0,17⟩
/-- Rotation entry 669 in the panel certificates modulo 79. -/
noncomputable def e79x669 : Entry := ⟨((-1025,-440,400),(440,-25,1100),(-400,1100,185)),1,0,6⟩
/-- Rotation entry 670 in the panel certificates modulo 79. -/
noncomputable def e79x670 : Entry := ⟨((-260,-815,820),(-220,860,785),(-1135,20,-340)),1,0,16⟩
/-- Rotation entry 671 in the panel certificates modulo 79. -/
noncomputable def e79x671 : Entry := ⟨((-185,-980,640),(-340,665,920),(-1120,-40,-385)),1,0,30⟩
/-- Rotation entry 672 in the panel certificates modulo 79. -/
noncomputable def e79x672 : Entry := ⟨((-175,-1060,500),(940,175,700),(-700,500,815)),1,0,31⟩
/-- Rotation entry 673 in the panel certificates modulo 79. -/
noncomputable def e79x673 : Entry := ⟨((160,-1040,-545),(1145,260,-160),(-260,505,-1040)),1,0,43⟩
/-- Rotation entry 674 in the panel certificates modulo 79. -/
noncomputable def e79x674 : Entry := ⟨((-385,-1120,-40),(-920,340,-665),(640,-185,-980)),1,0,46⟩
/-- Rotation entry 675 in the panel certificates modulo 79. -/
noncomputable def e79x675 : Entry := ⟨((-665,40,-980),(920,-385,-640),(-340,-1120,185)),1,0,62⟩
/-- Rotation entry 676 in the panel certificates modulo 79. -/
noncomputable def e79x676 : Entry := ⟨((40,-980,-665),(385,640,-920),(-1120,185,-340)),1,0,69⟩
/-- Rotation entry 677 in the panel certificates modulo 79. -/
noncomputable def e79x677 : Entry := ⟨((-760,-620,665),(280,665,940),(-865,760,-280)),3,0,16⟩
/-- Rotation entry 678 in the panel certificates modulo 79. -/
noncomputable def e79x678 : Entry := ⟨((280,-865,760),(665,760,620),(-940,280,665)),3,0,29⟩
/-- Rotation entry 679 in the panel certificates modulo 79. -/
noncomputable def e79x679 : Entry := ⟨((-700,-815,500),(175,500,1060),(-940,700,-175)),3,0,30⟩
/-- Rotation entry 680 in the panel certificates modulo 79. -/
noncomputable def e79x680 : Entry := ⟨((-865,-680,440),(-680,260,-935),(-440,935,580)),3,0,31⟩
/-- Rotation entry 681 in the panel certificates modulo 79. -/
noncomputable def e79x681 : Entry := ⟨((-500,-700,-815),(1060,-175,-500),(175,-940,700)),3,0,43⟩
/-- Rotation entry 682 in the panel certificates modulo 79. -/
noncomputable def e79x682 : Entry := ⟨((260,-680,935),(680,865,440),(-935,440,580)),3,0,46⟩
/-- Rotation entry 683 in the panel certificates modulo 79. -/
noncomputable def e79x683 : Entry := ⟨((-895,-440,-640),(-760,295,860),(160,-1060,505)),3,0,49⟩
/-- Rotation entry 684 in the panel certificates modulo 79. -/
noncomputable def e79x684 : Entry := ⟨((160,-505,1060),(760,860,295),(-895,640,440)),3,0,53⟩
/-- Rotation entry 685 in the panel certificates modulo 79. -/
noncomputable def e79x685 : Entry := ⟨((-785,-820,340),(-860,815,-20),(220,260,1135)),3,0,62⟩
/-- Rotation entry 686 in the panel certificates modulo 79. -/
noncomputable def e79x686 : Entry := ⟨((-1060,295,440),(-160,760,-895),(-505,-860,-640)),3,0,69⟩
/-- Rotation entry 687 in the panel certificates modulo 79. -/
noncomputable def e79x687 : Entry := ⟨((200,-1025,560),(700,560,775),(-935,200,700)),3,0,76⟩
/-- Rotation entry 688 in the panel certificates modulo 79. -/
noncomputable def e79x688 : Entry := ⟨((-640,-860,-505),(440,295,-1060),(-895,760,-160)),3,0,80⟩
/-- Rotation entry 689 in the panel certificates modulo 79. -/
noncomputable def e79x689 : Entry := ⟨((699,-918,270),(270,510,1035),(-918,-549,510)),0,1,2⟩
/-- Rotation entry 690 in the panel certificates modulo 79. -/
noncomputable def e79x690 : Entry := ⟨((-570,-1035,-90),(846,-522,645),(603,-246,-990)),0,1,5⟩
/-- Rotation entry 691 in the panel certificates modulo 79. -/
noncomputable def e79x691 : Entry := ⟨((-270,-1035,510),(414,402,1035),(1077,-414,-270)),0,1,6⟩
/-- Rotation entry 692 in the panel certificates modulo 79. -/
noncomputable def e79x692 : Entry := ⟨((-1077,-486,90),(90,-405,-1110),(-486,1002,-405)),0,1,29⟩
/-- Rotation entry 693 in the panel certificates modulo 79. -/
noncomputable def e79x693 : Entry := ⟨((-990,-570,-315),(18,549,-1050),(-651,882,450)),0,1,38⟩
/-- Rotation entry 694 in the panel certificates modulo 79. -/
noncomputable def e79x694 : Entry := ⟨((-270,-510,1035),(699,-918,-270),(-918,-549,-510)),0,1,48⟩
/-- Rotation entry 695 in the panel certificates modulo 79. -/
noncomputable def e79x695 : Entry := ⟨((-378,171,1110),(-450,1050,-315),(-1029,-522,-270)),0,1,53⟩
/-- Rotation entry 696 in the panel certificates modulo 79. -/
noncomputable def e79x696 : Entry := ⟨((-1170,165,-90),(186,1098,-405),(-27,414,1110)),0,1,58⟩
/-- Rotation entry 697 in the panel certificates modulo 79. -/
noncomputable def e79x697 : Entry := ⟨((-459,-462,990),(462,891,630),(990,-630,165)),0,1,76⟩
/-- Rotation entry 698 in the panel certificates modulo 79. -/
noncomputable def e79x698 : Entry := ⟨((27,-186,1170),(1110,-405,-90),(-414,-1098,-165)),0,4,2⟩
/-- Rotation entry 699 in the panel certificates modulo 79. -/
noncomputable def e79x699 : Entry := ⟨((-882,-774,165),(-726,693,-630),(-315,570,990)),0,4,6⟩
/-- Rotation entry 700 in the panel certificates modulo 79. -/
noncomputable def e79x700 : Entry := ⟨((-1035,-270,510),(-414,1077,-270),(-402,-414,-1035)),0,4,23⟩
/-- Rotation entry 701 in the panel certificates modulo 79. -/
noncomputable def e79x701 : Entry := ⟨((450,-1050,315),(882,549,570),(651,-18,-990)),0,4,53⟩
/-- Rotation entry 702 in the panel certificates modulo 79. -/
noncomputable def e79x702 : Entry := ⟨((-645,-990,90),(-846,603,570),(-522,246,-1035)),0,4,76⟩
/-- Rotation entry 703 in the panel certificates modulo 79. -/
noncomputable def e79x703 : Entry := ⟨((-1050,-549,-18),(-450,882,-651),(315,-570,-990)),0,6,6⟩
/-- Rotation entry 704 in the panel certificates modulo 79. -/
noncomputable def e79x704 : Entry := ⟨((-270,-1134,-213),(1110,-315,270),(315,138,-1134)),0,6,15⟩
/-- Rotation entry 705 in the panel certificates modulo 79. -/
noncomputable def e79x705 : Entry := ⟨((-570,-549,882),(-315,1050,450),(-990,-18,-651)),0,6,49⟩
/-- Rotation entry 706 in the panel certificates modulo 79. -/
noncomputable def e79x706 : Entry := ⟨((-367,-556,980),(1100,-400,185),(-244,-967,-640)),1,1,23⟩
/-- Rotation entry 707 in the panel certificates modulo 79. -/
noncomputable def e79x707 : Entry := ⟨((-1105,260,-340),(412,391,-1040),(-116,-1088,-455)),1,1,49⟩
/-- Rotation entry 708 in the panel certificates modulo 79. -/
noncomputable def e79x708 : Entry := ⟨((-281,-808,820),(692,556,785),(-920,665,340)),3,1,42⟩
/-- Rotation entry 709 in the panel certificates modulo 79. -/
noncomputable def e79x709 : Entry := ⟨((-281,-820,808),(-692,785,556),(920,340,665)),3,3,5⟩
/-- Rotation entry 710 in the panel certificates modulo 79. -/
noncomputable def e79x710 : Entry := ⟨((-1110,90,405),(270,1035,510),(-315,570,-990)),0,0,44⟩
/-- Rotation entry 711 in the panel certificates modulo 79. -/
noncomputable def e79x711 : Entry := ⟨((440,-1100,-25),(-1025,-400,-440),(-400,-185,1100)),3,0,2⟩
/-- Rotation entry 712 in the panel certificates modulo 79. -/
noncomputable def e79x712 : Entry := ⟨((-340,-665,920),(1120,-40,385),(185,-980,-640)),3,0,21⟩
/-- Rotation entry 713 in the panel certificates modulo 79. -/
noncomputable def e79x713 : Entry := ⟨((40,-1120,385),(980,-185,-640),(-665,-340,-920)),3,0,36⟩
/-- Rotation entry 714 in the panel certificates modulo 79. -/
noncomputable def e79x714 : Entry := ⟨((-860,-760,295),(-505,160,-1060),(640,-895,-440)),3,0,52⟩
/-- Rotation entry 715 in the panel certificates modulo 79. -/
noncomputable def e79x715 : Entry := ⟨((882,-774,165),(-315,-570,-990),(-726,-693,630)),0,1,3⟩
/-- Rotation entry 716 in the panel certificates modulo 79. -/
noncomputable def e79x716 : Entry := ⟨((-246,-603,990),(1035,-570,-90),(-522,-846,-645)),0,1,17⟩
/-- Rotation entry 717 in the panel certificates modulo 79. -/
noncomputable def e79x717 : Entry := ⟨((-213,-1134,-270),(1134,-138,-315),(-270,315,-1110)),0,1,26⟩
/-- Rotation entry 718 in the panel certificates modulo 79. -/
noncomputable def e79x718 : Entry := ⟨((570,-990,315),(882,651,450),(-549,18,1050)),0,1,28⟩
/-- Rotation entry 719 in the panel certificates modulo 79. -/
noncomputable def e79x719 : Entry := ⟨((-570,90,1035),(342,1131,90),(981,-342,570)),0,1,42⟩
/-- Rotation entry 720 in the panel certificates modulo 79. -/
noncomputable def e79x720 : Entry := ⟨((246,-990,-603),(1035,-90,570),(-522,-645,846)),0,3,20⟩
/-- Rotation entry 721 in the panel certificates modulo 79. -/
noncomputable def e79x721 : Entry := ⟨((0,1185,0),(-948,0,-711),(-711,0,948)),0,3,0⟩
/-- Rotation entry 722 in the panel certificates modulo 79. -/
noncomputable def e79x722 : Entry := ⟨((395,790,790),(-158,869,-790),(1106,-158,-395)),4,4,0⟩
/-- Rotation entry 723 in the panel certificates modulo 79. -/
noncomputable def e79x723 : Entry := ⟨((-640,980,185),(-920,-665,340),(385,40,1120)),1,0,1⟩
/-- Rotation entry 724 in the panel certificates modulo 79. -/
noncomputable def e79x724 : Entry := ⟨((-25,1100,440),(-440,400,-1025),(1100,185,-400)),1,0,29⟩
/-- Rotation entry 725 in the panel certificates modulo 79. -/
noncomputable def e79x725 : Entry := ⟨((-340,665,920),(-185,-980,640),(1120,40,385)),1,0,30⟩
/-- Rotation entry 726 in the panel certificates modulo 79. -/
noncomputable def e79x726 : Entry := ⟨((895,760,160),(440,-295,-1060),(640,-860,505)),1,0,58⟩
/-- Rotation entry 727 in the panel certificates modulo 79. -/
noncomputable def e79x727 : Entry := ⟨((560,200,1025),(-775,-700,560),(-700,935,200)),1,0,59⟩
/-- Rotation entry 728 in the panel certificates modulo 79. -/
noncomputable def e79x728 : Entry := ⟨((-185,1120,340),(-980,40,-665),(640,385,-920)),1,0,66⟩
/-- Rotation entry 729 in the panel certificates modulo 79. -/
noncomputable def e79x729 : Entry := ⟨((-860,505,640),(-760,-160,-895),(295,1060,-440)),1,0,67⟩
/-- Rotation entry 730 in the panel certificates modulo 79. -/
noncomputable def e79x730 : Entry := ⟨((549,918,510),(510,270,-1035),(918,-699,270)),0,4,9⟩
/-- Rotation entry 731 in the panel certificates modulo 79. -/
noncomputable def e79x731 : Entry := ⟨((-594,267,990),(-942,-594,-405),(-405,990,-510)),0,4,10⟩
/-- Rotation entry 732 in the panel certificates modulo 79. -/
noncomputable def e79x732 : Entry := ⟨((1131,342,-90),(342,-981,570),(-90,570,1035)),0,4,15⟩
/-- Rotation entry 733 in the panel certificates modulo 79. -/
noncomputable def e79x733 : Entry := ⟨((405,1110,90),(186,27,-1170),(1098,-414,165)),0,4,16⟩
/-- Rotation entry 734 in the panel certificates modulo 79. -/
noncomputable def e79x734 : Entry := ⟨((-549,-18,1050),(-570,-990,-315),(882,-651,450)),0,4,19⟩
/-- Rotation entry 735 in the panel certificates modulo 79. -/
noncomputable def e79x735 : Entry := ⟨((486,1002,405),(1077,-486,-90),(90,405,-1110)),0,4,22⟩
/-- Rotation entry 736 in the panel certificates modulo 79. -/
noncomputable def e79x736 : Entry := ⟨((-414,1077,-270),(-1035,-270,510),(402,414,1035)),0,4,23⟩
/-- Rotation entry 737 in the panel certificates modulo 79. -/
noncomputable def e79x737 : Entry := ⟨((405,1110,-90),(-186,-27,-1170),(-1098,414,165)),0,4,34⟩
/-- Rotation entry 738 in the panel certificates modulo 79. -/
noncomputable def e79x738 : Entry := ⟨((1110,270,-315),(378,-1029,450),(171,522,1050)),0,4,37⟩
/-- Rotation entry 739 in the panel certificates modulo 79. -/
noncomputable def e79x739 : Entry := ⟨((846,522,645),(570,-1035,90),(-603,-246,990)),0,4,46⟩
/-- Rotation entry 740 in the panel certificates modulo 79. -/
noncomputable def e79x740 : Entry := ⟨((-90,1170,165),(78,171,-1170),(1179,78,90)),0,4,70⟩
/-- Rotation entry 741 in the panel certificates modulo 79. -/
noncomputable def e79x741 : Entry := ⟨((-90,1170,-165),(-1179,-78,90),(78,171,1170)),0,4,73⟩
/-- Rotation entry 742 in the panel certificates modulo 79. -/
noncomputable def e79x742 : Entry := ⟨((-27,-414,1110),(186,-1098,-405),(-1170,-165,-90)),0,4,80⟩
/-- Rotation entry 743 in the panel certificates modulo 79. -/
noncomputable def e79x743 : Entry := ⟨((630,693,726),(165,774,-882),(-990,570,315)),0,6,35⟩
/-- Rotation entry 744 in the panel certificates modulo 79. -/
noncomputable def e79x744 : Entry := ⟨((-990,-315,570),(-630,726,-693),(165,882,774)),0,6,39⟩
/-- Rotation entry 745 in the panel certificates modulo 79. -/
noncomputable def e79x745 : Entry := ⟨((505,1060,160),(1028,-529,260),(-304,-28,1145)),1,4,51⟩
/-- Rotation entry 746 in the panel certificates modulo 79. -/
noncomputable def e79x746 : Entry := ⟨((-391,-412,1040),(1088,116,455),(-260,1105,340)),1,4,56⟩
/-- Rotation entry 747 in the panel certificates modulo 79. -/
noncomputable def e79x747 : Entry := ⟨((-665,280,940),(-760,-865,-280),(620,-760,665)),1,0,2⟩
/-- Rotation entry 748 in the panel certificates modulo 79. -/
noncomputable def e79x748 : Entry := ⟨((-20,1135,340),(-860,220,-785),(-815,-260,820)),1,0,7⟩
/-- Rotation entry 749 in the panel certificates modulo 79. -/
noncomputable def e79x749 : Entry := ⟨((-500,175,1060),(-700,-940,-175),(815,-700,500)),1,0,14⟩
/-- Rotation entry 750 in the panel certificates modulo 79. -/
noncomputable def e79x750 : Entry := ⟨((-700,815,500),(-175,500,-1060),(940,700,175)),1,0,21⟩
/-- Rotation entry 751 in the panel certificates modulo 79. -/
noncomputable def e79x751 : Entry := ⟨((680,260,935),(865,-680,-440),(440,935,-580)),1,0,24⟩
/-- Rotation entry 752 in the panel certificates modulo 79. -/
noncomputable def e79x752 : Entry := ⟨((260,-820,815),(220,-785,-860),(-1135,-340,20)),1,0,35⟩
/-- Rotation entry 753 in the panel certificates modulo 79. -/
noncomputable def e79x753 : Entry := ⟨((-260,340,1105),(340,1105,-260),(-1105,260,-340)),1,0,49⟩
/-- Rotation entry 754 in the panel certificates modulo 79. -/
noncomputable def e79x754 : Entry := ⟨((980,-40,665),(640,385,-920),(-185,1120,340)),1,0,66⟩
/-- Rotation entry 755 in the panel certificates modulo 79. -/
noncomputable def e79x755 : Entry := ⟨((775,-560,700),(700,-200,-935),(560,1025,200)),1,0,77⟩
/-- Rotation entry 756 in the panel certificates modulo 79. -/
noncomputable def e79x756 : Entry := ⟨((738,645,666),(834,-90,-837),(-405,990,-510)),0,3,10⟩
/-- Rotation entry 757 in the panel certificates modulo 79. -/
noncomputable def e79x757 : Entry := ⟨((837,-90,834),(510,990,-405),(-666,645,738)),0,3,17⟩
/-- Rotation entry 758 in the panel certificates modulo 79. -/
noncomputable def e79x758 : Entry := ⟨((402,-1035,414),(-1035,-510,-270),(-414,270,1077)),0,3,22⟩
/-- Rotation entry 759 in the panel certificates modulo 79. -/
noncomputable def e79x759 : Entry := ⟨((-90,1035,570),(342,570,-981),(1131,-90,342)),0,3,37⟩
/-- Rotation entry 760 in the panel certificates modulo 79. -/
noncomputable def e79x760 : Entry := ⟨((651,-450,882),(990,315,-570),(18,-1050,-549)),0,3,39⟩
/-- Rotation entry 761 in the panel certificates modulo 79. -/
noncomputable def e79x761 : Entry := ⟨((603,990,246),(846,-645,522),(-570,90,1035)),0,3,42⟩
/-- Rotation entry 762 in the panel certificates modulo 79. -/
noncomputable def e79x762 : Entry := ⟨((981,570,342),(342,90,-1131),(570,-1035,90)),0,3,46⟩
/-- Rotation entry 763 in the panel certificates modulo 79. -/
noncomputable def e79x763 : Entry := ⟨((522,270,1029),(1050,-315,-450),(-171,-1110,378)),0,3,50⟩
/-- Rotation entry 764 in the panel certificates modulo 79. -/
noncomputable def e79x764 : Entry := ⟨((-549,570,882),(-18,990,-651),(-1050,-315,-450)),0,3,51⟩
/-- Rotation entry 765 in the panel certificates modulo 79. -/
noncomputable def e79x765 : Entry := ⟨((990,165,630),(459,-990,-462),(462,630,-891)),0,3,73⟩
/-- Rotation entry 766 in the panel certificates modulo 79. -/
noncomputable def e79x766 : Entry := ⟨((-78,-90,1179),(-1170,-165,-90),(-171,1170,78)),0,3,80⟩
/-- Rotation entry 767 in the panel certificates modulo 79. -/
noncomputable def e79x767 : Entry := ⟨((-846,-522,645),(570,-1035,-90),(603,246,990)),0,4,4⟩
/-- Rotation entry 768 in the panel certificates modulo 79. -/
noncomputable def e79x768 : Entry := ⟨((-90,570,1035),(-342,981,-570),(-1131,-342,90)),0,4,15⟩
/-- Rotation entry 769 in the panel certificates modulo 79. -/
noncomputable def e79x769 : Entry := ⟨((90,-645,990),(-834,-738,-405),(-837,666,510)),0,4,59⟩
/-- Rotation entry 770 in the panel certificates modulo 79. -/
noncomputable def e79x770 : Entry := ⟨((1170,90,165),(-78,1179,-90),(-171,78,1170)),0,4,62⟩
/-- Rotation entry 771 in the panel certificates modulo 79. -/
noncomputable def e79x771 : Entry := ⟨((-414,27,1110),(-1098,-186,-405),(165,-1170,90)),0,4,65⟩
/-- Rotation entry 772 in the panel certificates modulo 79. -/
noncomputable def e79x772 : Entry := ⟨((388,-935,616),(-1100,-440,25),(-209,580,1012)),1,3,34⟩
/-- Rotation entry 773 in the panel certificates modulo 79. -/
noncomputable def e79x773 : Entry := ⟨((352,700,889),(-455,940,-560),(1036,175,-548)),1,3,48⟩
/-- Rotation entry 774 in the panel certificates modulo 79. -/
noncomputable def e79x774 : Entry := ⟨((-697,-340,896),(-496,-820,-697),(820,-785,340)),1,3,70⟩
/-- Rotation entry 775 in the panel certificates modulo 79. -/
noncomputable def e79x775 : Entry := ⟨((680,-865,440),(-769,-808,-400),(-592,56,1025)),1,4,5⟩
/-- Rotation entry 776 in the panel certificates modulo 79. -/
noncomputable def e79x776 : Entry := ⟨((260,-505,1040),(1012,-416,-455),(559,988,340)),1,4,43⟩
/-- Rotation entry 777 in the panel certificates modulo 79. -/
noncomputable def e79x777 : Entry := ⟨((676,832,505),(532,199,-1040),(-815,820,-260)),1,4,45⟩
/-- Rotation entry 778 in the panel certificates modulo 79. -/
noncomputable def e79x778 : Entry := ⟨((-270,-1110,-315),(-1035,90,570),(510,-405,990)),0,0,30⟩
/-- Rotation entry 779 in the panel certificates modulo 79. -/
noncomputable def e79x779 : Entry := ⟨((560,-1040,-95),(455,340,-1040),(940,455,560)),4,0,16⟩
/-- Rotation entry 780 in the panel certificates modulo 79. -/
noncomputable def e79x780 : Entry := ⟨((-260,-820,815),(-220,-785,-860),(1135,-340,20)),4,0,38⟩
/-- Rotation entry 781 in the panel certificates modulo 79. -/
noncomputable def e79x781 : Entry := ⟨((-1025,-400,440),(-400,-185,-1100),(440,-1100,25)),4,0,48⟩
/-- Rotation entry 782 in the panel certificates modulo 79. -/
noncomputable def e79x782 : Entry := ⟨((200,-935,700),(-1025,200,560),(-560,-700,-775)),4,0,61⟩
/-- Rotation entry 783 in the panel certificates modulo 79. -/
noncomputable def e79x783 : Entry := ⟨((700,-775,560),(200,-560,-1025),(-935,-700,200)),4,0,72⟩
/-- Rotation entry 784 in the panel certificates modulo 79. -/
noncomputable def e79x784 : Entry := ⟨((90,-1035,570),(-1131,90,342),(-342,-570,-981)),0,2,11⟩
/-- Rotation entry 785 in the panel certificates modulo 79. -/
noncomputable def e79x785 : Entry := ⟨((-549,-510,918),(-918,-270,-699),(-510,1035,270)),0,2,12⟩
/-- Rotation entry 786 in the panel certificates modulo 79. -/
noncomputable def e79x786 : Entry := ⟨((-510,-1035,270),(549,-510,-918),(918,-270,699)),0,2,35⟩
/-- Rotation entry 787 in the panel certificates modulo 79. -/
noncomputable def e79x787 : Entry := ⟨((-414,165,1098),(-1110,-90,-405),(27,-1170,186)),0,2,45⟩
/-- Rotation entry 788 in the panel certificates modulo 79. -/
noncomputable def e79x788 : Entry := ⟨((78,90,1179),(-171,1170,-78),(-1170,-165,90)),0,2,63⟩
/-- Rotation entry 789 in the panel certificates modulo 79. -/
noncomputable def e79x789 : Entry := ⟨((990,90,645),(246,1035,-522),(603,-570,-846)),0,2,64⟩
/-- Rotation entry 790 in the panel certificates modulo 79. -/
noncomputable def e79x790 : Entry := ⟨((-246,-990,603),(-1035,-90,-570),(-522,645,846)),0,3,27⟩
/-- Rotation entry 791 in the panel certificates modulo 79. -/
noncomputable def e79x791 : Entry := ⟨((522,-1050,-171),(270,315,-1110),(1029,450,378)),0,3,31⟩
/-- Rotation entry 792 in the panel certificates modulo 79. -/
noncomputable def e79x792 : Entry := ⟨((-738,405,834),(645,990,90),(666,-510,837)),0,3,74⟩
/-- Rotation entry 793 in the panel certificates modulo 79. -/
noncomputable def e79x793 : Entry := ⟨((1100,-185,400),(-337,340,1084),(-284,-1120,263)),4,2,28⟩
/-- Rotation entry 794 in the panel certificates modulo 79. -/
noncomputable def e79x794 : Entry := ⟨((-692,185,944),(-431,980,-508),(860,640,505)),4,2,57⟩
/-- Rotation entry 795 in the panel certificates modulo 79. -/
noncomputable def e79x795 : Entry := ⟨((0,1185,0),(948,0,-711),(711,0,948)),0,2,0⟩
/-- Rotation entry 796 in the panel certificates modulo 79. -/
noncomputable def e79x796 : Entry := ⟨((-395,790,790),(158,869,-790),(-1106,-158,-395)),1,1,0⟩
/-- Rotation entry 797 in the panel certificates modulo 79. -/
noncomputable def e79x797 : Entry := ⟨((640,980,185),(920,-665,340),(-385,40,1120)),4,0,8⟩
/-- Rotation entry 798 in the panel certificates modulo 79. -/
noncomputable def e79x798 : Entry := ⟨((340,665,920),(185,-980,640),(-1120,40,385)),4,0,27⟩
/-- Rotation entry 799 in the panel certificates modulo 79. -/
noncomputable def e79x799 : Entry := ⟨((25,1100,440),(440,400,-1025),(-1100,185,-400)),4,0,28⟩
/-- Rotation entry 800 in the panel certificates modulo 79. -/
noncomputable def e79x800 : Entry := ⟨((-560,200,1025),(775,-700,560),(700,935,200)),4,0,62⟩
/-- Rotation entry 801 in the panel certificates modulo 79. -/
noncomputable def e79x801 : Entry := ⟨((-895,760,160),(-440,-295,-1060),(-640,-860,505)),4,0,63⟩
/-- Rotation entry 802 in the panel certificates modulo 79. -/
noncomputable def e79x802 : Entry := ⟨((860,505,640),(760,-160,-895),(-295,1060,-440)),4,0,66⟩
/-- Rotation entry 803 in the panel certificates modulo 79. -/
noncomputable def e79x803 : Entry := ⟨((185,1120,340),(980,40,-665),(-640,385,-920)),4,0,67⟩
/-- Rotation entry 804 in the panel certificates modulo 79. -/
noncomputable def e79x804 : Entry := ⟨((-405,1110,90),(-186,27,-1170),(-1098,-414,165)),0,1,9⟩
/-- Rotation entry 805 in the panel certificates modulo 79. -/
noncomputable def e79x805 : Entry := ⟨((-1131,342,-90),(-342,-981,570),(90,570,1035)),0,1,10⟩
/-- Rotation entry 806 in the panel certificates modulo 79. -/
noncomputable def e79x806 : Entry := ⟨((594,267,990),(942,-594,-405),(405,990,-510)),0,1,15⟩
/-- Rotation entry 807 in the panel certificates modulo 79. -/
noncomputable def e79x807 : Entry := ⟨((-549,918,510),(-510,270,-1035),(-918,-699,270)),0,1,16⟩
/-- Rotation entry 808 in the panel certificates modulo 79. -/
noncomputable def e79x808 : Entry := ⟨((414,1077,-270),(1035,-270,510),(-402,414,1035)),0,1,18⟩
/-- Rotation entry 809 in the panel certificates modulo 79. -/
noncomputable def e79x809 : Entry := ⟨((-486,1002,405),(-1077,-486,-90),(-90,405,-1110)),0,1,19⟩
/-- Rotation entry 810 in the panel certificates modulo 79. -/
noncomputable def e79x810 : Entry := ⟨((549,-18,1050),(570,-990,-315),(-882,-651,450)),0,1,22⟩
/-- Rotation entry 811 in the panel certificates modulo 79. -/
noncomputable def e79x811 : Entry := ⟨((-1110,270,-315),(-378,-1029,450),(-171,522,1050)),0,1,36⟩
/-- Rotation entry 812 in the panel certificates modulo 79. -/
noncomputable def e79x812 : Entry := ⟨((-405,1110,-90),(186,-27,-1170),(1098,414,165)),0,1,39⟩
/-- Rotation entry 813 in the panel certificates modulo 79. -/
noncomputable def e79x813 : Entry := ⟨((-846,522,645),(-570,-1035,90),(603,-246,990)),0,1,43⟩
/-- Rotation entry 814 in the panel certificates modulo 79. -/
noncomputable def e79x814 : Entry := ⟨((90,1170,-165),(1179,-78,90),(-78,171,1170)),0,1,72⟩
/-- Rotation entry 815 in the panel certificates modulo 79. -/
noncomputable def e79x815 : Entry := ⟨((90,1170,165),(-78,171,-1170),(-1179,78,90)),0,1,75⟩
/-- Rotation entry 816 in the panel certificates modulo 79. -/
noncomputable def e79x816 : Entry := ⟨((27,-414,1110),(-186,-1098,-405),(1170,-165,-90)),0,1,77⟩
/-- Rotation entry 817 in the panel certificates modulo 79. -/
noncomputable def e79x817 : Entry := ⟨((990,-315,570),(630,726,-693),(-165,882,774)),0,6,34⟩
/-- Rotation entry 818 in the panel certificates modulo 79. -/
noncomputable def e79x818 : Entry := ⟨((-630,693,726),(-165,774,-882),(990,570,315)),0,6,38⟩
/-- Rotation entry 819 in the panel certificates modulo 79. -/
noncomputable def e79x819 : Entry := ⟨((-505,1060,160),(-1028,-529,260),(304,-28,1145)),4,1,50⟩
/-- Rotation entry 820 in the panel certificates modulo 79. -/
noncomputable def e79x820 : Entry := ⟨((391,-412,1040),(-1088,116,455),(260,1105,340)),4,1,53⟩
/-- Rotation entry 821 in the panel certificates modulo 79. -/
noncomputable def e79x821 : Entry := ⟨((20,1135,340),(860,220,-785),(815,-260,820)),4,0,2⟩
/-- Rotation entry 822 in the panel certificates modulo 79. -/
noncomputable def e79x822 : Entry := ⟨((665,280,940),(760,-865,-280),(-620,-760,665)),4,0,7⟩
/-- Rotation entry 823 in the panel certificates modulo 79. -/
noncomputable def e79x823 : Entry := ⟨((500,175,1060),(700,-940,-175),(-815,-700,500)),4,0,11⟩
/-- Rotation entry 824 in the panel certificates modulo 79. -/
noncomputable def e79x824 : Entry := ⟨((-680,260,935),(-865,-680,-440),(-440,935,-580)),4,0,17⟩
/-- Rotation entry 825 in the panel certificates modulo 79. -/
noncomputable def e79x825 : Entry := ⟨((700,815,500),(175,500,-1060),(-940,700,175)),4,0,20⟩
/-- Rotation entry 826 in the panel certificates modulo 79. -/
noncomputable def e79x826 : Entry := ⟨((260,340,1105),(-340,1105,-260),(1105,260,-340)),4,0,52⟩
/-- Rotation entry 827 in the panel certificates modulo 79. -/
noncomputable def e79x827 : Entry := ⟨((-980,-40,665),(-640,385,-920),(185,1120,340)),4,0,67⟩
/-- Rotation entry 828 in the panel certificates modulo 79. -/
noncomputable def e79x828 : Entry := ⟨((-775,-560,700),(-700,-200,-935),(-560,1025,200)),4,0,80⟩
/-- Rotation entry 829 in the panel certificates modulo 79. -/
noncomputable def e79x829 : Entry := ⟨((846,-522,645),(-570,-1035,-90),(-603,246,990)),0,1,5⟩
/-- Rotation entry 830 in the panel certificates modulo 79. -/
noncomputable def e79x830 : Entry := ⟨((90,570,1035),(342,981,-570),(1131,-342,90)),0,1,10⟩
/-- Rotation entry 831 in the panel certificates modulo 79. -/
noncomputable def e79x831 : Entry := ⟨((549,-918,510),(918,699,270),(-510,270,1035)),0,1,34⟩
/-- Rotation entry 832 in the panel certificates modulo 79. -/
noncomputable def e79x832 : Entry := ⟨((-990,405,510),(-594,-942,-405),(267,-594,990)),0,1,47⟩
/-- Rotation entry 833 in the panel certificates modulo 79. -/
noncomputable def e79x833 : Entry := ⟨((-651,-18,990),(-882,549,-570),(-450,-1050,-315)),0,1,50⟩
/-- Rotation entry 834 in the panel certificates modulo 79. -/
noncomputable def e79x834 : Entry := ⟨((-1029,-522,270),(450,-1050,-315),(378,-171,1110)),0,1,51⟩
/-- Rotation entry 835 in the panel certificates modulo 79. -/
noncomputable def e79x835 : Entry := ⟨((-1170,90,165),(78,1179,-90),(171,78,1170)),0,1,59⟩
/-- Rotation entry 836 in the panel certificates modulo 79. -/
noncomputable def e79x836 : Entry := ⟨((-90,-645,990),(834,-738,-405),(837,666,510)),0,1,62⟩
/-- Rotation entry 837 in the panel certificates modulo 79. -/
noncomputable def e79x837 : Entry := ⟨((414,27,1110),(1098,-186,-405),(-165,-1170,90)),0,1,68⟩
/-- Rotation entry 838 in the panel certificates modulo 79. -/
noncomputable def e79x838 : Entry := ⟨((-402,-1035,414),(1035,-510,-270),(414,270,1077)),0,2,19⟩
/-- Rotation entry 839 in the panel certificates modulo 79. -/
noncomputable def e79x839 : Entry := ⟨((-837,-90,834),(-510,990,-405),(666,645,738)),0,2,24⟩
/-- Rotation entry 840 in the panel certificates modulo 79. -/
noncomputable def e79x840 : Entry := ⟨((90,1035,570),(-342,570,-981),(-1131,-90,342)),0,2,36⟩
/-- Rotation entry 841 in the panel certificates modulo 79. -/
noncomputable def e79x841 : Entry := ⟨((-990,165,630),(-459,-990,-462),(-462,630,-891)),0,2,72⟩
/-- Rotation entry 842 in the panel certificates modulo 79. -/
noncomputable def e79x842 : Entry := ⟨((-680,-865,440),(769,-808,-400),(592,56,1025)),4,1,4⟩
/-- Rotation entry 843 in the panel certificates modulo 79. -/
noncomputable def e79x843 : Entry := ⟨((512,-584,895),(-400,-1025,-440),(-991,112,640)),4,1,39⟩
/-- Rotation entry 844 in the panel certificates modulo 79. -/
noncomputable def e79x844 : Entry := ⟨((-455,-940,560),(628,-721,-700),(896,28,775)),4,1,41⟩
/-- Rotation entry 845 in the panel certificates modulo 79. -/
noncomputable def e79x845 : Entry := ⟨((-676,832,505),(-532,199,-1040),(815,820,-260)),4,1,44⟩
/-- Rotation entry 846 in the panel certificates modulo 79. -/
noncomputable def e79x846 : Entry := ⟨((-260,-505,1040),(-1012,-416,-455),(-559,988,340)),4,1,46⟩
/-- Rotation entry 847 in the panel certificates modulo 79. -/
noncomputable def e79x847 : Entry := ⟨((-431,-508,980),(692,-944,-185),(860,505,640)),4,1,66⟩
/-- Rotation entry 848 in the panel certificates modulo 79. -/
noncomputable def e79x848 : Entry := ⟨((270,-1110,-315),(1035,90,570),(-510,-405,990)),0,0,27⟩
/-- Rotation entry 849 in the panel certificates modulo 79. -/
noncomputable def e79x849 : Entry := ⟨((-560,-1040,-95),(-455,340,-1040),(-940,455,560)),1,0,9⟩
/-- Rotation entry 850 in the panel certificates modulo 79. -/
noncomputable def e79x850 : Entry := ⟨((1025,-400,440),(400,-185,-1100),(-440,-1100,25)),1,0,41⟩
/-- Rotation entry 851 in the panel certificates modulo 79. -/
noncomputable def e79x851 : Entry := ⟨((-200,-935,700),(1025,200,560),(560,-700,-775)),1,0,60⟩
/-- Rotation entry 852 in the panel certificates modulo 79. -/
noncomputable def e79x852 : Entry := ⟨((-700,-775,560),(-200,-560,-1025),(935,-700,200)),1,0,73⟩
/-- Rotation entry 853 in the panel certificates modulo 79. -/
noncomputable def e79x853 : Entry := ⟨((-942,-405,594),(-405,-510,-990),(-594,990,-267)),0,2,14⟩
/-- Rotation entry 854 in the panel certificates modulo 79. -/
noncomputable def e79x854 : Entry := ⟨((-522,-1050,-171),(-270,315,-1110),(-1029,450,378)),0,2,26⟩
/-- Rotation entry 855 in the panel certificates modulo 79. -/
noncomputable def e79x855 : Entry := ⟨((246,-990,603),(1035,-90,-570),(522,645,846)),0,2,30⟩
/-- Rotation entry 856 in the panel certificates modulo 79. -/
noncomputable def e79x856 : Entry := ⟨((738,405,834),(-645,990,90),(-666,-510,837)),0,2,71⟩
/-- Rotation entry 857 in the panel certificates modulo 79. -/
noncomputable def e79x857 : Entry := ⟨((549,-510,918),(918,-270,-699),(510,1035,270)),0,3,13⟩
/-- Rotation entry 858 in the panel certificates modulo 79. -/
noncomputable def e79x858 : Entry := ⟨((414,165,1098),(1110,-90,-405),(-27,-1170,186)),0,3,44⟩
/-- Rotation entry 859 in the panel certificates modulo 79. -/
noncomputable def e79x859 : Entry := ⟨((199,-1040,532),(832,505,676),(820,-260,-815)),1,2,28⟩
/-- Rotation entry 860 in the panel certificates modulo 79. -/
noncomputable def e79x860 : Entry := ⟨((-1100,-185,400),(337,340,1084),(284,-1120,263)),1,3,29⟩
/-- Rotation entry 861 in the panel certificates modulo 79. -/
noncomputable def e79x861 : Entry := ⟨((0,1185,0),(0,0,1185),(1185,0,0)),0,0,0⟩
/-- Rotation entry 862 in the panel certificates modulo 79. -/
noncomputable def e79x862 : Entry := ⟨((0,0,1185),(0,1185,0),(1185,0,0)),0,0,0⟩
/-- Rotation entry 863 in the panel certificates modulo 79. -/
noncomputable def e79x863 : Entry := ⟨((395,-790,-790),(-790,395,-790),(-790,-790,395)),1,0,0⟩
/-- Rotation entry 864 in the panel certificates modulo 79. -/
noncomputable def e79x864 : Entry := ⟨((790,790,395),(-790,395,790),(395,-790,790)),2,0,0⟩
/-- Rotation entry 865 in the panel certificates modulo 79. -/
noncomputable def e79x865 : Entry := ⟨((790,395,790),(-790,790,395),(395,790,-790)),3,0,0⟩
/-- Rotation entry 866 in the panel certificates modulo 79. -/
noncomputable def e79x866 : Entry := ⟨((790,395,-790),(-395,-790,-790),(-790,790,-395)),4,0,0⟩
/-- Rotation entry 867 in the panel certificates modulo 79. -/
noncomputable def e79x867 : Entry := ⟨((0,0,-1185),(711,948,0),(948,-711,0)),0,1,0⟩
/-- Rotation entry 868 in the panel certificates modulo 79. -/
noncomputable def e79x868 : Entry := ⟨((0,-1185,0),(711,0,948),(948,0,-711)),0,2,0⟩
/-- Rotation entry 869 in the panel certificates modulo 79. -/
noncomputable def e79x869 : Entry := ⟨((1185,0,0),(0,-948,711),(0,-711,-948)),0,5,0⟩
/-- Rotation entry 870 in the panel certificates modulo 79. -/
noncomputable def e79x870 : Entry := ⟨((1185,0,0),(0,711,-948),(0,-948,-711)),0,6,0⟩
/-- Rotation entry 871 in the panel certificates modulo 79. -/
noncomputable def e79x871 : Entry := ⟨((395,-790,790),(-1106,-395,158),(158,-790,-869)),2,3,0⟩
/-- Rotation entry 872 in the panel certificates modulo 79. -/
noncomputable def e79x872 : Entry := ⟨((395,790,-790),(-1106,158,-395),(158,-869,-790)),3,4,0⟩
/-- Rotation entry 873 in the panel certificates modulo 79. -/
noncomputable def e79x873 : Entry := ⟨((158,790,-869),(395,790,790),(1106,-395,-158)),4,3,0⟩
/-- Rotation entry 874 in the panel certificates modulo 79. -/
noncomputable def e79x874 : Entry := ⟨((158,-869,790),(395,790,790),(1106,-158,-395)),4,4,0⟩
/-- Rotation entry 875 in the panel certificates modulo 79. -/
noncomputable def e79x875 : Entry := ⟨((-315,-1110,-270),(-570,-90,1035),(990,-405,510)),0,0,1⟩
/-- Rotation entry 876 in the panel certificates modulo 79. -/
noncomputable def e79x876 : Entry := ⟨((1110,-405,-90),(270,510,1035),(315,990,-570)),0,0,2⟩
/-- Rotation entry 877 in the panel certificates modulo 79. -/
noncomputable def e79x877 : Entry := ⟨((270,-1035,510),(-315,-570,-990),(1110,90,-405)),0,0,3⟩
/-- Rotation entry 878 in the panel certificates modulo 79. -/
noncomputable def e79x878 : Entry := ⟨((315,270,-1110),(-990,-510,-405),(-570,1035,90)),0,0,4⟩
/-- Rotation entry 879 in the panel certificates modulo 79. -/
noncomputable def e79x879 : Entry := ⟨((990,-510,-405),(-315,270,-1110),(-570,-1035,-90)),0,0,5⟩
/-- Rotation entry 880 in the panel certificates modulo 79. -/
noncomputable def e79x880 : Entry := ⟨((315,-570,-990),(-270,-1035,510),(1110,-90,405)),0,0,6⟩
/-- Rotation entry 881 in the panel certificates modulo 79. -/
noncomputable def e79x881 : Entry := ⟨((1110,405,90),(-270,510,1035),(-315,990,-570)),0,0,7⟩
/-- Rotation entry 882 in the panel certificates modulo 79. -/
noncomputable def e79x882 : Entry := ⟨((405,-1110,-90),(-990,-315,-570),(510,270,-1035)),0,0,9⟩
/-- Rotation entry 883 in the panel certificates modulo 79. -/
noncomputable def e79x883 : Entry := ⟨((405,-990,510),(-90,-570,-1035),(1110,315,-270)),0,0,10⟩
/-- Rotation entry 884 in the panel certificates modulo 79. -/
noncomputable def e79x884 : Entry := ⟨((405,-510,-990),(-1110,-270,-315),(-90,1035,-570)),0,0,11⟩
/-- Rotation entry 885 in the panel certificates modulo 79. -/
noncomputable def e79x885 : Entry := ⟨((990,570,-315),(-405,90,-1110),(-510,1035,270)),0,0,12⟩
/-- Rotation entry 886 in the panel certificates modulo 79. -/
noncomputable def e79x886 : Entry := ⟨((405,90,-1110),(-990,570,-315),(-510,-1035,-270)),0,0,13⟩
/-- Rotation entry 887 in the panel certificates modulo 79. -/
noncomputable def e79x887 : Entry := ⟨((90,-570,-1035),(-405,-990,510),(1110,-315,270)),0,0,15⟩
/-- Rotation entry 888 in the panel certificates modulo 79. -/
noncomputable def e79x888 : Entry := ⟨((510,-270,1035),(-405,-1110,-90),(990,-315,-570)),0,0,16⟩
/-- Rotation entry 889 in the panel certificates modulo 79. -/
noncomputable def e79x889 : Entry := ⟨((1035,-510,-270),(-570,-990,-315),(-90,405,-1110)),0,0,19⟩
/-- Rotation entry 890 in the panel certificates modulo 79. -/
noncomputable def e79x890 : Entry := ⟨((1035,-90,570),(-510,405,990),(270,1110,-315)),0,0,20⟩
/-- Rotation entry 891 in the panel certificates modulo 79. -/
noncomputable def e79x891 : Entry := ⟨((570,-990,-315),(-1035,-510,-270),(-90,-405,1110)),0,0,22⟩
/-- Rotation entry 892 in the panel certificates modulo 79. -/
noncomputable def e79x892 : Entry := ⟨((270,-315,-1110),(-1035,-570,-90),(510,-990,405)),0,0,24⟩
/-- Rotation entry 893 in the panel certificates modulo 79. -/
noncomputable def e79x893 : Entry := ⟨((570,-315,-990),(-1035,-270,-510),(-90,1110,-405)),0,0,25⟩
/-- Rotation entry 894 in the panel certificates modulo 79. -/
noncomputable def e79x894 : Entry := ⟨((1035,570,-90),(-510,990,405),(270,-315,1110)),0,0,26⟩
/-- Rotation entry 895 in the panel certificates modulo 79. -/
noncomputable def e79x895 : Entry := ⟨((270,-1110,-315),(-1035,-90,-570),(510,405,-990)),0,0,27⟩
/-- Rotation entry 896 in the panel certificates modulo 79. -/
noncomputable def e79x896 : Entry := ⟨((1035,-270,-510),(-570,-315,-990),(-90,-1110,405)),0,0,32⟩
/-- Rotation entry 897 in the panel certificates modulo 79. -/
noncomputable def e79x897 : Entry := ⟨((990,-315,570),(-405,-1110,90),(-510,270,1035)),0,0,34⟩
/-- Rotation entry 898 in the panel certificates modulo 79. -/
noncomputable def e79x898 : Entry := ⟨((510,1035,-270),(-405,-90,-1110),(990,-570,-315)),0,0,35⟩
/-- Rotation entry 899 in the panel certificates modulo 79. -/
noncomputable def e79x899 : Entry := ⟨((405,510,-990),(-90,-1035,-570),(1110,-270,315)),0,0,36⟩
/-- Rotation entry 900 in the panel certificates modulo 79. -/
noncomputable def e79x900 : Entry := ⟨((90,-1035,-570),(-405,510,-990),(1110,270,-315)),0,0,37⟩
/-- Rotation entry 901 in the panel certificates modulo 79. -/
noncomputable def e79x901 : Entry := ⟨((405,-90,-1110),(-510,1035,-270),(990,570,315)),0,0,38⟩
/-- Rotation entry 902 in the panel certificates modulo 79. -/
noncomputable def e79x902 : Entry := ⟨((405,-1110,90),(-990,-315,570),(-510,-270,-1035)),0,0,39⟩
/-- Rotation entry 903 in the panel certificates modulo 79. -/
noncomputable def e79x903 : Entry := ⟨((405,-990,-510),(-1110,-315,-270),(-90,-570,1035)),0,0,40⟩
/-- Rotation entry 904 in the panel certificates modulo 79. -/
noncomputable def e79x904 : Entry := ⟨((315,-990,-570),(-270,510,-1035),(1110,405,-90)),0,0,41⟩
/-- Rotation entry 905 in the panel certificates modulo 79. -/
noncomputable def e79x905 : Entry := ⟨((315,-1110,270),(-990,-405,-510),(-570,90,1035)),0,0,42⟩
/-- Rotation entry 906 in the panel certificates modulo 79. -/
noncomputable def e79x906 : Entry := ⟨((1110,-90,-405),(270,1035,510),(315,-570,990)),0,0,44⟩
/-- Rotation entry 907 in the panel certificates modulo 79. -/
noncomputable def e79x907 : Entry := ⟨((1110,90,405),(-270,1035,510),(-315,-570,990)),0,0,45⟩
/-- Rotation entry 908 in the panel certificates modulo 79. -/
noncomputable def e79x908 : Entry := ⟨((-315,-270,-1110),(-570,1035,-90),(990,510,-405)),0,0,46⟩
/-- Rotation entry 909 in the panel certificates modulo 79. -/
noncomputable def e79x909 : Entry := ⟨((990,-405,-510),(-315,-1110,270),(-570,-90,-1035)),0,0,47⟩
/-- Rotation entry 910 in the panel certificates modulo 79. -/
noncomputable def e79x910 : Entry := ⟨((270,510,-1035),(-315,-990,-570),(1110,-405,90)),0,0,48⟩
/-- Rotation entry 911 in the panel certificates modulo 79. -/
noncomputable def e79x911 : Entry := ⟨((315,-1050,-450),(450,-315,1050),(1050,450,-315)),0,0,49⟩
/-- Rotation entry 912 in the panel certificates modulo 79. -/
noncomputable def e79x912 : Entry := ⟨((-450,-1050,-315),(315,-450,1050),(1050,-315,-450)),0,0,50⟩
/-- Rotation entry 913 in the panel certificates modulo 79. -/
noncomputable def e79x913 : Entry := ⟨((450,-1050,-315),(-315,-450,1050),(-1050,-315,-450)),0,0,51⟩
/-- Rotation entry 914 in the panel certificates modulo 79. -/
noncomputable def e79x914 : Entry := ⟨((450,315,-1050),(-1050,450,-315),(-315,-1050,-450)),0,0,52⟩
/-- Rotation entry 915 in the panel certificates modulo 79. -/
noncomputable def e79x915 : Entry := ⟨((450,-1050,315),(-1050,-315,450),(-315,-450,-1050)),0,0,53⟩
/-- Rotation entry 916 in the panel certificates modulo 79. -/
noncomputable def e79x916 : Entry := ⟨((-450,-315,-1050),(315,1050,-450),(1050,-450,-315)),0,0,54⟩
/-- Rotation entry 917 in the panel certificates modulo 79. -/
noncomputable def e79x917 : Entry := ⟨((450,-315,-1050),(-315,1050,-450),(-1050,-450,-315)),0,0,55⟩
/-- Rotation entry 918 in the panel certificates modulo 79. -/
noncomputable def e79x918 : Entry := ⟨((315,-450,-1050),(450,1050,-315),(1050,-315,450)),0,0,56⟩
/-- Rotation entry 919 in the panel certificates modulo 79. -/
noncomputable def e79x919 : Entry := ⟨((630,-165,990),(-165,-1170,-90),(990,-90,-645)),0,0,57⟩
/-- Rotation entry 920 in the panel certificates modulo 79. -/
noncomputable def e79x920 : Entry := ⟨((1170,-165,90),(165,630,-990),(90,990,645)),0,0,58⟩
/-- Rotation entry 921 in the panel certificates modulo 79. -/
noncomputable def e79x921 : Entry := ⟨((990,645,-90),(-630,990,165),(-165,90,-1170)),0,0,61⟩
/-- Rotation entry 922 in the panel certificates modulo 79. -/
noncomputable def e79x922 : Entry := ⟨((1170,90,165),(-165,990,630),(90,645,-990)),0,0,62⟩
/-- Rotation entry 923 in the panel certificates modulo 79. -/
noncomputable def e79x923 : Entry := ⟨((1170,165,-90),(-90,990,645),(165,-630,990)),0,0,63⟩
/-- Rotation entry 924 in the panel certificates modulo 79. -/
noncomputable def e79x924 : Entry := ⟨((165,-1170,-90),(-630,-165,990),(990,90,645)),0,0,64⟩
/-- Rotation entry 925 in the panel certificates modulo 79. -/
noncomputable def e79x925 : Entry := ⟨((630,990,-165),(-165,-90,-1170),(990,-645,-90)),0,0,66⟩
/-- Rotation entry 926 in the panel certificates modulo 79. -/
noncomputable def e79x926 : Entry := ⟨((165,-90,-1170),(-630,990,-165),(990,645,90)),0,0,67⟩
/-- Rotation entry 927 in the panel certificates modulo 79. -/
noncomputable def e79x927 : Entry := ⟨((990,-90,645),(-630,165,990),(-165,-1170,90)),0,0,68⟩
/-- Rotation entry 928 in the panel certificates modulo 79. -/
noncomputable def e79x928 : Entry := ⟨((-90,-165,-1170),(-645,990,-90),(990,630,-165)),0,0,69⟩
/-- Rotation entry 929 in the panel certificates modulo 79. -/
noncomputable def e79x929 : Entry := ⟨((645,-90,990),(90,-1170,-165),(990,165,-630)),0,0,70⟩
/-- Rotation entry 930 in the panel certificates modulo 79. -/
noncomputable def e79x930 : Entry := ⟨((990,630,165),(-645,990,90),(-90,-165,1170)),0,0,71⟩
/-- Rotation entry 931 in the panel certificates modulo 79. -/
noncomputable def e79x931 : Entry := ⟨((990,165,630),(-645,90,990),(-90,1170,-165)),0,0,73⟩
/-- Rotation entry 932 in the panel certificates modulo 79. -/
noncomputable def e79x932 : Entry := ⟨((-90,-1170,-165),(-645,-90,990),(990,-165,630)),0,0,75⟩
/-- Rotation entry 933 in the panel certificates modulo 79. -/
noncomputable def e79x933 : Entry := ⟨((645,990,-90),(90,-165,-1170),(990,-630,165)),0,0,76⟩
/-- Rotation entry 934 in the panel certificates modulo 79. -/
noncomputable def e79x934 : Entry := ⟨((1170,-90,165),(-90,645,990),(165,990,-630)),0,0,78⟩
/-- Rotation entry 935 in the panel certificates modulo 79. -/
noncomputable def e79x935 : Entry := ⟨((1170,90,-165),(165,-990,630),(90,645,990)),0,0,79⟩
/-- Rotation entry 936 in the panel certificates modulo 79. -/
noncomputable def e79x936 : Entry := ⟨((1170,165,90),(-165,630,990),(90,-990,645)),0,0,80⟩
/-- Rotation entry 937 in the panel certificates modulo 79. -/
noncomputable def e79x937 : Entry := ⟨((175,700,-940),(-500,-815,-700),(1060,-500,-175)),2,0,8⟩
/-- Rotation entry 938 in the panel certificates modulo 79. -/
noncomputable def e79x938 : Entry := ⟨((580,-440,935),(-440,865,680),(935,680,-260)),2,0,14⟩
/-- Rotation entry 939 in the panel certificates modulo 79. -/
noncomputable def e79x939 : Entry := ⟨((700,-500,815),(175,1060,500),(940,175,-700)),2,0,17⟩
/-- Rotation entry 940 in the panel certificates modulo 79. -/
noncomputable def e79x940 : Entry := ⟨((560,455,940),(95,1040,-560),(1040,-340,-455)),2,0,18⟩
/-- Rotation entry 941 in the panel certificates modulo 79. -/
noncomputable def e79x941 : Entry := ⟨((865,-440,680),(-680,-935,260),(-440,580,935)),2,0,21⟩
/-- Rotation entry 942 in the panel certificates modulo 79. -/
noncomputable def e79x942 : Entry := ⟨((280,865,-760),(940,280,665),(665,-760,-620)),2,0,28⟩
/-- Rotation entry 943 in the panel certificates modulo 79. -/
noncomputable def e79x943 : Entry := ⟨((260,-160,-1145),(505,-1040,260),(1040,545,160)),2,0,30⟩
/-- Rotation entry 944 in the panel certificates modulo 79. -/
noncomputable def e79x944 : Entry := ⟨((340,-920,665),(-1120,-385,40),(185,-640,-980)),2,0,31⟩
/-- Rotation entry 945 in the panel certificates modulo 79. -/
noncomputable def e79x945 : Entry := ⟨((860,815,-20),(220,-260,-1135),(785,-820,340)),2,0,59⟩
/-- Rotation entry 946 in the panel certificates modulo 79. -/
noncomputable def e79x946 : Entry := ⟨((185,-1120,340),(-640,-385,-920),(980,-40,-665)),2,0,60⟩
/-- Rotation entry 947 in the panel certificates modulo 79. -/
noncomputable def e79x947 : Entry := ⟨((760,895,-160),(295,-440,-1060),(860,-640,505)),2,0,65⟩
/-- Rotation entry 948 in the panel certificates modulo 79. -/
noncomputable def e79x948 : Entry := ⟨((385,-920,-640),(-1120,-340,-185),(40,-665,980)),2,0,72⟩
/-- Rotation entry 949 in the panel certificates modulo 79. -/
noncomputable def e79x949 : Entry := ⟨((640,-860,-505),(440,-295,1060),(-895,-760,160)),2,0,77⟩
/-- Rotation entry 950 in the panel certificates modulo 79. -/
noncomputable def e79x950 : Entry := ⟨((260,-1145,-160),(505,260,-1040),(1040,160,545)),3,0,17⟩
/-- Rotation entry 951 in the panel certificates modulo 79. -/
noncomputable def e79x951 : Entry := ⟨((280,-760,865),(940,665,280),(665,-620,-760)),3,0,18⟩
/-- Rotation entry 952 in the panel certificates modulo 79. -/
noncomputable def e79x952 : Entry := ⟨((340,665,-920),(-1120,40,-385),(185,-980,-640)),3,0,21⟩
/-- Rotation entry 953 in the panel certificates modulo 79. -/
noncomputable def e79x953 : Entry := ⟨((560,940,455),(95,-560,1040),(1040,-455,-340)),3,0,28⟩
/-- Rotation entry 954 in the panel certificates modulo 79. -/
noncomputable def e79x954 : Entry := ⟨((700,815,-500),(175,500,1060),(940,-700,175)),3,0,30⟩
/-- Rotation entry 955 in the panel certificates modulo 79. -/
noncomputable def e79x955 : Entry := ⟨((865,680,-440),(-680,260,-935),(-440,935,580)),3,0,31⟩
/-- Rotation entry 956 in the panel certificates modulo 79. -/
noncomputable def e79x956 : Entry := ⟨((580,935,-440),(-440,680,865),(935,-260,680)),3,0,33⟩
/-- Rotation entry 957 in the panel certificates modulo 79. -/
noncomputable def e79x957 : Entry := ⟨((175,-940,700),(-500,-700,-815),(1060,-175,-500)),3,0,43⟩
/-- Rotation entry 958 in the panel certificates modulo 79. -/
noncomputable def e79x958 : Entry := ⟨((640,-505,-860),(440,1060,-295),(-895,160,-760)),3,0,59⟩
/-- Rotation entry 959 in the panel certificates modulo 79. -/
noncomputable def e79x959 : Entry := ⟨((760,-160,895),(295,-1060,-440),(860,505,-640)),3,0,60⟩
/-- Rotation entry 960 in the panel certificates modulo 79. -/
noncomputable def e79x960 : Entry := ⟨((185,340,-1120),(-640,-920,-385),(980,-665,-40)),3,0,65⟩
/-- Rotation entry 961 in the panel certificates modulo 79. -/
noncomputable def e79x961 : Entry := ⟨((385,-640,-920),(-1120,-185,-340),(40,980,-665)),3,0,74⟩
/-- Rotation entry 962 in the panel certificates modulo 79. -/
noncomputable def e79x962 : Entry := ⟨((860,-20,815),(220,-1135,-260),(785,340,-820)),3,0,77⟩
/-- Rotation entry 963 in the panel certificates modulo 79. -/
noncomputable def e79x963 : Entry := ⟨((549,1050,18),(570,-315,990),(882,-450,-651)),0,3,23⟩
/-- Rotation entry 964 in the panel certificates modulo 79. -/
noncomputable def e79x964 : Entry := ⟨((1035,-510,270),(-402,-1035,-414),(414,270,-1077)),0,3,29⟩
/-- Rotation entry 965 in the panel certificates modulo 79. -/
noncomputable def e79x965 : Entry := ⟨((846,570,-603),(-522,1035,246),(645,90,990)),0,3,72⟩
/-- Rotation entry 966 in the panel certificates modulo 79. -/
noncomputable def e79x966 : Entry := ⟨((1035,270,-510),(-402,-414,-1035),(414,-1077,270)),0,4,23⟩
/-- Rotation entry 967 in the panel certificates modulo 79. -/
noncomputable def e79x967 : Entry := ⟨((549,18,1050),(570,990,-315),(882,-651,-450)),0,4,29⟩
/-- Rotation entry 968 in the panel certificates modulo 79. -/
noncomputable def e79x968 : Entry := ⟨((846,-603,570),(-522,246,1035),(645,990,90)),0,4,74⟩
/-- Rotation entry 969 in the panel certificates modulo 79. -/
noncomputable def e79x969 : Entry := ⟨((928,-479,560),(-545,160,1040),(496,1072,95)),2,4,33⟩
/-- Rotation entry 970 in the panel certificates modulo 79. -/
noncomputable def e79x970 : Entry := ⟨((928,560,-479),(-545,1040,160),(496,95,1072)),3,3,14⟩
/-- Rotation entry 971 in the panel certificates modulo 79. -/
noncomputable def e79x971 : Entry := ⟨((790,-790,395),(-395,-790,-790),(-790,-395,790)),4,0,0⟩
/-- Rotation entry 972 in the panel certificates modulo 79. -/
noncomputable def e79x972 : Entry := ⟨((711,0,-948),(948,0,711),(0,1185,0)),0,3,0⟩
/-- Rotation entry 973 in the panel certificates modulo 79. -/
noncomputable def e79x973 : Entry := ⟨((711,-948,0),(948,711,0),(0,0,1185)),0,4,0⟩
/-- Rotation entry 974 in the panel certificates modulo 79. -/
noncomputable def e79x974 : Entry := ⟨((-395,-790,-790),(790,-790,395),(790,395,-790)),4,0,0⟩
/-- Rotation entry 975 in the panel certificates modulo 79. -/
noncomputable def e79x975 : Entry := ⟨((948,711,0),(711,-948,0),(0,0,-1185)),0,4,0⟩
/-- Rotation entry 976 in the panel certificates modulo 79. -/
noncomputable def e79x976 : Entry := ⟨((990,-405,510),(-570,-90,1035),(-315,-1110,-270)),0,0,1⟩
/-- Rotation entry 977 in the panel certificates modulo 79. -/
noncomputable def e79x977 : Entry := ⟨((1110,-270,-315),(-405,-510,-990),(-90,-1035,570)),0,0,14⟩
/-- Rotation entry 978 in the panel certificates modulo 79. -/
noncomputable def e79x978 : Entry := ⟨((990,-315,-570),(-405,-1110,-90),(510,-270,1035)),0,0,16⟩
/-- Rotation entry 979 in the panel certificates modulo 79. -/
noncomputable def e79x979 : Entry := ⟨((-270,-315,-1110),(-1035,570,90),(-510,-990,405)),0,0,17⟩
/-- Rotation entry 980 in the panel certificates modulo 79. -/
noncomputable def e79x980 : Entry := ⟨((-270,1110,-315),(-510,-405,-990),(1035,90,-570)),0,0,21⟩
/-- Rotation entry 981 in the panel certificates modulo 79. -/
noncomputable def e79x981 : Entry := ⟨((270,-1110,-315),(1035,90,570),(510,405,-990)),0,0,27⟩
/-- Rotation entry 982 in the panel certificates modulo 79. -/
noncomputable def e79x982 : Entry := ⟨((1035,510,-270),(570,-990,315),(90,405,1110)),0,0,28⟩
/-- Rotation entry 983 in the panel certificates modulo 79. -/
noncomputable def e79x983 : Entry := ⟨((1035,-90,-570),(-270,-1110,-315),(510,-405,990)),0,0,30⟩
/-- Rotation entry 984 in the panel certificates modulo 79. -/
noncomputable def e79x984 : Entry := ⟨((990,405,510),(-570,90,1035),(315,-1110,270)),0,0,42⟩
/-- Rotation entry 985 in the panel certificates modulo 79. -/
noncomputable def e79x985 : Entry := ⟨((315,-270,-1110),(570,1035,-90),(-990,510,-405)),0,0,43⟩
/-- Rotation entry 986 in the panel certificates modulo 79. -/
noncomputable def e79x986 : Entry := ⟨((-630,165,-990),(-165,-1170,-90),(990,-90,-645)),0,0,57⟩
/-- Rotation entry 987 in the panel certificates modulo 79. -/
noncomputable def e79x987 : Entry := ⟨((90,645,-990),(-1170,-90,-165),(-165,990,630)),0,0,62⟩
/-- Rotation entry 988 in the panel certificates modulo 79. -/
noncomputable def e79x988 : Entry := ⟨((-165,630,-990),(-1170,-165,90),(90,-990,-645)),0,0,63⟩
/-- Rotation entry 989 in the panel certificates modulo 79. -/
noncomputable def e79x989 : Entry := ⟨((-165,-90,-1170),(-630,-990,165),(-990,645,90)),0,0,66⟩
/-- Rotation entry 990 in the panel certificates modulo 79. -/
noncomputable def e79x990 : Entry := ⟨((-645,-90,-990),(-90,-1170,165),(990,-165,-630)),0,0,72⟩
/-- Rotation entry 991 in the panel certificates modulo 79. -/
noncomputable def e79x991 : Entry := ⟨((645,-90,-990),(90,-1170,165),(-990,-165,-630)),0,0,73⟩
/-- Rotation entry 992 in the panel certificates modulo 79. -/
noncomputable def e79x992 : Entry := ⟨((645,990,90),(-990,630,165),(-90,165,-1170)),0,0,74⟩
/-- Rotation entry 993 in the panel certificates modulo 79. -/
noncomputable def e79x993 : Entry := ⟨((1170,-165,-90),(-90,-990,645),(-165,-630,-990)),0,0,77⟩
/-- Rotation entry 994 in the panel certificates modulo 79. -/
noncomputable def e79x994 : Entry := ⟨((545,-160,-1040),(160,-1145,260),(-1040,-260,-505)),2,0,33⟩
/-- Rotation entry 995 in the panel certificates modulo 79. -/
noncomputable def e79x995 : Entry := ⟨((1135,-20,-340),(220,-860,785),(-260,-815,-820)),2,0,34⟩
/-- Rotation entry 996 in the panel certificates modulo 79. -/
noncomputable def e79x996 : Entry := ⟨((775,-560,-700),(-560,-1025,200),(700,-200,935)),2,0,58⟩
/-- Rotation entry 997 in the panel certificates modulo 79. -/
noncomputable def e79x997 : Entry := ⟨((640,-505,-860),(895,-160,760),(-440,-1060,295)),3,0,59⟩
/-- Rotation entry 998 in the panel certificates modulo 79. -/
noncomputable def e79x998 : Entry := ⟨((315,-1110,-270),(1134,270,213),(138,315,-1134)),0,3,8⟩
/-- Rotation entry 999 in the panel certificates modulo 79. -/
noncomputable def e79x999 : Entry := ⟨((-486,405,-1002),(90,1110,405),(1077,90,-486)),0,3,18⟩
/-- Rotation entry 1000 in the panel certificates modulo 79. -/
noncomputable def e79x1000 : Entry := ⟨((270,315,-1110),(-1029,-450,-378),(-522,1050,171)),0,3,31⟩
/-- Rotation entry 1001 in the panel certificates modulo 79. -/
noncomputable def e79x1001 : Entry := ⟨((405,1110,-90),(486,-90,1077),(1002,-405,-486)),0,3,34⟩
/-- Rotation entry 1002 in the panel certificates modulo 79. -/
noncomputable def e79x1002 : Entry := ⟨((1170,-165,90),(171,1170,-78),(78,-90,-1179)),0,3,58⟩
/-- Rotation entry 1003 in the panel certificates modulo 79. -/
noncomputable def e79x1003 : Entry := ⟨((882,315,-726),(-774,570,-693),(165,990,630)),0,3,59⟩
/-- Rotation entry 1004 in the panel certificates modulo 79. -/
noncomputable def e79x1004 : Entry := ⟨((990,90,-645),(-603,570,-846),(246,1035,522)),0,3,65⟩
/-- Rotation entry 1005 in the panel certificates modulo 79. -/
noncomputable def e79x1005 : Entry := ⟨((790,790,395),(-790,395,790),(-395,790,-790)),2,0,0⟩
/-- Rotation entry 1006 in the panel certificates modulo 79. -/
noncomputable def e79x1006 : Entry := ⟨((0,711,-948),(-1185,0,0),(0,948,711)),0,6,0⟩
/-- Rotation entry 1007 in the panel certificates modulo 79. -/
noncomputable def e79x1007 : Entry := ⟨((790,-790,-395),(869,790,158),(-158,395,-1106)),3,3,0⟩
/-- Rotation entry 1008 in the panel certificates modulo 79. -/
noncomputable def e79x1008 : Entry := ⟨((0,0,-1185),(-711,948,0),(-948,-711,0)),0,4,0⟩
/-- Rotation entry 1009 in the panel certificates modulo 79. -/
noncomputable def e79x1009 : Entry := ⟨((-90,-405,-1110),(-1035,-510,270),(-570,990,-315)),0,0,28⟩
/-- Rotation entry 1010 in the panel certificates modulo 79. -/
noncomputable def e79x1010 : Entry := ⟨((260,-1145,-160),(1040,160,545),(505,260,-1040)),3,0,17⟩
/-- Rotation entry 1011 in the panel certificates modulo 79. -/
noncomputable def e79x1011 : Entry := ⟨((138,315,-1134),(1134,270,213),(315,-1110,-270)),0,3,8⟩
/-- Rotation entry 1012 in the panel certificates modulo 79. -/
noncomputable def e79x1012 : Entry := ⟨((-395,-790,-790),(790,395,-790),(790,-790,395)),4,0,0⟩
/-- Rotation entry 1013 in the panel certificates modulo 79. -/
noncomputable def e79x1013 : Entry := ⟨((-405,90,-1110),(990,570,-315),(510,-1035,-270)),0,0,12⟩
/-- Rotation entry 1014 in the panel certificates modulo 79. -/
noncomputable def e79x1014 : Entry := ⟨((645,-990,90),(990,630,-165),(-90,-165,-1170)),0,0,69⟩
/-- Rotation entry 1015 in the panel certificates modulo 79. -/
noncomputable def e79x1015 : Entry := ⟨((440,-580,-935),(-865,440,-680),(680,935,-260)),2,0,21⟩
/-- Rotation entry 1016 in the panel certificates modulo 79. -/
noncomputable def e79x1016 : Entry := ⟨((1040,505,260),(545,-1040,-160),(160,260,-1145)),3,0,14⟩
/-- Rotation entry 1017 in the panel certificates modulo 79. -/
noncomputable def e79x1017 : Entry := ⟨((315,-1110,-270),(570,-90,1035),(-990,-405,510)),0,0,8⟩
/-- Rotation entry 1018 in the panel certificates modulo 79. -/
noncomputable def e79x1018 : Entry := ⟨((-90,-1110,-405),(-1035,270,-510),(-570,-315,990)),0,0,18⟩
/-- Rotation entry 1019 in the panel certificates modulo 79. -/
noncomputable def e79x1019 : Entry := ⟨((1170,-90,-165),(-90,645,-990),(-165,-990,-630)),0,0,59⟩
/-- Rotation entry 1020 in the panel certificates modulo 79. -/
noncomputable def e79x1020 : Entry := ⟨((295,-1060,-440),(760,-160,895),(-860,-505,640)),3,0,60⟩
/-- Rotation entry 1021 in the panel certificates modulo 79. -/
noncomputable def e79x1021 : Entry := ⟨((-405,90,-1110),(-186,-1170,-27),(1098,-165,-414)),0,3,12⟩
/-- Rotation entry 1022 in the panel certificates modulo 79. -/
noncomputable def e79x1022 : Entry := ⟨((-90,-1035,570),(-1131,-90,-342),(342,-570,-981)),0,3,14⟩
/-- Rotation entry 1023 in the panel certificates modulo 79. -/
noncomputable def e79x1023 : Entry := ⟨((0,-1185,0),(-711,0,948),(-948,0,-711)),0,3,0⟩
/-- Rotation entry 1024 in the panel certificates modulo 79. -/
noncomputable def e79x1024 : Entry := ⟨((990,510,405),(-570,1035,90),(315,270,-1110)),0,0,4⟩
/-- Rotation entry 1025 in the panel certificates modulo 79. -/
noncomputable def e79x1025 : Entry := ⟨((1035,-570,-90),(-270,-315,-1110),(510,990,-405)),0,0,17⟩
/-- Rotation entry 1026 in the panel certificates modulo 79. -/
noncomputable def e79x1026 : Entry := ⟨((1035,-270,510),(570,315,-990),(90,1110,405)),0,0,18⟩
/-- Rotation entry 1027 in the panel certificates modulo 79. -/
noncomputable def e79x1027 : Entry := ⟨((270,-315,-1110),(1035,570,90),(510,-990,405)),0,0,24⟩
/-- Rotation entry 1028 in the panel certificates modulo 79. -/
noncomputable def e79x1028 : Entry := ⟨((-270,-1110,-315),(-1035,90,570),(-510,405,-990)),0,0,30⟩
/-- Rotation entry 1029 in the panel certificates modulo 79. -/
noncomputable def e79x1029 : Entry := ⟨((-270,-315,1110),(-510,-990,-405),(1035,-570,90)),0,0,31⟩
/-- Rotation entry 1030 in the panel certificates modulo 79. -/
noncomputable def e79x1030 : Entry := ⟨((1110,-315,-270),(-405,-990,-510),(-90,570,-1035)),0,0,33⟩
/-- Rotation entry 1031 in the panel certificates modulo 79. -/
noncomputable def e79x1031 : Entry := ⟨((990,510,-405),(-570,1035,-90),(-315,-270,-1110)),0,0,46⟩
/-- Rotation entry 1032 in the panel certificates modulo 79. -/
noncomputable def e79x1032 : Entry := ⟨((-165,-1170,-90),(-630,165,-990),(-990,90,645)),0,0,57⟩
/-- Rotation entry 1033 in the panel certificates modulo 79. -/
noncomputable def e79x1033 : Entry := ⟨((165,-1170,-90),(630,165,-990),(990,90,645)),0,0,64⟩
/-- Rotation entry 1034 in the panel certificates modulo 79. -/
noncomputable def e79x1034 : Entry := ⟨((645,-990,-90),(90,165,-1170),(-990,-630,-165)),0,0,71⟩
/-- Rotation entry 1035 in the panel certificates modulo 79. -/
noncomputable def e79x1035 : Entry := ⟨((645,90,990),(-990,165,630),(-90,-1170,165)),0,0,72⟩
/-- Rotation entry 1036 in the panel certificates modulo 79. -/
noncomputable def e79x1036 : Entry := ⟨((-645,-990,-90),(-90,165,-1170),(990,-630,-165)),0,0,74⟩
/-- Rotation entry 1037 in the panel certificates modulo 79. -/
noncomputable def e79x1037 : Entry := ⟨((-165,-990,630),(-1170,90,-165),(90,-645,-990)),0,0,78⟩
/-- Rotation entry 1038 in the panel certificates modulo 79. -/
noncomputable def e79x1038 : Entry := ⟨((640,-860,-505),(895,760,-160),(-440,295,-1060)),2,0,77⟩
/-- Rotation entry 1039 in the panel certificates modulo 79. -/
noncomputable def e79x1039 : Entry := ⟨((1135,-340,-20),(220,785,-860),(-260,-820,-815)),3,0,12⟩
/-- Rotation entry 1040 in the panel certificates modulo 79. -/
noncomputable def e79x1040 : Entry := ⟨((545,-1040,-160),(160,260,-1145),(-1040,-505,-260)),3,0,14⟩
/-- Rotation entry 1041 in the panel certificates modulo 79. -/
noncomputable def e79x1041 : Entry := ⟨((775,-700,-560),(-560,200,-1025),(700,935,-200)),3,0,79⟩
/-- Rotation entry 1042 in the panel certificates modulo 79. -/
noncomputable def e79x1042 : Entry := ⟨((405,-90,1110),(486,1077,-90),(1002,-486,-405)),0,4,12⟩
/-- Rotation entry 1043 in the panel certificates modulo 79. -/
noncomputable def e79x1043 : Entry := ⟨((270,-1110,315),(-1029,-378,-450),(-522,171,1050)),0,4,21⟩
/-- Rotation entry 1044 in the panel certificates modulo 79. -/
noncomputable def e79x1044 : Entry := ⟨((-486,-1002,405),(90,405,1110),(1077,-486,90)),0,4,28⟩
/-- Rotation entry 1045 in the panel certificates modulo 79. -/
noncomputable def e79x1045 : Entry := ⟨((315,-270,-1110),(1134,213,270),(138,-1134,315)),0,4,43⟩
/-- Rotation entry 1046 in the panel certificates modulo 79. -/
noncomputable def e79x1046 : Entry := ⟨((990,-645,90),(-603,-846,570),(246,522,1035)),0,4,60⟩
/-- Rotation entry 1047 in the panel certificates modulo 79. -/
noncomputable def e79x1047 : Entry := ⟨((462,-891,-630),(-990,-630,165),(459,-462,990)),0,4,69⟩
/-- Rotation entry 1048 in the panel certificates modulo 79. -/
noncomputable def e79x1048 : Entry := ⟨((260,-160,-1145),(1040,545,160),(505,-1040,260)),2,0,30⟩
/-- Rotation entry 1049 in the panel certificates modulo 79. -/
noncomputable def e79x1049 : Entry := ⟨((138,-1134,315),(1134,213,270),(315,-270,-1110)),0,4,43⟩
/-- Rotation entry 1050 in the panel certificates modulo 79. -/
noncomputable def e79x1050 : Entry := ⟨((78,-1179,-90),(-1170,-90,165),(171,-78,1170)),0,4,79⟩
/-- Rotation entry 1051 in the panel certificates modulo 79. -/
noncomputable def e79x1051 : Entry := ⟨((295,-440,-1060),(760,895,-160),(-860,640,-505)),2,0,65⟩
/-- Rotation entry 1052 in the panel certificates modulo 79. -/
noncomputable def e79x1052 : Entry := ⟨((-90,570,-1035),(-1131,-342,-90),(342,-981,-570)),0,4,33⟩
/-- Rotation entry 1053 in the panel certificates modulo 79. -/
noncomputable def e79x1053 : Entry := ⟨((570,315,-990),(1035,-270,510),(-90,-1110,-405)),0,0,18⟩
/-- Rotation entry 1054 in the panel certificates modulo 79. -/
noncomputable def e79x1054 : Entry := ⟨((-405,-1110,90),(990,-315,570),(510,-270,-1035)),0,0,34⟩
/-- Rotation entry 1055 in the panel certificates modulo 79. -/
noncomputable def e79x1055 : Entry := ⟨((645,90,-990),(990,-165,630),(-90,-1170,-165)),0,0,75⟩
/-- Rotation entry 1056 in the panel certificates modulo 79. -/
noncomputable def e79x1056 : Entry := ⟨((1040,260,505),(545,-160,-1040),(160,-1145,260)),2,0,33⟩
/-- Rotation entry 1057 in the panel certificates modulo 79. -/
noncomputable def e79x1057 : Entry := ⟨((440,-935,-580),(-865,-680,440),(680,-260,935)),3,0,31⟩
/-- Rotation entry 1058 in the panel certificates modulo 79. -/
noncomputable def e79x1058 : Entry := ⟨((774,693,-570),(165,630,990),(882,-726,315)),0,4,77⟩
/-- Rotation entry 1059 in the panel certificates modulo 79. -/
noncomputable def e79x1059 : Entry := ⟨((790,395,790),(-790,790,395),(-395,-790,790)),3,0,0⟩
/-- Rotation entry 1060 in the panel certificates modulo 79. -/
noncomputable def e79x1060 : Entry := ⟨((0,-948,711),(-1185,0,0),(0,711,948)),0,5,0⟩
/-- Rotation entry 1061 in the panel certificates modulo 79. -/
noncomputable def e79x1061 : Entry := ⟨((790,-395,-790),(869,158,790),(-158,-1106,395)),2,4,0⟩
/-- Rotation entry 1062 in the panel certificates modulo 79. -/
noncomputable def e79x1062 : Entry := ⟨((0,1185,0),(0,0,1185),(-1185,0,0)),0,0,0⟩
/-- Rotation entry 1063 in the panel certificates modulo 79. -/
noncomputable def e79x1063 : Entry := ⟨((0,0,1185),(0,1185,0),(-1185,0,0)),0,0,0⟩
/-- Rotation entry 1064 in the panel certificates modulo 79. -/
noncomputable def e79x1064 : Entry := ⟨((-790,395,-790),(395,-790,-790),(790,790,-395)),1,0,0⟩
/-- Rotation entry 1065 in the panel certificates modulo 79. -/
noncomputable def e79x1065 : Entry := ⟨((-790,395,790),(790,790,395),(395,-790,790)),2,0,0⟩
/-- Rotation entry 1066 in the panel certificates modulo 79. -/
noncomputable def e79x1066 : Entry := ⟨((-790,790,395),(790,395,790),(395,790,-790)),3,0,0⟩
/-- Rotation entry 1067 in the panel certificates modulo 79. -/
noncomputable def e79x1067 : Entry := ⟨((-1185,0,0),(0,-948,711),(0,-711,-948)),0,5,0⟩
/-- Rotation entry 1068 in the panel certificates modulo 79. -/
noncomputable def e79x1068 : Entry := ⟨((-1185,0,0),(0,711,-948),(0,-948,-711)),0,6,0⟩
/-- Rotation entry 1069 in the panel certificates modulo 79. -/
noncomputable def e79x1069 : Entry := ⟨((-158,-869,790),(-395,790,790),(-1106,-158,-395)),1,1,0⟩
/-- Rotation entry 1070 in the panel certificates modulo 79. -/
noncomputable def e79x1070 : Entry := ⟨((-158,790,-869),(-395,790,790),(-1106,-395,-158)),1,2,0⟩
/-- Rotation entry 1071 in the panel certificates modulo 79. -/
noncomputable def e79x1071 : Entry := ⟨((-395,790,-790),(1106,158,-395),(-158,-869,-790)),2,1,0⟩
/-- Rotation entry 1072 in the panel certificates modulo 79. -/
noncomputable def e79x1072 : Entry := ⟨((-395,-790,790),(1106,-395,158),(-158,-790,-869)),3,2,0⟩
/-- Rotation entry 1073 in the panel certificates modulo 79. -/
noncomputable def e79x1073 : Entry := ⟨((-1110,405,90),(270,510,1035),(315,990,-570)),0,0,2⟩
/-- Rotation entry 1074 in the panel certificates modulo 79. -/
noncomputable def e79x1074 : Entry := ⟨((-315,-570,-990),(270,-1035,510),(-1110,-90,405)),0,0,3⟩
/-- Rotation entry 1075 in the panel certificates modulo 79. -/
noncomputable def e79x1075 : Entry := ⟨((-990,-510,-405),(315,270,-1110),(570,-1035,-90)),0,0,4⟩
/-- Rotation entry 1076 in the panel certificates modulo 79. -/
noncomputable def e79x1076 : Entry := ⟨((-315,270,-1110),(990,-510,-405),(570,1035,90)),0,0,5⟩
/-- Rotation entry 1077 in the panel certificates modulo 79. -/
noncomputable def e79x1077 : Entry := ⟨((-270,-1035,510),(315,-570,-990),(-1110,90,-405)),0,0,6⟩
/-- Rotation entry 1078 in the panel certificates modulo 79. -/
noncomputable def e79x1078 : Entry := ⟨((-1110,-405,-90),(-270,510,1035),(-315,990,-570)),0,0,7⟩
/-- Rotation entry 1079 in the panel certificates modulo 79. -/
noncomputable def e79x1079 : Entry := ⟨((-510,-270,1035),(405,-1110,-90),(-990,-315,-570)),0,0,9⟩
/-- Rotation entry 1080 in the panel certificates modulo 79. -/
noncomputable def e79x1080 : Entry := ⟨((-90,-570,-1035),(405,-990,510),(-1110,-315,270)),0,0,10⟩
/-- Rotation entry 1081 in the panel certificates modulo 79. -/
noncomputable def e79x1081 : Entry := ⟨((-990,570,-315),(405,90,-1110),(510,1035,270)),0,0,13⟩
/-- Rotation entry 1082 in the panel certificates modulo 79. -/
noncomputable def e79x1082 : Entry := ⟨((-405,-510,-990),(1110,-270,-315),(90,1035,-570)),0,0,14⟩
/-- Rotation entry 1083 in the panel certificates modulo 79. -/
noncomputable def e79x1083 : Entry := ⟨((-405,-990,510),(90,-570,-1035),(-1110,315,-270)),0,0,15⟩
/-- Rotation entry 1084 in the panel certificates modulo 79. -/
noncomputable def e79x1084 : Entry := ⟨((-405,-1110,-90),(990,-315,-570),(-510,270,-1035)),0,0,16⟩
/-- Rotation entry 1085 in the panel certificates modulo 79. -/
noncomputable def e79x1085 : Entry := ⟨((-270,-315,-1110),(1035,-570,-90),(-510,-990,405)),0,0,17⟩
/-- Rotation entry 1086 in the panel certificates modulo 79. -/
noncomputable def e79x1086 : Entry := ⟨((-570,-990,-315),(1035,-510,-270),(90,-405,1110)),0,0,19⟩
/-- Rotation entry 1087 in the panel certificates modulo 79. -/
noncomputable def e79x1087 : Entry := ⟨((-1035,-90,570),(510,405,990),(-270,1110,-315)),0,0,21⟩
/-- Rotation entry 1088 in the panel certificates modulo 79. -/
noncomputable def e79x1088 : Entry := ⟨((-1035,-510,-270),(570,-990,-315),(90,405,-1110)),0,0,22⟩
/-- Rotation entry 1089 in the panel certificates modulo 79. -/
noncomputable def e79x1089 : Entry := ⟨((-1035,-270,-510),(570,-315,-990),(90,-1110,405)),0,0,25⟩
/-- Rotation entry 1090 in the panel certificates modulo 79. -/
noncomputable def e79x1090 : Entry := ⟨((-270,-1110,-315),(1035,-90,-570),(-510,405,-990)),0,0,30⟩
/-- Rotation entry 1091 in the panel certificates modulo 79. -/
noncomputable def e79x1091 : Entry := ⟨((-1035,570,-90),(510,990,405),(-270,-315,1110)),0,0,31⟩
/-- Rotation entry 1092 in the panel certificates modulo 79. -/
noncomputable def e79x1092 : Entry := ⟨((-570,-315,-990),(1035,-270,-510),(90,1110,-405)),0,0,32⟩
/-- Rotation entry 1093 in the panel certificates modulo 79. -/
noncomputable def e79x1093 : Entry := ⟨((-405,-990,-510),(1110,-315,-270),(90,-570,1035)),0,0,33⟩
/-- Rotation entry 1094 in the panel certificates modulo 79. -/
noncomputable def e79x1094 : Entry := ⟨((-405,-90,-1110),(510,1035,-270),(-990,570,315)),0,0,35⟩
/-- Rotation entry 1095 in the panel certificates modulo 79. -/
noncomputable def e79x1095 : Entry := ⟨((-90,-1035,-570),(405,510,-990),(-1110,270,-315)),0,0,36⟩
/-- Rotation entry 1096 in the panel certificates modulo 79. -/
noncomputable def e79x1096 : Entry := ⟨((-405,510,-990),(90,-1035,-570),(-1110,-270,315)),0,0,37⟩
/-- Rotation entry 1097 in the panel certificates modulo 79. -/
noncomputable def e79x1097 : Entry := ⟨((-510,1035,-270),(405,-90,-1110),(-990,-570,-315)),0,0,38⟩
/-- Rotation entry 1098 in the panel certificates modulo 79. -/
noncomputable def e79x1098 : Entry := ⟨((-990,-315,570),(405,-1110,90),(510,270,1035)),0,0,39⟩
/-- Rotation entry 1099 in the panel certificates modulo 79. -/
noncomputable def e79x1099 : Entry := ⟨((-270,510,-1035),(315,-990,-570),(-1110,-405,90)),0,0,41⟩
/-- Rotation entry 1100 in the panel certificates modulo 79. -/
noncomputable def e79x1100 : Entry := ⟨((-990,-405,-510),(315,-1110,270),(570,-90,-1035)),0,0,42⟩
/-- Rotation entry 1101 in the panel certificates modulo 79. -/
noncomputable def e79x1101 : Entry := ⟨((-1110,90,405),(270,1035,510),(315,-570,990)),0,0,44⟩
/-- Rotation entry 1102 in the panel certificates modulo 79. -/
noncomputable def e79x1102 : Entry := ⟨((-1110,-90,-405),(-270,1035,510),(-315,-570,990)),0,0,45⟩
/-- Rotation entry 1103 in the panel certificates modulo 79. -/
noncomputable def e79x1103 : Entry := ⟨((-315,-1110,270),(990,-405,-510),(570,90,1035)),0,0,47⟩
/-- Rotation entry 1104 in the panel certificates modulo 79. -/
noncomputable def e79x1104 : Entry := ⟨((-315,-990,-570),(270,510,-1035),(-1110,405,-90)),0,0,48⟩
/-- Rotation entry 1105 in the panel certificates modulo 79. -/
noncomputable def e79x1105 : Entry := ⟨((-450,315,-1050),(1050,450,-315),(315,-1050,-450)),0,0,49⟩
/-- Rotation entry 1106 in the panel certificates modulo 79. -/
noncomputable def e79x1106 : Entry := ⟨((-315,-1050,-450),(-450,-315,1050),(-1050,450,-315)),0,0,52⟩
/-- Rotation entry 1107 in the panel certificates modulo 79. -/
noncomputable def e79x1107 : Entry := ⟨((-315,-450,-1050),(-450,1050,-315),(-1050,-315,450)),0,0,53⟩
/-- Rotation entry 1108 in the panel certificates modulo 79. -/
noncomputable def e79x1108 : Entry := ⟨((-450,-1050,315),(1050,-315,450),(315,-450,-1050)),0,0,56⟩
/-- Rotation entry 1109 in the panel certificates modulo 79. -/
noncomputable def e79x1109 : Entry := ⟨((-165,-1170,-90),(630,-165,990),(-990,90,645)),0,0,57⟩
/-- Rotation entry 1110 in the panel certificates modulo 79. -/
noncomputable def e79x1110 : Entry := ⟨((-1170,165,-90),(90,990,645),(-165,-630,990)),0,0,58⟩
/-- Rotation entry 1111 in the panel certificates modulo 79. -/
noncomputable def e79x1111 : Entry := ⟨((-1170,90,165),(165,990,630),(-90,645,-990)),0,0,59⟩
/-- Rotation entry 1112 in the panel certificates modulo 79. -/
noncomputable def e79x1112 : Entry := ⟨((-990,645,-90),(630,990,165),(165,90,-1170)),0,0,60⟩
/-- Rotation entry 1113 in the panel certificates modulo 79. -/
noncomputable def e79x1113 : Entry := ⟨((-1170,-165,90),(-165,630,-990),(-90,990,645)),0,0,63⟩
/-- Rotation entry 1114 in the panel certificates modulo 79. -/
noncomputable def e79x1114 : Entry := ⟨((-630,-165,990),(165,-1170,-90),(-990,-90,-645)),0,0,64⟩
/-- Rotation entry 1115 in the panel certificates modulo 79. -/
noncomputable def e79x1115 : Entry := ⟨((-990,-90,645),(630,165,990),(165,-1170,90)),0,0,65⟩
/-- Rotation entry 1116 in the panel certificates modulo 79. -/
noncomputable def e79x1116 : Entry := ⟨((-165,-90,-1170),(630,990,-165),(-990,645,90)),0,0,66⟩
/-- Rotation entry 1117 in the panel certificates modulo 79. -/
noncomputable def e79x1117 : Entry := ⟨((-630,990,-165),(165,-90,-1170),(-990,-645,-90)),0,0,67⟩
/-- Rotation entry 1118 in the panel certificates modulo 79. -/
noncomputable def e79x1118 : Entry := ⟨((-645,990,-90),(-90,-165,-1170),(-990,-630,165)),0,0,69⟩
/-- Rotation entry 1119 in the panel certificates modulo 79. -/
noncomputable def e79x1119 : Entry := ⟨((90,-1170,-165),(645,-90,990),(-990,-165,630)),0,0,70⟩
/-- Rotation entry 1120 in the panel certificates modulo 79. -/
noncomputable def e79x1120 : Entry := ⟨((-990,165,630),(645,90,990),(90,1170,-165)),0,0,72⟩
/-- Rotation entry 1121 in the panel certificates modulo 79. -/
noncomputable def e79x1121 : Entry := ⟨((-990,630,165),(645,990,90),(90,-165,1170)),0,0,74⟩
/-- Rotation entry 1122 in the panel certificates modulo 79. -/
noncomputable def e79x1122 : Entry := ⟨((-645,-90,990),(-90,-1170,-165),(-990,165,-630)),0,0,75⟩
/-- Rotation entry 1123 in the panel certificates modulo 79. -/
noncomputable def e79x1123 : Entry := ⟨((90,-165,-1170),(645,990,-90),(-990,630,-165)),0,0,76⟩
/-- Rotation entry 1124 in the panel certificates modulo 79. -/
noncomputable def e79x1124 : Entry := ⟨((-1170,165,90),(165,630,990),(-90,-990,645)),0,0,77⟩
/-- Rotation entry 1125 in the panel certificates modulo 79. -/
noncomputable def e79x1125 : Entry := ⟨((-1170,90,-165),(-165,-990,630),(-90,645,990)),0,0,78⟩
/-- Rotation entry 1126 in the panel certificates modulo 79. -/
noncomputable def e79x1126 : Entry := ⟨((-1170,-90,165),(90,645,990),(-165,990,-630)),0,0,79⟩
/-- Rotation entry 1127 in the panel certificates modulo 79. -/
noncomputable def e79x1127 : Entry := ⟨((-340,665,-920),(1120,40,-385),(-185,-980,-640)),2,0,20⟩
/-- Rotation entry 1128 in the panel certificates modulo 79. -/
noncomputable def e79x1128 : Entry := ⟨((-280,-760,865),(-940,665,280),(-665,-620,-760)),2,0,23⟩
/-- Rotation entry 1129 in the panel certificates modulo 79. -/
noncomputable def e79x1129 : Entry := ⟨((-260,-1145,-160),(-505,260,-1040),(-1040,160,545)),2,0,24⟩
/-- Rotation entry 1130 in the panel certificates modulo 79. -/
noncomputable def e79x1130 : Entry := ⟨((-865,680,-440),(680,260,-935),(440,935,580)),2,0,26⟩
/-- Rotation entry 1131 in the panel certificates modulo 79. -/
noncomputable def e79x1131 : Entry := ⟨((-700,815,-500),(-175,500,1060),(-940,-700,175)),2,0,27⟩
/-- Rotation entry 1132 in the panel certificates modulo 79. -/
noncomputable def e79x1132 : Entry := ⟨((-560,940,455),(-95,-560,1040),(-1040,-455,-340)),2,0,29⟩
/-- Rotation entry 1133 in the panel certificates modulo 79. -/
noncomputable def e79x1133 : Entry := ⟨((-580,935,-440),(440,680,865),(-935,-260,680)),2,0,40⟩
/-- Rotation entry 1134 in the panel certificates modulo 79. -/
noncomputable def e79x1134 : Entry := ⟨((-175,-940,700),(500,-700,-815),(-1060,-175,-500)),2,0,46⟩
/-- Rotation entry 1135 in the panel certificates modulo 79. -/
noncomputable def e79x1135 : Entry := ⟨((-760,-160,895),(-295,-1060,-440),(-860,505,-640)),2,0,61⟩
/-- Rotation entry 1136 in the panel certificates modulo 79. -/
noncomputable def e79x1136 : Entry := ⟨((-640,-505,-860),(-440,1060,-295),(895,160,-760)),2,0,62⟩
/-- Rotation entry 1137 in the panel certificates modulo 79. -/
noncomputable def e79x1137 : Entry := ⟨((-185,340,-1120),(640,-920,-385),(-980,-665,-40)),2,0,68⟩
/-- Rotation entry 1138 in the panel certificates modulo 79. -/
noncomputable def e79x1138 : Entry := ⟨((-385,-640,-920),(1120,-185,-340),(-40,980,-665)),2,0,71⟩
/-- Rotation entry 1139 in the panel certificates modulo 79. -/
noncomputable def e79x1139 : Entry := ⟨((-860,-20,815),(-220,-1135,-260),(-785,340,-820)),2,0,80⟩
/-- Rotation entry 1140 in the panel certificates modulo 79. -/
noncomputable def e79x1140 : Entry := ⟨((-175,700,-940),(500,-815,-700),(-1060,-500,-175)),3,0,1⟩
/-- Rotation entry 1141 in the panel certificates modulo 79. -/
noncomputable def e79x1141 : Entry := ⟨((-580,-440,935),(440,865,680),(-935,680,-260)),3,0,11⟩
/-- Rotation entry 1142 in the panel certificates modulo 79. -/
noncomputable def e79x1142 : Entry := ⟨((-865,-440,680),(680,-935,260),(440,580,935)),3,0,20⟩
/-- Rotation entry 1143 in the panel certificates modulo 79. -/
noncomputable def e79x1143 : Entry := ⟨((-560,455,940),(-95,1040,-560),(-1040,-340,-455)),3,0,23⟩
/-- Rotation entry 1144 in the panel certificates modulo 79. -/
noncomputable def e79x1144 : Entry := ⟨((-700,-500,815),(-175,1060,500),(-940,175,-700)),3,0,24⟩
/-- Rotation entry 1145 in the panel certificates modulo 79. -/
noncomputable def e79x1145 : Entry := ⟨((-340,-920,665),(1120,-385,40),(-185,-640,-980)),3,0,26⟩
/-- Rotation entry 1146 in the panel certificates modulo 79. -/
noncomputable def e79x1146 : Entry := ⟨((-260,-160,-1145),(-505,-1040,260),(-1040,545,160)),3,0,27⟩
/-- Rotation entry 1147 in the panel certificates modulo 79. -/
noncomputable def e79x1147 : Entry := ⟨((-280,865,-760),(-940,280,665),(-665,-760,-620)),3,0,29⟩
/-- Rotation entry 1148 in the panel certificates modulo 79. -/
noncomputable def e79x1148 : Entry := ⟨((-185,-1120,340),(640,-385,-920),(-980,-40,-665)),3,0,61⟩
/-- Rotation entry 1149 in the panel certificates modulo 79. -/
noncomputable def e79x1149 : Entry := ⟨((-860,815,-20),(-220,-260,-1135),(-785,-820,340)),3,0,62⟩
/-- Rotation entry 1150 in the panel certificates modulo 79. -/
noncomputable def e79x1150 : Entry := ⟨((-760,895,-160),(-295,-440,-1060),(-860,-640,505)),3,0,68⟩
/-- Rotation entry 1151 in the panel certificates modulo 79. -/
noncomputable def e79x1151 : Entry := ⟨((-385,-920,-640),(1120,-340,-185),(-40,-665,980)),3,0,73⟩
/-- Rotation entry 1152 in the panel certificates modulo 79. -/
noncomputable def e79x1152 : Entry := ⟨((-640,-860,-505),(-440,-295,1060),(895,-760,160)),3,0,80⟩
/-- Rotation entry 1153 in the panel certificates modulo 79. -/
noncomputable def e79x1153 : Entry := ⟨((-1035,270,-510),(402,-414,-1035),(-414,-1077,270)),0,1,18⟩
/-- Rotation entry 1154 in the panel certificates modulo 79. -/
noncomputable def e79x1154 : Entry := ⟨((-549,18,1050),(-570,990,-315),(-882,-651,-450)),0,1,28⟩
/-- Rotation entry 1155 in the panel certificates modulo 79. -/
noncomputable def e79x1155 : Entry := ⟨((-846,-603,570),(522,246,1035),(-645,990,90)),0,1,71⟩
/-- Rotation entry 1156 in the panel certificates modulo 79. -/
noncomputable def e79x1156 : Entry := ⟨((-549,1050,18),(-570,-315,990),(-882,-450,-651)),0,2,18⟩
/-- Rotation entry 1157 in the panel certificates modulo 79. -/
noncomputable def e79x1157 : Entry := ⟨((-1035,-510,270),(402,-1035,-414),(-414,270,-1077)),0,2,28⟩
/-- Rotation entry 1158 in the panel certificates modulo 79. -/
noncomputable def e79x1158 : Entry := ⟨((-846,570,-603),(522,1035,246),(-645,90,990)),0,2,73⟩
/-- Rotation entry 1159 in the panel certificates modulo 79. -/
noncomputable def e79x1159 : Entry := ⟨((-928,560,-479),(545,1040,160),(-496,95,1072)),2,2,11⟩
/-- Rotation entry 1160 in the panel certificates modulo 79. -/
noncomputable def e79x1160 : Entry := ⟨((-928,-479,560),(545,160,1040),(-496,1072,95)),3,1,40⟩
/-- Rotation entry 1161 in the panel certificates modulo 79. -/
noncomputable def e79x1161 : Entry := ⟨((-790,395,790),(790,790,395),(-395,790,-790)),2,0,0⟩
/-- Rotation entry 1162 in the panel certificates modulo 79. -/
noncomputable def e79x1162 : Entry := ⟨((-790,-790,395),(395,-790,-790),(790,-395,790)),1,0,0⟩
/-- Rotation entry 1163 in the panel certificates modulo 79. -/
noncomputable def e79x1163 : Entry := ⟨((-790,790,395),(790,395,790),(-395,-790,790)),3,0,0⟩
/-- Rotation entry 1164 in the panel certificates modulo 79. -/
noncomputable def e79x1164 : Entry := ⟨((-711,-948,0),(-948,711,0),(0,0,1185)),0,1,0⟩
/-- Rotation entry 1165 in the panel certificates modulo 79. -/
noncomputable def e79x1165 : Entry := ⟨((-711,0,-948),(-948,0,711),(0,1185,0)),0,2,0⟩
/-- Rotation entry 1166 in the panel certificates modulo 79. -/
noncomputable def e79x1166 : Entry := ⟨((395,-790,-790),(-790,-790,395),(-790,395,-790)),1,0,0⟩
/-- Rotation entry 1167 in the panel certificates modulo 79. -/
noncomputable def e79x1167 : Entry := ⟨((-948,711,0),(-711,-948,0),(0,0,-1185)),0,1,0⟩
/-- Rotation entry 1168 in the panel certificates modulo 79. -/
noncomputable def e79x1168 : Entry := ⟨((-990,-405,510),(570,-90,1035),(315,-1110,-270)),0,0,8⟩
/-- Rotation entry 1169 in the panel certificates modulo 79. -/
noncomputable def e79x1169 : Entry := ⟨((-990,-315,-570),(405,-1110,-90),(-510,-270,1035)),0,0,9⟩
/-- Rotation entry 1170 in the panel certificates modulo 79. -/
noncomputable def e79x1170 : Entry := ⟨((-1110,-270,-315),(405,-510,-990),(90,-1035,570)),0,0,11⟩
/-- Rotation entry 1171 in the panel certificates modulo 79. -/
noncomputable def e79x1171 : Entry := ⟨((270,1110,-315),(510,-405,-990),(-1035,90,-570)),0,0,20⟩
/-- Rotation entry 1172 in the panel certificates modulo 79. -/
noncomputable def e79x1172 : Entry := ⟨((-1035,-90,-570),(270,-1110,-315),(-510,-405,990)),0,0,27⟩
/-- Rotation entry 1173 in the panel certificates modulo 79. -/
noncomputable def e79x1173 : Entry := ⟨((-1035,510,-270),(-570,-990,315),(-90,405,1110)),0,0,29⟩
/-- Rotation entry 1174 in the panel certificates modulo 79. -/
noncomputable def e79x1174 : Entry := ⟨((-990,405,510),(570,90,1035),(-315,-1110,270)),0,0,47⟩
/-- Rotation entry 1175 in the panel certificates modulo 79. -/
noncomputable def e79x1175 : Entry := ⟨((165,630,-990),(1170,-165,90),(-90,-990,-645)),0,0,58⟩
/-- Rotation entry 1176 in the panel certificates modulo 79. -/
noncomputable def e79x1176 : Entry := ⟨((-90,645,-990),(1170,-90,-165),(165,990,630)),0,0,59⟩
/-- Rotation entry 1177 in the panel certificates modulo 79. -/
noncomputable def e79x1177 : Entry := ⟨((630,165,-990),(165,-1170,-90),(-990,-90,-645)),0,0,64⟩
/-- Rotation entry 1178 in the panel certificates modulo 79. -/
noncomputable def e79x1178 : Entry := ⟨((165,-90,-1170),(630,-990,165),(990,645,90)),0,0,67⟩
/-- Rotation entry 1179 in the panel certificates modulo 79. -/
noncomputable def e79x1179 : Entry := ⟨((-645,990,90),(990,630,165),(90,165,-1170)),0,0,71⟩
/-- Rotation entry 1180 in the panel certificates modulo 79. -/
noncomputable def e79x1180 : Entry := ⟨((-1170,-165,-90),(90,-990,645),(165,-630,-990)),0,0,80⟩
/-- Rotation entry 1181 in the panel certificates modulo 79. -/
noncomputable def e79x1181 : Entry := ⟨((-640,-505,-860),(-895,-160,760),(440,-1060,295)),2,0,62⟩
/-- Rotation entry 1182 in the panel certificates modulo 79. -/
noncomputable def e79x1182 : Entry := ⟨((-1135,-20,-340),(-220,-860,785),(260,-815,-820)),3,0,39⟩
/-- Rotation entry 1183 in the panel certificates modulo 79. -/
noncomputable def e79x1183 : Entry := ⟨((-545,-160,-1040),(-160,-1145,260),(1040,-260,-505)),3,0,40⟩
/-- Rotation entry 1184 in the panel certificates modulo 79. -/
noncomputable def e79x1184 : Entry := ⟨((-775,-560,-700),(560,-1025,200),(-700,-200,935)),3,0,63⟩
/-- Rotation entry 1185 in the panel certificates modulo 79. -/
noncomputable def e79x1185 : Entry := ⟨((-315,-1110,-270),(-1134,270,213),(-138,315,-1134)),0,2,1⟩
/-- Rotation entry 1186 in the panel certificates modulo 79. -/
noncomputable def e79x1186 : Entry := ⟨((486,405,-1002),(-90,1110,405),(-1077,90,-486)),0,2,23⟩
/-- Rotation entry 1187 in the panel certificates modulo 79. -/
noncomputable def e79x1187 : Entry := ⟨((-270,315,-1110),(1029,-450,-378),(522,1050,171)),0,2,26⟩
/-- Rotation entry 1188 in the panel certificates modulo 79. -/
noncomputable def e79x1188 : Entry := ⟨((-405,1110,-90),(-486,-90,1077),(-1002,-405,-486)),0,2,39⟩
/-- Rotation entry 1189 in the panel certificates modulo 79. -/
noncomputable def e79x1189 : Entry := ⟨((-882,315,-726),(774,570,-693),(-165,990,630)),0,2,62⟩
/-- Rotation entry 1190 in the panel certificates modulo 79. -/
noncomputable def e79x1190 : Entry := ⟨((-1170,-165,90),(-171,1170,-78),(-78,-90,-1179)),0,2,63⟩
/-- Rotation entry 1191 in the panel certificates modulo 79. -/
noncomputable def e79x1191 : Entry := ⟨((-990,90,-645),(603,570,-846),(-246,1035,522)),0,2,68⟩
/-- Rotation entry 1192 in the panel certificates modulo 79. -/
noncomputable def e79x1192 : Entry := ⟨((0,711,-948),(1185,0,0),(0,948,711)),0,6,0⟩
/-- Rotation entry 1193 in the panel certificates modulo 79. -/
noncomputable def e79x1193 : Entry := ⟨((-790,-790,-395),(-869,790,158),(158,395,-1106)),2,2,0⟩
/-- Rotation entry 1194 in the panel certificates modulo 79. -/
noncomputable def e79x1194 : Entry := ⟨((90,-405,-1110),(1035,-510,270),(570,990,-315)),0,0,29⟩
/-- Rotation entry 1195 in the panel certificates modulo 79. -/
noncomputable def e79x1195 : Entry := ⟨((-260,-1145,-160),(-1040,160,545),(-505,260,-1040)),2,0,24⟩
/-- Rotation entry 1196 in the panel certificates modulo 79. -/
noncomputable def e79x1196 : Entry := ⟨((-138,315,-1134),(-1134,270,213),(-315,-1110,-270)),0,2,1⟩
/-- Rotation entry 1197 in the panel certificates modulo 79. -/
noncomputable def e79x1197 : Entry := ⟨((-645,-990,90),(-990,630,-165),(90,-165,-1170)),0,0,76⟩
/-- Rotation entry 1198 in the panel certificates modulo 79. -/
noncomputable def e79x1198 : Entry := ⟨((-1040,505,260),(-545,-1040,-160),(-160,260,-1145)),2,0,11⟩
/-- Rotation entry 1199 in the panel certificates modulo 79. -/
noncomputable def e79x1199 : Entry := ⟨((-440,-580,-935),(865,440,-680),(-680,935,-260)),3,0,20⟩
/-- Rotation entry 1200 in the panel certificates modulo 79. -/
noncomputable def e79x1200 : Entry := ⟨((90,-1110,-405),(1035,270,-510),(570,-315,990)),0,0,23⟩
/-- Rotation entry 1201 in the panel certificates modulo 79. -/
noncomputable def e79x1201 : Entry := ⟨((-1170,-90,-165),(90,645,-990),(165,-990,-630)),0,0,62⟩
/-- Rotation entry 1202 in the panel certificates modulo 79. -/
noncomputable def e79x1202 : Entry := ⟨((-295,-1060,-440),(-760,-160,895),(860,-505,640)),2,0,61⟩
/-- Rotation entry 1203 in the panel certificates modulo 79. -/
noncomputable def e79x1203 : Entry := ⟨((90,-1035,570),(1131,-90,-342),(-342,-570,-981)),0,2,11⟩
/-- Rotation entry 1204 in the panel certificates modulo 79. -/
noncomputable def e79x1204 : Entry := ⟨((405,90,-1110),(186,-1170,-27),(-1098,-165,-414)),0,2,13⟩
/-- Rotation entry 1205 in the panel certificates modulo 79. -/
noncomputable def e79x1205 : Entry := ⟨((-990,510,405),(570,1035,90),(-315,270,-1110)),0,0,5⟩
/-- Rotation entry 1206 in the panel certificates modulo 79. -/
noncomputable def e79x1206 : Entry := ⟨((-1035,-270,510),(-570,315,-990),(-90,1110,405)),0,0,23⟩
/-- Rotation entry 1207 in the panel certificates modulo 79. -/
noncomputable def e79x1207 : Entry := ⟨((-1035,-570,-90),(270,-315,-1110),(-510,990,-405)),0,0,24⟩
/-- Rotation entry 1208 in the panel certificates modulo 79. -/
noncomputable def e79x1208 : Entry := ⟨((270,-315,1110),(510,-990,-405),(-1035,-570,90)),0,0,26⟩
/-- Rotation entry 1209 in the panel certificates modulo 79. -/
noncomputable def e79x1209 : Entry := ⟨((-1110,-315,-270),(405,-990,-510),(90,570,-1035)),0,0,40⟩
/-- Rotation entry 1210 in the panel certificates modulo 79. -/
noncomputable def e79x1210 : Entry := ⟨((-990,510,-405),(570,1035,-90),(315,-270,-1110)),0,0,43⟩
/-- Rotation entry 1211 in the panel certificates modulo 79. -/
noncomputable def e79x1211 : Entry := ⟨((-645,90,990),(990,165,630),(90,-1170,165)),0,0,73⟩
/-- Rotation entry 1212 in the panel certificates modulo 79. -/
noncomputable def e79x1212 : Entry := ⟨((165,-990,630),(1170,90,-165),(-90,-645,-990)),0,0,79⟩
/-- Rotation entry 1213 in the panel certificates modulo 79. -/
noncomputable def e79x1213 : Entry := ⟨((-545,-1040,-160),(-160,260,-1145),(1040,-505,-260)),2,0,11⟩
/-- Rotation entry 1214 in the panel certificates modulo 79. -/
noncomputable def e79x1214 : Entry := ⟨((-1135,-340,-20),(-220,785,-860),(260,-820,-815)),2,0,13⟩
/-- Rotation entry 1215 in the panel certificates modulo 79. -/
noncomputable def e79x1215 : Entry := ⟨((-775,-700,-560),(560,200,-1025),(-700,935,-200)),2,0,78⟩
/-- Rotation entry 1216 in the panel certificates modulo 79. -/
noncomputable def e79x1216 : Entry := ⟨((-640,-860,-505),(-895,760,-160),(440,295,-1060)),3,0,80⟩
/-- Rotation entry 1217 in the panel certificates modulo 79. -/
noncomputable def e79x1217 : Entry := ⟨((-405,-90,1110),(-486,1077,-90),(-1002,-486,-405)),0,1,13⟩
/-- Rotation entry 1218 in the panel certificates modulo 79. -/
noncomputable def e79x1218 : Entry := ⟨((-270,-1110,315),(1029,-378,-450),(522,171,1050)),0,1,20⟩
/-- Rotation entry 1219 in the panel certificates modulo 79. -/
noncomputable def e79x1219 : Entry := ⟨((486,-1002,405),(-90,405,1110),(-1077,-486,90)),0,1,29⟩
/-- Rotation entry 1220 in the panel certificates modulo 79. -/
noncomputable def e79x1220 : Entry := ⟨((-315,-270,-1110),(-1134,213,270),(-138,-1134,315)),0,1,46⟩
/-- Rotation entry 1221 in the panel certificates modulo 79. -/
noncomputable def e79x1221 : Entry := ⟨((-990,-645,90),(603,-846,570),(-246,522,1035)),0,1,61⟩
/-- Rotation entry 1222 in the panel certificates modulo 79. -/
noncomputable def e79x1222 : Entry := ⟨((-462,-891,-630),(990,-630,165),(459,462,-990)),0,1,76⟩
/-- Rotation entry 1223 in the panel certificates modulo 79. -/
noncomputable def e79x1223 : Entry := ⟨((-260,-160,-1145),(-1040,545,160),(-505,-1040,260)),3,0,27⟩
/-- Rotation entry 1224 in the panel certificates modulo 79. -/
noncomputable def e79x1224 : Entry := ⟨((-138,-1134,315),(-1134,213,270),(-315,-270,-1110)),0,1,46⟩
/-- Rotation entry 1225 in the panel certificates modulo 79. -/
noncomputable def e79x1225 : Entry := ⟨((-78,-1179,-90),(1170,-90,165),(-171,-78,1170)),0,1,78⟩
/-- Rotation entry 1226 in the panel certificates modulo 79. -/
noncomputable def e79x1226 : Entry := ⟨((-295,-440,-1060),(-760,895,-160),(860,640,-505)),3,0,68⟩
/-- Rotation entry 1227 in the panel certificates modulo 79. -/
noncomputable def e79x1227 : Entry := ⟨((405,-1110,90),(186,-27,-1170),(-1098,-414,-165)),0,1,39⟩
/-- Rotation entry 1228 in the panel certificates modulo 79. -/
noncomputable def e79x1228 : Entry := ⟨((-570,315,-990),(-1035,-270,510),(90,-1110,-405)),0,0,23⟩
/-- Rotation entry 1229 in the panel certificates modulo 79. -/
noncomputable def e79x1229 : Entry := ⟨((-645,90,-990),(-990,-165,630),(90,-1170,-165)),0,0,70⟩
/-- Rotation entry 1230 in the panel certificates modulo 79. -/
noncomputable def e79x1230 : Entry := ⟨((-440,-935,-580),(865,-680,440),(-680,-260,935)),2,0,26⟩
/-- Rotation entry 1231 in the panel certificates modulo 79. -/
noncomputable def e79x1231 : Entry := ⟨((-1040,260,505),(-545,-160,-1040),(-160,-1145,260)),3,0,40⟩
/-- Rotation entry 1232 in the panel certificates modulo 79. -/
noncomputable def e79x1232 : Entry := ⟨((-774,693,-570),(-165,630,990),(-882,-726,315)),0,1,80⟩
/-- Rotation entry 1233 in the panel certificates modulo 79. -/
noncomputable def e79x1233 : Entry := ⟨((0,-948,711),(1185,0,0),(0,711,948)),0,5,0⟩
/-- Rotation entry 1234 in the panel certificates modulo 79. -/
noncomputable def e79x1234 : Entry := ⟨((-790,-395,-790),(-869,158,790),(158,-1106,395)),3,1,0⟩
/-- Rotation entry 1235 in the panel certificates modulo 79. -/
noncomputable def e79x1235 : Entry := ⟨((711,948,0),(0,0,-1185),(-948,711,0)),0,1,0⟩
/-- Rotation entry 1236 in the panel certificates modulo 79. -/
noncomputable def e79x1236 : Entry := ⟨((711,0,948),(0,-1185,0),(-948,0,711)),0,2,0⟩
/-- Rotation entry 1237 in the panel certificates modulo 79. -/
noncomputable def e79x1237 : Entry := ⟨((948,0,711),(711,0,-948),(0,-1185,0)),0,3,0⟩
/-- Rotation entry 1238 in the panel certificates modulo 79. -/
noncomputable def e79x1238 : Entry := ⟨((-711,948,0),(0,0,-1185),(948,711,0)),0,4,0⟩
/-- Rotation entry 1239 in the panel certificates modulo 79. -/
noncomputable def e79x1239 : Entry := ⟨((395,-158,1106),(790,-790,-395),(790,869,-158)),3,5,0⟩
/-- Rotation entry 1240 in the panel certificates modulo 79. -/
noncomputable def e79x1240 : Entry := ⟨((790,158,869),(395,-1106,-158),(790,395,-790)),4,5,0⟩
/-- Rotation entry 1241 in the panel certificates modulo 79. -/
noncomputable def e79x1241 : Entry := ⟨((-570,-90,1035),(990,-405,510),(315,1110,270)),0,0,1⟩
/-- Rotation entry 1242 in the panel certificates modulo 79. -/
noncomputable def e79x1242 : Entry := ⟨((270,510,1035),(-1110,405,90),(-315,-990,570)),0,0,2⟩
/-- Rotation entry 1243 in the panel certificates modulo 79. -/
noncomputable def e79x1243 : Entry := ⟨((315,570,990),(-1110,-90,405),(-270,1035,-510)),0,0,3⟩
/-- Rotation entry 1244 in the panel certificates modulo 79. -/
noncomputable def e79x1244 : Entry := ⟨((-315,570,990),(1110,-90,405),(270,1035,-510)),0,0,6⟩
/-- Rotation entry 1245 in the panel certificates modulo 79. -/
noncomputable def e79x1245 : Entry := ⟨((-270,510,1035),(-1110,-405,-90),(315,-990,570)),0,0,7⟩
/-- Rotation entry 1246 in the panel certificates modulo 79. -/
noncomputable def e79x1246 : Entry := ⟨((570,-90,1035),(315,-1110,-270),(990,405,-510)),0,0,8⟩
/-- Rotation entry 1247 in the panel certificates modulo 79. -/
noncomputable def e79x1247 : Entry := ⟨((1110,315,-270),(405,-990,510),(90,570,1035)),0,0,10⟩
/-- Rotation entry 1248 in the panel certificates modulo 79. -/
noncomputable def e79x1248 : Entry := ⟨((-510,1035,270),(-990,-570,315),(-405,90,-1110)),0,0,12⟩
/-- Rotation entry 1249 in the panel certificates modulo 79. -/
noncomputable def e79x1249 : Entry := ⟨((510,1035,270),(990,-570,315),(405,90,-1110)),0,0,13⟩
/-- Rotation entry 1250 in the panel certificates modulo 79. -/
noncomputable def e79x1250 : Entry := ⟨((90,1035,-570),(-1110,270,315),(405,510,990)),0,0,14⟩
/-- Rotation entry 1251 in the panel certificates modulo 79. -/
noncomputable def e79x1251 : Entry := ⟨((510,405,990),(-1035,-90,570),(270,-1110,315)),0,0,21⟩
/-- Rotation entry 1252 in the panel certificates modulo 79. -/
noncomputable def e79x1252 : Entry := ⟨((-90,-405,1110),(570,-990,-315),(1035,510,270)),0,0,22⟩
/-- Rotation entry 1253 in the panel certificates modulo 79. -/
noncomputable def e79x1253 : Entry := ⟨((1035,570,90),(270,-315,-1110),(-510,990,-405)),0,0,24⟩
/-- Rotation entry 1254 in the panel certificates modulo 79. -/
noncomputable def e79x1254 : Entry := ⟨((-90,1110,-405),(570,-315,-990),(1035,270,510)),0,0,25⟩
/-- Rotation entry 1255 in the panel certificates modulo 79. -/
noncomputable def e79x1255 : Entry := ⟨((1035,90,570),(270,-1110,-315),(-510,-405,990)),0,0,27⟩
/-- Rotation entry 1256 in the panel certificates modulo 79. -/
noncomputable def e79x1256 : Entry := ⟨((510,990,405),(-1035,570,-90),(270,315,-1110)),0,0,31⟩
/-- Rotation entry 1257 in the panel certificates modulo 79. -/
noncomputable def e79x1257 : Entry := ⟨((90,1110,-405),(-570,-315,-990),(-1035,270,510)),0,0,32⟩
/-- Rotation entry 1258 in the panel certificates modulo 79. -/
noncomputable def e79x1258 : Entry := ⟨((90,-570,1035),(-1110,315,270),(405,990,510)),0,0,33⟩
/-- Rotation entry 1259 in the panel certificates modulo 79. -/
noncomputable def e79x1259 : Entry := ⟨((1110,-270,315),(405,510,-990),(90,1035,570)),0,0,36⟩
/-- Rotation entry 1260 in the panel certificates modulo 79. -/
noncomputable def e79x1260 : Entry := ⟨((1110,315,270),(-90,-570,1035),(405,-990,-510)),0,0,40⟩
/-- Rotation entry 1261 in the panel certificates modulo 79. -/
noncomputable def e79x1261 : Entry := ⟨((570,1035,-90),(315,-270,-1110),(990,-510,405)),0,0,43⟩
/-- Rotation entry 1262 in the panel certificates modulo 79. -/
noncomputable def e79x1262 : Entry := ⟨((270,1035,510),(-1110,90,405),(-315,570,-990)),0,0,44⟩
/-- Rotation entry 1263 in the panel certificates modulo 79. -/
noncomputable def e79x1263 : Entry := ⟨((-270,1035,510),(-1110,-90,-405),(315,570,-990)),0,0,45⟩
/-- Rotation entry 1264 in the panel certificates modulo 79. -/
noncomputable def e79x1264 : Entry := ⟨((-570,1035,-90),(990,510,-405),(315,270,1110)),0,0,46⟩
/-- Rotation entry 1265 in the panel certificates modulo 79. -/
noncomputable def e79x1265 : Entry := ⟨((570,90,1035),(-990,405,510),(315,1110,-270)),0,0,47⟩
/-- Rotation entry 1266 in the panel certificates modulo 79. -/
noncomputable def e79x1266 : Entry := ⟨((315,990,570),(-1110,405,-90),(-270,-510,1035)),0,0,48⟩
/-- Rotation entry 1267 in the panel certificates modulo 79. -/
noncomputable def e79x1267 : Entry := ⟨((1050,450,-315),(-450,315,-1050),(-315,1050,450)),0,0,49⟩
/-- Rotation entry 1268 in the panel certificates modulo 79. -/
noncomputable def e79x1268 : Entry := ⟨((1050,315,450),(450,-1050,-315),(-315,-450,1050)),0,0,51⟩
/-- Rotation entry 1269 in the panel certificates modulo 79. -/
noncomputable def e79x1269 : Entry := ⟨((-450,1050,-315),(-315,-450,-1050),(1050,315,-450)),0,0,53⟩
/-- Rotation entry 1270 in the panel certificates modulo 79. -/
noncomputable def e79x1270 : Entry := ⟨((315,1050,-450),(-450,-315,-1050),(-1050,450,315)),0,0,54⟩
/-- Rotation entry 1271 in the panel certificates modulo 79. -/
noncomputable def e79x1271 : Entry := ⟨((-315,1050,-450),(450,-315,-1050),(1050,450,315)),0,0,55⟩
/-- Rotation entry 1272 in the panel certificates modulo 79. -/
noncomputable def e79x1272 : Entry := ⟨((1050,-315,450),(-450,-1050,315),(-315,450,1050)),0,0,56⟩
/-- Rotation entry 1273 in the panel certificates modulo 79. -/
noncomputable def e79x1273 : Entry := ⟨((165,990,630),(-1170,90,165),(90,-645,990)),0,0,59⟩
/-- Rotation entry 1274 in the panel certificates modulo 79. -/
noncomputable def e79x1274 : Entry := ⟨((630,990,165),(-990,645,-90),(-165,-90,1170)),0,0,60⟩
/-- Rotation entry 1275 in the panel certificates modulo 79. -/
noncomputable def e79x1275 : Entry := ⟨((990,645,-90),(630,-990,-165),(-165,90,-1170)),0,0,61⟩
/-- Rotation entry 1276 in the panel certificates modulo 79. -/
noncomputable def e79x1276 : Entry := ⟨((630,165,990),(-990,-90,645),(-165,1170,-90)),0,0,65⟩
/-- Rotation entry 1277 in the panel certificates modulo 79. -/
noncomputable def e79x1277 : Entry := ⟨((-630,165,990),(990,-90,645),(165,1170,-90)),0,0,68⟩
/-- Rotation entry 1278 in the panel certificates modulo 79. -/
noncomputable def e79x1278 : Entry := ⟨((990,630,-165),(645,-990,90),(90,165,1170)),0,0,69⟩
/-- Rotation entry 1279 in the panel certificates modulo 79. -/
noncomputable def e79x1279 : Entry := ⟨((990,-165,630),(645,90,-990),(90,1170,165)),0,0,75⟩
/-- Rotation entry 1280 in the panel certificates modulo 79. -/
noncomputable def e79x1280 : Entry := ⟨((165,630,990),(-1170,165,90),(90,990,-645)),0,0,77⟩
/-- Rotation entry 1281 in the panel certificates modulo 79. -/
noncomputable def e79x1281 : Entry := ⟨((90,645,990),(-1170,-90,165),(165,-990,630)),0,0,79⟩
/-- Rotation entry 1282 in the panel certificates modulo 79. -/
noncomputable def e79x1282 : Entry := ⟨((935,440,-580),(-260,-680,-935),(680,-865,440)),1,0,5⟩
/-- Rotation entry 1283 in the panel certificates modulo 79. -/
noncomputable def e79x1283 : Entry := ⟨((455,-340,1040),(-560,-1040,-95),(-940,455,560)),1,0,9⟩
/-- Rotation entry 1284 in the panel certificates modulo 79. -/
noncomputable def e79x1284 : Entry := ⟨((-160,1145,260),(1040,260,-505),(545,-160,1040)),1,0,15⟩
/-- Rotation entry 1285 in the panel certificates modulo 79. -/
noncomputable def e79x1285 : Entry := ⟨((-340,920,665),(-1120,-385,-40),(185,-640,980)),1,0,17⟩
/-- Rotation entry 1286 in the panel certificates modulo 79. -/
noncomputable def e79x1286 : Entry := ⟨((1100,-400,185),(25,-440,-1100),(440,1025,-400)),1,0,23⟩
/-- Rotation entry 1287 in the panel certificates modulo 79. -/
noncomputable def e79x1287 : Entry := ⟨((1040,-160,545),(-260,-1145,160),(-505,260,1040)),1,0,26⟩
/-- Rotation entry 1288 in the panel certificates modulo 79. -/
noncomputable def e79x1288 : Entry := ⟨((1100,185,-400),(25,-1100,-440),(440,-400,1025)),1,0,29⟩
/-- Rotation entry 1289 in the panel certificates modulo 79. -/
noncomputable def e79x1289 : Entry := ⟨((-340,665,920),(-1120,-40,-385),(185,980,-640)),1,0,30⟩
/-- Rotation entry 1290 in the panel certificates modulo 79. -/
noncomputable def e79x1290 : Entry := ⟨((1040,-505,260),(-160,260,1145),(545,1040,-160)),1,0,37⟩
/-- Rotation entry 1291 in the panel certificates modulo 79. -/
noncomputable def e79x1291 : Entry := ⟨((455,1040,-340),(-560,-95,-1040),(-940,560,455)),1,0,38⟩
/-- Rotation entry 1292 in the panel certificates modulo 79. -/
noncomputable def e79x1292 : Entry := ⟨((-400,185,1100),(1025,-400,440),(440,1100,-25)),1,0,41⟩
/-- Rotation entry 1293 in the panel certificates modulo 79. -/
noncomputable def e79x1293 : Entry := ⟨((860,20,815),(785,-340,-820),(-220,-1135,260)),1,0,63⟩
/-- Rotation entry 1294 in the panel certificates modulo 79. -/
noncomputable def e79x1294 : Entry := ⟨((-860,640,505),(295,-440,1060),(760,895,160)),1,0,64⟩
/-- Rotation entry 1295 in the panel certificates modulo 79. -/
noncomputable def e79x1295 : Entry := ⟨((295,1060,-440),(-760,-160,-895),(-860,505,640)),1,0,67⟩
/-- Rotation entry 1296 in the panel certificates modulo 79. -/
noncomputable def e79x1296 : Entry := ⟨((860,815,20),(785,-820,-340),(-220,260,-1135)),1,0,78⟩
/-- Rotation entry 1297 in the panel certificates modulo 79. -/
noncomputable def e79x1297 : Entry := ⟨((665,980,-40),(-340,185,-1120),(920,-640,-385)),1,0,80⟩
/-- Rotation entry 1298 in the panel certificates modulo 79. -/
noncomputable def e79x1298 : Entry := ⟨((-260,505,1040),(160,-1040,545),(-1145,-260,-160)),2,0,5⟩
/-- Rotation entry 1299 in the panel certificates modulo 79. -/
noncomputable def e79x1299 : Entry := ⟨((760,-620,665),(-865,-760,280),(-280,665,940)),2,0,9⟩
/-- Rotation entry 1300 in the panel certificates modulo 79. -/
noncomputable def e79x1300 : Entry := ⟨((-25,1100,-440),(440,-400,-1025),(1100,185,400)),2,0,19⟩
/-- Rotation entry 1301 in the panel certificates modulo 79. -/
noncomputable def e79x1301 : Entry := ⟨((-940,665,280),(-280,-760,865),(665,620,760)),2,0,23⟩
/-- Rotation entry 1302 in the panel certificates modulo 79. -/
noncomputable def e79x1302 : Entry := ⟨((1040,455,340),(560,-940,-455),(95,560,-1040)),2,0,29⟩
/-- Rotation entry 1303 in the panel certificates modulo 79. -/
noncomputable def e79x1303 : Entry := ⟨((1040,545,160),(260,-160,-1145),(-505,1040,-260)),2,0,30⟩
/-- Rotation entry 1304 in the panel certificates modulo 79. -/
noncomputable def e79x1304 : Entry := ⟨((980,185,640),(665,-340,-920),(-40,-1120,385)),2,0,37⟩
/-- Rotation entry 1305 in the panel certificates modulo 79. -/
noncomputable def e79x1305 : Entry := ⟨((560,1040,-95),(455,-340,-1040),(-940,455,-560)),2,0,39⟩
/-- Rotation entry 1306 in the panel certificates modulo 79. -/
noncomputable def e79x1306 : Entry := ⟨((1105,340,260),(340,-260,-1105),(-260,1105,-340)),2,0,50⟩
/-- Rotation entry 1307 in the panel certificates modulo 79. -/
noncomputable def e79x1307 : Entry := ⟨((160,1060,-505),(-760,-295,-860),(895,-440,-640)),2,0,52⟩
/-- Rotation entry 1308 in the panel certificates modulo 79. -/
noncomputable def e79x1308 : Entry := ⟨((920,-640,385),(-340,185,1120),(665,980,40)),2,0,63⟩
/-- Rotation entry 1309 in the panel certificates modulo 79. -/
noncomputable def e79x1309 : Entry := ⟨((-200,700,935),(-560,775,-700),(-1025,-560,200)),2,0,64⟩
/-- Rotation entry 1310 in the panel certificates modulo 79. -/
noncomputable def e79x1310 : Entry := ⟨((-645,666,738),(-990,-510,-405),(-90,837,-834)),0,5,4⟩
/-- Rotation entry 1311 in the panel certificates modulo 79. -/
noncomputable def e79x1311 : Entry := ⟨((-90,1035,-570),(-990,246,603),(645,522,846)),0,5,11⟩
/-- Rotation entry 1312 in the panel certificates modulo 79. -/
noncomputable def e79x1312 : Entry := ⟨((-90,570,1035),(645,-846,522),(990,603,-246)),0,5,15⟩
/-- Rotation entry 1313 in the panel certificates modulo 79. -/
noncomputable def e79x1313 : Entry := ⟨((-405,594,942),(-510,-990,405),(-990,267,-594)),0,5,17⟩
/-- Rotation entry 1314 in the panel certificates modulo 79. -/
noncomputable def e79x1314 : Entry := ⟨((-510,1035,-270),(1035,402,-414),(270,414,1077)),0,5,38⟩
/-- Rotation entry 1315 in the panel certificates modulo 79. -/
noncomputable def e79x1315 : Entry := ⟨((510,270,1035),(1035,-414,-402),(270,1077,-414)),0,5,39⟩
/-- Rotation entry 1316 in the panel certificates modulo 79. -/
noncomputable def e79x1316 : Entry := ⟨((-270,1029,522),(-315,450,-1050),(-1110,-378,171)),0,5,50⟩
/-- Rotation entry 1317 in the panel certificates modulo 79. -/
noncomputable def e79x1317 : Entry := ⟨((-165,90,1170),(-90,-1179,78),(-1170,78,-171)),0,5,67⟩
/-- Rotation entry 1318 in the panel certificates modulo 79. -/
noncomputable def e79x1318 : Entry := ⟨((990,630,165),(315,-726,882),(-570,693,774)),0,5,71⟩
/-- Rotation entry 1319 in the panel certificates modulo 79. -/
noncomputable def e79x1319 : Entry := ⟨((165,990,-630),(-990,459,462),(630,462,891)),0,5,78⟩
/-- Rotation entry 1320 in the panel certificates modulo 79. -/
noncomputable def e79x1320 : Entry := ⟨((990,-462,459),(165,-630,-990),(630,891,-462)),0,5,80⟩
/-- Rotation entry 1321 in the panel certificates modulo 79. -/
noncomputable def e79x1321 : Entry := ⟨((400,991,-512),(1025,-112,584),(-440,640,895)),1,5,52⟩
/-- Rotation entry 1322 in the panel certificates modulo 79. -/
noncomputable def e79x1322 : Entry := ⟨((-711,0,948),(0,-1185,0),(948,0,711)),0,3,0⟩
/-- Rotation entry 1323 in the panel certificates modulo 79. -/
noncomputable def e79x1323 : Entry := ⟨((395,1106,-158),(790,-395,-790),(790,-158,869)),2,6,0⟩
/-- Rotation entry 1324 in the panel certificates modulo 79. -/
noncomputable def e79x1324 : Entry := ⟨((-395,1106,-158),(-790,-395,-790),(-790,-158,869)),3,6,0⟩
/-- Rotation entry 1325 in the panel certificates modulo 79. -/
noncomputable def e79x1325 : Entry := ⟨((790,869,158),(395,-158,-1106),(790,-790,395)),4,6,0⟩
/-- Rotation entry 1326 in the panel certificates modulo 79. -/
noncomputable def e79x1326 : Entry := ⟨((570,1035,90),(-990,510,405),(315,-270,1110)),0,0,5⟩
/-- Rotation entry 1327 in the panel certificates modulo 79. -/
noncomputable def e79x1327 : Entry := ⟨((-90,1035,-570),(1110,270,315),(-405,510,990)),0,0,11⟩
/-- Rotation entry 1328 in the panel certificates modulo 79. -/
noncomputable def e79x1328 : Entry := ⟨((90,-405,1110),(-570,-990,-315),(-1035,510,270)),0,0,19⟩
/-- Rotation entry 1329 in the panel certificates modulo 79. -/
noncomputable def e79x1329 : Entry := ⟨((510,270,1035),(990,315,-570),(405,-1110,90)),0,0,39⟩
/-- Rotation entry 1330 in the panel certificates modulo 79. -/
noncomputable def e79x1330 : Entry := ⟨((450,-315,1050),(315,-1050,-450),(-1050,-450,315)),0,0,49⟩
/-- Rotation entry 1331 in the panel certificates modulo 79. -/
noncomputable def e79x1331 : Entry := ⟨((315,-450,1050),(-450,-1050,-315),(-1050,315,450)),0,0,50⟩
/-- Rotation entry 1332 in the panel certificates modulo 79. -/
noncomputable def e79x1332 : Entry := ⟨((-315,-450,1050),(450,-1050,-315),(1050,315,450)),0,0,51⟩
/-- Rotation entry 1333 in the panel certificates modulo 79. -/
noncomputable def e79x1333 : Entry := ⟨((-400,1100,185),(1025,440,-400),(440,-25,1100)),1,0,6⟩
/-- Rotation entry 1334 in the panel certificates modulo 79. -/
noncomputable def e79x1334 : Entry := ⟨((-25,440,1100),(1100,-400,185),(-440,-1025,400)),1,0,23⟩
/-- Rotation entry 1335 in the panel certificates modulo 79. -/
noncomputable def e79x1335 : Entry := ⟨((-160,260,1145),(1040,-505,260),(545,1040,-160)),1,0,37⟩
/-- Rotation entry 1336 in the panel certificates modulo 79. -/
noncomputable def e79x1336 : Entry := ⟨((-440,640,895),(295,-860,760),(-1060,-505,-160)),1,0,52⟩
/-- Rotation entry 1337 in the panel certificates modulo 79. -/
noncomputable def e79x1337 : Entry := ⟨((665,-40,980),(-340,-1120,185),(920,-385,-640)),1,0,62⟩
/-- Rotation entry 1338 in the panel certificates modulo 79. -/
noncomputable def e79x1338 : Entry := ⟨((295,-440,1060),(-760,-895,-160),(-860,640,505)),1,0,64⟩
/-- Rotation entry 1339 in the panel certificates modulo 79. -/
noncomputable def e79x1339 : Entry := ⟨((700,-560,775),(-200,-1025,-560),(935,200,-700)),1,0,71⟩
/-- Rotation entry 1340 in the panel certificates modulo 79. -/
noncomputable def e79x1340 : Entry := ⟨((-95,-560,1040),(-560,940,455),(1040,455,340)),2,0,29⟩
/-- Rotation entry 1341 in the panel certificates modulo 79. -/
noncomputable def e79x1341 : Entry := ⟨((260,1040,505),(-160,545,-1040),(1145,-160,-260)),2,0,42⟩
/-- Rotation entry 1342 in the panel certificates modulo 79. -/
noncomputable def e79x1342 : Entry := ⟨((560,-775,700),(-1025,-560,200),(-200,700,935)),2,0,64⟩
/-- Rotation entry 1343 in the panel certificates modulo 79. -/
noncomputable def e79x1343 : Entry := ⟨((-20,-815,860),(1135,-260,-220),(340,820,785)),2,0,67⟩
/-- Rotation entry 1344 in the panel certificates modulo 79. -/
noncomputable def e79x1344 : Entry := ⟨((-90,1077,486),(-1110,90,-405),(-405,-486,1002)),0,5,6⟩
/-- Rotation entry 1345 in the panel certificates modulo 79. -/
noncomputable def e79x1345 : Entry := ⟨((-1035,522,246),(90,645,-990),(570,846,603)),0,5,62⟩
/-- Rotation entry 1346 in the panel certificates modulo 79. -/
noncomputable def e79x1346 : Entry := ⟨((-315,-270,1110),(-450,-1029,-378),(1050,-522,171)),0,6,4⟩
/-- Rotation entry 1347 in the panel certificates modulo 79. -/
noncomputable def e79x1347 : Entry := ⟨((790,790,-395),(869,-790,158),(158,395,1106)),1,3,0⟩
/-- Rotation entry 1348 in the panel certificates modulo 79. -/
noncomputable def e79x1348 : Entry := ⟨((-790,395,-790),(-790,158,869),(395,1106,158)),1,5,0⟩
/-- Rotation entry 1349 in the panel certificates modulo 79. -/
noncomputable def e79x1349 : Entry := ⟨((869,790,158),(790,-790,-395),(158,-395,1106)),3,3,0⟩
/-- Rotation entry 1350 in the panel certificates modulo 79. -/
noncomputable def e79x1350 : Entry := ⟨((-1035,570,90),(-270,-315,-1110),(510,990,-405)),0,0,17⟩
/-- Rotation entry 1351 in the panel certificates modulo 79. -/
noncomputable def e79x1351 : Entry := ⟨((990,315,-570),(510,270,1035),(-405,1110,-90)),0,0,39⟩
/-- Rotation entry 1352 in the panel certificates modulo 79. -/
noncomputable def e79x1352 : Entry := ⟨((-570,1035,-90),(-315,-270,-1110),(-990,-510,405)),0,0,46⟩
/-- Rotation entry 1353 in the panel certificates modulo 79. -/
noncomputable def e79x1353 : Entry := ⟨((-1050,450,-315),(450,315,-1050),(315,1050,450)),0,0,52⟩
/-- Rotation entry 1354 in the panel certificates modulo 79. -/
noncomputable def e79x1354 : Entry := ⟨((-90,645,990),(1170,-90,165),(-165,-990,630)),0,0,78⟩
/-- Rotation entry 1355 in the panel certificates modulo 79. -/
noncomputable def e79x1355 : Entry := ⟨((1100,440,25),(-400,1025,-440),(-185,400,1100)),2,0,16⟩
/-- Rotation entry 1356 in the panel certificates modulo 79. -/
noncomputable def e79x1356 : Entry := ⟨((-940,665,280),(-665,-620,-760),(280,760,-865)),2,0,23⟩
/-- Rotation entry 1357 in the panel certificates modulo 79. -/
noncomputable def e79x1357 : Entry := ⟨((-385,920,640),(40,-665,980),(1120,340,185)),2,0,72⟩
/-- Rotation entry 1358 in the panel certificates modulo 79. -/
noncomputable def e79x1358 : Entry := ⟨((-267,990,-594),(-594,405,942),(990,510,405)),0,3,4⟩
/-- Rotation entry 1359 in the panel certificates modulo 79. -/
noncomputable def e79x1359 : Entry := ⟨((-405,1110,90),(-1002,-405,486),(-486,-90,-1077)),0,3,9⟩
/-- Rotation entry 1360 in the panel certificates modulo 79. -/
noncomputable def e79x1360 : Entry := ⟨((-1110,315,-270),(378,450,-1029),(171,1050,522)),0,3,15⟩
/-- Rotation entry 1361 in the panel certificates modulo 79. -/
noncomputable def e79x1361 : Entry := ⟨((-315,990,570),(-882,165,-774),(-726,-630,693)),0,3,41⟩
/-- Rotation entry 1362 in the panel certificates modulo 79. -/
noncomputable def e79x1362 : Entry := ⟨((-171,1170,78),(78,90,-1179),(-1170,-165,-90)),0,3,80⟩
/-- Rotation entry 1363 in the panel certificates modulo 79. -/
noncomputable def e79x1363 : Entry := ⟨((990,315,570),(630,-726,-693),(165,882,-774)),0,5,9⟩
/-- Rotation entry 1364 in the panel certificates modulo 79. -/
noncomputable def e79x1364 : Entry := ⟨((405,738,834),(990,-645,90),(510,666,-837)),0,5,60⟩
/-- Rotation entry 1365 in the panel certificates modulo 79. -/
noncomputable def e79x1365 : Entry := ⟨((980,-40,-665),(-532,665,-824),(401,980,532)),2,3,60⟩
/-- Rotation entry 1366 in the panel certificates modulo 79. -/
noncomputable def e79x1366 : Entry := ⟨((-165,630,990),(1170,165,90),(-90,990,-645)),0,0,80⟩
/-- Rotation entry 1367 in the panel certificates modulo 79. -/
noncomputable def e79x1367 : Entry := ⟨((1035,-246,522),(90,-990,-645),(570,603,-846)),0,5,63⟩
/-- Rotation entry 1368 in the panel certificates modulo 79. -/
noncomputable def e79x1368 : Entry := ⟨((1035,510,270),(402,-1035,414),(-414,270,1077)),0,3,22⟩
/-- Rotation entry 1369 in the panel certificates modulo 79. -/
noncomputable def e79x1369 : Entry := ⟨((90,405,-1110),(1170,-186,27),(165,1098,414)),0,5,22⟩
/-- Rotation entry 1370 in the panel certificates modulo 79. -/
noncomputable def e79x1370 : Entry := ⟨((-340,185,1120),(337,-1100,284),(1084,400,263)),2,3,63⟩
/-- Rotation entry 1371 in the panel certificates modulo 79. -/
noncomputable def e79x1371 : Entry := ⟨((385,1120,-40),(640,-185,980),(920,-340,-665)),2,0,4⟩
/-- Rotation entry 1372 in the panel certificates modulo 79. -/
noncomputable def e79x1372 : Entry := ⟨((-920,640,-385),(-665,-980,-40),(-340,185,1120)),2,0,63⟩
/-- Rotation entry 1373 in the panel certificates modulo 79. -/
noncomputable def e79x1373 : Entry := ⟨((-510,270,1035),(-1035,-414,-402),(-270,1077,-414)),0,5,34⟩
/-- Rotation entry 1374 in the panel certificates modulo 79. -/
noncomputable def e79x1374 : Entry := ⟨((-857,700,-424),(-260,-815,-820),(776,500,-743)),2,3,34⟩
/-- Rotation entry 1375 in the panel certificates modulo 79. -/
noncomputable def e79x1375 : Entry := ⟨((-395,-158,1106),(-790,-790,-395),(-790,869,-158)),2,5,0⟩
/-- Rotation entry 1376 in the panel certificates modulo 79. -/
noncomputable def e79x1376 : Entry := ⟨((790,395,-790),(790,158,869),(-395,1106,158)),4,5,0⟩
/-- Rotation entry 1377 in the panel certificates modulo 79. -/
noncomputable def e79x1377 : Entry := ⟨((-990,315,-570),(-510,270,1035),(405,1110,-90)),0,0,34⟩
/-- Rotation entry 1378 in the panel certificates modulo 79. -/
noncomputable def e79x1378 : Entry := ⟨((-570,90,1035),(990,405,510),(-315,1110,-270)),0,0,42⟩
/-- Rotation entry 1379 in the panel certificates modulo 79. -/
noncomputable def e79x1379 : Entry := ⟨((450,1050,-315),(315,-450,-1050),(-1050,315,-450)),0,0,56⟩
/-- Rotation entry 1380 in the panel certificates modulo 79. -/
noncomputable def e79x1380 : Entry := ⟨((-165,990,630),(1170,90,165),(-90,-645,990)),0,0,62⟩
/-- Rotation entry 1381 in the panel certificates modulo 79. -/
noncomputable def e79x1381 : Entry := ⟨((-185,640,980),(-340,920,-665),(1120,385,-40)),2,0,31⟩
/-- Rotation entry 1382 in the panel certificates modulo 79. -/
noncomputable def e79x1382 : Entry := ⟨((440,680,865),(580,-935,440),(935,260,-680)),2,0,40⟩
/-- Rotation entry 1383 in the panel certificates modulo 79. -/
noncomputable def e79x1383 : Entry := ⟨((20,860,-815),(-1135,-220,-260),(-340,785,820)),2,0,57⟩
/-- Rotation entry 1384 in the panel certificates modulo 79. -/
noncomputable def e79x1384 : Entry := ⟨((-980,40,665),(-640,-385,-920),(-185,1120,-340)),2,0,60⟩
/-- Rotation entry 1385 in the panel certificates modulo 79. -/
noncomputable def e79x1385 : Entry := ⟨((-560,775,-700),(-200,700,935),(1025,560,-200)),2,0,64⟩
/-- Rotation entry 1386 in the panel certificates modulo 79. -/
noncomputable def e79x1386 : Entry := ⟨((-1179,90,-78),(-90,-165,1170),(78,1170,171)),0,3,71⟩
/-- Rotation entry 1387 in the panel certificates modulo 79. -/
noncomputable def e79x1387 : Entry := ⟨((990,315,570),(-630,726,693),(165,882,-774)),0,5,9⟩
/-- Rotation entry 1388 in the panel certificates modulo 79. -/
noncomputable def e79x1388 : Entry := ⟨((315,726,-882),(-570,-693,-774),(990,-630,-165)),0,5,74⟩
/-- Rotation entry 1389 in the panel certificates modulo 79. -/
noncomputable def e79x1389 : Entry := ⟨((-1110,315,-270),(-405,-990,510),(-90,570,1035)),0,0,15⟩
/-- Rotation entry 1390 in the panel certificates modulo 79. -/
noncomputable def e79x1390 : Entry := ⟨((-990,645,-90),(-630,-990,-165),(165,90,-1170)),0,0,60⟩
/-- Rotation entry 1391 in the panel certificates modulo 79. -/
noncomputable def e79x1391 : Entry := ⟨((-869,790,158),(-790,-790,-395),(-158,-395,1106)),2,2,0⟩
/-- Rotation entry 1392 in the panel certificates modulo 79. -/
noncomputable def e79x1392 : Entry := ⟨((-790,790,-395),(-869,-790,158),(-158,395,1106)),4,2,0⟩
/-- Rotation entry 1393 in the panel certificates modulo 79. -/
noncomputable def e79x1393 : Entry := ⟨((570,-90,1035),(-990,-405,510),(-315,1110,270)),0,0,8⟩
/-- Rotation entry 1394 in the panel certificates modulo 79. -/
noncomputable def e79x1394 : Entry := ⟨((270,1035,510),(1110,-90,-405),(-315,570,-990)),0,0,44⟩
/-- Rotation entry 1395 in the panel certificates modulo 79. -/
noncomputable def e79x1395 : Entry := ⟨((-990,-165,630),(-645,90,-990),(-90,1170,165)),0,0,70⟩
/-- Rotation entry 1396 in the panel certificates modulo 79. -/
noncomputable def e79x1396 : Entry := ⟨((260,815,-820),(-1135,20,-340),(-220,860,785)),1,0,16⟩
/-- Rotation entry 1397 in the panel certificates modulo 79. -/
noncomputable def e79x1397 : Entry := ⟨((175,1060,-500),(940,175,700),(700,-500,-815)),1,0,31⟩
/-- Rotation entry 1398 in the panel certificates modulo 79. -/
noncomputable def e79x1398 : Entry := ⟨((-500,1060,175),(-815,-500,700),(700,175,940)),1,0,33⟩
/-- Rotation entry 1399 in the panel certificates modulo 79. -/
noncomputable def e79x1399 : Entry := ⟨((40,385,1120),(980,-640,185),(665,920,-340)),1,0,40⟩
/-- Rotation entry 1400 in the panel certificates modulo 79. -/
noncomputable def e79x1400 : Entry := ⟨((1040,560,95),(-340,455,1040),(-455,940,-560)),1,0,48⟩
/-- Rotation entry 1401 in the panel certificates modulo 79. -/
noncomputable def e79x1401 : Entry := ⟨((160,505,1060),(895,640,-440),(-760,860,-295)),1,0,50⟩
/-- Rotation entry 1402 in the panel certificates modulo 79. -/
noncomputable def e79x1402 : Entry := ⟨((980,665,-40),(-640,920,-385),(-185,340,1120)),1,0,57⟩
/-- Rotation entry 1403 in the panel certificates modulo 79. -/
noncomputable def e79x1403 : Entry := ⟨((220,1135,-260),(860,20,815),(785,-340,-820)),1,0,63⟩
/-- Rotation entry 1404 in the panel certificates modulo 79. -/
noncomputable def e79x1404 : Entry := ⟨((160,760,895),(505,-860,640),(1060,295,-440)),1,0,74⟩
/-- Rotation entry 1405 in the panel certificates modulo 79. -/
noncomputable def e79x1405 : Entry := ⟨((340,1135,20),(820,-260,815),(-785,220,860)),2,0,22⟩
/-- Rotation entry 1406 in the panel certificates modulo 79. -/
noncomputable def e79x1406 : Entry := ⟨((-175,500,1060),(-700,815,-500),(940,700,-175)),2,0,27⟩
/-- Rotation entry 1407 in the panel certificates modulo 79. -/
noncomputable def e79x1407 : Entry := ⟨((260,505,1040),(-160,-1040,545),(1145,-260,-160)),3,0,4⟩
/-- Rotation entry 1408 in the panel certificates modulo 79. -/
noncomputable def e79x1408 : Entry := ⟨((-385,1120,-40),(-640,-185,980),(-920,-340,-665)),3,0,5⟩
/-- Rotation entry 1409 in the panel certificates modulo 79. -/
noncomputable def e79x1409 : Entry := ⟨((400,1025,-440),(-1100,440,25),(-185,-400,-1100)),3,0,9⟩
/-- Rotation entry 1410 in the panel certificates modulo 79. -/
noncomputable def e79x1410 : Entry := ⟨((-340,1135,20),(-820,-260,815),(785,220,860)),3,0,19⟩
/-- Rotation entry 1411 in the panel certificates modulo 79. -/
noncomputable def e79x1411 : Entry := ⟨((25,1100,-440),(-440,-400,-1025),(-1100,185,400)),3,0,22⟩
/-- Rotation entry 1412 in the panel certificates modulo 79. -/
noncomputable def e79x1412 : Entry := ⟨((-1040,545,160),(-260,-160,-1145),(505,1040,-260)),3,0,27⟩
/-- Rotation entry 1413 in the panel certificates modulo 79. -/
noncomputable def e79x1413 : Entry := ⟨((-440,680,865),(-580,-935,440),(-935,260,-680)),3,0,33⟩
/-- Rotation entry 1414 in the panel certificates modulo 79. -/
noncomputable def e79x1414 : Entry := ⟨((-700,940,-175),(-815,-700,-500),(500,175,-1060)),3,0,37⟩
/-- Rotation entry 1415 in the panel certificates modulo 79. -/
noncomputable def e79x1415 : Entry := ⟨((-560,1025,-200),(-775,-560,-700),(700,200,-935)),3,0,63⟩
/-- Rotation entry 1416 in the panel certificates modulo 79. -/
noncomputable def e79x1416 : Entry := ⟨((-20,860,-815),(1135,-220,-260),(340,785,820)),3,0,64⟩
/-- Rotation entry 1417 in the panel certificates modulo 79. -/
noncomputable def e79x1417 : Entry := ⟨((500,700,-815),(175,-940,-700),(1060,-175,500)),4,0,5⟩
/-- Rotation entry 1418 in the panel certificates modulo 79. -/
noncomputable def e79x1418 : Entry := ⟨((-260,815,-820),(1135,20,-340),(220,860,785)),4,0,9⟩
/-- Rotation entry 1419 in the panel certificates modulo 79. -/
noncomputable def e79x1419 : Entry := ⟨((-175,1060,-500),(-940,175,700),(-700,-500,-815)),4,0,26⟩
/-- Rotation entry 1420 in the panel certificates modulo 79. -/
noncomputable def e79x1420 : Entry := ⟨((340,665,920),(1120,-40,-385),(-185,980,-640)),4,0,27⟩
/-- Rotation entry 1421 in the panel certificates modulo 79. -/
noncomputable def e79x1421 : Entry := ⟨((-40,385,1120),(-980,-640,185),(-665,920,-340)),4,0,33⟩
/-- Rotation entry 1422 in the panel certificates modulo 79. -/
noncomputable def e79x1422 : Entry := ⟨((-935,680,260),(-580,-440,-935),(440,865,-680)),4,0,37⟩
/-- Rotation entry 1423 in the panel certificates modulo 79. -/
noncomputable def e79x1423 : Entry := ⟨((500,1060,175),(815,-500,700),(-700,175,940)),4,0,40⟩
/-- Rotation entry 1424 in the panel certificates modulo 79. -/
noncomputable def e79x1424 : Entry := ⟨((-1040,560,95),(340,455,1040),(455,940,-560)),4,0,41⟩
/-- Rotation entry 1425 in the panel certificates modulo 79. -/
noncomputable def e79x1425 : Entry := ⟨((400,185,1100),(-1025,-400,440),(-440,1100,-25)),4,0,48⟩
/-- Rotation entry 1426 in the panel certificates modulo 79. -/
noncomputable def e79x1426 : Entry := ⟨((860,640,505),(-295,-440,1060),(-760,895,160)),4,0,57⟩
/-- Rotation entry 1427 in the panel certificates modulo 79. -/
noncomputable def e79x1427 : Entry := ⟨((-895,760,160),(-440,-295,-1060),(640,860,-505)),4,0,63⟩
/-- Rotation entry 1428 in the panel certificates modulo 79. -/
noncomputable def e79x1428 : Entry := ⟨((-980,665,-40),(640,920,-385),(185,340,1120)),4,0,64⟩
/-- Rotation entry 1429 in the panel certificates modulo 79. -/
noncomputable def e79x1429 : Entry := ⟨((-160,760,895),(-505,-860,640),(-1060,295,-440)),4,0,71⟩
/-- Rotation entry 1430 in the panel certificates modulo 79. -/
noncomputable def e79x1430 : Entry := ⟨((981,570,-342),(570,-1035,-90),(-342,-90,-1131)),0,2,4⟩
/-- Rotation entry 1431 in the panel certificates modulo 79. -/
noncomputable def e79x1431 : Entry := ⟨((594,405,942),(-267,-990,594),(990,-510,-405)),0,2,5⟩
/-- Rotation entry 1432 in the panel certificates modulo 79. -/
noncomputable def e79x1432 : Entry := ⟨((-18,1050,-549),(651,-450,-882),(-990,-315,-570)),0,2,9⟩
/-- Rotation entry 1433 in the panel certificates modulo 79. -/
noncomputable def e79x1433 : Entry := ⟨((405,1110,90),(1002,-405,486),(486,-90,-1077)),0,2,16⟩
/-- Rotation entry 1434 in the panel certificates modulo 79. -/
noncomputable def e79x1434 : Entry := ⟨((-1035,510,270),(-402,-1035,414),(414,270,1077)),0,2,19⟩
/-- Rotation entry 1435 in the panel certificates modulo 79. -/
noncomputable def e79x1435 : Entry := ⟨((774,165,882),(693,630,-726),(-570,990,315)),0,2,22⟩
/-- Rotation entry 1436 in the panel certificates modulo 79. -/
noncomputable def e79x1436 : Entry := ⟨((213,-270,1134),(-1134,-315,138),(-270,1110,315)),0,2,27⟩
/-- Rotation entry 1437 in the panel certificates modulo 79. -/
noncomputable def e79x1437 : Entry := ⟨((-1035,90,570),(-522,-645,-846),(-246,990,-603)),0,2,30⟩
/-- Rotation entry 1438 in the panel certificates modulo 79. -/
noncomputable def e79x1438 : Entry := ⟨((-405,990,510),(-834,90,-837),(738,645,-666)),0,2,40⟩
/-- Rotation entry 1439 in the panel certificates modulo 79. -/
noncomputable def e79x1439 : Entry := ⟨((-1077,270,414),(-270,510,-1035),(414,1035,402)),0,2,41⟩
/-- Rotation entry 1440 in the panel certificates modulo 79. -/
noncomputable def e79x1440 : Entry := ⟨((315,990,570),(882,165,-774),(726,-630,693)),0,2,48⟩
/-- Rotation entry 1441 in the panel certificates modulo 79. -/
noncomputable def e79x1441 : Entry := ⟨((549,570,882),(1050,-315,-450),(-18,-990,651)),0,2,50⟩
/-- Rotation entry 1442 in the panel certificates modulo 79. -/
noncomputable def e79x1442 : Entry := ⟨((-462,990,459),(-891,-630,462),(630,-165,990)),0,2,57⟩
/-- Rotation entry 1443 in the panel certificates modulo 79. -/
noncomputable def e79x1443 : Entry := ⟨((-645,990,90),(666,510,-837),(738,405,834)),0,2,71⟩
/-- Rotation entry 1444 in the panel certificates modulo 79. -/
noncomputable def e79x1444 : Entry := ⟨((18,1050,-549),(-651,-450,-882),(990,-315,-570)),0,3,16⟩
/-- Rotation entry 1445 in the panel certificates modulo 79. -/
noncomputable def e79x1445 : Entry := ⟨((-774,165,882),(-693,630,-726),(570,990,315)),0,3,19⟩
/-- Rotation entry 1446 in the panel certificates modulo 79. -/
noncomputable def e79x1446 : Entry := ⟨((-213,-270,1134),(1134,-315,138),(270,1110,315)),0,3,30⟩
/-- Rotation entry 1447 in the panel certificates modulo 79. -/
noncomputable def e79x1447 : Entry := ⟨((405,990,510),(834,90,-837),(-738,645,-666)),0,3,33⟩
/-- Rotation entry 1448 in the panel certificates modulo 79. -/
noncomputable def e79x1448 : Entry := ⟨((-1131,90,-342),(-342,-570,981),(-90,1035,570)),0,3,37⟩
/-- Rotation entry 1449 in the panel certificates modulo 79. -/
noncomputable def e79x1449 : Entry := ⟨((1077,270,414),(270,510,-1035),(-414,1035,402)),0,3,48⟩
/-- Rotation entry 1450 in the panel certificates modulo 79. -/
noncomputable def e79x1450 : Entry := ⟨((171,1110,-378),(-522,-270,-1029),(-1050,315,450)),0,3,50⟩
/-- Rotation entry 1451 in the panel certificates modulo 79. -/
noncomputable def e79x1451 : Entry := ⟨((462,990,459),(891,-630,462),(-630,-165,990)),0,3,64⟩
/-- Rotation entry 1452 in the panel certificates modulo 79. -/
noncomputable def e79x1452 : Entry := ⟨((-25,1100,440),(1100,185,-400),(-440,400,-1025)),1,0,29⟩
/-- Rotation entry 1453 in the panel certificates modulo 79. -/
noncomputable def e79x1453 : Entry := ⟨((-315,1110,-270),(-450,-378,-1029),(1050,171,-522)),0,5,42⟩
/-- Rotation entry 1454 in the panel certificates modulo 79. -/
noncomputable def e79x1454 : Entry := ⟨((200,935,-700),(1025,200,560),(-560,700,775)),1,0,60⟩
/-- Rotation entry 1455 in the panel certificates modulo 79. -/
noncomputable def e79x1455 : Entry := ⟨((260,680,935),(-680,865,-440),(-935,-440,580)),1,0,5⟩
/-- Rotation entry 1456 in the panel certificates modulo 79. -/
noncomputable def e79x1456 : Entry := ⟨((-790,158,869),(-395,-1106,-158),(-790,395,-790)),1,5,0⟩
/-- Rotation entry 1457 in the panel certificates modulo 79. -/
noncomputable def e79x1457 : Entry := ⟨((-570,-90,1035),(-315,-1110,-270),(-990,405,-510)),0,0,1⟩
/-- Rotation entry 1458 in the panel certificates modulo 79. -/
noncomputable def e79x1458 : Entry := ⟨((270,510,1035),(1110,-405,-90),(-315,-990,570)),0,0,2⟩
/-- Rotation entry 1459 in the panel certificates modulo 79. -/
noncomputable def e79x1459 : Entry := ⟨((-270,510,1035),(1110,405,90),(315,-990,570)),0,0,7⟩
/-- Rotation entry 1460 in the panel certificates modulo 79. -/
noncomputable def e79x1460 : Entry := ⟨((-510,405,990),(1035,-90,570),(-270,-1110,315)),0,0,20⟩
/-- Rotation entry 1461 in the panel certificates modulo 79. -/
noncomputable def e79x1461 : Entry := ⟨((-510,990,405),(1035,570,-90),(-270,315,-1110)),0,0,26⟩
/-- Rotation entry 1462 in the panel certificates modulo 79. -/
noncomputable def e79x1462 : Entry := ⟨((-1035,90,570),(-270,-1110,-315),(510,-405,990)),0,0,30⟩
/-- Rotation entry 1463 in the panel certificates modulo 79. -/
noncomputable def e79x1463 : Entry := ⟨((-510,270,1035),(-990,315,-570),(-405,-1110,90)),0,0,34⟩
/-- Rotation entry 1464 in the panel certificates modulo 79. -/
noncomputable def e79x1464 : Entry := ⟨((-1110,-270,315),(-405,510,-990),(-90,1035,570)),0,0,37⟩
/-- Rotation entry 1465 in the panel certificates modulo 79. -/
noncomputable def e79x1465 : Entry := ⟨((-90,-570,1035),(1110,315,270),(-405,990,510)),0,0,40⟩
/-- Rotation entry 1466 in the panel certificates modulo 79. -/
noncomputable def e79x1466 : Entry := ⟨((-315,990,570),(1110,405,-90),(270,-510,1035)),0,0,41⟩
/-- Rotation entry 1467 in the panel certificates modulo 79. -/
noncomputable def e79x1467 : Entry := ⟨((-270,1035,510),(1110,90,405),(315,570,-990)),0,0,45⟩
/-- Rotation entry 1468 in the panel certificates modulo 79. -/
noncomputable def e79x1468 : Entry := ⟨((-450,-315,1050),(-315,-1050,-450),(1050,-450,315)),0,0,52⟩
/-- Rotation entry 1469 in the panel certificates modulo 79. -/
noncomputable def e79x1469 : Entry := ⟨((-1050,-315,450),(450,-1050,315),(315,450,1050)),0,0,53⟩
/-- Rotation entry 1470 in the panel certificates modulo 79. -/
noncomputable def e79x1470 : Entry := ⟨((-630,990,165),(990,645,-90),(165,-90,1170)),0,0,61⟩
/-- Rotation entry 1471 in the panel certificates modulo 79. -/
noncomputable def e79x1471 : Entry := ⟨((-260,680,935),(680,865,-440),(935,-440,580)),4,0,4⟩
/-- Rotation entry 1472 in the panel certificates modulo 79. -/
noncomputable def e79x1472 : Entry := ⟨((160,1145,260),(-1040,260,-505),(545,160,-1040)),4,0,10⟩
/-- Rotation entry 1473 in the panel certificates modulo 79. -/
noncomputable def e79x1473 : Entry := ⟨((-455,-340,1040),(560,-1040,-95),(940,455,560)),4,0,16⟩
/-- Rotation entry 1474 in the panel certificates modulo 79. -/
noncomputable def e79x1474 : Entry := ⟨((25,440,1100),(-1100,-400,185),(440,-1025,400)),4,0,18⟩
/-- Rotation entry 1475 in the panel certificates modulo 79. -/
noncomputable def e79x1475 : Entry := ⟨((25,1100,440),(-1100,185,-400),(440,400,-1025)),4,0,28⟩
/-- Rotation entry 1476 in the panel certificates modulo 79. -/
noncomputable def e79x1476 : Entry := ⟨((-1040,-160,545),(260,-1145,160),(505,260,1040)),4,0,31⟩
/-- Rotation entry 1477 in the panel certificates modulo 79. -/
noncomputable def e79x1477 : Entry := ⟨((160,260,1145),(-1040,-505,260),(545,-1040,160)),4,0,36⟩
/-- Rotation entry 1478 in the panel certificates modulo 79. -/
noncomputable def e79x1478 : Entry := ⟨((-295,-440,1060),(760,-895,-160),(860,640,505)),4,0,57⟩
/-- Rotation entry 1479 in the panel certificates modulo 79. -/
noncomputable def e79x1479 : Entry := ⟨((-860,20,815),(-785,-340,-820),(220,-1135,260)),4,0,58⟩
/-- Rotation entry 1480 in the panel certificates modulo 79. -/
noncomputable def e79x1480 : Entry := ⟨((-665,980,-40),(340,185,-1120),(-920,-640,-385)),4,0,77⟩
/-- Rotation entry 1481 in the panel certificates modulo 79. -/
noncomputable def e79x1481 : Entry := ⟨((645,666,738),(990,-510,-405),(90,837,-834)),0,5,5⟩
/-- Rotation entry 1482 in the panel certificates modulo 79. -/
noncomputable def e79x1482 : Entry := ⟨((-1050,315,450),(-450,-1050,-315),(315,-450,1050)),0,0,50⟩
/-- Rotation entry 1483 in the panel certificates modulo 79. -/
noncomputable def e79x1483 : Entry := ⟨((160,260,1145),(-1040,-505,260),(-545,1040,-160)),4,0,36⟩
/-- Rotation entry 1484 in the panel certificates modulo 79. -/
noncomputable def e79x1484 : Entry := ⟨((-200,935,-700),(-1025,200,560),(560,700,775)),4,0,61⟩
/-- Rotation entry 1485 in the panel certificates modulo 79. -/
noncomputable def e79x1485 : Entry := ⟨((270,1029,522),(315,450,-1050),(1110,-378,171)),0,5,51⟩
/-- Rotation entry 1486 in the panel certificates modulo 79. -/
noncomputable def e79x1486 : Entry := ⟨((-990,630,165),(-315,-726,882),(570,693,774)),0,5,74⟩
/-- Rotation entry 1487 in the panel certificates modulo 79. -/
noncomputable def e79x1487 : Entry := ⟨((-1110,315,270),(90,-570,1035),(-405,-990,-510)),0,0,33⟩
/-- Rotation entry 1488 in the panel certificates modulo 79. -/
noncomputable def e79x1488 : Entry := ⟨((-760,-620,665),(865,-760,280),(280,665,940)),3,0,16⟩
/-- Rotation entry 1489 in the panel certificates modulo 79. -/
noncomputable def e79x1489 : Entry := ⟨((940,665,280),(665,-620,-760),(-280,760,-865)),3,0,18⟩
/-- Rotation entry 1490 in the panel certificates modulo 79. -/
noncomputable def e79x1490 : Entry := ⟨((-1040,455,340),(-560,-940,-455),(-95,560,-1040)),3,0,28⟩
/-- Rotation entry 1491 in the panel certificates modulo 79. -/
noncomputable def e79x1491 : Entry := ⟨((-980,185,640),(-665,-340,-920),(40,-1120,385)),3,0,36⟩
/-- Rotation entry 1492 in the panel certificates modulo 79. -/
noncomputable def e79x1492 : Entry := ⟨((-1105,340,260),(-340,-260,-1105),(260,1105,-340)),3,0,51⟩
/-- Rotation entry 1493 in the panel certificates modulo 79. -/
noncomputable def e79x1493 : Entry := ⟨((200,700,935),(560,775,-700),(1025,-560,200)),3,0,57⟩
/-- Rotation entry 1494 in the panel certificates modulo 79. -/
noncomputable def e79x1494 : Entry := ⟨((-935,440,-580),(260,-680,-935),(-680,-865,440)),4,0,4⟩
/-- Rotation entry 1495 in the panel certificates modulo 79. -/
noncomputable def e79x1495 : Entry := ⟨((-1100,185,-400),(-25,-1100,-440),(-440,-400,1025)),4,0,28⟩
/-- Rotation entry 1496 in the panel certificates modulo 79. -/
noncomputable def e79x1496 : Entry := ⟨((90,570,1035),(-645,-846,522),(-990,603,-246)),0,5,10⟩
/-- Rotation entry 1497 in the panel certificates modulo 79. -/
noncomputable def e79x1497 : Entry := ⟨((-1035,-246,522),(-90,-990,-645),(-570,603,-846)),0,5,58⟩
/-- Rotation entry 1498 in the panel certificates modulo 79. -/
noncomputable def e79x1498 : Entry := ⟨((-405,738,834),(-990,-645,90),(-510,666,-837)),0,5,61⟩
/-- Rotation entry 1499 in the panel certificates modulo 79. -/
noncomputable def e79x1499 : Entry := ⟨((-990,-462,459),(-165,-630,-990),(-630,891,-462)),0,5,77⟩
/-- Rotation entry 1500 in the panel certificates modulo 79. -/
noncomputable def e79x1500 : Entry := ⟨((-570,1035,90),(990,510,405),(-315,-270,1110)),0,0,4⟩
/-- Rotation entry 1501 in the panel certificates modulo 79. -/
noncomputable def e79x1501 : Entry := ⟨((-990,630,-165),(-645,-990,90),(-90,165,1170)),0,0,76⟩
/-- Rotation entry 1502 in the panel certificates modulo 79. -/
noncomputable def e79x1502 : Entry := ⟨((400,1100,185),(-1025,440,-400),(-440,-25,1100)),4,0,3⟩
/-- Rotation entry 1503 in the panel certificates modulo 79. -/
noncomputable def e79x1503 : Entry := ⟨((340,920,665),(1120,-385,-40),(-185,-640,980)),4,0,24⟩
/-- Rotation entry 1504 in the panel certificates modulo 79. -/
noncomputable def e79x1504 : Entry := ⟨((-455,1040,-340),(560,-95,-1040),(940,560,455)),4,0,35⟩
/-- Rotation entry 1505 in the panel certificates modulo 79. -/
noncomputable def e79x1505 : Entry := ⟨((440,640,895),(-295,-860,760),(1060,-505,-160)),4,0,49⟩
/-- Rotation entry 1506 in the panel certificates modulo 79. -/
noncomputable def e79x1506 : Entry := ⟨((-665,-40,980),(340,-1120,185),(-920,-385,-640)),4,0,59⟩
/-- Rotation entry 1507 in the panel certificates modulo 79. -/
noncomputable def e79x1507 : Entry := ⟨((-295,1060,-440),(760,-160,-895),(860,505,640)),4,0,66⟩
/-- Rotation entry 1508 in the panel certificates modulo 79. -/
noncomputable def e79x1508 : Entry := ⟨((-860,815,20),(-785,-820,-340),(220,260,-1135)),4,0,79⟩
/-- Rotation entry 1509 in the panel certificates modulo 79. -/
noncomputable def e79x1509 : Entry := ⟨((315,1110,-270),(450,-378,-1029),(-1050,171,-522)),0,5,47⟩
/-- Rotation entry 1510 in the panel certificates modulo 79. -/
noncomputable def e79x1510 : Entry := ⟨((-500,700,-815),(-175,-940,-700),(-1060,-175,500)),1,0,4⟩
/-- Rotation entry 1511 in the panel certificates modulo 79. -/
noncomputable def e79x1511 : Entry := ⟨((935,680,260),(580,-440,-935),(-440,865,-680)),1,0,36⟩
/-- Rotation entry 1512 in the panel certificates modulo 79. -/
noncomputable def e79x1512 : Entry := ⟨((895,760,160),(440,-295,-1060),(-640,860,-505)),1,0,58⟩
/-- Rotation entry 1513 in the panel certificates modulo 79. -/
noncomputable def e79x1513 : Entry := ⟨((-400,1025,-440),(1100,440,25),(185,-400,-1100)),2,0,16⟩
/-- Rotation entry 1514 in the panel certificates modulo 79. -/
noncomputable def e79x1514 : Entry := ⟨((700,940,-175),(815,-700,-500),(-500,175,-1060)),2,0,36⟩
/-- Rotation entry 1515 in the panel certificates modulo 79. -/
noncomputable def e79x1515 : Entry := ⟨((560,1025,-200),(775,-560,-700),(-700,200,-935)),2,0,58⟩
/-- Rotation entry 1516 in the panel certificates modulo 79. -/
noncomputable def e79x1516 : Entry := ⟨((-1100,440,25),(400,1025,-440),(185,400,1100)),3,0,9⟩
/-- Rotation entry 1517 in the panel certificates modulo 79. -/
noncomputable def e79x1517 : Entry := ⟨((175,500,1060),(700,815,-500),(-940,700,-175)),3,0,30⟩
/-- Rotation entry 1518 in the panel certificates modulo 79. -/
noncomputable def e79x1518 : Entry := ⟨((920,640,-385),(665,-980,-40),(340,185,1120)),3,0,58⟩
/-- Rotation entry 1519 in the panel certificates modulo 79. -/
noncomputable def e79x1519 : Entry := ⟨((-160,505,1060),(-895,640,-440),(760,860,-295)),4,0,51⟩
/-- Rotation entry 1520 in the panel certificates modulo 79. -/
noncomputable def e79x1520 : Entry := ⟨((-220,1135,-260),(-860,20,815),(-785,-340,-820)),4,0,58⟩
/-- Rotation entry 1521 in the panel certificates modulo 79. -/
noncomputable def e79x1521 : Entry := ⟨((267,990,-594),(594,405,942),(-990,510,405)),0,2,5⟩
/-- Rotation entry 1522 in the panel certificates modulo 79. -/
noncomputable def e79x1522 : Entry := ⟨((1131,90,-342),(342,-570,981),(90,1035,570)),0,2,36⟩
/-- Rotation entry 1523 in the panel certificates modulo 79. -/
noncomputable def e79x1523 : Entry := ⟨((-171,1110,-378),(522,-270,-1029),(1050,315,450)),0,2,51⟩
/-- Rotation entry 1524 in the panel certificates modulo 79. -/
noncomputable def e79x1524 : Entry := ⟨((-594,405,942),(267,-990,594),(-990,-510,-405)),0,3,4⟩
/-- Rotation entry 1525 in the panel certificates modulo 79. -/
noncomputable def e79x1525 : Entry := ⟨((-981,570,-342),(-570,-1035,-90),(342,-90,-1131)),0,3,5⟩
/-- Rotation entry 1526 in the panel certificates modulo 79. -/
noncomputable def e79x1526 : Entry := ⟨((1035,90,570),(522,-645,-846),(246,990,-603)),0,3,27⟩
/-- Rotation entry 1527 in the panel certificates modulo 79. -/
noncomputable def e79x1527 : Entry := ⟨((-549,570,882),(-1050,-315,-450),(18,-990,651)),0,3,51⟩
/-- Rotation entry 1528 in the panel certificates modulo 79. -/
noncomputable def e79x1528 : Entry := ⟨((185,640,980),(340,920,-665),(-1120,385,-40)),3,0,26⟩
/-- Rotation entry 1529 in the panel certificates modulo 79. -/
noncomputable def e79x1529 : Entry := ⟨((560,775,-700),(200,700,935),(-1025,560,-200)),3,0,57⟩
/-- Rotation entry 1530 in the panel certificates modulo 79. -/
noncomputable def e79x1530 : Entry := ⟨((980,40,665),(640,-385,-920),(185,1120,-340)),3,0,61⟩
/-- Rotation entry 1531 in the panel certificates modulo 79. -/
noncomputable def e79x1531 : Entry := ⟨((1110,315,-270),(-378,450,-1029),(-171,1050,522)),0,2,10⟩
/-- Rotation entry 1532 in the panel certificates modulo 79. -/
noncomputable def e79x1532 : Entry := ⟨((-990,315,570),(630,726,693),(-165,882,-774)),0,5,16⟩
/-- Rotation entry 1533 in the panel certificates modulo 79. -/
noncomputable def e79x1533 : Entry := ⟨((-90,405,-1110),(-1170,-186,27),(-165,1098,414)),0,5,19⟩
/-- Rotation entry 1534 in the panel certificates modulo 79. -/
noncomputable def e79x1534 : Entry := ⟨((-315,726,-882),(570,-693,-774),(-990,-630,-165)),0,5,71⟩
/-- Rotation entry 1535 in the panel certificates modulo 79. -/
noncomputable def e79x1535 : Entry := ⟨((-990,315,570),(-630,-726,-693),(-165,882,-774)),0,5,16⟩
/-- Rotation entry 1536 in the panel certificates modulo 79. -/
noncomputable def e79x1536 : Entry := ⟨((857,700,-424),(260,-815,-820),(-776,500,-743)),3,2,39⟩
/-- Rotation entry 1537 in the panel certificates modulo 79. -/
noncomputable def e79x1537 : Entry := ⟨((-980,-40,-665),(532,665,-824),(-401,980,532)),3,2,61⟩
/-- Rotation entry 1538 in the panel certificates modulo 79. -/
noncomputable def e79x1538 : Entry := ⟨((340,185,1120),(-337,-1100,284),(-1084,400,263)),3,2,58⟩
/-- Rotation entry 1539 in the panel certificates modulo 79. -/
noncomputable def e79x1539 : Entry := ⟨((-920,-640,385),(340,185,1120),(-665,980,40)),3,0,58⟩
/-- Rotation entry 1540 in the panel certificates modulo 79. -/
noncomputable def e79x1540 : Entry := ⟨((385,920,640),(-40,-665,980),(-1120,340,185)),3,0,73⟩
/-- Rotation entry 1541 in the panel certificates modulo 79. -/
noncomputable def e79x1541 : Entry := ⟨((171,1170,78),(-78,90,-1179),(1170,-165,-90)),0,2,77⟩
/-- Rotation entry 1542 in the panel certificates modulo 79. -/
noncomputable def e79x1542 : Entry := ⟨((-790,869,158),(-395,-158,-1106),(-790,-790,395)),1,6,0⟩
/-- Rotation entry 1543 in the panel certificates modulo 79. -/
noncomputable def e79x1543 : Entry := ⟨((570,1035,-90),(-990,510,-405),(-315,270,1110)),0,0,43⟩
/-- Rotation entry 1544 in the panel certificates modulo 79. -/
noncomputable def e79x1544 : Entry := ⟨((940,665,280),(280,-760,865),(-665,620,760)),3,0,18⟩
/-- Rotation entry 1545 in the panel certificates modulo 79. -/
noncomputable def e79x1545 : Entry := ⟨((95,-560,1040),(560,940,455),(-1040,455,340)),3,0,28⟩
/-- Rotation entry 1546 in the panel certificates modulo 79. -/
noncomputable def e79x1546 : Entry := ⟨((-260,1040,505),(160,545,-1040),(-1145,-160,-260)),3,0,47⟩
/-- Rotation entry 1547 in the panel certificates modulo 79. -/
noncomputable def e79x1547 : Entry := ⟨((-160,1060,-505),(760,-295,-860),(-895,-440,-640)),3,0,49⟩
/-- Rotation entry 1548 in the panel certificates modulo 79. -/
noncomputable def e79x1548 : Entry := ⟨((-560,-775,700),(1025,-560,200),(200,700,935)),3,0,57⟩
/-- Rotation entry 1549 in the panel certificates modulo 79. -/
noncomputable def e79x1549 : Entry := ⟨((20,-815,860),(-1135,-260,-220),(-340,820,785)),3,0,66⟩
/-- Rotation entry 1550 in the panel certificates modulo 79. -/
noncomputable def e79x1550 : Entry := ⟨((-700,-560,775),(200,-1025,-560),(-935,200,-700)),4,0,74⟩
/-- Rotation entry 1551 in the panel certificates modulo 79. -/
noncomputable def e79x1551 : Entry := ⟨((90,1077,486),(1110,90,-405),(405,-486,1002)),0,5,3⟩
/-- Rotation entry 1552 in the panel certificates modulo 79. -/
noncomputable def e79x1552 : Entry := ⟨((405,594,942),(510,-990,405),(990,267,-594)),0,5,24⟩
/-- Rotation entry 1553 in the panel certificates modulo 79. -/
noncomputable def e79x1553 : Entry := ⟨((510,1035,-270),(-1035,402,-414),(-270,414,1077)),0,5,35⟩
/-- Rotation entry 1554 in the panel certificates modulo 79. -/
noncomputable def e79x1554 : Entry := ⟨((1035,522,246),(-90,645,-990),(-570,846,603)),0,5,59⟩
/-- Rotation entry 1555 in the panel certificates modulo 79. -/
noncomputable def e79x1555 : Entry := ⟨((-165,990,-630),(990,459,462),(-630,462,891)),0,5,79⟩
/-- Rotation entry 1556 in the panel certificates modulo 79. -/
noncomputable def e79x1556 : Entry := ⟨((315,-270,1110),(450,-1029,-378),(-1050,-522,171)),0,6,5⟩
/-- Rotation entry 1557 in the panel certificates modulo 79. -/
noncomputable def e79x1557 : Entry := ⟨((-948,0,711),(-711,0,-948),(0,-1185,0)),0,2,0⟩
/-- Rotation entry 1558 in the panel certificates modulo 79. -/
noncomputable def e79x1558 : Entry := ⟨((-560,1040,-95),(-455,-340,-1040),(940,455,-560)),3,0,34⟩
/-- Rotation entry 1559 in the panel certificates modulo 79. -/
noncomputable def e79x1559 : Entry := ⟨((160,1145,260),(-1040,260,-505),(-545,-160,1040)),4,0,10⟩
/-- Rotation entry 1560 in the panel certificates modulo 79. -/
noncomputable def e79x1560 : Entry := ⟨((-1100,-400,185),(-25,-440,-1100),(-440,1025,-400)),4,0,18⟩
/-- Rotation entry 1561 in the panel certificates modulo 79. -/
noncomputable def e79x1561 : Entry := ⟨((-1040,-505,260),(160,260,1145),(-545,1040,-160)),4,0,36⟩
/-- Rotation entry 1562 in the panel certificates modulo 79. -/
noncomputable def e79x1562 : Entry := ⟨((90,1035,-570),(990,246,603),(-645,522,846)),0,5,14⟩
/-- Rotation entry 1563 in the panel certificates modulo 79. -/
noncomputable def e79x1563 : Entry := ⟨((165,90,1170),(90,-1179,78),(1170,78,-171)),0,5,66⟩
/-- Rotation entry 1564 in the panel certificates modulo 79. -/
noncomputable def e79x1564 : Entry := ⟨((-400,991,-512),(-1025,-112,584),(440,640,895)),4,5,49⟩
/-- Rotation entry 1565 in the panel certificates modulo 79. -/
noncomputable def e79x1565 : Entry := ⟨((1106,158,-395),(-395,790,-790),(158,869,790)),2,1,0⟩
/-- Rotation entry 1566 in the panel certificates modulo 79. -/
noncomputable def e79x1566 : Entry := ⟨((869,-158,-790),(-158,1106,-395),(790,395,790)),3,1,0⟩
/-- Rotation entry 1567 in the panel certificates modulo 79. -/
noncomputable def e79x1567 : Entry := ⟨((1106,-395,158),(395,790,-790),(158,790,869)),3,2,0⟩
/-- Rotation entry 1568 in the panel certificates modulo 79. -/
noncomputable def e79x1568 : Entry := ⟨((990,-570,315),(510,1035,270),(-405,-90,1110)),0,0,13⟩
/-- Rotation entry 1569 in the panel certificates modulo 79. -/
noncomputable def e79x1569 : Entry := ⟨((-405,-990,510),(-1110,315,-270),(90,-570,-1035)),0,0,15⟩
/-- Rotation entry 1570 in the panel certificates modulo 79. -/
noncomputable def e79x1570 : Entry := ⟨((-570,-990,-315),(90,-405,1110),(1035,-510,-270)),0,0,19⟩
/-- Rotation entry 1571 in the panel certificates modulo 79. -/
noncomputable def e79x1571 : Entry := ⟨((570,-315,-990),(-90,1110,-405),(-1035,-270,-510)),0,0,25⟩
/-- Rotation entry 1572 in the panel certificates modulo 79. -/
noncomputable def e79x1572 : Entry := ⟨((-570,-990,315),(-1035,510,-270),(90,-405,-1110)),0,0,29⟩
/-- Rotation entry 1573 in the panel certificates modulo 79. -/
noncomputable def e79x1573 : Entry := ⟨((990,-570,-315),(-405,-90,-1110),(510,1035,-270)),0,0,35⟩
/-- Rotation entry 1574 in the panel certificates modulo 79. -/
noncomputable def e79x1574 : Entry := ⟨((405,-90,-1110),(-990,-570,-315),(510,-1035,270)),0,0,38⟩
/-- Rotation entry 1575 in the panel certificates modulo 79. -/
noncomputable def e79x1575 : Entry := ⟨((450,-315,-1050),(1050,450,315),(315,-1050,450)),0,0,55⟩
/-- Rotation entry 1576 in the panel certificates modulo 79. -/
noncomputable def e79x1576 : Entry := ⟨((-630,-990,165),(-165,-90,-1170),(990,-645,-90)),0,0,66⟩
/-- Rotation entry 1577 in the panel certificates modulo 79. -/
noncomputable def e79x1577 : Entry := ⟨((630,-990,165),(165,-90,-1170),(-990,-645,-90)),0,0,67⟩
/-- Rotation entry 1578 in the panel certificates modulo 79. -/
noncomputable def e79x1578 : Entry := ⟨((990,-90,645),(630,-165,-990),(-165,-1170,90)),0,0,68⟩
/-- Rotation entry 1579 in the panel certificates modulo 79. -/
noncomputable def e79x1579 : Entry := ⟨((640,-185,980),(385,1120,-40),(-920,340,665)),2,0,4⟩
/-- Rotation entry 1580 in the panel certificates modulo 79. -/
noncomputable def e79x1580 : Entry := ⟨((1025,-400,-440),(-400,185,-1100),(440,1100,25)),2,0,7⟩
/-- Rotation entry 1581 in the panel certificates modulo 79. -/
noncomputable def e79x1581 : Entry := ⟨((980,-640,-185),(-665,-920,-340),(40,385,-1120)),2,0,10⟩
/-- Rotation entry 1582 in the panel certificates modulo 79. -/
noncomputable def e79x1582 : Entry := ⟨((385,40,-1120),(-920,-665,-340),(640,-980,185)),2,0,47⟩
/-- Rotation entry 1583 in the panel certificates modulo 79. -/
noncomputable def e79x1583 : Entry := ⟨((620,-760,-665),(-665,280,-940),(-760,-865,280)),2,0,48⟩
/-- Rotation entry 1584 in the panel certificates modulo 79. -/
noncomputable def e79x1584 : Entry := ⟨((-505,-160,1060),(-640,-895,-440),(860,-760,295)),2,0,49⟩
/-- Rotation entry 1585 in the panel certificates modulo 79. -/
noncomputable def e79x1585 : Entry := ⟨((440,-640,895),(-295,860,760),(-1060,-505,160)),2,0,54⟩
/-- Rotation entry 1586 in the panel certificates modulo 79. -/
noncomputable def e79x1586 : Entry := ⟨((-160,-760,895),(-1060,-295,-440),(-505,860,640)),2,0,76⟩
/-- Rotation entry 1587 in the panel certificates modulo 79. -/
noncomputable def e79x1587 : Entry := ⟨((920,-385,640),(665,-40,-980),(340,1120,185)),2,0,79⟩
/-- Rotation entry 1588 in the panel certificates modulo 79. -/
noncomputable def e79x1588 : Entry := ⟨((510,-1035,-270),(-549,-510,918),(918,270,699)),0,2,12⟩
/-- Rotation entry 1589 in the panel certificates modulo 79. -/
noncomputable def e79x1589 : Entry := ⟨((1029,-450,-378),(-270,315,-1110),(522,1050,171)),0,2,26⟩
/-- Rotation entry 1590 in the panel certificates modulo 79. -/
noncomputable def e79x1590 : Entry := ⟨((402,-1035,-414),(-1035,-510,270),(414,-270,1077)),0,2,28⟩
/-- Rotation entry 1591 in the panel certificates modulo 79. -/
noncomputable def e79x1591 : Entry := ⟨((990,-315,570),(-651,-450,882),(-18,-1050,-549)),0,2,34⟩
/-- Rotation entry 1592 in the panel certificates modulo 79. -/
noncomputable def e79x1592 : Entry := ⟨((981,-570,-342),(-342,90,-1131),(570,1035,-90)),0,2,43⟩
/-- Rotation entry 1593 in the panel certificates modulo 79. -/
noncomputable def e79x1593 : Entry := ⟨((267,-990,-594),(-990,-510,405),(-594,405,-942)),0,2,46⟩
/-- Rotation entry 1594 in the panel certificates modulo 79. -/
noncomputable def e79x1594 : Entry := ⟨((1029,270,522),(-378,1110,171),(450,315,-1050)),0,2,52⟩
/-- Rotation entry 1595 in the panel certificates modulo 79. -/
noncomputable def e79x1595 : Entry := ⟨((990,165,-630),(-462,-630,-891),(459,-990,462)),0,2,70⟩
/-- Rotation entry 1596 in the panel certificates modulo 79. -/
noncomputable def e79x1596 : Entry := ⟨((776,260,-857),(500,815,700),(743,-820,424)),2,2,8⟩
/-- Rotation entry 1597 in the panel certificates modulo 79. -/
noncomputable def e79x1597 : Entry := ⟨((1110,270,315),(-90,1035,-570),(405,-510,-990)),0,0,11⟩
/-- Rotation entry 1598 in the panel certificates modulo 79. -/
noncomputable def e79x1598 : Entry := ⟨((-1035,-510,270),(-90,-405,-1110),(570,-990,315)),0,0,28⟩
/-- Rotation entry 1599 in the panel certificates modulo 79. -/
noncomputable def e79x1599 : Entry := ⟨((1035,-510,270),(90,-405,-1110),(-570,-990,315)),0,0,29⟩
/-- Rotation entry 1600 in the panel certificates modulo 79. -/
noncomputable def e79x1600 : Entry := ⟨((-630,-990,-165),(-990,645,-90),(-165,-90,1170)),0,0,60⟩
/-- Rotation entry 1601 in the panel certificates modulo 79. -/
noncomputable def e79x1601 : Entry := ⟨((630,-990,-165),(990,645,-90),(165,-90,1170)),0,0,61⟩
/-- Rotation entry 1602 in the panel certificates modulo 79. -/
noncomputable def e79x1602 : Entry := ⟨((815,-820,-260),(-860,-785,-220),(-20,340,-1135)),2,0,3⟩
/-- Rotation entry 1603 in the panel certificates modulo 79. -/
noncomputable def e79x1603 : Entry := ⟨((-665,-920,-340),(-980,640,185),(-40,-385,1120)),2,0,10⟩
/-- Rotation entry 1604 in the panel certificates modulo 79. -/
noncomputable def e79x1604 : Entry := ⟨((-440,-1025,-400),(-25,440,-1100),(1100,-400,-185)),2,0,25⟩
/-- Rotation entry 1605 in the panel certificates modulo 79. -/
noncomputable def e79x1605 : Entry := ⟨((-760,-895,160),(-860,640,-505),(295,-440,-1060)),2,0,65⟩
/-- Rotation entry 1606 in the panel certificates modulo 79. -/
noncomputable def e79x1606 : Entry := ⟨((260,-220,1135),(-820,785,340),(-815,-860,20)),2,0,73⟩
/-- Rotation entry 1607 in the panel certificates modulo 79. -/
noncomputable def e79x1607 : Entry := ⟨((-603,-990,246),(-846,645,522),(-570,90,-1035)),0,2,8⟩
/-- Rotation entry 1608 in the panel certificates modulo 79. -/
noncomputable def e79x1608 : Entry := ⟨((522,-270,-1029),(1050,315,450),(171,-1110,378)),0,2,51⟩
/-- Rotation entry 1609 in the panel certificates modulo 79. -/
noncomputable def e79x1609 : Entry := ⟨((27,-1110,-414),(-186,405,-1098),(-1170,-90,165)),0,2,79⟩
/-- Rotation entry 1610 in the panel certificates modulo 79. -/
noncomputable def e79x1610 : Entry := ⟨((895,-440,-640),(-584,-1025,-112),(512,-400,991)),2,2,52⟩
/-- Rotation entry 1611 in the panel certificates modulo 79. -/
noncomputable def e79x1611 : Entry := ⟨((1110,-90,405),(-315,570,990),(-270,-1035,510)),0,0,6⟩
/-- Rotation entry 1612 in the panel certificates modulo 79. -/
noncomputable def e79x1612 : Entry := ⟨((-450,-1050,-315),(-1050,315,450),(-315,450,-1050)),0,0,50⟩
/-- Rotation entry 1613 in the panel certificates modulo 79. -/
noncomputable def e79x1613 : Entry := ⟨((450,-1050,-315),(1050,315,450),(315,450,-1050)),0,0,51⟩
/-- Rotation entry 1614 in the panel certificates modulo 79. -/
noncomputable def e79x1614 : Entry := ⟨((220,-860,785),(1135,-20,-340),(260,815,820)),2,0,34⟩
/-- Rotation entry 1615 in the panel certificates modulo 79. -/
noncomputable def e79x1615 : Entry := ⟨((-700,-775,-560),(-935,700,200),(-200,-560,1025)),2,0,70⟩
/-- Rotation entry 1616 in the panel certificates modulo 79. -/
noncomputable def e79x1616 : Entry := ⟨((1002,-405,486),(405,1110,90),(-486,90,1077)),0,2,16⟩
/-- Rotation entry 1617 in the panel certificates modulo 79. -/
noncomputable def e79x1617 : Entry := ⟨((869,-790,-158),(-158,-395,1106),(790,790,395)),2,2,0⟩
/-- Rotation entry 1618 in the panel certificates modulo 79. -/
noncomputable def e79x1618 : Entry := ⟨((405,-990,510),(1110,315,-270),(-90,-570,-1035)),0,0,10⟩
/-- Rotation entry 1619 in the panel certificates modulo 79. -/
noncomputable def e79x1619 : Entry := ⟨((-990,-570,315),(-510,1035,270),(405,-90,1110)),0,0,12⟩
/-- Rotation entry 1620 in the panel certificates modulo 79. -/
noncomputable def e79x1620 : Entry := ⟨((510,-405,-990),(270,1110,-315),(1035,-90,570)),0,0,20⟩
/-- Rotation entry 1621 in the panel certificates modulo 79. -/
noncomputable def e79x1621 : Entry := ⟨((-990,-90,645),(-630,-165,-990),(165,-1170,90)),0,0,65⟩
/-- Rotation entry 1622 in the panel certificates modulo 79. -/
noncomputable def e79x1622 : Entry := ⟨((20,-340,1135),(-815,820,260),(860,785,220)),2,0,3⟩
/-- Rotation entry 1623 in the panel certificates modulo 79. -/
noncomputable def e79x1623 : Entry := ⟨((-545,-1040,-160),(-1040,505,260),(160,-260,1145)),2,0,11⟩
/-- Rotation entry 1624 in the panel certificates modulo 79. -/
noncomputable def e79x1624 : Entry := ⟨((-395,-1106,158),(790,-158,869),(-790,395,790)),2,6,0⟩
/-- Rotation entry 1625 in the panel certificates modulo 79. -/
noncomputable def e79x1625 : Entry := ⟨((395,-1106,158),(-790,-158,869),(790,395,790)),3,6,0⟩
/-- Rotation entry 1626 in the panel certificates modulo 79. -/
noncomputable def e79x1626 : Entry := ⟨((-1110,-90,405),(315,570,990),(270,-1035,510)),0,0,3⟩
/-- Rotation entry 1627 in the panel certificates modulo 79. -/
noncomputable def e79x1627 : Entry := ⟨((-450,-315,-1050),(-1050,450,315),(-315,-1050,450)),0,0,54⟩
/-- Rotation entry 1628 in the panel certificates modulo 79. -/
noncomputable def e79x1628 : Entry := ⟨((-90,-990,645),(1170,-165,-90),(165,630,990)),0,0,77⟩
/-- Rotation entry 1629 in the panel certificates modulo 79. -/
noncomputable def e79x1629 : Entry := ⟨((455,-940,-560),(-340,455,-1040),(1040,560,-95)),2,0,2⟩
/-- Rotation entry 1630 in the panel certificates modulo 79. -/
noncomputable def e79x1630 : Entry := ⟨((400,-185,1100),(440,1100,25),(1025,-400,-440)),2,0,7⟩
/-- Rotation entry 1631 in the panel certificates modulo 79. -/
noncomputable def e79x1631 : Entry := ⟨((-280,-940,-665),(865,280,-760),(760,-665,620)),2,0,35⟩
/-- Rotation entry 1632 in the panel certificates modulo 79. -/
noncomputable def e79x1632 : Entry := ⟨((-185,-1100,-400),(-400,440,-1025),(-1100,25,440)),2,0,38⟩
/-- Rotation entry 1633 in the panel certificates modulo 79. -/
noncomputable def e79x1633 : Entry := ⟨((-935,-440,-580),(-260,-680,935),(680,-865,-440)),2,0,43⟩
/-- Rotation entry 1634 in the panel certificates modulo 79. -/
noncomputable def e79x1634 : Entry := ⟨((400,-1100,185),(-1025,-440,-400),(440,-25,-1100)),2,0,44⟩
/-- Rotation entry 1635 in the panel certificates modulo 79. -/
noncomputable def e79x1635 : Entry := ⟨((-385,-40,1120),(-640,980,-185),(-920,-665,-340)),2,0,47⟩
/-- Rotation entry 1636 in the panel certificates modulo 79. -/
noncomputable def e79x1636 : Entry := ⟨((640,-440,-895),(505,1060,-160),(860,-295,760)),2,0,53⟩
/-- Rotation entry 1637 in the panel certificates modulo 79. -/
noncomputable def e79x1637 : Entry := ⟨((775,-560,-700),(560,1025,-200),(700,-200,935)),2,0,58⟩
/-- Rotation entry 1638 in the panel certificates modulo 79. -/
noncomputable def e79x1638 : Entry := ⟨((-665,-980,-40),(-920,640,-385),(340,-185,-1120)),2,0,63⟩
/-- Rotation entry 1639 in the panel certificates modulo 79. -/
noncomputable def e79x1639 : Entry := ⟨((935,-700,-200),(-200,-560,1025),(-700,-775,-560)),2,0,70⟩
/-- Rotation entry 1640 in the panel certificates modulo 79. -/
noncomputable def e79x1640 : Entry := ⟨((1060,-440,-295),(160,895,-760),(-505,-640,-860)),2,0,75⟩
/-- Rotation entry 1641 in the panel certificates modulo 79. -/
noncomputable def e79x1641 : Entry := ⟨((-405,-594,942),(-510,990,405),(990,267,594)),0,6,26⟩
/-- Rotation entry 1642 in the panel certificates modulo 79. -/
noncomputable def e79x1642 : Entry := ⟨((405,-594,942),(510,990,405),(-990,267,594)),0,6,31⟩
/-- Rotation entry 1643 in the panel certificates modulo 79. -/
noncomputable def e79x1643 : Entry := ⟨((645,-666,738),(-90,837,834),(990,510,-405)),0,6,46⟩
/-- Rotation entry 1644 in the panel certificates modulo 79. -/
noncomputable def e79x1644 : Entry := ⟨((-315,-1050,-450),(-990,18,651),(570,-549,882)),0,6,52⟩
/-- Rotation entry 1645 in the panel certificates modulo 79. -/
noncomputable def e79x1645 : Entry := ⟨((-790,-790,-395),(-395,-158,1106),(790,-869,158)),2,5,0⟩
/-- Rotation entry 1646 in the panel certificates modulo 79. -/
noncomputable def e79x1646 : Entry := ⟨((790,-790,-395),(395,-158,1106),(-790,-869,158)),3,5,0⟩
/-- Rotation entry 1647 in the panel certificates modulo 79. -/
noncomputable def e79x1647 : Entry := ⟨((-869,-790,-158),(158,-395,1106),(-790,790,395)),3,3,0⟩
/-- Rotation entry 1648 in the panel certificates modulo 79. -/
noncomputable def e79x1648 : Entry := ⟨((90,-990,645),(-1170,-165,-90),(-165,630,990)),0,0,80⟩
/-- Rotation entry 1649 in the panel certificates modulo 79. -/
noncomputable def e79x1649 : Entry := ⟨((-400,-185,1100),(-440,1100,25),(-1025,-400,-440)),3,0,2⟩
/-- Rotation entry 1650 in the panel certificates modulo 79. -/
noncomputable def e79x1650 : Entry := ⟨((-455,-940,-560),(340,455,-1040),(-1040,560,-95)),3,0,7⟩
/-- Rotation entry 1651 in the panel certificates modulo 79. -/
noncomputable def e79x1651 : Entry := ⟨((185,-1100,-400),(400,440,-1025),(1100,25,440)),3,0,35⟩
/-- Rotation entry 1652 in the panel certificates modulo 79. -/
noncomputable def e79x1652 : Entry := ⟨((280,-940,-665),(-865,280,-760),(-760,-665,620)),3,0,38⟩
/-- Rotation entry 1653 in the panel certificates modulo 79. -/
noncomputable def e79x1653 : Entry := ⟨((385,-40,1120),(640,980,-185),(920,-665,-340)),3,0,42⟩
/-- Rotation entry 1654 in the panel certificates modulo 79. -/
noncomputable def e79x1654 : Entry := ⟨((-400,-1100,185),(1025,-440,-400),(-440,-25,-1100)),3,0,45⟩
/-- Rotation entry 1655 in the panel certificates modulo 79. -/
noncomputable def e79x1655 : Entry := ⟨((935,-440,-580),(260,-680,935),(-680,-865,-440)),3,0,46⟩
/-- Rotation entry 1656 in the panel certificates modulo 79. -/
noncomputable def e79x1656 : Entry := ⟨((505,-160,1060),(640,-895,-440),(-860,-760,295)),3,0,52⟩
/-- Rotation entry 1657 in the panel certificates modulo 79. -/
noncomputable def e79x1657 : Entry := ⟨((-640,-440,-895),(-505,1060,-160),(-860,-295,760)),3,0,56⟩
/-- Rotation entry 1658 in the panel certificates modulo 79. -/
noncomputable def e79x1658 : Entry := ⟨((665,-980,-40),(920,640,-385),(-340,-185,-1120)),3,0,58⟩
/-- Rotation entry 1659 in the panel certificates modulo 79. -/
noncomputable def e79x1659 : Entry := ⟨((-775,-560,-700),(-560,1025,-200),(-700,-200,935)),3,0,63⟩
/-- Rotation entry 1660 in the panel certificates modulo 79. -/
noncomputable def e79x1660 : Entry := ⟨((-1060,-440,-295),(-160,895,-760),(505,-640,-860)),3,0,70⟩
/-- Rotation entry 1661 in the panel certificates modulo 79. -/
noncomputable def e79x1661 : Entry := ⟨((-935,-700,-200),(200,-560,1025),(700,-775,-560)),3,0,75⟩
/-- Rotation entry 1662 in the panel certificates modulo 79. -/
noncomputable def e79x1662 : Entry := ⟨((-645,-666,738),(90,837,834),(-990,510,-405)),0,6,43⟩
/-- Rotation entry 1663 in the panel certificates modulo 79. -/
noncomputable def e79x1663 : Entry := ⟨((315,-1050,-450),(990,18,651),(-570,-549,882)),0,6,49⟩
/-- Rotation entry 1664 in the panel certificates modulo 79. -/
noncomputable def e79x1664 : Entry := ⟨((-1106,-395,158),(-395,790,-790),(-158,790,869)),2,3,0⟩
/-- Rotation entry 1665 in the panel certificates modulo 79. -/
noncomputable def e79x1665 : Entry := ⟨((-510,-405,-990),(-270,1110,-315),(-1035,-90,570)),0,0,21⟩
/-- Rotation entry 1666 in the panel certificates modulo 79. -/
noncomputable def e79x1666 : Entry := ⟨((570,-990,-315),(-90,-405,1110),(-1035,-510,-270)),0,0,22⟩
/-- Rotation entry 1667 in the panel certificates modulo 79. -/
noncomputable def e79x1667 : Entry := ⟨((-405,-90,-1110),(990,-570,-315),(-510,-1035,270)),0,0,35⟩
/-- Rotation entry 1668 in the panel certificates modulo 79. -/
noncomputable def e79x1668 : Entry := ⟨((-990,-570,-315),(405,-90,-1110),(-510,1035,-270)),0,0,38⟩
/-- Rotation entry 1669 in the panel certificates modulo 79. -/
noncomputable def e79x1669 : Entry := ⟨((-1025,-400,-440),(400,185,-1100),(-440,1100,25)),3,0,2⟩
/-- Rotation entry 1670 in the panel certificates modulo 79. -/
noncomputable def e79x1670 : Entry := ⟨((-20,-340,1135),(815,820,260),(-860,785,220)),3,0,6⟩
/-- Rotation entry 1671 in the panel certificates modulo 79. -/
noncomputable def e79x1671 : Entry := ⟨((545,-1040,-160),(1040,505,260),(-160,-260,1145)),3,0,14⟩
/-- Rotation entry 1672 in the panel certificates modulo 79. -/
noncomputable def e79x1672 : Entry := ⟨((-220,-860,785),(-1135,-20,-340),(-260,815,820)),3,0,39⟩
/-- Rotation entry 1673 in the panel certificates modulo 79. -/
noncomputable def e79x1673 : Entry := ⟨((-385,40,-1120),(920,-665,-340),(-640,-980,185)),3,0,42⟩
/-- Rotation entry 1674 in the panel certificates modulo 79. -/
noncomputable def e79x1674 : Entry := ⟨((-440,-640,895),(295,860,760),(1060,-505,160)),3,0,55⟩
/-- Rotation entry 1675 in the panel certificates modulo 79. -/
noncomputable def e79x1675 : Entry := ⟨((700,-775,-560),(935,700,200),(200,-560,1025)),3,0,75⟩
/-- Rotation entry 1676 in the panel certificates modulo 79. -/
noncomputable def e79x1676 : Entry := ⟨((-1002,-405,486),(-405,1110,90),(486,90,1077)),0,3,9⟩
/-- Rotation entry 1677 in the panel certificates modulo 79. -/
noncomputable def e79x1677 : Entry := ⟨((-1029,-450,-378),(270,315,-1110),(-522,1050,171)),0,3,31⟩
/-- Rotation entry 1678 in the panel certificates modulo 79. -/
noncomputable def e79x1678 : Entry := ⟨((-267,-990,-594),(990,-510,405),(594,405,-942)),0,3,43⟩
/-- Rotation entry 1679 in the panel certificates modulo 79. -/
noncomputable def e79x1679 : Entry := ⟨((-981,-570,-342),(342,90,-1131),(-570,1035,-90)),0,3,46⟩
/-- Rotation entry 1680 in the panel certificates modulo 79. -/
noncomputable def e79x1680 : Entry := ⟨((-1110,270,315),(90,1035,-570),(-405,-510,-990)),0,0,14⟩
/-- Rotation entry 1681 in the panel certificates modulo 79. -/
noncomputable def e79x1681 : Entry := ⟨((-815,-820,-260),(860,-785,-220),(20,340,-1135)),3,0,6⟩
/-- Rotation entry 1682 in the panel certificates modulo 79. -/
noncomputable def e79x1682 : Entry := ⟨((665,-920,-340),(980,640,185),(40,-385,1120)),3,0,15⟩
/-- Rotation entry 1683 in the panel certificates modulo 79. -/
noncomputable def e79x1683 : Entry := ⟨((440,-1025,-400),(-25,-440,1100),(-1100,-400,-185)),3,0,32⟩
/-- Rotation entry 1684 in the panel certificates modulo 79. -/
noncomputable def e79x1684 : Entry := ⟨((760,-895,160),(860,640,-505),(-295,-440,-1060)),3,0,68⟩
/-- Rotation entry 1685 in the panel certificates modulo 79. -/
noncomputable def e79x1685 : Entry := ⟨((-260,-220,1135),(820,785,340),(815,-860,20)),3,0,72⟩
/-- Rotation entry 1686 in the panel certificates modulo 79. -/
noncomputable def e79x1686 : Entry := ⟨((-920,-385,640),(-665,-40,-980),(-340,1120,185)),3,0,78⟩
/-- Rotation entry 1687 in the panel certificates modulo 79. -/
noncomputable def e79x1687 : Entry := ⟨((-640,-185,980),(-385,1120,-40),(920,340,665)),3,0,5⟩
/-- Rotation entry 1688 in the panel certificates modulo 79. -/
noncomputable def e79x1688 : Entry := ⟨((603,-990,246),(846,645,522),(570,90,-1035)),0,3,1⟩
/-- Rotation entry 1689 in the panel certificates modulo 79. -/
noncomputable def e79x1689 : Entry := ⟨((-990,-315,570),(651,-450,882),(18,-1050,-549)),0,3,39⟩
/-- Rotation entry 1690 in the panel certificates modulo 79. -/
noncomputable def e79x1690 : Entry := ⟨((-522,-270,-1029),(-1050,315,450),(-171,-1110,378)),0,3,50⟩
/-- Rotation entry 1691 in the panel certificates modulo 79. -/
noncomputable def e79x1691 : Entry := ⟨((-990,165,-630),(462,-630,-891),(-459,-990,462)),0,3,75⟩
/-- Rotation entry 1692 in the panel certificates modulo 79. -/
noncomputable def e79x1692 : Entry := ⟨((-27,-1110,-414),(186,405,-1098),(1170,-90,165)),0,3,78⟩
/-- Rotation entry 1693 in the panel certificates modulo 79. -/
noncomputable def e79x1693 : Entry := ⟨((-895,-440,-640),(584,-1025,-112),(-512,-400,991)),3,3,49⟩
/-- Rotation entry 1694 in the panel certificates modulo 79. -/
noncomputable def e79x1694 : Entry := ⟨((-869,-158,-790),(158,1106,-395),(-790,395,790)),2,4,0⟩
/-- Rotation entry 1695 in the panel certificates modulo 79. -/
noncomputable def e79x1695 : Entry := ⟨((-1106,158,-395),(395,790,-790),(-158,869,790)),3,4,0⟩
/-- Rotation entry 1696 in the panel certificates modulo 79. -/
noncomputable def e79x1696 : Entry := ⟨((570,-990,315),(1035,510,-270),(-90,-405,-1110)),0,0,28⟩
/-- Rotation entry 1697 in the panel certificates modulo 79. -/
noncomputable def e79x1697 : Entry := ⟨((-570,-315,-990),(90,1110,-405),(1035,-270,-510)),0,0,32⟩
/-- Rotation entry 1698 in the panel certificates modulo 79. -/
noncomputable def e79x1698 : Entry := ⟨((-980,-640,-185),(665,-920,-340),(-40,385,-1120)),3,0,15⟩
/-- Rotation entry 1699 in the panel certificates modulo 79. -/
noncomputable def e79x1699 : Entry := ⟨((-620,-760,-665),(665,280,-940),(760,-865,280)),3,0,41⟩
/-- Rotation entry 1700 in the panel certificates modulo 79. -/
noncomputable def e79x1700 : Entry := ⟨((160,-760,895),(1060,-295,-440),(505,860,640)),3,0,69⟩
/-- Rotation entry 1701 in the panel certificates modulo 79. -/
noncomputable def e79x1701 : Entry := ⟨((-510,-1035,-270),(549,-510,918),(-918,270,699)),0,3,13⟩
/-- Rotation entry 1702 in the panel certificates modulo 79. -/
noncomputable def e79x1702 : Entry := ⟨((-402,-1035,-414),(1035,-510,270),(-414,-270,1077)),0,3,29⟩
/-- Rotation entry 1703 in the panel certificates modulo 79. -/
noncomputable def e79x1703 : Entry := ⟨((-1029,270,522),(378,1110,171),(-450,315,-1050)),0,3,49⟩
/-- Rotation entry 1704 in the panel certificates modulo 79. -/
noncomputable def e79x1704 : Entry := ⟨((-776,260,-857),(-500,815,700),(-743,-820,424)),3,3,1⟩
/-- Rotation entry 1705 in the panel certificates modulo 79. -/
noncomputable def e79x1705 : Entry := ⟨((-440,895,640),(295,760,-860),(-1060,-160,-505)),1,0,53⟩
/-- Rotation entry 1706 in the panel certificates modulo 79. -/
noncomputable def e79x1706 : Entry := ⟨((700,775,-560),(-200,-560,-1025),(935,-700,200)),1,0,73⟩
/-- Rotation entry 1707 in the panel certificates modulo 79. -/
noncomputable def e79x1707 : Entry := ⟨((980,640,185),(665,-920,-340),(-40,385,-1120)),3,0,15⟩
/-- Rotation entry 1708 in the panel certificates modulo 79. -/
noncomputable def e79x1708 : Entry := ⟨((1040,160,545),(260,-1145,-160),(-505,-260,1040)),3,0,17⟩
/-- Rotation entry 1709 in the panel certificates modulo 79. -/
noncomputable def e79x1709 : Entry := ⟨((-95,1040,-560),(-560,455,940),(1040,340,455)),3,0,23⟩
/-- Rotation entry 1710 in the panel certificates modulo 79. -/
noncomputable def e79x1710 : Entry := ⟨((-940,280,665),(-280,865,-760),(665,760,620)),3,0,29⟩
/-- Rotation entry 1711 in the panel certificates modulo 79. -/
noncomputable def e79x1711 : Entry := ⟨((760,665,-620),(-865,280,-760),(-280,940,665)),3,0,38⟩
/-- Rotation entry 1712 in the panel certificates modulo 79. -/
noncomputable def e79x1712 : Entry := ⟨((160,-505,1060),(-760,-860,-295),(895,-640,-440)),3,0,53⟩
/-- Rotation entry 1713 in the panel certificates modulo 79. -/
noncomputable def e79x1713 : Entry := ⟨((-200,935,700),(-560,-700,775),(-1025,200,-560)),3,0,67⟩
/-- Rotation entry 1714 in the panel certificates modulo 79. -/
noncomputable def e79x1714 : Entry := ⟨((920,385,-640),(-340,1120,185),(665,40,980)),3,0,78⟩
/-- Rotation entry 1715 in the panel certificates modulo 79. -/
noncomputable def e79x1715 : Entry := ⟨((-510,-270,1035),(1035,-414,402),(270,1077,414)),0,6,9⟩
/-- Rotation entry 1716 in the panel certificates modulo 79. -/
noncomputable def e79x1716 : Entry := ⟨((-405,942,594),(-510,405,-990),(-990,-594,267)),0,6,30⟩
/-- Rotation entry 1717 in the panel certificates modulo 79. -/
noncomputable def e79x1717 : Entry := ⟨((-90,1035,570),(645,522,-846),(990,-246,603)),0,6,37⟩
/-- Rotation entry 1718 in the panel certificates modulo 79. -/
noncomputable def e79x1718 : Entry := ⟨((-90,486,1077),(-1110,-405,90),(-405,1002,-486)),0,6,41⟩
/-- Rotation entry 1719 in the panel certificates modulo 79. -/
noncomputable def e79x1719 : Entry := ⟨((-645,738,666),(-990,-405,-510),(-90,-834,837)),0,6,42⟩
/-- Rotation entry 1720 in the panel certificates modulo 79. -/
noncomputable def e79x1720 : Entry := ⟨((990,459,-462),(165,-990,-630),(630,-462,891)),0,6,62⟩
/-- Rotation entry 1721 in the panel certificates modulo 79. -/
noncomputable def e79x1721 : Entry := ⟨((165,-630,990),(-990,462,459),(630,891,462)),0,6,63⟩
/-- Rotation entry 1722 in the panel certificates modulo 79. -/
noncomputable def e79x1722 : Entry := ⟨((990,165,630),(315,882,-726),(-570,774,693)),0,6,73⟩
/-- Rotation entry 1723 in the panel certificates modulo 79. -/
noncomputable def e79x1723 : Entry := ⟨((-1035,246,522),(90,-990,645),(570,603,846)),0,6,80⟩
/-- Rotation entry 1724 in the panel certificates modulo 79. -/
noncomputable def e79x1724 : Entry := ⟨((1050,450,315),(450,-315,-1050),(-315,1050,-450)),0,0,55⟩
/-- Rotation entry 1725 in the panel certificates modulo 79. -/
noncomputable def e79x1725 : Entry := ⟨((1040,545,-160),(-260,160,-1145),(-505,1040,260)),1,0,20⟩
/-- Rotation entry 1726 in the panel certificates modulo 79. -/
noncomputable def e79x1726 : Entry := ⟨((935,-580,440),(-260,-935,-680),(680,440,-865)),1,0,47⟩
/-- Rotation entry 1727 in the panel certificates modulo 79. -/
noncomputable def e79x1727 : Entry := ⟨((-860,505,640),(295,1060,-440),(760,160,895)),1,0,67⟩
/-- Rotation entry 1728 in the panel certificates modulo 79. -/
noncomputable def e79x1728 : Entry := ⟨((560,-95,1040),(455,-1040,-340),(-940,-560,455)),3,0,13⟩
/-- Rotation entry 1729 in the panel certificates modulo 79. -/
noncomputable def e79x1729 : Entry := ⟨((1040,340,455),(560,-455,-940),(95,-1040,560)),3,0,23⟩
/-- Rotation entry 1730 in the panel certificates modulo 79. -/
noncomputable def e79x1730 : Entry := ⟨((-25,-440,1100),(440,-1025,-400),(1100,400,185)),3,0,32⟩
/-- Rotation entry 1731 in the panel certificates modulo 79. -/
noncomputable def e79x1731 : Entry := ⟨((-160,-545,1040),(-260,1040,505),(1145,160,260)),3,0,47⟩
/-- Rotation entry 1732 in the panel certificates modulo 79. -/
noncomputable def e79x1732 : Entry := ⟨((1105,260,340),(340,-1105,-260),(-260,-340,1105)),3,0,54⟩
/-- Rotation entry 1733 in the panel certificates modulo 79. -/
noncomputable def e79x1733 : Entry := ⟨((510,1035,270),(1035,-402,-414),(270,-414,1077)),0,6,13⟩
/-- Rotation entry 1734 in the panel certificates modulo 79. -/
noncomputable def e79x1734 : Entry := ⟨((-90,-570,1035),(-990,603,246),(645,846,522)),0,6,40⟩
/-- Rotation entry 1735 in the panel certificates modulo 79. -/
noncomputable def e79x1735 : Entry := ⟨((-270,522,1029),(-315,-1050,450),(-1110,171,-378)),0,6,54⟩
/-- Rotation entry 1736 in the panel certificates modulo 79. -/
noncomputable def e79x1736 : Entry := ⟨((-165,1170,90),(-90,78,-1179),(-1170,-171,78)),0,6,64⟩
/-- Rotation entry 1737 in the panel certificates modulo 79. -/
noncomputable def e79x1737 : Entry := ⟨((-440,895,640),(1025,584,-112),(400,-512,991)),1,6,53⟩
/-- Rotation entry 1738 in the panel certificates modulo 79. -/
noncomputable def e79x1738 : Entry := ⟨((40,1120,385),(980,185,-640),(665,-340,920)),1,0,11⟩
/-- Rotation entry 1739 in the panel certificates modulo 79. -/
noncomputable def e79x1739 : Entry := ⟨((-90,990,645),(1170,165,-90),(-165,630,-990)),0,0,63⟩
/-- Rotation entry 1740 in the panel certificates modulo 79. -/
noncomputable def e79x1740 : Entry := ⟨((200,-700,935),(1025,560,200),(-560,775,700)),1,0,65⟩
/-- Rotation entry 1741 in the panel certificates modulo 79. -/
noncomputable def e79x1741 : Entry := ⟨((-940,280,665),(-665,-760,-620),(280,-865,760)),3,0,29⟩
/-- Rotation entry 1742 in the panel certificates modulo 79. -/
noncomputable def e79x1742 : Entry := ⟨((405,834,738),(-510,837,-666),(-990,-90,645)),0,6,65⟩
/-- Rotation entry 1743 in the panel certificates modulo 79. -/
noncomputable def e79x1743 : Entry := ⟨((1035,522,-246),(90,-645,-990),(570,-846,603)),0,6,78⟩
/-- Rotation entry 1744 in the panel certificates modulo 79. -/
noncomputable def e79x1744 : Entry := ⟨((260,935,680),(-680,-440,865),(-935,580,-440)),1,0,47⟩
/-- Rotation entry 1745 in the panel certificates modulo 79. -/
noncomputable def e79x1745 : Entry := ⟨((-220,785,860),(-1135,-340,20),(260,-820,815)),1,0,35⟩
/-- Rotation entry 1746 in the panel certificates modulo 79. -/
noncomputable def e79x1746 : Entry := ⟨((790,-395,790),(869,158,-790),(158,1106,395)),1,4,0⟩
/-- Rotation entry 1747 in the panel certificates modulo 79. -/
noncomputable def e79x1747 : Entry := ⟨((-790,-790,395),(-790,869,158),(395,158,1106)),1,6,0⟩
/-- Rotation entry 1748 in the panel certificates modulo 79. -/
noncomputable def e79x1748 : Entry := ⟨((869,158,790),(790,-395,-790),(158,1106,-395)),2,4,0⟩
/-- Rotation entry 1749 in the panel certificates modulo 79. -/
noncomputable def e79x1749 : Entry := ⟨((1100,25,440),(-400,-440,1025),(-185,1100,400)),3,0,35⟩
/-- Rotation entry 1750 in the panel certificates modulo 79. -/
noncomputable def e79x1750 : Entry := ⟨((-385,640,920),(40,980,-665),(1120,185,340)),3,0,74⟩
/-- Rotation entry 1751 in the panel certificates modulo 79. -/
noncomputable def e79x1751 : Entry := ⟨((-315,570,990),(-882,-774,165),(-726,693,-630)),0,4,6⟩
/-- Rotation entry 1752 in the panel certificates modulo 79. -/
noncomputable def e79x1752 : Entry := ⟨((-1110,-270,315),(378,-1029,450),(171,522,1050)),0,4,37⟩
/-- Rotation entry 1753 in the panel certificates modulo 79. -/
noncomputable def e79x1753 : Entry := ⟨((-405,90,1110),(-1002,486,-405),(-486,-1077,-90)),0,4,38⟩
/-- Rotation entry 1754 in the panel certificates modulo 79. -/
noncomputable def e79x1754 : Entry := ⟨((-267,-594,990),(-594,942,405),(990,405,510)),0,4,42⟩
/-- Rotation entry 1755 in the panel certificates modulo 79. -/
noncomputable def e79x1755 : Entry := ⟨((-171,78,1170),(78,-1179,90),(-1170,-90,-165)),0,4,62⟩
/-- Rotation entry 1756 in the panel certificates modulo 79. -/
noncomputable def e79x1756 : Entry := ⟨((990,570,315),(630,-693,-726),(165,-774,882)),0,6,38⟩
/-- Rotation entry 1757 in the panel certificates modulo 79. -/
noncomputable def e79x1757 : Entry := ⟨((980,-665,-40),(-532,-824,665),(401,532,980)),3,4,65⟩
/-- Rotation entry 1758 in the panel certificates modulo 79. -/
noncomputable def e79x1758 : Entry := ⟨((1035,270,510),(414,-1077,-270),(-402,-414,1035)),0,4,25⟩
/-- Rotation entry 1759 in the panel certificates modulo 79. -/
noncomputable def e79x1759 : Entry := ⟨((90,-1110,405),(1170,27,-186),(165,414,1098)),0,6,25⟩
/-- Rotation entry 1760 in the panel certificates modulo 79. -/
noncomputable def e79x1760 : Entry := ⟨((-340,1120,185),(337,284,-1100),(1084,263,400)),3,4,78⟩
/-- Rotation entry 1761 in the panel certificates modulo 79. -/
noncomputable def e79x1761 : Entry := ⟨((-510,1035,270),(-1035,-402,-414),(-270,-414,1077)),0,6,12⟩
/-- Rotation entry 1762 in the panel certificates modulo 79. -/
noncomputable def e79x1762 : Entry := ⟨((-857,-424,700),(-260,-820,-815),(776,-743,500)),3,4,12⟩
/-- Rotation entry 1763 in the panel certificates modulo 79. -/
noncomputable def e79x1763 : Entry := ⟨((440,865,680),(580,440,-935),(935,-680,260)),3,0,11⟩
/-- Rotation entry 1764 in the panel certificates modulo 79. -/
noncomputable def e79x1764 : Entry := ⟨((-185,980,640),(-340,-665,920),(1120,-40,385)),3,0,21⟩
/-- Rotation entry 1765 in the panel certificates modulo 79. -/
noncomputable def e79x1765 : Entry := ⟨((-980,665,40),(-640,-920,-385),(-185,-340,1120)),3,0,65⟩
/-- Rotation entry 1766 in the panel certificates modulo 79. -/
noncomputable def e79x1766 : Entry := ⟨((645,90,990),(-666,-837,510),(-738,834,405)),0,4,72⟩
/-- Rotation entry 1767 in the panel certificates modulo 79. -/
noncomputable def e79x1767 : Entry := ⟨((990,570,315),(-630,693,726),(165,-774,882)),0,6,38⟩
/-- Rotation entry 1768 in the panel certificates modulo 79. -/
noncomputable def e79x1768 : Entry := ⟨((315,-882,726),(-570,-774,-693),(990,-165,-630)),0,6,72⟩
/-- Rotation entry 1769 in the panel certificates modulo 79. -/
noncomputable def e79x1769 : Entry := ⟨((-869,158,790),(-790,-395,-790),(-158,1106,-395)),3,1,0⟩
/-- Rotation entry 1770 in the panel certificates modulo 79. -/
noncomputable def e79x1770 : Entry := ⟨((-790,-395,790),(-869,158,-790),(-158,1106,395)),4,1,0⟩
/-- Rotation entry 1771 in the panel certificates modulo 79. -/
noncomputable def e79x1771 : Entry := ⟨((1040,95,560),(-340,1040,455),(-455,-560,940)),1,0,3⟩
/-- Rotation entry 1772 in the panel certificates modulo 79. -/
noncomputable def e79x1772 : Entry := ⟨((-500,175,1060),(-815,700,-500),(700,940,175)),1,0,14⟩
/-- Rotation entry 1773 in the panel certificates modulo 79. -/
noncomputable def e79x1773 : Entry := ⟨((175,-500,1060),(940,700,175),(700,-815,-500)),1,0,21⟩
/-- Rotation entry 1774 in the panel certificates modulo 79. -/
noncomputable def e79x1774 : Entry := ⟨((160,1060,505),(895,-440,640),(-760,-295,860)),1,0,54⟩
/-- Rotation entry 1775 in the panel certificates modulo 79. -/
noncomputable def e79x1775 : Entry := ⟨((980,-40,665),(-640,-385,920),(-185,1120,340)),1,0,66⟩
/-- Rotation entry 1776 in the panel certificates modulo 79. -/
noncomputable def e79x1776 : Entry := ⟨((160,895,760),(505,640,-860),(1060,-440,295)),1,0,72⟩
/-- Rotation entry 1777 in the panel certificates modulo 79. -/
noncomputable def e79x1777 : Entry := ⟨((220,-260,1135),(860,815,20),(785,-820,-340)),1,0,78⟩
/-- Rotation entry 1778 in the panel certificates modulo 79. -/
noncomputable def e79x1778 : Entry := ⟨((-440,865,680),(-580,440,-935),(-935,-680,260)),2,0,14⟩
/-- Rotation entry 1779 in the panel certificates modulo 79. -/
noncomputable def e79x1779 : Entry := ⟨((-700,-175,940),(-815,-500,-700),(500,-1060,175)),2,0,15⟩
/-- Rotation entry 1780 in the panel certificates modulo 79. -/
noncomputable def e79x1780 : Entry := ⟨((-1040,160,545),(-260,-1145,-160),(505,-260,1040)),2,0,24⟩
/-- Rotation entry 1781 in the panel certificates modulo 79. -/
noncomputable def e79x1781 : Entry := ⟨((25,-440,1100),(-440,-1025,-400),(-1100,400,185)),2,0,25⟩
/-- Rotation entry 1782 in the panel certificates modulo 79. -/
noncomputable def e79x1782 : Entry := ⟨((-340,20,1135),(-820,815,-260),(785,860,220)),2,0,32⟩
/-- Rotation entry 1783 in the panel certificates modulo 79. -/
noncomputable def e79x1783 : Entry := ⟨((-1100,25,440),(400,-440,1025),(185,1100,400)),2,0,38⟩
/-- Rotation entry 1784 in the panel certificates modulo 79. -/
noncomputable def e79x1784 : Entry := ⟨((-560,-200,1025),(-775,-700,-560),(700,-935,200)),2,0,78⟩
/-- Rotation entry 1785 in the panel certificates modulo 79. -/
noncomputable def e79x1785 : Entry := ⟨((-175,1060,500),(-700,-500,815),(940,-175,700)),3,0,24⟩
/-- Rotation entry 1786 in the panel certificates modulo 79. -/
noncomputable def e79x1786 : Entry := ⟨((340,20,1135),(820,815,-260),(-785,860,220)),3,0,25⟩
/-- Rotation entry 1787 in the panel certificates modulo 79. -/
noncomputable def e79x1787 : Entry := ⟨((-1040,95,560),(340,1040,455),(455,-560,940)),4,0,6⟩
/-- Rotation entry 1788 in the panel certificates modulo 79. -/
noncomputable def e79x1788 : Entry := ⟨((500,175,1060),(815,700,-500),(-700,940,175)),4,0,11⟩
/-- Rotation entry 1789 in the panel certificates modulo 79. -/
noncomputable def e79x1789 : Entry := ⟨((-40,1120,385),(-980,185,-640),(-665,-340,920)),4,0,14⟩
/-- Rotation entry 1790 in the panel certificates modulo 79. -/
noncomputable def e79x1790 : Entry := ⟨((-935,260,680),(-580,-935,-440),(440,-680,865)),4,0,15⟩
/-- Rotation entry 1791 in the panel certificates modulo 79. -/
noncomputable def e79x1791 : Entry := ⟨((-175,-500,1060),(-940,700,175),(-700,-815,-500)),4,0,20⟩
/-- Rotation entry 1792 in the panel certificates modulo 79. -/
noncomputable def e79x1792 : Entry := ⟨((220,785,860),(1135,-340,20),(-260,-820,815)),4,0,38⟩
/-- Rotation entry 1793 in the panel certificates modulo 79. -/
noncomputable def e79x1793 : Entry := ⟨((500,-815,700),(175,-700,-940),(1060,500,-175)),4,0,47⟩
/-- Rotation entry 1794 in the panel certificates modulo 79. -/
noncomputable def e79x1794 : Entry := ⟨((860,505,640),(-295,1060,-440),(-760,160,895)),4,0,66⟩
/-- Rotation entry 1795 in the panel certificates modulo 79. -/
noncomputable def e79x1795 : Entry := ⟨((-980,-40,665),(640,-385,920),(185,1120,340)),4,0,67⟩
/-- Rotation entry 1796 in the panel certificates modulo 79. -/
noncomputable def e79x1796 : Entry := ⟨((-160,895,760),(-505,640,-860),(-1060,-440,295)),4,0,73⟩
/-- Rotation entry 1797 in the panel certificates modulo 79. -/
noncomputable def e79x1797 : Entry := ⟨((-895,160,760),(-440,-1060,-295),(640,-505,860)),4,0,78⟩
/-- Rotation entry 1798 in the panel certificates modulo 79. -/
noncomputable def e79x1798 : Entry := ⟨((315,570,990),(882,-774,165),(726,693,-630)),0,1,3⟩
/-- Rotation entry 1799 in the panel certificates modulo 79. -/
noncomputable def e79x1799 : Entry := ⟨((-1077,414,270),(-270,-1035,510),(414,402,1035)),0,1,6⟩
/-- Rotation entry 1800 in the panel certificates modulo 79. -/
noncomputable def e79x1800 : Entry := ⟨((-405,510,990),(-834,-837,90),(738,-666,645)),0,1,11⟩
/-- Rotation entry 1801 in the panel certificates modulo 79. -/
noncomputable def e79x1801 : Entry := ⟨((-1035,570,90),(-522,-846,-645),(-246,-603,990)),0,1,17⟩
/-- Rotation entry 1802 in the panel certificates modulo 79. -/
noncomputable def e79x1802 : Entry := ⟨((213,1134,-270),(-1134,138,-315),(-270,315,1110)),0,1,24⟩
/-- Rotation entry 1803 in the panel certificates modulo 79. -/
noncomputable def e79x1803 : Entry := ⟨((-570,315,990),(-774,-882,-165),(693,-726,630)),0,1,25⟩
/-- Rotation entry 1804 in the panel certificates modulo 79. -/
noncomputable def e79x1804 : Entry := ⟨((-1035,270,510),(-414,-1077,-270),(402,-414,1035)),0,1,32⟩
/-- Rotation entry 1805 in the panel certificates modulo 79. -/
noncomputable def e79x1805 : Entry := ⟨((405,90,1110),(1002,486,-405),(486,-1077,-90)),0,1,35⟩
/-- Rotation entry 1806 in the panel certificates modulo 79. -/
noncomputable def e79x1806 : Entry := ⟨((-18,-549,1050),(651,-882,-450),(-990,-570,-315)),0,1,38⟩
/-- Rotation entry 1807 in the panel certificates modulo 79. -/
noncomputable def e79x1807 : Entry := ⟨((981,-342,570),(570,-90,-1035),(-342,-1131,-90)),0,1,42⟩
/-- Rotation entry 1808 in the panel certificates modulo 79. -/
noncomputable def e79x1808 : Entry := ⟨((594,942,405),(-267,594,-990),(990,-405,-510)),0,1,47⟩
/-- Rotation entry 1809 in the panel certificates modulo 79. -/
noncomputable def e79x1809 : Entry := ⟨((549,882,570),(1050,-450,-315),(-18,651,-990)),0,1,54⟩
/-- Rotation entry 1810 in the panel certificates modulo 79. -/
noncomputable def e79x1810 : Entry := ⟨((-462,459,990),(-891,462,-630),(-630,-990,165)),0,1,66⟩
/-- Rotation entry 1811 in the panel certificates modulo 79. -/
noncomputable def e79x1811 : Entry := ⟨((1179,-78,90),(90,1170,-165),(-78,171,1170)),0,1,72⟩
/-- Rotation entry 1812 in the panel certificates modulo 79. -/
noncomputable def e79x1812 : Entry := ⟨((1077,414,270),(270,-1035,510),(-414,402,1035)),0,4,3⟩
/-- Rotation entry 1813 in the panel certificates modulo 79. -/
noncomputable def e79x1813 : Entry := ⟨((405,510,990),(834,-837,90),(-738,-666,645)),0,4,14⟩
/-- Rotation entry 1814 in the panel certificates modulo 79. -/
noncomputable def e79x1814 : Entry := ⟨((-1131,-342,90),(-342,981,-570),(-90,570,1035)),0,4,15⟩
/-- Rotation entry 1815 in the panel certificates modulo 79. -/
noncomputable def e79x1815 : Entry := ⟨((-213,1134,-270),(1134,138,-315),(270,315,1110)),0,4,17⟩
/-- Rotation entry 1816 in the panel certificates modulo 79. -/
noncomputable def e79x1816 : Entry := ⟨((570,315,990),(774,-882,-165),(-693,-726,630)),0,4,32⟩
/-- Rotation entry 1817 in the panel certificates modulo 79. -/
noncomputable def e79x1817 : Entry := ⟨((18,-549,1050),(-651,-882,-450),(990,-570,-315)),0,4,35⟩
/-- Rotation entry 1818 in the panel certificates modulo 79. -/
noncomputable def e79x1818 : Entry := ⟨((171,-378,1110),(-522,-1029,-270),(-1050,450,315)),0,4,54⟩
/-- Rotation entry 1819 in the panel certificates modulo 79. -/
noncomputable def e79x1819 : Entry := ⟨((462,459,990),(891,462,-630),(630,-990,165)),0,4,67⟩
/-- Rotation entry 1820 in the panel certificates modulo 79. -/
noncomputable def e79x1820 : Entry := ⟨((440,895,640),(-295,760,-860),(1060,-160,-505)),4,0,56⟩
/-- Rotation entry 1821 in the panel certificates modulo 79. -/
noncomputable def e79x1821 : Entry := ⟨((645,738,666),(990,-405,-510),(90,-834,837)),0,6,47⟩
/-- Rotation entry 1822 in the panel certificates modulo 79. -/
noncomputable def e79x1822 : Entry := ⟨((90,990,645),(-1170,165,-90),(165,630,-990)),0,0,58⟩
/-- Rotation entry 1823 in the panel certificates modulo 79. -/
noncomputable def e79x1823 : Entry := ⟨((-1040,545,-160),(260,160,-1145),(505,1040,260)),4,0,21⟩
/-- Rotation entry 1824 in the panel certificates modulo 79. -/
noncomputable def e79x1824 : Entry := ⟨((-260,935,680),(680,-440,865),(935,580,-440)),4,0,42⟩
/-- Rotation entry 1825 in the panel certificates modulo 79. -/
noncomputable def e79x1825 : Entry := ⟨((-1050,450,315),(-450,-315,-1050),(315,1050,-450)),0,0,54⟩
/-- Rotation entry 1826 in the panel certificates modulo 79. -/
noncomputable def e79x1826 : Entry := ⟨((-200,-700,935),(-1025,560,200),(560,775,700)),4,0,68⟩
/-- Rotation entry 1827 in the panel certificates modulo 79. -/
noncomputable def e79x1827 : Entry := ⟨((270,522,1029),(315,-1050,450),(1110,171,-378)),0,6,55⟩
/-- Rotation entry 1828 in the panel certificates modulo 79. -/
noncomputable def e79x1828 : Entry := ⟨((-990,165,630),(-315,882,-726),(570,774,693)),0,6,72⟩
/-- Rotation entry 1829 in the panel certificates modulo 79. -/
noncomputable def e79x1829 : Entry := ⟨((-980,640,185),(-665,-920,-340),(40,385,-1120)),2,0,10⟩
/-- Rotation entry 1830 in the panel certificates modulo 79. -/
noncomputable def e79x1830 : Entry := ⟨((940,280,665),(665,-760,-620),(-280,-865,760)),2,0,28⟩
/-- Rotation entry 1831 in the panel certificates modulo 79. -/
noncomputable def e79x1831 : Entry := ⟨((-760,665,-620),(865,280,-760),(280,940,665)),2,0,35⟩
/-- Rotation entry 1832 in the panel certificates modulo 79. -/
noncomputable def e79x1832 : Entry := ⟨((160,-545,1040),(260,1040,505),(-1145,160,260)),2,0,42⟩
/-- Rotation entry 1833 in the panel certificates modulo 79. -/
noncomputable def e79x1833 : Entry := ⟨((-1105,260,340),(-340,-1105,-260),(260,-340,1105)),2,0,55⟩
/-- Rotation entry 1834 in the panel certificates modulo 79. -/
noncomputable def e79x1834 : Entry := ⟨((200,935,700),(560,-700,775),(1025,200,-560)),2,0,66⟩
/-- Rotation entry 1835 in the panel certificates modulo 79. -/
noncomputable def e79x1835 : Entry := ⟨((-935,-580,440),(260,-935,-680),(-680,440,-865)),4,0,42⟩
/-- Rotation entry 1836 in the panel certificates modulo 79. -/
noncomputable def e79x1836 : Entry := ⟨((90,1035,570),(-645,522,-846),(-990,-246,603)),0,6,36⟩
/-- Rotation entry 1837 in the panel certificates modulo 79. -/
noncomputable def e79x1837 : Entry := ⟨((-990,459,-462),(-165,-990,-630),(-630,-462,891)),0,6,59⟩
/-- Rotation entry 1838 in the panel certificates modulo 79. -/
noncomputable def e79x1838 : Entry := ⟨((-405,834,738),(510,837,-666),(990,-90,645)),0,6,68⟩
/-- Rotation entry 1839 in the panel certificates modulo 79. -/
noncomputable def e79x1839 : Entry := ⟨((-1035,522,-246),(-90,-645,-990),(-570,-846,603)),0,6,79⟩
/-- Rotation entry 1840 in the panel certificates modulo 79. -/
noncomputable def e79x1840 : Entry := ⟨((935,260,680),(580,-935,-440),(-440,-680,865)),1,0,10⟩
/-- Rotation entry 1841 in the panel certificates modulo 79. -/
noncomputable def e79x1841 : Entry := ⟨((-500,-815,700),(-175,-700,-940),(-1060,500,-175)),1,0,42⟩
/-- Rotation entry 1842 in the panel certificates modulo 79. -/
noncomputable def e79x1842 : Entry := ⟨((895,160,760),(440,-1060,-295),(-640,-505,860)),1,0,79⟩
/-- Rotation entry 1843 in the panel certificates modulo 79. -/
noncomputable def e79x1843 : Entry := ⟨((175,1060,500),(700,-500,815),(-940,-175,700)),2,0,17⟩
/-- Rotation entry 1844 in the panel certificates modulo 79. -/
noncomputable def e79x1844 : Entry := ⟨((700,-175,940),(815,-500,-700),(-500,-1060,175)),3,0,10⟩
/-- Rotation entry 1845 in the panel certificates modulo 79. -/
noncomputable def e79x1845 : Entry := ⟨((560,-200,1025),(775,-700,-560),(-700,-935,200)),3,0,79⟩
/-- Rotation entry 1846 in the panel certificates modulo 79. -/
noncomputable def e79x1846 : Entry := ⟨((-160,1060,505),(-895,-440,640),(760,-295,860)),4,0,55⟩
/-- Rotation entry 1847 in the panel certificates modulo 79. -/
noncomputable def e79x1847 : Entry := ⟨((-220,-260,1135),(-860,815,20),(-785,-820,-340)),4,0,79⟩
/-- Rotation entry 1848 in the panel certificates modulo 79. -/
noncomputable def e79x1848 : Entry := ⟨((1131,-342,90),(342,981,-570),(90,570,1035)),0,1,10⟩
/-- Rotation entry 1849 in the panel certificates modulo 79. -/
noncomputable def e79x1849 : Entry := ⟨((267,-594,990),(594,942,405),(-990,405,510)),0,1,47⟩
/-- Rotation entry 1850 in the panel certificates modulo 79. -/
noncomputable def e79x1850 : Entry := ⟨((-171,-378,1110),(522,-1029,-270),(1050,450,315)),0,1,55⟩
/-- Rotation entry 1851 in the panel certificates modulo 79. -/
noncomputable def e79x1851 : Entry := ⟨((1035,570,90),(522,-846,-645),(246,-603,990)),0,4,24⟩
/-- Rotation entry 1852 in the panel certificates modulo 79. -/
noncomputable def e79x1852 : Entry := ⟨((-594,942,405),(267,594,-990),(-990,-405,-510)),0,4,42⟩
/-- Rotation entry 1853 in the panel certificates modulo 79. -/
noncomputable def e79x1853 : Entry := ⟨((-981,-342,570),(-570,-90,-1035),(342,-1131,-90)),0,4,47⟩
/-- Rotation entry 1854 in the panel certificates modulo 79. -/
noncomputable def e79x1854 : Entry := ⟨((-549,882,570),(-1050,-450,-315),(18,651,-990)),0,4,55⟩
/-- Rotation entry 1855 in the panel certificates modulo 79. -/
noncomputable def e79x1855 : Entry := ⟨((790,-790,395),(790,869,158),(-395,158,1106)),4,6,0⟩
/-- Rotation entry 1856 in the panel certificates modulo 79. -/
noncomputable def e79x1856 : Entry := ⟨((185,980,640),(340,-665,920),(-1120,-40,385)),2,0,20⟩
/-- Rotation entry 1857 in the panel certificates modulo 79. -/
noncomputable def e79x1857 : Entry := ⟨((980,665,40),(640,-920,-385),(185,-340,1120)),2,0,68⟩
/-- Rotation entry 1858 in the panel certificates modulo 79. -/
noncomputable def e79x1858 : Entry := ⟨((1110,-270,315),(-378,-1029,450),(-171,522,1050)),0,1,36⟩
/-- Rotation entry 1859 in the panel certificates modulo 79. -/
noncomputable def e79x1859 : Entry := ⟨((-90,-1110,405),(-1170,27,-186),(-165,414,1098)),0,6,32⟩
/-- Rotation entry 1860 in the panel certificates modulo 79. -/
noncomputable def e79x1860 : Entry := ⟨((-990,570,315),(630,693,726),(-165,-774,882)),0,6,35⟩
/-- Rotation entry 1861 in the panel certificates modulo 79. -/
noncomputable def e79x1861 : Entry := ⟨((-315,-882,726),(570,-774,-693),(-990,-165,-630)),0,6,73⟩
/-- Rotation entry 1862 in the panel certificates modulo 79. -/
noncomputable def e79x1862 : Entry := ⟨((-990,570,315),(-630,-693,-726),(-165,-774,882)),0,6,35⟩
/-- Rotation entry 1863 in the panel certificates modulo 79. -/
noncomputable def e79x1863 : Entry := ⟨((857,-424,700),(260,-820,-815),(-776,-743,500)),2,1,13⟩
/-- Rotation entry 1864 in the panel certificates modulo 79. -/
noncomputable def e79x1864 : Entry := ⟨((-980,-665,-40),(532,-824,665),(-401,532,980)),2,1,68⟩
/-- Rotation entry 1865 in the panel certificates modulo 79. -/
noncomputable def e79x1865 : Entry := ⟨((340,1120,185),(-337,284,-1100),(-1084,263,400)),2,1,79⟩
/-- Rotation entry 1866 in the panel certificates modulo 79. -/
noncomputable def e79x1866 : Entry := ⟨((385,640,920),(-40,980,-665),(-1120,185,340)),2,0,71⟩
/-- Rotation entry 1867 in the panel certificates modulo 79. -/
noncomputable def e79x1867 : Entry := ⟨((-920,385,-640),(340,1120,185),(-665,40,980)),2,0,79⟩
/-- Rotation entry 1868 in the panel certificates modulo 79. -/
noncomputable def e79x1868 : Entry := ⟨((171,78,1170),(-78,-1179,90),(1170,-90,-165)),0,1,59⟩
/-- Rotation entry 1869 in the panel certificates modulo 79. -/
noncomputable def e79x1869 : Entry := ⟨((95,1040,-560),(560,455,940),(-1040,340,455)),2,0,18⟩
/-- Rotation entry 1870 in the panel certificates modulo 79. -/
noncomputable def e79x1870 : Entry := ⟨((940,280,665),(280,865,-760),(-665,760,620)),2,0,28⟩
/-- Rotation entry 1871 in the panel certificates modulo 79. -/
noncomputable def e79x1871 : Entry := ⟨((-160,-505,1060),(760,-860,-295),(-895,-640,-440)),2,0,56⟩
/-- Rotation entry 1872 in the panel certificates modulo 79. -/
noncomputable def e79x1872 : Entry := ⟨((-700,775,-560),(200,-560,-1025),(-935,-700,200)),4,0,72⟩
/-- Rotation entry 1873 in the panel certificates modulo 79. -/
noncomputable def e79x1873 : Entry := ⟨((510,-270,1035),(-1035,-414,402),(-270,1077,414)),0,6,16⟩
/-- Rotation entry 1874 in the panel certificates modulo 79. -/
noncomputable def e79x1874 : Entry := ⟨((405,942,594),(510,405,-990),(990,-594,267)),0,6,27⟩
/-- Rotation entry 1875 in the panel certificates modulo 79. -/
noncomputable def e79x1875 : Entry := ⟨((90,486,1077),(1110,-405,90),(405,1002,-486)),0,6,48⟩
/-- Rotation entry 1876 in the panel certificates modulo 79. -/
noncomputable def e79x1876 : Entry := ⟨((-165,-630,990),(990,462,459),(-630,891,462)),0,6,58⟩
/-- Rotation entry 1877 in the panel certificates modulo 79. -/
noncomputable def e79x1877 : Entry := ⟨((1035,246,522),(-90,-990,645),(-570,603,846)),0,6,77⟩
/-- Rotation entry 1878 in the panel certificates modulo 79. -/
noncomputable def e79x1878 : Entry := ⟨((-560,-95,1040),(-455,-1040,-340),(940,-560,455)),2,0,12⟩
/-- Rotation entry 1879 in the panel certificates modulo 79. -/
noncomputable def e79x1879 : Entry := ⟨((-1040,340,455),(-560,-455,-940),(-95,-1040,560)),2,0,18⟩
/-- Rotation entry 1880 in the panel certificates modulo 79. -/
noncomputable def e79x1880 : Entry := ⟨((90,-570,1035),(990,603,246),(-645,846,522)),0,6,33⟩
/-- Rotation entry 1881 in the panel certificates modulo 79. -/
noncomputable def e79x1881 : Entry := ⟨((165,1170,90),(90,78,-1179),(1170,-171,78)),0,6,57⟩
/-- Rotation entry 1882 in the panel certificates modulo 79. -/
noncomputable def e79x1882 : Entry := ⟨((440,895,640),(-1025,584,-112),(-400,-512,991)),4,6,56⟩
/-- Rotation entry 1883 in the panel certificates modulo 79. -/
noncomputable def e79x1883 : Entry := ⟨((1106,158,-395),(395,-790,790),(158,869,790)),2,1,0⟩
/-- Rotation entry 1884 in the panel certificates modulo 79. -/
noncomputable def e79x1884 : Entry := ⟨((1106,-395,158),(-395,-790,790),(158,790,869)),3,2,0⟩
/-- Rotation entry 1885 in the panel certificates modulo 79. -/
noncomputable def e79x1885 : Entry := ⟨((-405,510,-990),(-1110,-270,315),(90,-1035,-570)),0,0,37⟩
/-- Rotation entry 1886 in the panel certificates modulo 79. -/
noncomputable def e79x1886 : Entry := ⟨((620,-665,-760),(-665,-940,280),(-760,280,-865)),3,0,3⟩
/-- Rotation entry 1887 in the panel certificates modulo 79. -/
noncomputable def e79x1887 : Entry := ⟨((385,-1120,40),(-920,-340,-665),(640,185,-980)),3,0,5⟩
/-- Rotation entry 1888 in the panel certificates modulo 79. -/
noncomputable def e79x1888 : Entry := ⟨((980,-185,-640),(-665,-340,-920),(40,-1120,385)),3,0,36⟩
/-- Rotation entry 1889 in the panel certificates modulo 79. -/
noncomputable def e79x1889 : Entry := ⟨((640,980,-185),(385,-40,1120),(-920,665,340)),3,0,42⟩
/-- Rotation entry 1890 in the panel certificates modulo 79. -/
noncomputable def e79x1890 : Entry := ⟨((1025,-440,-400),(-400,-1100,185),(440,25,1100)),3,0,45⟩
/-- Rotation entry 1891 in the panel certificates modulo 79. -/
noncomputable def e79x1891 : Entry := ⟨((440,895,-640),(-295,760,860),(-1060,160,-505)),3,0,50⟩
/-- Rotation entry 1892 in the panel certificates modulo 79. -/
noncomputable def e79x1892 : Entry := ⟨((-505,1060,-160),(-640,-440,-895),(860,295,-760)),3,0,56⟩
/-- Rotation entry 1893 in the panel certificates modulo 79. -/
noncomputable def e79x1893 : Entry := ⟨((-160,895,-760),(-1060,-440,-295),(-505,640,860)),3,0,70⟩
/-- Rotation entry 1894 in the panel certificates modulo 79. -/
noncomputable def e79x1894 : Entry := ⟨((267,-594,-990),(-990,405,-510),(-594,-942,405)),0,1,1⟩
/-- Rotation entry 1895 in the panel certificates modulo 79. -/
noncomputable def e79x1895 : Entry := ⟨((981,-342,-570),(-342,-1131,90),(570,-90,1035)),0,1,8⟩
/-- Rotation entry 1896 in the panel certificates modulo 79. -/
noncomputable def e79x1896 : Entry := ⟨((-18,-549,-1050),(-990,-570,315),(-651,882,-450)),0,1,12⟩
/-- Rotation entry 1897 in the panel certificates modulo 79. -/
noncomputable def e79x1897 : Entry := ⟨((402,-414,-1035),(-1035,270,-510),(414,1077,-270)),0,1,18⟩
/-- Rotation entry 1898 in the panel certificates modulo 79. -/
noncomputable def e79x1898 : Entry := ⟨((1029,-378,-450),(-270,-1110,315),(522,171,1050)),0,1,20⟩
/-- Rotation entry 1899 in the panel certificates modulo 79. -/
noncomputable def e79x1899 : Entry := ⟨((510,-270,-1035),(-549,918,-510),(918,699,270)),0,1,34⟩
/-- Rotation entry 1900 in the panel certificates modulo 79. -/
noncomputable def e79x1900 : Entry := ⟨((1029,522,270),(-378,171,1110),(450,-1050,315)),0,1,53⟩
/-- Rotation entry 1901 in the panel certificates modulo 79. -/
noncomputable def e79x1901 : Entry := ⟨((776,-857,260),(500,700,815),(743,424,-820)),3,1,43⟩
/-- Rotation entry 1902 in the panel certificates modulo 79. -/
noncomputable def e79x1902 : Entry := ⟨((-1035,270,-510),(-90,-1110,-405),(570,315,-990)),0,0,18⟩
/-- Rotation entry 1903 in the panel certificates modulo 79. -/
noncomputable def e79x1903 : Entry := ⟨((1035,270,-510),(90,-1110,-405),(-570,315,-990)),0,0,23⟩
/-- Rotation entry 1904 in the panel certificates modulo 79. -/
noncomputable def e79x1904 : Entry := ⟨((-630,-165,-990),(-990,-90,645),(-165,1170,-90)),0,0,65⟩
/-- Rotation entry 1905 in the panel certificates modulo 79. -/
noncomputable def e79x1905 : Entry := ⟨((630,-165,-990),(990,-90,645),(165,1170,-90)),0,0,68⟩
/-- Rotation entry 1906 in the panel certificates modulo 79. -/
noncomputable def e79x1906 : Entry := ⟨((-440,-400,-1025),(-25,-1100,440),(1100,-185,-400)),3,0,22⟩
/-- Rotation entry 1907 in the panel certificates modulo 79. -/
noncomputable def e79x1907 : Entry := ⟨((-665,-340,-920),(-980,185,640),(-40,1120,-385)),3,0,36⟩
/-- Rotation entry 1908 in the panel certificates modulo 79. -/
noncomputable def e79x1908 : Entry := ⟨((815,-260,-820),(-860,-220,-785),(-20,-1135,340)),3,0,48⟩
/-- Rotation entry 1909 in the panel certificates modulo 79. -/
noncomputable def e79x1909 : Entry := ⟨((-760,160,-895),(-860,-505,640),(295,-1060,-440)),3,0,60⟩
/-- Rotation entry 1910 in the panel certificates modulo 79. -/
noncomputable def e79x1910 : Entry := ⟨((260,1135,-220),(-820,340,785),(-815,20,-860)),3,0,71⟩
/-- Rotation entry 1911 in the panel certificates modulo 79. -/
noncomputable def e79x1911 : Entry := ⟨((-603,246,-990),(-846,522,645),(-570,-1035,90)),0,1,43⟩
/-- Rotation entry 1912 in the panel certificates modulo 79. -/
noncomputable def e79x1912 : Entry := ⟨((522,-1029,-270),(1050,450,315),(171,378,-1110)),0,1,55⟩
/-- Rotation entry 1913 in the panel certificates modulo 79. -/
noncomputable def e79x1913 : Entry := ⟨((27,-414,-1110),(-186,-1098,405),(-1170,165,-90)),0,1,58⟩
/-- Rotation entry 1914 in the panel certificates modulo 79. -/
noncomputable def e79x1914 : Entry := ⟨((895,-640,-440),(-584,-112,-1025),(512,991,-400)),3,1,53⟩
/-- Rotation entry 1915 in the panel certificates modulo 79. -/
noncomputable def e79x1915 : Entry := ⟨((1110,405,-90),(-315,990,570),(-270,510,-1035)),0,0,41⟩
/-- Rotation entry 1916 in the panel certificates modulo 79. -/
noncomputable def e79x1916 : Entry := ⟨((220,785,-860),(1135,-340,-20),(260,820,815)),3,0,12⟩
/-- Rotation entry 1917 in the panel certificates modulo 79. -/
noncomputable def e79x1917 : Entry := ⟨((-700,-560,-775),(-935,200,700),(-200,1025,-560)),3,0,76⟩
/-- Rotation entry 1918 in the panel certificates modulo 79. -/
noncomputable def e79x1918 : Entry := ⟨((1002,486,-405),(405,90,1110),(-486,1077,90)),0,1,35⟩
/-- Rotation entry 1919 in the panel certificates modulo 79. -/
noncomputable def e79x1919 : Entry := ⟨((510,-990,-405),(270,-315,1110),(1035,570,-90)),0,0,26⟩
/-- Rotation entry 1920 in the panel certificates modulo 79. -/
noncomputable def e79x1920 : Entry := ⟨((405,510,-990),(1110,-270,315),(-90,-1035,-570)),0,0,36⟩
/-- Rotation entry 1921 in the panel certificates modulo 79. -/
noncomputable def e79x1921 : Entry := ⟨((20,1135,-340),(-815,260,820),(860,220,785)),3,0,48⟩
/-- Rotation entry 1922 in the panel certificates modulo 79. -/
noncomputable def e79x1922 : Entry := ⟨((395,158,-1106),(-790,869,-158),(790,790,395)),2,5,0⟩
/-- Rotation entry 1923 in the panel certificates modulo 79. -/
noncomputable def e79x1923 : Entry := ⟨((-1110,405,-90),(315,990,570),(270,510,-1035)),0,0,48⟩
/-- Rotation entry 1924 in the panel certificates modulo 79. -/
noncomputable def e79x1924 : Entry := ⟨((400,185,-1100),(-1025,-400,-440),(440,-1100,-25)),3,0,2⟩
/-- Rotation entry 1925 in the panel certificates modulo 79. -/
noncomputable def e79x1925 : Entry := ⟨((-935,-580,-440),(-260,935,-680),(680,-440,-865)),3,0,8⟩
/-- Rotation entry 1926 in the panel certificates modulo 79. -/
noncomputable def e79x1926 : Entry := ⟨((-185,-400,-1100),(-400,-1025,440),(-1100,440,25)),3,0,9⟩
/-- Rotation entry 1927 in the panel certificates modulo 79. -/
noncomputable def e79x1927 : Entry := ⟨((-280,-665,-940),(865,-760,280),(760,620,-665)),3,0,16⟩
/-- Rotation entry 1928 in the panel certificates modulo 79. -/
noncomputable def e79x1928 : Entry := ⟨((455,-560,-940),(-340,-1040,455),(1040,-95,560)),3,0,44⟩
/-- Rotation entry 1929 in the panel certificates modulo 79. -/
noncomputable def e79x1929 : Entry := ⟨((400,1100,-185),(440,25,1100),(1025,-440,-400)),3,0,45⟩
/-- Rotation entry 1930 in the panel certificates modulo 79. -/
noncomputable def e79x1930 : Entry := ⟨((640,-895,-440),(505,-160,1060),(860,760,-295)),3,0,52⟩
/-- Rotation entry 1931 in the panel certificates modulo 79. -/
noncomputable def e79x1931 : Entry := ⟨((1060,-295,-440),(160,-760,895),(-505,-860,-640)),3,0,69⟩
/-- Rotation entry 1932 in the panel certificates modulo 79. -/
noncomputable def e79x1932 : Entry := ⟨((935,-200,-700),(-200,1025,-560),(-700,-560,-775)),3,0,76⟩
/-- Rotation entry 1933 in the panel certificates modulo 79. -/
noncomputable def e79x1933 : Entry := ⟨((-665,-40,-980),(-920,-385,640),(340,-1120,-185)),3,0,78⟩
/-- Rotation entry 1934 in the panel certificates modulo 79. -/
noncomputable def e79x1934 : Entry := ⟨((775,-700,-560),(560,-200,1025),(700,935,-200)),3,0,79⟩
/-- Rotation entry 1935 in the panel certificates modulo 79. -/
noncomputable def e79x1935 : Entry := ⟨((645,738,-666),(-90,834,837),(990,-405,510)),0,5,1⟩
/-- Rotation entry 1936 in the panel certificates modulo 79. -/
noncomputable def e79x1936 : Entry := ⟨((-405,942,-594),(-510,405,990),(990,594,267)),0,5,20⟩
/-- Rotation entry 1937 in the panel certificates modulo 79. -/
noncomputable def e79x1937 : Entry := ⟨((405,942,-594),(510,405,990),(-990,594,267)),0,5,21⟩
/-- Rotation entry 1938 in the panel certificates modulo 79. -/
noncomputable def e79x1938 : Entry := ⟨((-315,-450,-1050),(-990,651,18),(570,882,-549)),0,5,53⟩
/-- Rotation entry 1939 in the panel certificates modulo 79. -/
noncomputable def e79x1939 : Entry := ⟨((-395,158,-1106),(790,869,-158),(-790,790,395)),3,5,0⟩
/-- Rotation entry 1940 in the panel certificates modulo 79. -/
noncomputable def e79x1940 : Entry := ⟨((790,-395,-790),(395,1106,-158),(-790,158,-869)),2,6,0⟩
/-- Rotation entry 1941 in the panel certificates modulo 79. -/
noncomputable def e79x1941 : Entry := ⟨((-790,-395,-790),(-395,1106,-158),(790,158,-869)),3,6,0⟩
/-- Rotation entry 1942 in the panel certificates modulo 79. -/
noncomputable def e79x1942 : Entry := ⟨((935,-580,-440),(260,935,-680),(-680,-440,-865)),2,0,1⟩
/-- Rotation entry 1943 in the panel certificates modulo 79. -/
noncomputable def e79x1943 : Entry := ⟨((-400,185,-1100),(1025,-400,-440),(-440,-1100,-25)),2,0,7⟩
/-- Rotation entry 1944 in the panel certificates modulo 79. -/
noncomputable def e79x1944 : Entry := ⟨((280,-665,-940),(-865,-760,280),(-760,620,-665)),2,0,9⟩
/-- Rotation entry 1945 in the panel certificates modulo 79. -/
noncomputable def e79x1945 : Entry := ⟨((185,-400,-1100),(400,-1025,440),(1100,440,25)),2,0,16⟩
/-- Rotation entry 1946 in the panel certificates modulo 79. -/
noncomputable def e79x1946 : Entry := ⟨((-400,1100,-185),(-440,25,1100),(-1025,-440,-400)),2,0,44⟩
/-- Rotation entry 1947 in the panel certificates modulo 79. -/
noncomputable def e79x1947 : Entry := ⟨((-455,-560,-940),(340,-1040,455),(-1040,-95,560)),2,0,45⟩
/-- Rotation entry 1948 in the panel certificates modulo 79. -/
noncomputable def e79x1948 : Entry := ⟨((-640,-895,-440),(-505,-160,1060),(-860,760,-295)),2,0,49⟩
/-- Rotation entry 1949 in the panel certificates modulo 79. -/
noncomputable def e79x1949 : Entry := ⟨((505,1060,-160),(640,-440,-895),(-860,295,-760)),2,0,53⟩
/-- Rotation entry 1950 in the panel certificates modulo 79. -/
noncomputable def e79x1950 : Entry := ⟨((-935,-200,-700),(200,1025,-560),(700,-560,-775)),2,0,69⟩
/-- Rotation entry 1951 in the panel certificates modulo 79. -/
noncomputable def e79x1951 : Entry := ⟨((-1060,-295,-440),(-160,-760,895),(505,-860,-640)),2,0,76⟩
/-- Rotation entry 1952 in the panel certificates modulo 79. -/
noncomputable def e79x1952 : Entry := ⟨((-775,-700,-560),(-560,-200,1025),(-700,935,-200)),2,0,78⟩
/-- Rotation entry 1953 in the panel certificates modulo 79. -/
noncomputable def e79x1953 : Entry := ⟨((665,-40,-980),(920,-385,640),(-340,-1120,-185)),2,0,79⟩
/-- Rotation entry 1954 in the panel certificates modulo 79. -/
noncomputable def e79x1954 : Entry := ⟨((-645,738,-666),(90,834,837),(-990,-405,510)),0,5,8⟩
/-- Rotation entry 1955 in the panel certificates modulo 79. -/
noncomputable def e79x1955 : Entry := ⟨((315,-450,-1050),(990,651,18),(-570,882,-549)),0,5,56⟩
/-- Rotation entry 1956 in the panel certificates modulo 79. -/
noncomputable def e79x1956 : Entry := ⟨((-1106,158,-395),(-395,-790,790),(-158,869,790)),3,4,0⟩
/-- Rotation entry 1957 in the panel certificates modulo 79. -/
noncomputable def e79x1957 : Entry := ⟨((-510,-990,-405),(-270,-315,1110),(-1035,570,-90)),0,0,31⟩
/-- Rotation entry 1958 in the panel certificates modulo 79. -/
noncomputable def e79x1958 : Entry := ⟨((-385,-1120,40),(920,-340,-665),(-640,185,-980)),2,0,4⟩
/-- Rotation entry 1959 in the panel certificates modulo 79. -/
noncomputable def e79x1959 : Entry := ⟨((-220,785,-860),(-1135,-340,-20),(-260,820,815)),2,0,13⟩
/-- Rotation entry 1960 in the panel certificates modulo 79. -/
noncomputable def e79x1960 : Entry := ⟨((-20,1135,-340),(815,260,820),(-860,220,785)),2,0,41⟩
/-- Rotation entry 1961 in the panel certificates modulo 79. -/
noncomputable def e79x1961 : Entry := ⟨((-1025,-440,-400),(400,-1100,185),(-440,25,1100)),2,0,44⟩
/-- Rotation entry 1962 in the panel certificates modulo 79. -/
noncomputable def e79x1962 : Entry := ⟨((-440,895,-640),(295,760,860),(1060,160,-505)),2,0,51⟩
/-- Rotation entry 1963 in the panel certificates modulo 79. -/
noncomputable def e79x1963 : Entry := ⟨((700,-560,-775),(935,200,700),(200,1025,-560)),2,0,69⟩
/-- Rotation entry 1964 in the panel certificates modulo 79. -/
noncomputable def e79x1964 : Entry := ⟨((-981,-342,-570),(342,-1131,90),(-570,-90,1035)),0,4,1⟩
/-- Rotation entry 1965 in the panel certificates modulo 79. -/
noncomputable def e79x1965 : Entry := ⟨((-267,-594,-990),(990,405,-510),(594,-942,405)),0,4,8⟩
/-- Rotation entry 1966 in the panel certificates modulo 79. -/
noncomputable def e79x1966 : Entry := ⟨((-1029,-378,-450),(270,-1110,315),(-522,171,1050)),0,4,21⟩
/-- Rotation entry 1967 in the panel certificates modulo 79. -/
noncomputable def e79x1967 : Entry := ⟨((-1002,486,-405),(-405,90,1110),(486,1077,90)),0,4,38⟩
/-- Rotation entry 1968 in the panel certificates modulo 79. -/
noncomputable def e79x1968 : Entry := ⟨((440,-400,-1025),(-25,1100,-440),(-1100,-185,-400)),2,0,19⟩
/-- Rotation entry 1969 in the panel certificates modulo 79. -/
noncomputable def e79x1969 : Entry := ⟨((665,-340,-920),(980,185,640),(40,1120,-385)),2,0,37⟩
/-- Rotation entry 1970 in the panel certificates modulo 79. -/
noncomputable def e79x1970 : Entry := ⟨((-815,-260,-820),(860,-220,-785),(20,-1135,340)),2,0,41⟩
/-- Rotation entry 1971 in the panel certificates modulo 79. -/
noncomputable def e79x1971 : Entry := ⟨((760,160,-895),(860,-505,640),(-295,-1060,-440)),2,0,61⟩
/-- Rotation entry 1972 in the panel certificates modulo 79. -/
noncomputable def e79x1972 : Entry := ⟨((-260,1135,-220),(820,340,785),(815,20,-860)),2,0,74⟩
/-- Rotation entry 1973 in the panel certificates modulo 79. -/
noncomputable def e79x1973 : Entry := ⟨((-640,980,-185),(-385,-40,1120),(920,665,340)),2,0,47⟩
/-- Rotation entry 1974 in the panel certificates modulo 79. -/
noncomputable def e79x1974 : Entry := ⟨((18,-549,-1050),(990,-570,315),(651,882,-450)),0,4,13⟩
/-- Rotation entry 1975 in the panel certificates modulo 79. -/
noncomputable def e79x1975 : Entry := ⟨((603,246,-990),(846,522,645),(570,-1035,90)),0,4,46⟩
/-- Rotation entry 1976 in the panel certificates modulo 79. -/
noncomputable def e79x1976 : Entry := ⟨((-522,-1029,-270),(-1050,450,315),(-171,378,-1110)),0,4,54⟩
/-- Rotation entry 1977 in the panel certificates modulo 79. -/
noncomputable def e79x1977 : Entry := ⟨((-27,-414,-1110),(186,-1098,405),(1170,165,-90)),0,4,63⟩
/-- Rotation entry 1978 in the panel certificates modulo 79. -/
noncomputable def e79x1978 : Entry := ⟨((462,-891,-630),(-990,-630,165),(-459,462,-990)),0,4,69⟩
/-- Rotation entry 1979 in the panel certificates modulo 79. -/
noncomputable def e79x1979 : Entry := ⟨((-895,-640,-440),(584,-112,-1025),(-512,991,-400)),2,4,56⟩
/-- Rotation entry 1980 in the panel certificates modulo 79. -/
noncomputable def e79x1980 : Entry := ⟨((-1106,-395,158),(395,-790,790),(-158,790,869)),2,3,0⟩
/-- Rotation entry 1981 in the panel certificates modulo 79. -/
noncomputable def e79x1981 : Entry := ⟨((-620,-665,-760),(665,-940,280),(760,280,-865)),2,0,6⟩
/-- Rotation entry 1982 in the panel certificates modulo 79. -/
noncomputable def e79x1982 : Entry := ⟨((-980,-185,-640),(665,-340,-920),(-40,-1120,385)),2,0,37⟩
/-- Rotation entry 1983 in the panel certificates modulo 79. -/
noncomputable def e79x1983 : Entry := ⟨((160,895,-760),(1060,-440,-295),(505,640,860)),2,0,75⟩
/-- Rotation entry 1984 in the panel certificates modulo 79. -/
noncomputable def e79x1984 : Entry := ⟨((-402,-414,-1035),(1035,270,-510),(-414,1077,-270)),0,4,23⟩
/-- Rotation entry 1985 in the panel certificates modulo 79. -/
noncomputable def e79x1985 : Entry := ⟨((-510,-270,-1035),(549,918,-510),(-918,699,270)),0,4,39⟩
/-- Rotation entry 1986 in the panel certificates modulo 79. -/
noncomputable def e79x1986 : Entry := ⟨((-1029,522,270),(378,171,1110),(-450,-1050,315)),0,4,56⟩
/-- Rotation entry 1987 in the panel certificates modulo 79. -/
noncomputable def e79x1987 : Entry := ⟨((-776,-857,260),(-500,700,815),(-743,424,-820)),2,4,46⟩
/-- Rotation entry 1988 in the panel certificates modulo 79. -/
noncomputable def e79x1988 : Entry := ⟨((790,-158,869),(-395,-1106,158),(790,-395,-790)),2,6,0⟩
/-- Rotation entry 1989 in the panel certificates modulo 79. -/
noncomputable def e79x1989 : Entry := ⟨((790,869,-158),(-395,158,-1106),(790,-790,-395)),3,5,0⟩
/-- Rotation entry 1990 in the panel certificates modulo 79. -/
noncomputable def e79x1990 : Entry := ⟨((865,-280,-760),(-280,940,-665),(760,665,620)),4,0,12⟩
/-- Rotation entry 1991 in the panel certificates modulo 79. -/
noncomputable def e79x1991 : Entry := ⟨((665,340,-920),(40,-1120,-385),(980,-185,640)),4,0,14⟩
/-- Rotation entry 1992 in the panel certificates modulo 79. -/
noncomputable def e79x1992 : Entry := ⟨((865,680,440),(-680,260,935),(440,-935,580)),4,0,17⟩
/-- Rotation entry 1993 in the panel certificates modulo 79. -/
noncomputable def e79x1993 : Entry := ⟨((865,440,680),(-680,935,260),(440,580,-935)),4,0,30⟩
/-- Rotation entry 1994 in the panel certificates modulo 79. -/
noncomputable def e79x1994 : Entry := ⟨((665,-920,340),(40,-385,-1120),(980,640,-185)),4,0,33⟩
/-- Rotation entry 1995 in the panel certificates modulo 79. -/
noncomputable def e79x1995 : Entry := ⟨((865,-760,-280),(-280,-665,940),(760,620,665)),4,0,34⟩
/-- Rotation entry 1996 in the panel certificates modulo 79. -/
noncomputable def e79x1996 : Entry := ⟨((505,-1060,-160),(-640,-440,895),(860,295,760)),4,0,50⟩
/-- Rotation entry 1997 in the panel certificates modulo 79. -/
noncomputable def e79x1997 : Entry := ⟨((895,-640,440),(-760,-860,295),(160,-505,-1060)),4,0,51⟩
/-- Rotation entry 1998 in the panel certificates modulo 79. -/
noncomputable def e79x1998 : Entry := ⟨((505,-160,-1060),(-640,895,-440),(860,760,295)),4,0,54⟩
/-- Rotation entry 1999 in the panel certificates modulo 79. -/
noncomputable def e79x1999 : Entry := ⟨((895,440,-640),(-760,295,-860),(160,-1060,-505)),4,0,55⟩
/-- Rotation entry 2000 in the panel certificates modulo 79. -/
noncomputable def e79x2000 : Entry := ⟨((340,-1120,185),(-665,-40,980),(920,385,640)),4,0,59⟩
/-- Rotation entry 2001 in the panel certificates modulo 79. -/
noncomputable def e79x2001 : Entry := ⟨((820,-340,785),(-815,20,860),(-260,-1135,-220)),4,0,69⟩
/-- Rotation entry 2002 in the panel certificates modulo 79. -/
noncomputable def e79x2002 : Entry := ⟨((200,-560,-1025),(-935,-700,200),(700,-775,560)),4,0,72⟩
/-- Rotation entry 2003 in the panel certificates modulo 79. -/
noncomputable def e79x2003 : Entry := ⟨((200,-1025,-560),(-935,200,-700),(700,560,-775)),4,0,74⟩
/-- Rotation entry 2004 in the panel certificates modulo 79. -/
noncomputable def e79x2004 : Entry := ⟨((820,785,-340),(-815,860,20),(-260,-220,-1135)),4,0,75⟩
/-- Rotation entry 2005 in the panel certificates modulo 79. -/
noncomputable def e79x2005 : Entry := ⟨((340,185,-1120),(-665,980,-40),(920,640,385)),4,0,77⟩
/-- Rotation entry 2006 in the panel certificates modulo 79. -/
noncomputable def e79x2006 : Entry := ⟨((918,549,-510),(-699,918,-270),(-270,-510,-1035)),0,1,2⟩
/-- Rotation entry 2007 in the panel certificates modulo 79. -/
noncomputable def e79x2007 : Entry := ⟨((1035,-270,510),(-414,-1077,270),(-402,414,1035)),0,1,18⟩
/-- Rotation entry 2008 in the panel certificates modulo 79. -/
noncomputable def e79x2008 : Entry := ⟨((666,738,-645),(-837,834,90),(510,405,990)),0,1,21⟩
/-- Rotation entry 2009 in the panel certificates modulo 79. -/
noncomputable def e79x2009 : Entry := ⟨((882,651,450),(-570,990,-315),(549,-18,-1050)),0,1,28⟩
/-- Rotation entry 2010 in the panel certificates modulo 79. -/
noncomputable def e79x2010 : Entry := ⟨((486,-1002,405),(-90,405,1110),(1077,486,-90)),0,1,29⟩
/-- Rotation entry 2011 in the panel certificates modulo 79. -/
noncomputable def e79x2011 : Entry := ⟨((522,846,-645),(-246,-603,-990),(1035,-570,90)),0,1,31⟩
/-- Rotation entry 2012 in the panel certificates modulo 79. -/
noncomputable def e79x2012 : Entry := ⟨((1077,-414,270),(-414,-402,1035),(270,1035,510)),0,1,44⟩
/-- Rotation entry 2013 in the panel certificates modulo 79. -/
noncomputable def e79x2013 : Entry := ⟨((891,-462,-630),(-462,459,-990),(-630,-990,-165)),0,1,60⟩
/-- Rotation entry 2014 in the panel certificates modulo 79. -/
noncomputable def e79x2014 : Entry := ⟨((630,165,990),(-693,-774,570),(726,-882,-315)),0,1,65⟩
/-- Rotation entry 2015 in the panel certificates modulo 79. -/
noncomputable def e79x2015 : Entry := ⟨((837,666,-510),(-834,738,-405),(90,645,990)),0,1,79⟩
/-- Rotation entry 2016 in the panel certificates modulo 79. -/
noncomputable def e79x2016 : Entry := ⟨((1077,270,-414),(-414,1035,-402),(270,510,1035)),0,2,2⟩
/-- Rotation entry 2017 in the panel certificates modulo 79. -/
noncomputable def e79x2017 : Entry := ⟨((882,450,651),(-570,-315,990),(549,-1050,-18)),0,2,18⟩
/-- Rotation entry 2018 in the panel certificates modulo 79. -/
noncomputable def e79x2018 : Entry := ⟨((522,-645,846),(-246,-990,-603),(1035,90,-570)),0,2,21⟩
/-- Rotation entry 2019 in the panel certificates modulo 79. -/
noncomputable def e79x2019 : Entry := ⟨((486,405,-1002),(-90,1110,405),(1077,-90,486)),0,2,23⟩
/-- Rotation entry 2020 in the panel certificates modulo 79. -/
noncomputable def e79x2020 : Entry := ⟨((1035,510,-270),(-414,270,-1077),(-402,1035,414)),0,2,28⟩
/-- Rotation entry 2021 in the panel certificates modulo 79. -/
noncomputable def e79x2021 : Entry := ⟨((666,-645,738),(-837,90,834),(510,990,405)),0,2,31⟩
/-- Rotation entry 2022 in the panel certificates modulo 79. -/
noncomputable def e79x2022 : Entry := ⟨((918,-510,549),(-699,-270,918),(-270,-1035,-510)),0,2,44⟩
/-- Rotation entry 2023 in the panel certificates modulo 79. -/
noncomputable def e79x2023 : Entry := ⟨((837,-510,666),(-834,-405,738),(90,990,645)),0,2,58⟩
/-- Rotation entry 2024 in the panel certificates modulo 79. -/
noncomputable def e79x2024 : Entry := ⟨((630,990,165),(-693,570,-774),(726,-315,-882)),0,2,60⟩
/-- Rotation entry 2025 in the panel certificates modulo 79. -/
noncomputable def e79x2025 : Entry := ⟨((891,-630,-462),(-462,-990,459),(-630,-165,-990)),0,2,65⟩
/-- Rotation entry 2026 in the panel certificates modulo 79. -/
noncomputable def e79x2026 : Entry := ⟨((837,-90,834),(-510,-990,405),(666,-645,-738)),0,3,17⟩
/-- Rotation entry 2027 in the panel certificates modulo 79. -/
noncomputable def e79x2027 : Entry := ⟨((1134,315,138),(-270,1110,-315),(-213,270,1134)),0,3,21⟩
/-- Rotation entry 2028 in the panel certificates modulo 79. -/
noncomputable def e79x2028 : Entry := ⟨((1134,-315,138),(-213,-270,1134),(-270,-1110,-315)),0,3,30⟩
/-- Rotation entry 2029 in the panel certificates modulo 79. -/
noncomputable def e79x2029 : Entry := ⟨((270,315,-1110),(-1029,-450,-378),(522,-1050,-171)),0,3,31⟩
/-- Rotation entry 2030 in the panel certificates modulo 79. -/
noncomputable def e79x2030 : Entry := ⟨((834,90,-837),(405,990,510),(738,-645,666)),0,3,33⟩
/-- Rotation entry 2031 in the panel certificates modulo 79. -/
noncomputable def e79x2031 : Entry := ⟨((486,-90,1077),(405,1110,-90),(1002,-405,-486)),0,3,34⟩
/-- Rotation entry 2032 in the panel certificates modulo 79. -/
noncomputable def e79x2032 : Entry := ⟨((549,-570,-882),(-1050,-315,-450),(18,-990,651)),0,3,51⟩
/-- Rotation entry 2033 in the panel certificates modulo 79. -/
noncomputable def e79x2033 : Entry := ⟨((1029,270,-522),(-378,1110,-171),(-450,-315,-1050)),0,3,54⟩
/-- Rotation entry 2034 in the panel certificates modulo 79. -/
noncomputable def e79x2034 : Entry := ⟨((651,990,-18),(-450,315,1050),(882,-570,549)),0,3,55⟩
/-- Rotation entry 2035 in the panel certificates modulo 79. -/
noncomputable def e79x2035 : Entry := ⟨((738,405,-834),(666,510,837),(645,-990,90)),0,3,69⟩
/-- Rotation entry 2036 in the panel certificates modulo 79. -/
noncomputable def e79x2036 : Entry := ⟨((462,-630,-891),(-990,165,-630),(459,990,-462)),0,3,75⟩
/-- Rotation entry 2037 in the panel certificates modulo 79. -/
noncomputable def e79x2037 : Entry := ⟨((165,-990,630),(-774,-570,-693),(882,-315,-726)),0,3,79⟩
/-- Rotation entry 2038 in the panel certificates modulo 79. -/
noncomputable def e79x2038 : Entry := ⟨((486,1077,-90),(405,-90,1110),(1002,-486,-405)),0,4,12⟩
/-- Rotation entry 2039 in the panel certificates modulo 79. -/
noncomputable def e79x2039 : Entry := ⟨((834,-837,90),(405,510,990),(738,666,-645)),0,4,14⟩
/-- Rotation entry 2040 in the panel certificates modulo 79. -/
noncomputable def e79x2040 : Entry := ⟨((1029,-522,270),(-378,-171,1110),(-450,-1050,-315)),0,4,50⟩
/-- Rotation entry 2041 in the panel certificates modulo 79. -/
noncomputable def e79x2041 : Entry := ⟨((165,630,-990),(-774,-693,-570),(882,-726,-315)),0,4,58⟩
/-- Rotation entry 2042 in the panel certificates modulo 79. -/
noncomputable def e79x2042 : Entry := ⟨((90,-1110,-405),(-165,-414,1098),(1170,27,186)),0,5,23⟩
/-- Rotation entry 2043 in the panel certificates modulo 79. -/
noncomputable def e79x2043 : Entry := ⟨((1050,522,171),(-315,270,1110),(-450,1029,-378)),0,5,43⟩
/-- Rotation entry 2044 in the panel certificates modulo 79. -/
noncomputable def e79x2044 : Entry := ⟨((450,-882,-651),(-315,570,-990),(1050,549,-18)),0,5,44⟩
/-- Rotation entry 2045 in the panel certificates modulo 79. -/
noncomputable def e79x2045 : Entry := ⟨((570,-603,846),(-90,-990,-645),(1035,246,-522)),0,5,58⟩
/-- Rotation entry 2046 in the panel certificates modulo 79. -/
noncomputable def e79x2046 : Entry := ⟨((990,-645,90),(405,738,834),(-510,-666,837)),0,5,60⟩
/-- Rotation entry 2047 in the panel certificates modulo 79. -/
noncomputable def e79x2047 : Entry := ⟨((990,459,462),(-165,990,-630),(630,-462,-891)),0,5,79⟩
/-- Rotation entry 2048 in the panel certificates modulo 79. -/
noncomputable def e79x2048 : Entry := ⟨((450,-651,-882),(-315,-990,570),(1050,-18,549)),0,6,2⟩
/-- Rotation entry 2049 in the panel certificates modulo 79. -/
noncomputable def e79x2049 : Entry := ⟨((1050,171,522),(-315,1110,270),(-450,-378,1029)),0,6,8⟩
/-- Rotation entry 2050 in the panel certificates modulo 79. -/
noncomputable def e79x2050 : Entry := ⟨((90,-405,-1110),(-165,1098,-414),(1170,186,27)),0,6,29⟩
/-- Rotation entry 2051 in the panel certificates modulo 79. -/
noncomputable def e79x2051 : Entry := ⟨((990,462,459),(-165,-630,990),(630,-891,-462)),0,6,58⟩
/-- Rotation entry 2052 in the panel certificates modulo 79. -/
noncomputable def e79x2052 : Entry := ⟨((990,90,-645),(405,834,738),(-510,837,-666)),0,6,65⟩
/-- Rotation entry 2053 in the panel certificates modulo 79. -/
noncomputable def e79x2053 : Entry := ⟨((570,846,-603),(-90,-645,-990),(1035,-522,246)),0,6,79⟩
/-- Rotation entry 2054 in the panel certificates modulo 79. -/
noncomputable def e79x2054 : Entry := ⟨((1151,-160,232),(-32,895,776),(-280,-760,865)),2,3,23⟩
/-- Rotation entry 2055 in the panel certificates modulo 79. -/
noncomputable def e79x2055 : Entry := ⟨((584,-295,988),(-665,760,620),(788,860,-209)),2,3,28⟩
/-- Rotation entry 2056 in the panel certificates modulo 79. -/
noncomputable def e79x2056 : Entry := ⟨((889,700,-352),(-560,940,455),(548,-175,1036)),2,3,29⟩
/-- Rotation entry 2057 in the panel certificates modulo 79. -/
noncomputable def e79x2057 : Entry := ⟨((623,-980,236),(-940,-665,-280),(-364,40,1127)),3,3,18⟩
/-- Rotation entry 2058 in the panel certificates modulo 79. -/
noncomputable def e79x2058 : Entry := ⟨((391,260,-1088),(-1040,-340,-455),(412,-1105,-116)),3,3,23⟩
/-- Rotation entry 2059 in the panel certificates modulo 79. -/
noncomputable def e79x2059 : Entry := ⟨((904,-97,760),(353,1096,-280),(680,-440,-865)),3,4,8⟩
/-- Rotation entry 2060 in the panel certificates modulo 79. -/
noncomputable def e79x2060 : Entry := ⟨((1127,136,340),(-136,1177,-20),(-340,-20,1135)),4,1,23⟩
/-- Rotation entry 2061 in the panel certificates modulo 79. -/
noncomputable def e79x2061 : Entry := ⟨((1064,352,385),(-385,1120,40),(-352,-161,1120)),4,1,43⟩
/-- Rotation entry 2062 in the panel certificates modulo 79. -/
noncomputable def e79x2062 : Entry := ⟨((1064,385,352),(-385,40,1120),(-352,1120,-161)),4,2,8⟩
/-- Rotation entry 2063 in the panel certificates modulo 79. -/
noncomputable def e79x2063 : Entry := ⟨((440,-1025,400),(-640,112,991),(895,584,512)),4,5,18⟩
/-- Rotation entry 2064 in the panel certificates modulo 79. -/
noncomputable def e79x2064 : Entry := ⟨((1135,188,284),(-220,1159,112),(260,160,-1145)),4,5,21⟩
/-- Rotation entry 2065 in the panel certificates modulo 79. -/
noncomputable def e79x2065 : Entry := ⟨((865,-808,56),(-440,-400,1025),(-680,-769,-592)),4,5,28⟩
/-- Rotation entry 2066 in the panel certificates modulo 79. -/
noncomputable def e79x2066 : Entry := ⟨((815,-500,-700),(-500,-1060,175),(-700,175,-940)),3,0,10⟩
/-- Rotation entry 2067 in the panel certificates modulo 79. -/
noncomputable def e79x2067 : Entry := ⟨((505,-1060,160),(-860,-295,760),(-640,-440,-895)),3,0,56⟩
/-- Rotation entry 2068 in the panel certificates modulo 79. -/
noncomputable def e79x2068 : Entry := ⟨((1025,-560,200),(-560,-775,700),(-200,-700,-935)),3,0,57⟩
/-- Rotation entry 2069 in the panel certificates modulo 79. -/
noncomputable def e79x2069 : Entry := ⟨((-522,-270,-1029),(171,1110,-378),(1050,-315,-450)),0,3,50⟩
/-- Rotation entry 2070 in the panel certificates modulo 79. -/
noncomputable def e79x2070 : Entry := ⟨((891,-630,462),(462,990,459),(630,165,-990)),0,3,64⟩
/-- Rotation entry 2071 in the panel certificates modulo 79. -/
noncomputable def e79x2071 : Entry := ⟨((-78,-1170,-171),(-90,-165,1170),(1179,-90,78)),0,3,71⟩
/-- Rotation entry 2072 in the panel certificates modulo 79. -/
noncomputable def e79x2072 : Entry := ⟨((1110,-270,-315),(315,1134,138),(270,-213,1134)),0,6,14⟩
/-- Rotation entry 2073 in the panel certificates modulo 79. -/
noncomputable def e79x2073 : Entry := ⟨((270,-699,-918),(-510,-918,549),(-1035,270,-510)),0,6,18⟩
/-- Rotation entry 2074 in the panel certificates modulo 79. -/
noncomputable def e79x2074 : Entry := ⟨((1110,-378,-171),(315,450,1050),(-270,-1029,522)),0,6,53⟩
/-- Rotation entry 2075 in the panel certificates modulo 79. -/
noncomputable def e79x2075 : Entry := ⟨((405,186,-1098),(-90,1170,165),(-1110,-27,-414)),0,6,70⟩
/-- Rotation entry 2076 in the panel certificates modulo 79. -/
noncomputable def e79x2076 : Entry := ⟨((340,-1135,-20),(-1127,-340,136),(-136,-20,-1177)),3,3,19⟩
/-- Rotation entry 2077 in the panel certificates modulo 79. -/
noncomputable def e79x2077 : Entry := ⟨((548,-560,-889),(175,-940,700),(1036,455,352)),3,3,43⟩
/-- Rotation entry 2078 in the panel certificates modulo 79. -/
noncomputable def e79x2078 : Entry := ⟨((-220,-752,-889),(785,-764,452),(860,505,-640)),3,6,60⟩
/-- Rotation entry 2079 in the panel certificates modulo 79. -/
noncomputable def e79x2079 : Entry := ⟨((815,-700,-500),(-500,175,-1060),(-700,-940,175)),2,0,36⟩
/-- Rotation entry 2080 in the panel certificates modulo 79. -/
noncomputable def e79x2080 : Entry := ⟨((505,160,-1060),(-860,760,-295),(-640,-895,-440)),2,0,49⟩
/-- Rotation entry 2081 in the panel certificates modulo 79. -/
noncomputable def e79x2081 : Entry := ⟨((1025,200,-560),(-560,700,-775),(-200,-935,-700)),2,0,66⟩
/-- Rotation entry 2082 in the panel certificates modulo 79. -/
noncomputable def e79x2082 : Entry := ⟨((-405,-1110,90),(-186,-27,-1170),(1098,-414,-165)),0,4,34⟩
/-- Rotation entry 2083 in the panel certificates modulo 79. -/
noncomputable def e79x2083 : Entry := ⟨((-522,-1029,-270),(171,-378,1110),(1050,-450,-315)),0,4,54⟩
/-- Rotation entry 2084 in the panel certificates modulo 79. -/
noncomputable def e79x2084 : Entry := ⟨((891,462,-630),(462,459,990),(630,-990,165)),0,4,67⟩
/-- Rotation entry 2085 in the panel certificates modulo 79. -/
noncomputable def e79x2085 : Entry := ⟨((-78,-171,-1170),(-90,1170,-165),(1179,78,-90)),0,4,73⟩
/-- Rotation entry 2086 in the panel certificates modulo 79. -/
noncomputable def e79x2086 : Entry := ⟨((270,-918,-699),(-510,549,-918),(-1035,-510,270)),0,5,28⟩
/-- Rotation entry 2087 in the panel certificates modulo 79. -/
noncomputable def e79x2087 : Entry := ⟨((1110,-315,-270),(315,138,1134),(270,1134,-213)),0,5,33⟩
/-- Rotation entry 2088 in the panel certificates modulo 79. -/
noncomputable def e79x2088 : Entry := ⟨((1110,-171,-378),(315,1050,450),(-270,522,-1029)),0,5,52⟩
/-- Rotation entry 2089 in the panel certificates modulo 79. -/
noncomputable def e79x2089 : Entry := ⟨((405,-1098,186),(-90,165,1170),(-1110,-414,-27)),0,5,76⟩
/-- Rotation entry 2090 in the panel certificates modulo 79. -/
noncomputable def e79x2090 : Entry := ⟨((548,-889,-560),(175,700,-940),(1036,352,455)),2,4,8⟩
/-- Rotation entry 2091 in the panel certificates modulo 79. -/
noncomputable def e79x2091 : Entry := ⟨((340,-20,-1135),(-1127,136,-340),(-136,-1177,-20)),2,4,32⟩
/-- Rotation entry 2092 in the panel certificates modulo 79. -/
noncomputable def e79x2092 : Entry := ⟨((-220,-889,-752),(785,452,-764),(860,-640,505)),2,5,65⟩
/-- Rotation entry 2093 in the panel certificates modulo 79. -/
noncomputable def e79x2093 : Entry := ⟨((-790,869,-158),(395,158,-1106),(-790,-790,-395)),2,5,0⟩
/-- Rotation entry 2094 in the panel certificates modulo 79. -/
noncomputable def e79x2094 : Entry := ⟨((-790,-158,869),(395,-1106,158),(-790,-395,-790)),3,6,0⟩
/-- Rotation entry 2095 in the panel certificates modulo 79. -/
noncomputable def e79x2095 : Entry := ⟨((-665,340,-920),(-40,-1120,-385),(-980,-185,640)),1,0,11⟩
/-- Rotation entry 2096 in the panel certificates modulo 79. -/
noncomputable def e79x2096 : Entry := ⟨((-865,-280,-760),(280,940,-665),(-760,665,620)),1,0,13⟩
/-- Rotation entry 2097 in the panel certificates modulo 79. -/
noncomputable def e79x2097 : Entry := ⟨((-865,680,440),(680,260,935),(-440,-935,580)),1,0,24⟩
/-- Rotation entry 2098 in the panel certificates modulo 79. -/
noncomputable def e79x2098 : Entry := ⟨((-865,440,680),(680,935,260),(-440,580,-935)),1,0,27⟩
/-- Rotation entry 2099 in the panel certificates modulo 79. -/
noncomputable def e79x2099 : Entry := ⟨((-865,-760,-280),(280,-665,940),(-760,620,665)),1,0,39⟩
/-- Rotation entry 2100 in the panel certificates modulo 79. -/
noncomputable def e79x2100 : Entry := ⟨((-665,-920,340),(-40,-385,-1120),(-980,640,-185)),1,0,40⟩
/-- Rotation entry 2101 in the panel certificates modulo 79. -/
noncomputable def e79x2101 : Entry := ⟨((-895,-640,440),(760,-860,295),(-160,-505,-1060)),1,0,50⟩
/-- Rotation entry 2102 in the panel certificates modulo 79. -/
noncomputable def e79x2102 : Entry := ⟨((-505,-1060,-160),(640,-440,895),(-860,295,760)),1,0,51⟩
/-- Rotation entry 2103 in the panel certificates modulo 79. -/
noncomputable def e79x2103 : Entry := ⟨((-895,440,-640),(760,295,-860),(-160,-1060,-505)),1,0,54⟩
/-- Rotation entry 2104 in the panel certificates modulo 79. -/
noncomputable def e79x2104 : Entry := ⟨((-505,-160,-1060),(640,895,-440),(-860,760,295)),1,0,55⟩
/-- Rotation entry 2105 in the panel certificates modulo 79. -/
noncomputable def e79x2105 : Entry := ⟨((-340,-1120,185),(665,-40,980),(-920,385,640)),1,0,62⟩
/-- Rotation entry 2106 in the panel certificates modulo 79. -/
noncomputable def e79x2106 : Entry := ⟨((-820,785,-340),(815,860,20),(260,-220,-1135)),1,0,70⟩
/-- Rotation entry 2107 in the panel certificates modulo 79. -/
noncomputable def e79x2107 : Entry := ⟨((-200,-1025,-560),(935,200,-700),(-700,560,-775)),1,0,71⟩
/-- Rotation entry 2108 in the panel certificates modulo 79. -/
noncomputable def e79x2108 : Entry := ⟨((-200,-560,-1025),(935,-700,200),(-700,-775,560)),1,0,73⟩
/-- Rotation entry 2109 in the panel certificates modulo 79. -/
noncomputable def e79x2109 : Entry := ⟨((-820,-340,785),(815,20,860),(260,-1135,-220)),1,0,76⟩
/-- Rotation entry 2110 in the panel certificates modulo 79. -/
noncomputable def e79x2110 : Entry := ⟨((-340,185,-1120),(665,980,-40),(-920,640,385)),1,0,80⟩
/-- Rotation entry 2111 in the panel certificates modulo 79. -/
noncomputable def e79x2111 : Entry := ⟨((-834,-837,90),(-405,510,990),(-738,666,-645)),0,1,11⟩
/-- Rotation entry 2112 in the panel certificates modulo 79. -/
noncomputable def e79x2112 : Entry := ⟨((-486,1077,-90),(-405,-90,1110),(-1002,-486,-405)),0,1,13⟩
/-- Rotation entry 2113 in the panel certificates modulo 79. -/
noncomputable def e79x2113 : Entry := ⟨((-270,-1110,315),(1029,-378,-450),(-522,-171,-1050)),0,1,20⟩
/-- Rotation entry 2114 in the panel certificates modulo 79. -/
noncomputable def e79x2114 : Entry := ⟨((-1134,138,-315),(213,1134,-270),(270,-315,-1110)),0,1,24⟩
/-- Rotation entry 2115 in the panel certificates modulo 79. -/
noncomputable def e79x2115 : Entry := ⟨((-1134,138,315),(270,-315,1110),(213,1134,270)),0,1,26⟩
/-- Rotation entry 2116 in the panel certificates modulo 79. -/
noncomputable def e79x2116 : Entry := ⟨((-837,834,-90),(510,405,-990),(-666,-738,-645)),0,1,27⟩
/-- Rotation entry 2117 in the panel certificates modulo 79. -/
noncomputable def e79x2117 : Entry := ⟨((-651,-18,990),(450,1050,315),(-882,549,-570)),0,1,50⟩
/-- Rotation entry 2118 in the panel certificates modulo 79. -/
noncomputable def e79x2118 : Entry := ⟨((-1029,-522,270),(378,-171,1110),(450,-1050,-315)),0,1,51⟩
/-- Rotation entry 2119 in the panel certificates modulo 79. -/
noncomputable def e79x2119 : Entry := ⟨((-549,-882,-570),(1050,-450,-315),(-18,651,-990)),0,1,54⟩
/-- Rotation entry 2120 in the panel certificates modulo 79. -/
noncomputable def e79x2120 : Entry := ⟨((-165,630,-990),(774,-693,-570),(-882,-726,-315)),0,1,63⟩
/-- Rotation entry 2121 in the panel certificates modulo 79. -/
noncomputable def e79x2121 : Entry := ⟨((-738,-834,405),(-666,837,510),(-645,90,-990)),0,1,70⟩
/-- Rotation entry 2122 in the panel certificates modulo 79. -/
noncomputable def e79x2122 : Entry := ⟨((-486,-90,1077),(-405,1110,-90),(-1002,-405,-486)),0,2,39⟩
/-- Rotation entry 2123 in the panel certificates modulo 79. -/
noncomputable def e79x2123 : Entry := ⟨((-834,90,-837),(-405,990,510),(-738,-645,666)),0,2,40⟩
/-- Rotation entry 2124 in the panel certificates modulo 79. -/
noncomputable def e79x2124 : Entry := ⟨((-1029,270,-522),(378,1110,-171),(450,-315,-1050)),0,2,55⟩
/-- Rotation entry 2125 in the panel certificates modulo 79. -/
noncomputable def e79x2125 : Entry := ⟨((-165,-990,630),(774,-570,-693),(-882,-315,-726)),0,2,78⟩
/-- Rotation entry 2126 in the panel certificates modulo 79. -/
noncomputable def e79x2126 : Entry := ⟨((-1077,270,-414),(414,1035,-402),(-270,510,1035)),0,3,7⟩
/-- Rotation entry 2127 in the panel certificates modulo 79. -/
noncomputable def e79x2127 : Entry := ⟨((-486,405,-1002),(90,1110,405),(-1077,-90,486)),0,3,18⟩
/-- Rotation entry 2128 in the panel certificates modulo 79. -/
noncomputable def e79x2128 : Entry := ⟨((-522,-645,846),(246,-990,-603),(-1035,90,-570)),0,3,20⟩
/-- Rotation entry 2129 in the panel certificates modulo 79. -/
noncomputable def e79x2129 : Entry := ⟨((-882,450,651),(570,-315,990),(-549,-1050,-18)),0,3,23⟩
/-- Rotation entry 2130 in the panel certificates modulo 79. -/
noncomputable def e79x2130 : Entry := ⟨((-666,-645,738),(837,90,834),(-510,990,405)),0,3,26⟩
/-- Rotation entry 2131 in the panel certificates modulo 79. -/
noncomputable def e79x2131 : Entry := ⟨((-1035,510,-270),(414,270,-1077),(402,1035,414)),0,3,29⟩
/-- Rotation entry 2132 in the panel certificates modulo 79. -/
noncomputable def e79x2132 : Entry := ⟨((-918,-510,549),(699,-270,918),(270,-1035,-510)),0,3,45⟩
/-- Rotation entry 2133 in the panel certificates modulo 79. -/
noncomputable def e79x2133 : Entry := ⟨((-630,990,165),(693,570,-774),(-726,-315,-882)),0,3,61⟩
/-- Rotation entry 2134 in the panel certificates modulo 79. -/
noncomputable def e79x2134 : Entry := ⟨((-837,-510,666),(834,-405,738),(-90,990,645)),0,3,63⟩
/-- Rotation entry 2135 in the panel certificates modulo 79. -/
noncomputable def e79x2135 : Entry := ⟨((-891,-630,-462),(462,-990,459),(630,-165,-990)),0,3,68⟩
/-- Rotation entry 2136 in the panel certificates modulo 79. -/
noncomputable def e79x2136 : Entry := ⟨((-918,549,-510),(699,918,-270),(270,-510,-1035)),0,4,7⟩
/-- Rotation entry 2137 in the panel certificates modulo 79. -/
noncomputable def e79x2137 : Entry := ⟨((-666,738,-645),(837,834,90),(-510,405,990)),0,4,20⟩
/-- Rotation entry 2138 in the panel certificates modulo 79. -/
noncomputable def e79x2138 : Entry := ⟨((-1035,-270,510),(414,-1077,270),(402,414,1035)),0,4,23⟩
/-- Rotation entry 2139 in the panel certificates modulo 79. -/
noncomputable def e79x2139 : Entry := ⟨((-522,846,-645),(246,-603,-990),(-1035,-570,90)),0,4,26⟩
/-- Rotation entry 2140 in the panel certificates modulo 79. -/
noncomputable def e79x2140 : Entry := ⟨((-486,-1002,405),(90,405,1110),(-1077,486,-90)),0,4,28⟩
/-- Rotation entry 2141 in the panel certificates modulo 79. -/
noncomputable def e79x2141 : Entry := ⟨((-882,651,450),(570,990,-315),(-549,-18,-1050)),0,4,29⟩
/-- Rotation entry 2142 in the panel certificates modulo 79. -/
noncomputable def e79x2142 : Entry := ⟨((-1077,-414,270),(414,-402,1035),(-270,1035,510)),0,4,45⟩
/-- Rotation entry 2143 in the panel certificates modulo 79. -/
noncomputable def e79x2143 : Entry := ⟨((-891,-462,-630),(462,459,-990),(630,-990,-165)),0,4,61⟩
/-- Rotation entry 2144 in the panel certificates modulo 79. -/
noncomputable def e79x2144 : Entry := ⟨((-630,165,990),(693,-774,570),(-726,-882,-315)),0,4,68⟩
/-- Rotation entry 2145 in the panel certificates modulo 79. -/
noncomputable def e79x2145 : Entry := ⟨((-837,666,-510),(834,738,-405),(-90,645,990)),0,4,78⟩
/-- Rotation entry 2146 in the panel certificates modulo 79. -/
noncomputable def e79x2146 : Entry := ⟨((-90,-1110,-405),(165,-414,1098),(-1170,27,186)),0,5,18⟩
/-- Rotation entry 2147 in the panel certificates modulo 79. -/
noncomputable def e79x2147 : Entry := ⟨((-450,-882,-651),(315,570,-990),(-1050,549,-18)),0,5,45⟩
/-- Rotation entry 2148 in the panel certificates modulo 79. -/
noncomputable def e79x2148 : Entry := ⟨((-1050,522,171),(315,270,1110),(450,1029,-378)),0,5,46⟩
/-- Rotation entry 2149 in the panel certificates modulo 79. -/
noncomputable def e79x2149 : Entry := ⟨((-990,-645,90),(-405,738,834),(510,-666,837)),0,5,61⟩
/-- Rotation entry 2150 in the panel certificates modulo 79. -/
noncomputable def e79x2150 : Entry := ⟨((-570,-603,846),(90,-990,-645),(-1035,246,-522)),0,5,63⟩
/-- Rotation entry 2151 in the panel certificates modulo 79. -/
noncomputable def e79x2151 : Entry := ⟨((-990,459,462),(165,990,-630),(-630,-462,-891)),0,5,78⟩
/-- Rotation entry 2152 in the panel certificates modulo 79. -/
noncomputable def e79x2152 : Entry := ⟨((-1050,171,522),(315,1110,270),(450,-378,1029)),0,6,1⟩
/-- Rotation entry 2153 in the panel certificates modulo 79. -/
noncomputable def e79x2153 : Entry := ⟨((-450,-651,-882),(315,-990,570),(-1050,-18,549)),0,6,7⟩
/-- Rotation entry 2154 in the panel certificates modulo 79. -/
noncomputable def e79x2154 : Entry := ⟨((-90,-405,-1110),(165,1098,-414),(-1170,186,27)),0,6,28⟩
/-- Rotation entry 2155 in the panel certificates modulo 79. -/
noncomputable def e79x2155 : Entry := ⟨((-990,462,459),(165,-630,990),(-630,-891,-462)),0,6,63⟩
/-- Rotation entry 2156 in the panel certificates modulo 79. -/
noncomputable def e79x2156 : Entry := ⟨((-990,90,-645),(-405,834,738),(510,837,-666)),0,6,68⟩
/-- Rotation entry 2157 in the panel certificates modulo 79. -/
noncomputable def e79x2157 : Entry := ⟨((-570,846,-603),(90,-645,-990),(-1035,-522,246)),0,6,78⟩
/-- Rotation entry 2158 in the panel certificates modulo 79. -/
noncomputable def e79x2158 : Entry := ⟨((-1064,385,352),(385,40,1120),(352,1120,-161)),1,3,1⟩
/-- Rotation entry 2159 in the panel certificates modulo 79. -/
noncomputable def e79x2159 : Entry := ⟨((-1127,136,340),(136,1177,-20),(340,-20,1135)),1,4,18⟩
/-- Rotation entry 2160 in the panel certificates modulo 79. -/
noncomputable def e79x2160 : Entry := ⟨((-1135,188,284),(220,1159,112),(-260,160,-1145)),1,5,20⟩
/-- Rotation entry 2161 in the panel certificates modulo 79. -/
noncomputable def e79x2161 : Entry := ⟨((-440,-1025,400),(640,112,991),(-895,584,512)),1,5,23⟩
/-- Rotation entry 2162 in the panel certificates modulo 79. -/
noncomputable def e79x2162 : Entry := ⟨((-865,-808,56),(440,-400,1025),(680,-769,-592)),1,5,29⟩
/-- Rotation entry 2163 in the panel certificates modulo 79. -/
noncomputable def e79x2163 : Entry := ⟨((-904,-97,760),(-353,1096,-280),(-680,-440,-865)),2,1,1⟩
/-- Rotation entry 2164 in the panel certificates modulo 79. -/
noncomputable def e79x2164 : Entry := ⟨((-889,-352,700),(560,455,940),(-548,1036,-175)),2,1,18⟩
/-- Rotation entry 2165 in the panel certificates modulo 79. -/
noncomputable def e79x2165 : Entry := ⟨((-584,988,-295),(665,620,760),(-788,-209,860)),2,1,23⟩
/-- Rotation entry 2166 in the panel certificates modulo 79. -/
noncomputable def e79x2166 : Entry := ⟨((-391,-1088,260),(1040,-455,-340),(-412,-116,-1105)),3,1,28⟩
/-- Rotation entry 2167 in the panel certificates modulo 79. -/
noncomputable def e79x2167 : Entry := ⟨((-623,236,-980),(364,1127,40),(940,-280,-665)),3,1,29⟩
/-- Rotation entry 2168 in the panel certificates modulo 79. -/
noncomputable def e79x2168 : Entry := ⟨((-1151,-160,232),(32,895,776),(280,-760,865)),3,2,18⟩
/-- Rotation entry 2169 in the panel certificates modulo 79. -/
noncomputable def e79x2169 : Entry := ⟨((-815,-500,-700),(500,-1060,175),(700,175,-940)),2,0,15⟩
/-- Rotation entry 2170 in the panel certificates modulo 79. -/
noncomputable def e79x2170 : Entry := ⟨((-505,-1060,160),(860,-295,760),(640,-440,-895)),2,0,53⟩
/-- Rotation entry 2171 in the panel certificates modulo 79. -/
noncomputable def e79x2171 : Entry := ⟨((-1025,-560,200),(560,-775,700),(200,-700,-935)),2,0,64⟩
/-- Rotation entry 2172 in the panel certificates modulo 79. -/
noncomputable def e79x2172 : Entry := ⟨((522,-270,-1029),(-171,1110,-378),(-1050,-315,-450)),0,2,51⟩
/-- Rotation entry 2173 in the panel certificates modulo 79. -/
noncomputable def e79x2173 : Entry := ⟨((-891,-630,462),(-462,990,459),(-630,165,-990)),0,2,57⟩
/-- Rotation entry 2174 in the panel certificates modulo 79. -/
noncomputable def e79x2174 : Entry := ⟨((-462,-630,-891),(990,165,-630),(459,-990,462)),0,2,70⟩
/-- Rotation entry 2175 in the panel certificates modulo 79. -/
noncomputable def e79x2175 : Entry := ⟨((78,-1170,-171),(90,-165,1170),(-1179,-90,78)),0,2,74⟩
/-- Rotation entry 2176 in the panel certificates modulo 79. -/
noncomputable def e79x2176 : Entry := ⟨((-1110,-270,-315),(-315,1134,138),(-270,-213,1134)),0,6,11⟩
/-- Rotation entry 2177 in the panel certificates modulo 79. -/
noncomputable def e79x2177 : Entry := ⟨((-270,-699,-918),(510,-918,549),(1035,270,-510)),0,6,23⟩
/-- Rotation entry 2178 in the panel certificates modulo 79. -/
noncomputable def e79x2178 : Entry := ⟨((-1110,-378,-171),(-315,450,1050),(270,-1029,522)),0,6,56⟩
/-- Rotation entry 2179 in the panel certificates modulo 79. -/
noncomputable def e79x2179 : Entry := ⟨((-405,186,-1098),(90,1170,165),(1110,-27,-414)),0,6,75⟩
/-- Rotation entry 2180 in the panel certificates modulo 79. -/
noncomputable def e79x2180 : Entry := ⟨((-340,-1135,-20),(1127,-340,136),(136,-20,-1177)),2,2,22⟩
/-- Rotation entry 2181 in the panel certificates modulo 79. -/
noncomputable def e79x2181 : Entry := ⟨((-548,-560,-889),(-175,-940,700),(-1036,455,352)),2,2,46⟩
/-- Rotation entry 2182 in the panel certificates modulo 79. -/
noncomputable def e79x2182 : Entry := ⟨((220,-752,-889),(-785,-764,452),(-860,505,-640)),2,6,61⟩
/-- Rotation entry 2183 in the panel certificates modulo 79. -/
noncomputable def e79x2183 : Entry := ⟨((-815,-700,-500),(500,175,-1060),(700,-940,175)),3,0,37⟩
/-- Rotation entry 2184 in the panel certificates modulo 79. -/
noncomputable def e79x2184 : Entry := ⟨((-505,160,-1060),(860,760,-295),(640,-895,-440)),3,0,52⟩
/-- Rotation entry 2185 in the panel certificates modulo 79. -/
noncomputable def e79x2185 : Entry := ⟨((-1025,200,-560),(560,700,-775),(200,-935,-700)),3,0,67⟩
/-- Rotation entry 2186 in the panel certificates modulo 79. -/
noncomputable def e79x2186 : Entry := ⟨((522,-1029,-270),(-171,-378,1110),(-1050,-450,-315)),0,1,55⟩
/-- Rotation entry 2187 in the panel certificates modulo 79. -/
noncomputable def e79x2187 : Entry := ⟨((-891,462,-630),(-462,459,990),(-630,-990,165)),0,1,66⟩
/-- Rotation entry 2188 in the panel certificates modulo 79. -/
noncomputable def e79x2188 : Entry := ⟨((78,-171,-1170),(90,1170,-165),(-1179,78,-90)),0,1,72⟩
/-- Rotation entry 2189 in the panel certificates modulo 79. -/
noncomputable def e79x2189 : Entry := ⟨((-270,-918,-699),(510,549,-918),(1035,-510,270)),0,5,29⟩
/-- Rotation entry 2190 in the panel certificates modulo 79. -/
noncomputable def e79x2190 : Entry := ⟨((-1110,-315,-270),(-315,138,1134),(-270,1134,-213)),0,5,40⟩
/-- Rotation entry 2191 in the panel certificates modulo 79. -/
noncomputable def e79x2191 : Entry := ⟨((-1110,-171,-378),(-315,1050,450),(270,522,-1029)),0,5,49⟩
/-- Rotation entry 2192 in the panel certificates modulo 79. -/
noncomputable def e79x2192 : Entry := ⟨((-405,-1098,186),(90,165,1170),(1110,-414,-27)),0,5,69⟩
/-- Rotation entry 2193 in the panel certificates modulo 79. -/
noncomputable def e79x2193 : Entry := ⟨((-548,-889,-560),(-175,700,-940),(-1036,352,455)),3,1,1⟩
/-- Rotation entry 2194 in the panel certificates modulo 79. -/
noncomputable def e79x2194 : Entry := ⟨((-340,-20,-1135),(1127,136,-340),(136,-1177,-20)),3,1,25⟩
/-- Rotation entry 2195 in the panel certificates modulo 79. -/
noncomputable def e79x2195 : Entry := ⟨((220,-889,-752),(-785,452,-764),(-860,-640,505)),3,5,68⟩
/-- Rotation entry 2196 in the panel certificates modulo 79. -/
noncomputable def e79x2196 : Entry := ⟨((-160,1145,260),(1040,260,-505),(-545,160,-1040)),1,0,15⟩
/-- Rotation entry 2197 in the panel certificates modulo 79. -/
noncomputable def e79x2197 : Entry := ⟨((-400,1025,440),(-1100,-440,25),(185,-400,1100)),1,0,34⟩
/-- Rotation entry 2198 in the panel certificates modulo 79. -/
noncomputable def e79x2198 : Entry := ⟨((-935,700,200),(-700,-775,-560),(200,560,-1025)),2,0,70⟩
/-- Rotation entry 2199 in the panel certificates modulo 79. -/
noncomputable def e79x2199 : Entry := ⟨((981,570,-342),(570,-1035,-90),(342,90,1131)),0,2,4⟩
/-- Rotation entry 2200 in the panel certificates modulo 79. -/
noncomputable def e79x2200 : Entry := ⟨((-90,1110,405),(486,405,-1002),(-1077,90,-486)),0,2,23⟩
/-- Rotation entry 2201 in the panel certificates modulo 79. -/
noncomputable def e79x2201 : Entry := ⟨((-171,1170,-78),(-1170,-165,90),(78,90,1179)),0,2,63⟩
/-- Rotation entry 2202 in the panel certificates modulo 79. -/
noncomputable def e79x2202 : Entry := ⟨((645,990,90),(-666,510,-837),(-738,405,834)),0,3,74⟩
/-- Rotation entry 2203 in the panel certificates modulo 79. -/
noncomputable def e79x2203 : Entry := ⟨((-570,981,-342),(-1035,-570,90),(-90,342,1131)),0,5,26⟩
/-- Rotation entry 2204 in the panel certificates modulo 79. -/
noncomputable def e79x2204 : Entry := ⟨((570,981,-342),(1035,-570,90),(90,342,1131)),0,5,31⟩
/-- Rotation entry 2205 in the panel certificates modulo 79. -/
noncomputable def e79x2205 : Entry := ⟨((-315,1134,-138),(1110,270,-315),(-270,-213,-1134)),0,5,37⟩
/-- Rotation entry 2206 in the panel certificates modulo 79. -/
noncomputable def e79x2206 : Entry := ⟨((-315,1110,-270),(1050,171,-522),(-450,-378,-1029)),0,5,42⟩
/-- Rotation entry 2207 in the panel certificates modulo 79. -/
noncomputable def e79x2207 : Entry := ⟨((935,700,200),(700,-775,-560),(-200,560,-1025)),3,0,75⟩
/-- Rotation entry 2208 in the panel certificates modulo 79. -/
noncomputable def e79x2208 : Entry := ⟨((400,1025,440),(1100,-440,25),(-185,-400,1100)),4,0,39⟩
/-- Rotation entry 2209 in the panel certificates modulo 79. -/
noncomputable def e79x2209 : Entry := ⟨((-981,570,-342),(-570,-1035,-90),(-342,90,1131)),0,3,5⟩
/-- Rotation entry 2210 in the panel certificates modulo 79. -/
noncomputable def e79x2210 : Entry := ⟨((90,1110,405),(-486,405,-1002),(1077,90,-486)),0,3,18⟩
/-- Rotation entry 2211 in the panel certificates modulo 79. -/
noncomputable def e79x2211 : Entry := ⟨((171,1170,-78),(1170,-165,90),(-78,90,1179)),0,3,58⟩
/-- Rotation entry 2212 in the panel certificates modulo 79. -/
noncomputable def e79x2212 : Entry := ⟨((315,1134,-138),(-1110,270,-315),(270,-213,-1134)),0,5,36⟩
/-- Rotation entry 2213 in the panel certificates modulo 79. -/
noncomputable def e79x2213 : Entry := ⟨((315,1110,-270),(-1050,171,-522),(450,-378,-1029)),0,5,47⟩
/-- Rotation entry 2214 in the panel certificates modulo 79. -/
noncomputable def e79x2214 : Entry := ⟨((-837,-90,834),(510,-990,405),(-666,-645,-738)),0,2,24⟩
/-- Rotation entry 2215 in the panel certificates modulo 79. -/
noncomputable def e79x2215 : Entry := ⟨((-395,-790,790),(-1106,158,-395),(158,-869,-790)),3,4,0⟩
/-- Rotation entry 2216 in the panel certificates modulo 79. -/
noncomputable def e79x2216 : Entry := ⟨((-342,-1131,90),(-570,90,-1035),(981,-342,-570)),0,1,8⟩
/-- Rotation entry 2217 in the panel certificates modulo 79. -/
noncomputable def e79x2217 : Entry := ⟨((270,-315,1110),(-1134,138,315),(-213,-1134,-270)),0,1,26⟩
/-- Rotation entry 2218 in the panel certificates modulo 79. -/
noncomputable def e79x2218 : Entry := ⟨((-570,-1035,90),(-603,246,-990),(846,-522,-645)),0,1,43⟩
/-- Rotation entry 2219 in the panel certificates modulo 79. -/
noncomputable def e79x2219 : Entry := ⟨((378,-171,1110),(-450,1050,315),(-1029,-522,270)),0,1,51⟩
/-- Rotation entry 2220 in the panel certificates modulo 79. -/
noncomputable def e79x2220 : Entry := ⟨((-837,-666,510),(90,645,990),(834,-738,405)),0,1,79⟩
/-- Rotation entry 2221 in the panel certificates modulo 79. -/
noncomputable def e79x2221 : Entry := ⟨((882,-570,-549),(-450,315,-1050),(-651,-990,-18)),0,2,49⟩
/-- Rotation entry 2222 in the panel certificates modulo 79. -/
noncomputable def e79x2222 : Entry := ⟨((738,-405,834),(-666,510,837),(-645,-990,90)),0,2,76⟩
/-- Rotation entry 2223 in the panel certificates modulo 79. -/
noncomputable def e79x2223 : Entry := ⟨((1064,-385,352),(352,1120,161),(-385,-40,1120)),2,2,47⟩
/-- Rotation entry 2224 in the panel certificates modulo 79. -/
noncomputable def e79x2224 : Entry := ⟨((871,-680,428),(728,935,4),(340,-260,-1105)),2,2,50⟩
/-- Rotation entry 2225 in the panel certificates modulo 79. -/
noncomputable def e79x2225 : Entry := ⟨((-175,-1060,-500),(940,175,-700),(700,-500,815)),2,0,17⟩
/-- Rotation entry 2226 in the panel certificates modulo 79. -/
noncomputable def e79x2226 : Entry := ⟨((340,-665,920),(185,980,640),(1120,40,-385)),2,0,20⟩
/-- Rotation entry 2227 in the panel certificates modulo 79. -/
noncomputable def e79x2227 : Entry := ⟨((820,-260,815),(340,1135,20),(785,-220,-860)),2,0,22⟩
/-- Rotation entry 2228 in the panel certificates modulo 79. -/
noncomputable def e79x2228 : Entry := ⟨((940,-455,560),(560,1040,-95),(455,-340,-1040)),2,0,39⟩
/-- Rotation entry 2229 in the panel certificates modulo 79. -/
noncomputable def e79x2229 : Entry := ⟨((-160,-505,1060),(-760,860,295),(-895,-640,-440)),2,0,56⟩
/-- Rotation entry 2230 in the panel certificates modulo 79. -/
noncomputable def e79x2230 : Entry := ⟨((570,-1035,-90),(981,570,-342),(-342,-90,-1131)),0,2,4⟩
/-- Rotation entry 2231 in the panel certificates modulo 79. -/
noncomputable def e79x2231 : Entry := ⟨((-402,-1035,414),(-1035,510,270),(-414,-270,-1077)),0,2,19⟩
/-- Rotation entry 2232 in the panel certificates modulo 79. -/
noncomputable def e79x2232 : Entry := ⟨((1029,-450,-378),(-270,315,-1110),(-522,-1050,-171)),0,2,26⟩
/-- Rotation entry 2233 in the panel certificates modulo 79. -/
noncomputable def e79x2233 : Entry := ⟨((-171,-1050,522),(378,450,1029),(-1110,315,270)),0,2,33⟩
/-- Rotation entry 2234 in the panel certificates modulo 79. -/
noncomputable def e79x2234 : Entry := ⟨((-570,-1035,90),(-342,90,-1131),(-981,570,342)),0,2,43⟩
/-- Rotation entry 2235 in the panel certificates modulo 79. -/
noncomputable def e79x2235 : Entry := ⟨((-270,-1035,-510),(-699,-270,918),(918,-510,549)),0,2,44⟩
/-- Rotation entry 2236 in the panel certificates modulo 79. -/
noncomputable def e79x2236 : Entry := ⟨((18,-990,-651),(-549,570,-882),(1050,315,-450)),0,2,53⟩
/-- Rotation entry 2237 in the panel certificates modulo 79. -/
noncomputable def e79x2237 : Entry := ⟨((1170,-90,-165),(186,405,1098),(-27,-1110,414)),0,2,59⟩
/-- Rotation entry 2238 in the panel certificates modulo 79. -/
noncomputable def e79x2238 : Entry := ⟨((603,-570,-846),(-990,-90,-645),(-246,-1035,522)),0,2,64⟩
/-- Rotation entry 2239 in the panel certificates modulo 79. -/
noncomputable def e79x2239 : Entry := ⟨((630,-990,165),(726,315,-882),(693,570,774)),0,2,67⟩
/-- Rotation entry 2240 in the panel certificates modulo 79. -/
noncomputable def e79x2240 : Entry := ⟨((1050,-549,-18),(450,882,-651),(315,570,990)),0,6,3⟩
/-- Rotation entry 2241 in the panel certificates modulo 79. -/
noncomputable def e79x2241 : Entry := ⟨((-270,-414,1077),(1035,402,414),(510,-1035,-270)),0,6,12⟩
/-- Rotation entry 2242 in the panel certificates modulo 79. -/
noncomputable def e79x2242 : Entry := ⟨((90,-834,837),(-990,405,510),(-645,-738,-666)),0,6,47⟩
/-- Rotation entry 2243 in the panel certificates modulo 79. -/
noncomputable def e79x2243 : Entry := ⟨((896,-775,28),(455,560,940),(-628,-700,721)),2,2,45⟩
/-- Rotation entry 2244 in the panel certificates modulo 79. -/
noncomputable def e79x2244 : Entry := ⟨((-820,-260,815),(-340,1135,20),(-785,-220,-860)),3,0,19⟩
/-- Rotation entry 2245 in the panel certificates modulo 79. -/
noncomputable def e79x2245 : Entry := ⟨((-340,-665,920),(-185,980,640),(-1120,40,-385)),3,0,21⟩
/-- Rotation entry 2246 in the panel certificates modulo 79. -/
noncomputable def e79x2246 : Entry := ⟨((175,-1060,-500),(-940,175,-700),(-700,-500,815)),3,0,24⟩
/-- Rotation entry 2247 in the panel certificates modulo 79. -/
noncomputable def e79x2247 : Entry := ⟨((440,-1025,-400),(25,440,-1100),(-1100,-400,-185)),3,0,32⟩
/-- Rotation entry 2248 in the panel certificates modulo 79. -/
noncomputable def e79x2248 : Entry := ⟨((-940,-455,560),(-560,1040,-95),(-455,-340,-1040)),3,0,34⟩
/-- Rotation entry 2249 in the panel certificates modulo 79. -/
noncomputable def e79x2249 : Entry := ⟨((160,-505,1060),(760,860,295),(895,-640,-440)),3,0,53⟩
/-- Rotation entry 2250 in the panel certificates modulo 79. -/
noncomputable def e79x2250 : Entry := ⟨((-570,-1035,-90),(-981,570,-342),(342,-90,-1131)),0,3,5⟩
/-- Rotation entry 2251 in the panel certificates modulo 79. -/
noncomputable def e79x2251 : Entry := ⟨((402,-1035,414),(1035,510,270),(414,-270,-1077)),0,3,22⟩
/-- Rotation entry 2252 in the panel certificates modulo 79. -/
noncomputable def e79x2252 : Entry := ⟨((-1029,-450,-378),(270,315,-1110),(522,-1050,-171)),0,3,31⟩
/-- Rotation entry 2253 in the panel certificates modulo 79. -/
noncomputable def e79x2253 : Entry := ⟨((171,-1050,522),(-378,450,1029),(1110,315,270)),0,3,40⟩
/-- Rotation entry 2254 in the panel certificates modulo 79. -/
noncomputable def e79x2254 : Entry := ⟨((270,-1035,-510),(699,-270,918),(-918,-510,549)),0,3,45⟩
/-- Rotation entry 2255 in the panel certificates modulo 79. -/
noncomputable def e79x2255 : Entry := ⟨((570,-1035,90),(342,90,-1131),(981,570,342)),0,3,46⟩
/-- Rotation entry 2256 in the panel certificates modulo 79. -/
noncomputable def e79x2256 : Entry := ⟨((-882,-570,-549),(450,315,-1050),(651,-990,-18)),0,3,52⟩
/-- Rotation entry 2257 in the panel certificates modulo 79. -/
noncomputable def e79x2257 : Entry := ⟨((-18,-990,-651),(549,570,-882),(-1050,315,-450)),0,3,56⟩
/-- Rotation entry 2258 in the panel certificates modulo 79. -/
noncomputable def e79x2258 : Entry := ⟨((-603,-570,-846),(990,-90,-645),(246,-1035,522)),0,3,57⟩
/-- Rotation entry 2259 in the panel certificates modulo 79. -/
noncomputable def e79x2259 : Entry := ⟨((-1170,-90,-165),(-186,405,1098),(27,-1110,414)),0,3,62⟩
/-- Rotation entry 2260 in the panel certificates modulo 79. -/
noncomputable def e79x2260 : Entry := ⟨((-630,-990,165),(-726,315,-882),(-693,570,774)),0,3,66⟩
/-- Rotation entry 2261 in the panel certificates modulo 79. -/
noncomputable def e79x2261 : Entry := ⟨((-1050,-549,-18),(-450,882,-651),(-315,570,990)),0,6,6⟩
/-- Rotation entry 2262 in the panel certificates modulo 79. -/
noncomputable def e79x2262 : Entry := ⟨((270,-414,1077),(-1035,402,414),(-510,-1035,-270)),0,6,13⟩
/-- Rotation entry 2263 in the panel certificates modulo 79. -/
noncomputable def e79x2263 : Entry := ⟨((-90,-834,837),(990,405,510),(645,-738,-666)),0,6,42⟩
/-- Rotation entry 2264 in the panel certificates modulo 79. -/
noncomputable def e79x2264 : Entry := ⟨((-896,-775,28),(-455,560,940),(628,-700,721)),3,3,44⟩
/-- Rotation entry 2265 in the panel certificates modulo 79. -/
noncomputable def e79x2265 : Entry := ⟨((395,-790,790),(1106,158,-395),(-158,-869,-790)),2,1,0⟩
/-- Rotation entry 2266 in the panel certificates modulo 79. -/
noncomputable def e79x2266 : Entry := ⟨((-171,-1050,-522),(378,450,-1029),(1110,-315,270)),0,3,15⟩
/-- Rotation entry 2267 in the panel certificates modulo 79. -/
noncomputable def e79x2267 : Entry := ⟨((-738,-405,834),(666,510,837),(645,-990,90)),0,3,69⟩
/-- Rotation entry 2268 in the panel certificates modulo 79. -/
noncomputable def e79x2268 : Entry := ⟨((342,-1131,90),(570,90,-1035),(-981,-342,-570)),0,4,1⟩
/-- Rotation entry 2269 in the panel certificates modulo 79. -/
noncomputable def e79x2269 : Entry := ⟨((-1064,-385,352),(-352,1120,161),(385,-40,1120)),3,3,42⟩
/-- Rotation entry 2270 in the panel certificates modulo 79. -/
noncomputable def e79x2270 : Entry := ⟨((-871,-680,428),(-728,935,4),(-340,-260,-1105)),3,3,51⟩
/-- Rotation entry 2271 in the panel certificates modulo 79. -/
noncomputable def e79x2271 : Entry := ⟨((837,834,-90),(-510,405,-990),(666,-738,-645)),0,4,30⟩
/-- Rotation entry 2272 in the panel certificates modulo 79. -/
noncomputable def e79x2272 : Entry := ⟨((270,1077,414),(1035,-414,402),(-510,-270,1035)),0,6,9⟩
/-- Rotation entry 2273 in the panel certificates modulo 79. -/
noncomputable def e79x2273 : Entry := ⟨((-400,440,1025),(-1100,25,-440),(185,1100,-400)),1,0,12⟩
/-- Rotation entry 2274 in the panel certificates modulo 79. -/
noncomputable def e79x2274 : Entry := ⟨((-160,260,1145),(1040,-505,260),(-545,-1040,160)),1,0,37⟩
/-- Rotation entry 2275 in the panel certificates modulo 79. -/
noncomputable def e79x2275 : Entry := ⟨((-935,200,700),(-700,-560,-775),(200,-1025,560)),3,0,76⟩
/-- Rotation entry 2276 in the panel certificates modulo 79. -/
noncomputable def e79x2276 : Entry := ⟨((-90,405,1110),(486,-1002,405),(-1077,-486,90)),0,1,29⟩
/-- Rotation entry 2277 in the panel certificates modulo 79. -/
noncomputable def e79x2277 : Entry := ⟨((981,-342,570),(570,-90,-1035),(342,1131,90)),0,1,42⟩
/-- Rotation entry 2278 in the panel certificates modulo 79. -/
noncomputable def e79x2278 : Entry := ⟨((-645,90,990),(666,-837,510),(738,834,405)),0,1,73⟩
/-- Rotation entry 2279 in the panel certificates modulo 79. -/
noncomputable def e79x2279 : Entry := ⟨((-171,-78,1170),(-1170,90,-165),(78,1179,90)),0,1,78⟩
/-- Rotation entry 2280 in the panel certificates modulo 79. -/
noncomputable def e79x2280 : Entry := ⟨((-315,-138,1134),(1110,-315,270),(-270,-1134,-213)),0,6,15⟩
/-- Rotation entry 2281 in the panel certificates modulo 79. -/
noncomputable def e79x2281 : Entry := ⟨((-570,-342,981),(-1035,90,-570),(-90,1131,342)),0,6,20⟩
/-- Rotation entry 2282 in the panel certificates modulo 79. -/
noncomputable def e79x2282 : Entry := ⟨((570,-342,981),(1035,90,-570),(90,1131,342)),0,6,21⟩
/-- Rotation entry 2283 in the panel certificates modulo 79. -/
noncomputable def e79x2283 : Entry := ⟨((935,200,700),(700,-560,-775),(-200,-1025,560)),2,0,69⟩
/-- Rotation entry 2284 in the panel certificates modulo 79. -/
noncomputable def e79x2284 : Entry := ⟨((400,440,1025),(1100,25,-440),(-185,1100,-400)),4,0,13⟩
/-- Rotation entry 2285 in the panel certificates modulo 79. -/
noncomputable def e79x2285 : Entry := ⟨((90,405,1110),(-486,-1002,405),(1077,-486,90)),0,4,28⟩
/-- Rotation entry 2286 in the panel certificates modulo 79. -/
noncomputable def e79x2286 : Entry := ⟨((-981,-342,570),(-570,-90,-1035),(-342,1131,90)),0,4,47⟩
/-- Rotation entry 2287 in the panel certificates modulo 79. -/
noncomputable def e79x2287 : Entry := ⟨((171,-78,1170),(1170,90,-165),(-78,1179,90)),0,4,79⟩
/-- Rotation entry 2288 in the panel certificates modulo 79. -/
noncomputable def e79x2288 : Entry := ⟨((315,-138,1134),(-1110,-315,270),(270,-1134,-213)),0,6,10⟩
/-- Rotation entry 2289 in the panel certificates modulo 79. -/
noncomputable def e79x2289 : Entry := ⟨((-270,1077,414),(-1035,-414,402),(510,-270,1035)),0,6,16⟩
/-- Rotation entry 2290 in the panel certificates modulo 79. -/
noncomputable def e79x2290 : Entry := ⟨((-395,790,-790),(-1106,-395,158),(158,-790,-869)),2,3,0⟩
/-- Rotation entry 2291 in the panel certificates modulo 79. -/
noncomputable def e79x2291 : Entry := ⟨((171,-522,-1050),(-378,-1029,450),(-1110,270,-315)),0,1,36⟩
/-- Rotation entry 2292 in the panel certificates modulo 79. -/
noncomputable def e79x2292 : Entry := ⟨((882,-549,-570),(-450,-1050,315),(-651,-18,-990)),0,1,56⟩
/-- Rotation entry 2293 in the panel certificates modulo 79. -/
noncomputable def e79x2293 : Entry := ⟨((738,834,-405),(-666,837,510),(-645,90,-990)),0,1,70⟩
/-- Rotation entry 2294 in the panel certificates modulo 79. -/
noncomputable def e79x2294 : Entry := ⟨((990,-630,165),(-462,-891,-630),(459,462,-990)),0,1,76⟩
/-- Rotation entry 2295 in the panel certificates modulo 79. -/
noncomputable def e79x2295 : Entry := ⟨((-342,90,-1131),(-570,-1035,90),(981,-570,-342)),0,2,43⟩
/-- Rotation entry 2296 in the panel certificates modulo 79. -/
noncomputable def e79x2296 : Entry := ⟨((1064,352,-385),(352,161,1120),(-385,1120,-40)),3,1,5⟩
/-- Rotation entry 2297 in the panel certificates modulo 79. -/
noncomputable def e79x2297 : Entry := ⟨((871,428,-680),(728,4,935),(340,-1105,-260)),3,1,54⟩
/-- Rotation entry 2298 in the panel certificates modulo 79. -/
noncomputable def e79x2298 : Entry := ⟨((160,1040,-545),(260,505,1040),(-1145,260,160)),3,0,4⟩
/-- Rotation entry 2299 in the panel certificates modulo 79. -/
noncomputable def e79x2299 : Entry := ⟨((940,560,-455),(560,-95,1040),(455,-1040,-340)),3,0,13⟩
/-- Rotation entry 2300 in the panel certificates modulo 79. -/
noncomputable def e79x2300 : Entry := ⟨((820,815,-260),(340,20,1135),(785,-860,-220)),3,0,25⟩
/-- Rotation entry 2301 in the panel certificates modulo 79. -/
noncomputable def e79x2301 : Entry := ⟨((340,920,-665),(185,640,980),(1120,-385,40)),3,0,26⟩
/-- Rotation entry 2302 in the panel certificates modulo 79. -/
noncomputable def e79x2302 : Entry := ⟨((-175,-500,-1060),(940,-700,175),(700,815,-500)),3,0,30⟩
/-- Rotation entry 2303 in the panel certificates modulo 79. -/
noncomputable def e79x2303 : Entry := ⟨((-160,1060,-505),(-760,295,860),(-895,-440,-640)),3,0,49⟩
/-- Rotation entry 2304 in the panel certificates modulo 79. -/
noncomputable def e79x2304 : Entry := ⟨((-570,90,-1035),(-342,-1131,90),(-981,342,570)),0,1,8⟩
/-- Rotation entry 2305 in the panel certificates modulo 79. -/
noncomputable def e79x2305 : Entry := ⟨((-171,522,-1050),(378,1029,450),(-1110,270,315)),0,1,14⟩
/-- Rotation entry 2306 in the panel certificates modulo 79. -/
noncomputable def e79x2306 : Entry := ⟨((1029,-378,-450),(-270,-1110,315),(-522,-171,-1050)),0,1,20⟩
/-- Rotation entry 2307 in the panel certificates modulo 79. -/
noncomputable def e79x2307 : Entry := ⟨((-402,414,-1035),(-1035,270,510),(-414,-1077,-270)),0,1,32⟩
/-- Rotation entry 2308 in the panel certificates modulo 79. -/
noncomputable def e79x2308 : Entry := ⟨((570,-90,-1035),(981,-342,570),(-342,-1131,-90)),0,1,42⟩
/-- Rotation entry 2309 in the panel certificates modulo 79. -/
noncomputable def e79x2309 : Entry := ⟨((-603,246,-990),(-570,-1035,90),(-846,522,645)),0,1,43⟩
/-- Rotation entry 2310 in the panel certificates modulo 79. -/
noncomputable def e79x2310 : Entry := ⟨((18,-651,-990),(-549,-882,570),(1050,-450,315)),0,1,52⟩
/-- Rotation entry 2311 in the panel certificates modulo 79. -/
noncomputable def e79x2311 : Entry := ⟨((630,165,-990),(726,-882,315),(693,774,570)),0,1,64⟩
/-- Rotation entry 2312 in the panel certificates modulo 79. -/
noncomputable def e79x2312 : Entry := ⟨((603,-846,-570),(-990,-645,-90),(-246,522,-1035)),0,1,67⟩
/-- Rotation entry 2313 in the panel certificates modulo 79. -/
noncomputable def e79x2313 : Entry := ⟨((1170,-165,-90),(186,1098,405),(-27,414,-1110)),0,1,77⟩
/-- Rotation entry 2314 in the panel certificates modulo 79. -/
noncomputable def e79x2314 : Entry := ⟨((90,837,-834),(-990,510,405),(-645,-666,-738)),0,5,5⟩
/-- Rotation entry 2315 in the panel certificates modulo 79. -/
noncomputable def e79x2315 : Entry := ⟨((-270,1077,-414),(1035,414,402),(510,-270,-1035)),0,5,34⟩
/-- Rotation entry 2316 in the panel certificates modulo 79. -/
noncomputable def e79x2316 : Entry := ⟨((1050,-18,-549),(450,-651,882),(315,990,570)),0,5,48⟩
/-- Rotation entry 2317 in the panel certificates modulo 79. -/
noncomputable def e79x2317 : Entry := ⟨((896,28,-775),(455,940,560),(-628,721,-700)),3,1,7⟩
/-- Rotation entry 2318 in the panel certificates modulo 79. -/
noncomputable def e79x2318 : Entry := ⟨((-160,1040,-545),(-260,505,1040),(1145,260,160)),2,0,5⟩
/-- Rotation entry 2319 in the panel certificates modulo 79. -/
noncomputable def e79x2319 : Entry := ⟨((-940,560,-455),(-560,-95,1040),(-455,-1040,-340)),2,0,12⟩
/-- Rotation entry 2320 in the panel certificates modulo 79. -/
noncomputable def e79x2320 : Entry := ⟨((440,-400,-1025),(25,-1100,440),(-1100,-185,-400)),2,0,19⟩
/-- Rotation entry 2321 in the panel certificates modulo 79. -/
noncomputable def e79x2321 : Entry := ⟨((175,-500,-1060),(-940,-700,175),(-700,815,-500)),2,0,27⟩
/-- Rotation entry 2322 in the panel certificates modulo 79. -/
noncomputable def e79x2322 : Entry := ⟨((-340,920,-665),(-185,640,980),(-1120,-385,40)),2,0,31⟩
/-- Rotation entry 2323 in the panel certificates modulo 79. -/
noncomputable def e79x2323 : Entry := ⟨((-820,815,-260),(-340,20,1135),(-785,-860,-220)),2,0,32⟩
/-- Rotation entry 2324 in the panel certificates modulo 79. -/
noncomputable def e79x2324 : Entry := ⟨((160,1060,-505),(760,295,860),(895,-440,-640)),2,0,52⟩
/-- Rotation entry 2325 in the panel certificates modulo 79. -/
noncomputable def e79x2325 : Entry := ⟨((570,90,-1035),(342,-1131,90),(981,342,570)),0,4,1⟩
/-- Rotation entry 2326 in the panel certificates modulo 79. -/
noncomputable def e79x2326 : Entry := ⟨((171,522,-1050),(-378,1029,450),(1110,270,315)),0,4,11⟩
/-- Rotation entry 2327 in the panel certificates modulo 79. -/
noncomputable def e79x2327 : Entry := ⟨((-1029,-378,-450),(270,-1110,315),(522,-171,-1050)),0,4,21⟩
/-- Rotation entry 2328 in the panel certificates modulo 79. -/
noncomputable def e79x2328 : Entry := ⟨((402,414,-1035),(1035,270,510),(414,-1077,-270)),0,4,25⟩
/-- Rotation entry 2329 in the panel certificates modulo 79. -/
noncomputable def e79x2329 : Entry := ⟨((603,246,-990),(570,-1035,90),(846,522,645)),0,4,46⟩
/-- Rotation entry 2330 in the panel certificates modulo 79. -/
noncomputable def e79x2330 : Entry := ⟨((-570,-90,-1035),(-981,-342,570),(342,-1131,-90)),0,4,47⟩
/-- Rotation entry 2331 in the panel certificates modulo 79. -/
noncomputable def e79x2331 : Entry := ⟨((-18,-651,-990),(549,-882,570),(-1050,-450,315)),0,4,49⟩
/-- Rotation entry 2332 in the panel certificates modulo 79. -/
noncomputable def e79x2332 : Entry := ⟨((-882,-549,-570),(450,-1050,315),(651,-18,-990)),0,4,53⟩
/-- Rotation entry 2333 in the panel certificates modulo 79. -/
noncomputable def e79x2333 : Entry := ⟨((-630,165,-990),(-726,-882,315),(-693,774,570)),0,4,57⟩
/-- Rotation entry 2334 in the panel certificates modulo 79. -/
noncomputable def e79x2334 : Entry := ⟨((-603,-846,-570),(990,-645,-90),(246,522,-1035)),0,4,66⟩
/-- Rotation entry 2335 in the panel certificates modulo 79. -/
noncomputable def e79x2335 : Entry := ⟨((-1170,-165,-90),(-186,1098,405),(27,414,-1110)),0,4,80⟩
/-- Rotation entry 2336 in the panel certificates modulo 79. -/
noncomputable def e79x2336 : Entry := ⟨((-90,837,-834),(990,510,405),(645,-666,-738)),0,5,4⟩
/-- Rotation entry 2337 in the panel certificates modulo 79. -/
noncomputable def e79x2337 : Entry := ⟨((270,1077,-414),(-1035,414,402),(-510,-270,-1035)),0,5,39⟩
/-- Rotation entry 2338 in the panel certificates modulo 79. -/
noncomputable def e79x2338 : Entry := ⟨((-1050,-18,-549),(-450,-651,882),(-315,990,570)),0,5,41⟩
/-- Rotation entry 2339 in the panel certificates modulo 79. -/
noncomputable def e79x2339 : Entry := ⟨((-896,28,-775),(-455,940,560),(628,721,-700)),2,4,2⟩
/-- Rotation entry 2340 in the panel certificates modulo 79. -/
noncomputable def e79x2340 : Entry := ⟨((395,790,-790),(1106,-395,158),(-158,-790,-869)),3,2,0⟩
/-- Rotation entry 2341 in the panel certificates modulo 79. -/
noncomputable def e79x2341 : Entry := ⟨((570,90,-1035),(603,-990,246),(-846,-645,-522)),0,3,1⟩
/-- Rotation entry 2342 in the panel certificates modulo 79. -/
noncomputable def e79x2342 : Entry := ⟨((-1134,-315,-138),(-213,270,1134),(270,-1110,315)),0,3,21⟩
/-- Rotation entry 2343 in the panel certificates modulo 79. -/
noncomputable def e79x2343 : Entry := ⟨((342,90,-1131),(570,-1035,90),(-981,-570,-342)),0,3,46⟩
/-- Rotation entry 2344 in the panel certificates modulo 79. -/
noncomputable def e79x2344 : Entry := ⟨((-378,1110,-171),(450,315,1050),(1029,270,-522)),0,3,54⟩
/-- Rotation entry 2345 in the panel certificates modulo 79. -/
noncomputable def e79x2345 : Entry := ⟨((837,510,-666),(-90,990,645),(-834,405,-738)),0,3,63⟩
/-- Rotation entry 2346 in the panel certificates modulo 79. -/
noncomputable def e79x2346 : Entry := ⟨((-990,-630,165),(462,-891,-630),(-459,462,-990)),0,4,69⟩
/-- Rotation entry 2347 in the panel certificates modulo 79. -/
noncomputable def e79x2347 : Entry := ⟨((-738,834,-405),(666,837,510),(645,90,-990)),0,4,75⟩
/-- Rotation entry 2348 in the panel certificates modulo 79. -/
noncomputable def e79x2348 : Entry := ⟨((-1064,352,-385),(-352,161,1120),(385,1120,-40)),2,4,4⟩
/-- Rotation entry 2349 in the panel certificates modulo 79. -/
noncomputable def e79x2349 : Entry := ⟨((-871,428,-680),(-728,4,935),(-340,-1105,-260)),2,4,55⟩
/-- Rotation entry 2350 in the panel certificates modulo 79. -/
noncomputable def e79x2350 : Entry := ⟨((1185,0,0),(0,0,-1185),(0,-1185,0)),0,0,0⟩
/-- Rotation entry 2351 in the panel certificates modulo 79. -/
noncomputable def e79x2351 : Entry := ⟨((790,790,-395),(395,-790,-790),(790,-395,790)),1,0,0⟩
/-- Rotation entry 2352 in the panel certificates modulo 79. -/
noncomputable def e79x2352 : Entry := ⟨((395,-790,790),(-790,395,790),(790,790,395)),2,0,0⟩
/-- Rotation entry 2353 in the panel certificates modulo 79. -/
noncomputable def e79x2353 : Entry := ⟨((948,-711,0),(0,0,1185),(-711,-948,0)),0,1,0⟩
/-- Rotation entry 2354 in the panel certificates modulo 79. -/
noncomputable def e79x2354 : Entry := ⟨((711,0,948),(0,1185,0),(948,0,-711)),0,2,0⟩
/-- Rotation entry 2355 in the panel certificates modulo 79. -/
noncomputable def e79x2355 : Entry := ⟨((948,0,711),(-711,0,948),(0,-1185,0)),0,3,0⟩
/-- Rotation entry 2356 in the panel certificates modulo 79. -/
noncomputable def e79x2356 : Entry := ⟨((711,-948,0),(-948,-711,0),(0,0,1185)),0,4,0⟩
/-- Rotation entry 2357 in the panel certificates modulo 79. -/
noncomputable def e79x2357 : Entry := ⟨((0,-711,-948),(0,948,-711),(1185,0,0)),0,5,0⟩
/-- Rotation entry 2358 in the panel certificates modulo 79. -/
noncomputable def e79x2358 : Entry := ⟨((790,-790,395),(-395,158,1106),(790,869,158)),4,6,0⟩
/-- Rotation entry 2359 in the panel certificates modulo 79. -/
noncomputable def e79x2359 : Entry := ⟨((315,1110,270),(-570,-90,1035),(990,-405,510)),0,0,1⟩
/-- Rotation entry 2360 in the panel certificates modulo 79. -/
noncomputable def e79x2360 : Entry := ⟨((570,-1035,-90),(-315,-270,1110),(990,510,405)),0,0,4⟩
/-- Rotation entry 2361 in the panel certificates modulo 79. -/
noncomputable def e79x2361 : Entry := ⟨((990,-510,-405),(-315,270,-1110),(570,1035,90)),0,0,5⟩
/-- Rotation entry 2362 in the panel certificates modulo 79. -/
noncomputable def e79x2362 : Entry := ⟨((1110,-90,405),(-315,570,990),(270,1035,-510)),0,0,6⟩
/-- Rotation entry 2363 in the panel certificates modulo 79. -/
noncomputable def e79x2363 : Entry := ⟨((1110,405,90),(-270,510,1035),(315,-990,570)),0,0,7⟩
/-- Rotation entry 2364 in the panel certificates modulo 79. -/
noncomputable def e79x2364 : Entry := ⟨((510,270,-1035),(-405,1110,90),(-990,-315,-570)),0,0,9⟩
/-- Rotation entry 2365 in the panel certificates modulo 79. -/
noncomputable def e79x2365 : Entry := ⟨((1110,315,-270),(-90,-570,-1035),(-405,990,-510)),0,0,10⟩
/-- Rotation entry 2366 in the panel certificates modulo 79. -/
noncomputable def e79x2366 : Entry := ⟨((1110,270,315),(90,-1035,570),(405,-510,-990)),0,0,11⟩
/-- Rotation entry 2367 in the panel certificates modulo 79. -/
noncomputable def e79x2367 : Entry := ⟨((510,1035,270),(-990,570,-315),(405,90,-1110)),0,0,13⟩
/-- Rotation entry 2368 in the panel certificates modulo 79. -/
noncomputable def e79x2368 : Entry := ⟨((990,-315,-570),(405,1110,90),(-510,270,-1035)),0,0,16⟩
/-- Rotation entry 2369 in the panel certificates modulo 79. -/
noncomputable def e79x2369 : Entry := ⟨((570,315,-990),(-90,-1110,-405),(1035,-270,510)),0,0,18⟩
/-- Rotation entry 2370 in the panel certificates modulo 79. -/
noncomputable def e79x2370 : Entry := ⟨((1035,-510,-270),(-570,-990,-315),(90,-405,1110)),0,0,19⟩
/-- Rotation entry 2371 in the panel certificates modulo 79. -/
noncomputable def e79x2371 : Entry := ⟨((1035,-90,570),(270,1110,-315),(510,-405,-990)),0,0,20⟩
/-- Rotation entry 2372 in the panel certificates modulo 79. -/
noncomputable def e79x2372 : Entry := ⟨((1035,510,270),(-90,-405,1110),(-570,990,315)),0,0,22⟩
/-- Rotation entry 2373 in the panel certificates modulo 79. -/
noncomputable def e79x2373 : Entry := ⟨((570,-315,990),(-1035,-270,510),(90,-1110,-405)),0,0,23⟩
/-- Rotation entry 2374 in the panel certificates modulo 79. -/
noncomputable def e79x2374 : Entry := ⟨((1035,570,90),(-270,315,1110),(-510,990,-405)),0,0,24⟩
/-- Rotation entry 2375 in the panel certificates modulo 79. -/
noncomputable def e79x2375 : Entry := ⟨((270,-315,1110),(-510,990,405),(1035,570,-90)),0,0,26⟩
/-- Rotation entry 2376 in the panel certificates modulo 79. -/
noncomputable def e79x2376 : Entry := ⟨((510,405,-990),(-270,1110,315),(1035,90,570)),0,0,27⟩
/-- Rotation entry 2377 in the panel certificates modulo 79. -/
noncomputable def e79x2377 : Entry := ⟨((570,-990,315),(90,405,1110),(1035,510,-270)),0,0,28⟩
/-- Rotation entry 2378 in the panel certificates modulo 79. -/
noncomputable def e79x2378 : Entry := ⟨((270,315,-1110),(510,990,405),(1035,-570,90)),0,0,31⟩
/-- Rotation entry 2379 in the panel certificates modulo 79. -/
noncomputable def e79x2379 : Entry := ⟨((-90,570,-1035),(-405,-990,-510),(1110,-315,-270)),0,0,33⟩
/-- Rotation entry 2380 in the panel certificates modulo 79. -/
noncomputable def e79x2380 : Entry := ⟨((405,1110,-90),(510,-270,-1035),(990,-315,570)),0,0,34⟩
/-- Rotation entry 2381 in the panel certificates modulo 79. -/
noncomputable def e79x2381 : Entry := ⟨((1110,-270,315),(-405,-510,990),(90,1035,570)),0,0,36⟩
/-- Rotation entry 2382 in the panel certificates modulo 79. -/
noncomputable def e79x2382 : Entry := ⟨((405,-510,990),(90,-1035,-570),(1110,270,-315)),0,0,37⟩
/-- Rotation entry 2383 in the panel certificates modulo 79. -/
noncomputable def e79x2383 : Entry := ⟨((990,570,315),(-510,1035,-270),(-405,90,1110)),0,0,38⟩
/-- Rotation entry 2384 in the panel certificates modulo 79. -/
noncomputable def e79x2384 : Entry := ⟨((1110,315,270),(90,570,-1035),(-405,990,510)),0,0,40⟩
/-- Rotation entry 2385 in the panel certificates modulo 79. -/
noncomputable def e79x2385 : Entry := ⟨((990,510,-405),(315,270,1110),(570,-1035,90)),0,0,46⟩
/-- Rotation entry 2386 in the panel certificates modulo 79. -/
noncomputable def e79x2386 : Entry := ⟨((315,1110,-270),(570,90,1035),(990,-405,-510)),0,0,47⟩
/-- Rotation entry 2387 in the panel certificates modulo 79. -/
noncomputable def e79x2387 : Entry := ⟨((315,990,570),(270,510,-1035),(1110,-405,90)),0,0,48⟩
/-- Rotation entry 2388 in the panel certificates modulo 79. -/
noncomputable def e79x2388 : Entry := ⟨((450,-1050,-315),(-315,-450,1050),(1050,315,450)),0,0,51⟩
/-- Rotation entry 2389 in the panel certificates modulo 79. -/
noncomputable def e79x2389 : Entry := ⟨((315,1050,450),(-450,-315,1050),(1050,-450,315)),0,0,52⟩
/-- Rotation entry 2390 in the panel certificates modulo 79. -/
noncomputable def e79x2390 : Entry := ⟨((1050,315,-450),(-315,-450,-1050),(-450,1050,-315)),0,0,53⟩
/-- Rotation entry 2391 in the panel certificates modulo 79. -/
noncomputable def e79x2391 : Entry := ⟨((1050,-315,450),(-315,450,1050),(450,1050,-315)),0,0,56⟩
/-- Rotation entry 2392 in the panel certificates modulo 79. -/
noncomputable def e79x2392 : Entry := ⟨((990,-90,-645),(-630,165,-990),(165,1170,90)),0,0,57⟩
/-- Rotation entry 2393 in the panel certificates modulo 79. -/
noncomputable def e79x2393 : Entry := ⟨((165,630,-990),(-90,-990,-645),(1170,-165,90)),0,0,58⟩
/-- Rotation entry 2394 in the panel certificates modulo 79. -/
noncomputable def e79x2394 : Entry := ⟨((-165,-990,-630),(90,-645,990),(1170,-90,-165)),0,0,59⟩
/-- Rotation entry 2395 in the panel certificates modulo 79. -/
noncomputable def e79x2395 : Entry := ⟨((630,990,165),(-990,645,-90),(165,90,-1170)),0,0,60⟩
/-- Rotation entry 2396 in the panel certificates modulo 79. -/
noncomputable def e79x2396 : Entry := ⟨((1170,90,165),(-165,990,630),(-90,-645,990)),0,0,62⟩
/-- Rotation entry 2397 in the panel certificates modulo 79. -/
noncomputable def e79x2397 : Entry := ⟨((630,165,-990),(165,-1170,-90),(990,90,645)),0,0,64⟩
/-- Rotation entry 2398 in the panel certificates modulo 79. -/
noncomputable def e79x2398 : Entry := ⟨((990,90,-645),(-165,1170,-90),(630,165,990)),0,0,65⟩
/-- Rotation entry 2399 in the panel certificates modulo 79. -/
noncomputable def e79x2399 : Entry := ⟨((990,-645,-90),(165,90,1170),(-630,-990,165)),0,0,66⟩
/-- Rotation entry 2400 in the panel certificates modulo 79. -/
noncomputable def e79x2400 : Entry := ⟨((990,645,90),(-165,90,1170),(-630,990,-165)),0,0,67⟩
/-- Rotation entry 2401 in the panel certificates modulo 79. -/
noncomputable def e79x2401 : Entry := ⟨((645,-990,90),(-990,-630,165),(90,165,1170)),0,0,69⟩
/-- Rotation entry 2402 in the panel certificates modulo 79. -/
noncomputable def e79x2402 : Entry := ⟨((645,-90,990),(-90,1170,165),(990,165,-630)),0,0,70⟩
/-- Rotation entry 2403 in the panel certificates modulo 79. -/
noncomputable def e79x2403 : Entry := ⟨((90,165,-1170),(-645,990,90),(990,630,165)),0,0,71⟩
/-- Rotation entry 2404 in the panel certificates modulo 79. -/
noncomputable def e79x2404 : Entry := ⟨((990,-165,-630),(90,1170,-165),(645,90,990)),0,0,72⟩
/-- Rotation entry 2405 in the panel certificates modulo 79. -/
noncomputable def e79x2405 : Entry := ⟨((645,-90,-990),(-90,1170,-165),(-990,-165,-630)),0,0,73⟩
/-- Rotation entry 2406 in the panel certificates modulo 79. -/
noncomputable def e79x2406 : Entry := ⟨((-90,-990,645),(-165,-630,-990),(1170,-165,-90)),0,0,77⟩
/-- Rotation entry 2407 in the panel certificates modulo 79. -/
noncomputable def e79x2407 : Entry := ⟨((165,990,-630),(90,-645,-990),(1170,-90,165)),0,0,78⟩
/-- Rotation entry 2408 in the panel certificates modulo 79. -/
noncomputable def e79x2408 : Entry := ⟨((665,940,-280),(-760,280,-865),(620,-665,-760)),3,0,3⟩
/-- Rotation entry 2409 in the panel certificates modulo 79. -/
noncomputable def e79x2409 : Entry := ⟨((680,-440,-865),(-935,-580,-440),(260,-935,680)),3,0,8⟩
/-- Rotation entry 2410 in the panel certificates modulo 79. -/
noncomputable def e79x2410 : Entry := ⟨((545,-1040,-160),(-160,-260,1145),(1040,505,260)),3,0,14⟩
/-- Rotation entry 2411 in the panel certificates modulo 79. -/
noncomputable def e79x2411 : Entry := ⟨((665,-920,-340),(-980,-640,-185),(-40,385,-1120)),3,0,15⟩
/-- Rotation entry 2412 in the panel certificates modulo 79. -/
noncomputable def e79x2412 : Entry := ⟨((1040,160,545),(-505,-260,1040),(260,-1145,-160)),3,0,17⟩
/-- Rotation entry 2413 in the panel certificates modulo 79. -/
noncomputable def e79x2413 : Entry := ⟨((785,-860,-220),(-820,-815,260),(-340,-20,-1135)),3,0,25⟩
/-- Rotation entry 2414 in the panel certificates modulo 79. -/
noncomputable def e79x2414 : Entry := ⟨((940,-700,175),(-700,-815,500),(175,500,1060)),3,0,30⟩
/-- Rotation entry 2415 in the panel certificates modulo 79. -/
noncomputable def e79x2415 : Entry := ⟨((1100,400,185),(-440,1025,400),(-25,-440,1100)),3,0,32⟩
/-- Rotation entry 2416 in the panel certificates modulo 79. -/
noncomputable def e79x2416 : Entry := ⟨((185,-1100,-400),(-1100,-25,-440),(400,440,-1025)),3,0,35⟩
/-- Rotation entry 2417 in the panel certificates modulo 79. -/
noncomputable def e79x2417 : Entry := ⟨((260,-815,-820),(-1135,-20,-340),(220,860,-785)),3,0,39⟩
/-- Rotation entry 2418 in the panel certificates modulo 79. -/
noncomputable def e79x2418 : Entry := ⟨((620,760,665),(-665,-280,940),(760,-865,280)),3,0,41⟩
/-- Rotation entry 2419 in the panel certificates modulo 79. -/
noncomputable def e79x2419 : Entry := ⟨((455,-560,-940),(-1040,95,-560),(340,1040,-455)),3,0,44⟩
/-- Rotation entry 2420 in the panel certificates modulo 79. -/
noncomputable def e79x2420 : Entry := ⟨((340,-1105,-260),(-260,-340,1105),(1105,260,340)),3,0,54⟩
/-- Rotation entry 2421 in the panel certificates modulo 79. -/
noncomputable def e79x2421 : Entry := ⟨((1060,-505,160),(-440,-640,895),(295,860,760)),3,0,55⟩
/-- Rotation entry 2422 in the panel certificates modulo 79. -/
noncomputable def e79x2422 : Entry := ⟨((640,-385,-920),(-185,-1120,340),(-980,-40,-665)),3,0,61⟩
/-- Rotation entry 2423 in the panel certificates modulo 79. -/
noncomputable def e79x2423 : Entry := ⟨((775,560,700),(-700,-200,935),(560,-1025,200)),3,0,63⟩
/-- Rotation entry 2424 in the panel certificates modulo 79. -/
noncomputable def e79x2424 : Entry := ⟨((760,-895,160),(295,440,1060),(-860,-640,505)),3,0,68⟩
/-- Rotation entry 2425 in the panel certificates modulo 79. -/
noncomputable def e79x2425 : Entry := ⟨((935,-200,-700),(-700,-560,-775),(200,-1025,560)),3,0,76⟩
/-- Rotation entry 2426 in the panel certificates modulo 79. -/
noncomputable def e79x2426 : Entry := ⟨((440,295,-1060),(-895,760,-160),(640,860,505)),3,0,80⟩
/-- Rotation entry 2427 in the panel certificates modulo 79. -/
noncomputable def e79x2427 : Entry := ⟨((510,-1035,-270),(-270,-414,1077),(1035,402,414)),0,6,12⟩
/-- Rotation entry 2428 in the panel certificates modulo 79. -/
noncomputable def e79x2428 : Entry := ⟨((1035,90,-570),(-570,342,-981),(90,1131,342)),0,6,21⟩
/-- Rotation entry 2429 in the panel certificates modulo 79. -/
noncomputable def e79x2429 : Entry := ⟨((165,-1098,414),(90,-405,-1110),(1170,186,27)),0,6,29⟩
/-- Rotation entry 2430 in the panel certificates modulo 79. -/
noncomputable def e79x2430 : Entry := ⟨((645,-738,-666),(-90,-834,837),(-990,-405,-510)),0,6,42⟩
/-- Rotation entry 2431 in the panel certificates modulo 79. -/
noncomputable def e79x2431 : Entry := ⟨((645,666,-738),(-990,510,-405),(90,837,834)),0,6,43⟩
/-- Rotation entry 2432 in the panel certificates modulo 79. -/
noncomputable def e79x2432 : Entry := ⟨((1110,90,405),(90,1077,-486),(405,-486,-1002)),0,6,45⟩
/-- Rotation entry 2433 in the panel certificates modulo 79. -/
noncomputable def e79x2433 : Entry := ⟨((570,549,-882),(-315,1050,450),(-990,-18,-651)),0,6,49⟩
/-- Rotation entry 2434 in the panel certificates modulo 79. -/
noncomputable def e79x2434 : Entry := ⟨((315,-450,1050),(-570,882,549),(990,651,-18)),0,6,50⟩
/-- Rotation entry 2435 in the panel certificates modulo 79. -/
noncomputable def e79x2435 : Entry := ⟨((1110,414,-27),(-405,1098,186),(90,-165,1170)),0,6,74⟩
/-- Rotation entry 2436 in the panel certificates modulo 79. -/
noncomputable def e79x2436 : Entry := ⟨((-90,-1170,-165),(-405,186,-1098),(1110,-27,-414)),0,6,75⟩
/-- Rotation entry 2437 in the panel certificates modulo 79. -/
noncomputable def e79x2437 : Entry := ⟨((570,846,-603),(90,645,990),(1035,-522,246)),0,6,79⟩
/-- Rotation entry 2438 in the panel certificates modulo 79. -/
noncomputable def e79x2438 : Entry := ⟨((0,-1185,0),(-1185,0,0),(0,0,-1185)),0,0,0⟩
/-- Rotation entry 2439 in the panel certificates modulo 79. -/
noncomputable def e79x2439 : Entry := ⟨((790,790,-395),(-395,790,790),(790,-395,790)),1,0,0⟩
/-- Rotation entry 2440 in the panel certificates modulo 79. -/
noncomputable def e79x2440 : Entry := ⟨((395,1106,-158),(-790,395,790),(790,-158,869)),2,6,0⟩
/-- Rotation entry 2441 in the panel certificates modulo 79. -/
noncomputable def e79x2441 : Entry := ⟨((790,158,-869),(395,-1106,158),(-790,-395,-790)),3,6,0⟩
/-- Rotation entry 2442 in the panel certificates modulo 79. -/
noncomputable def e79x2442 : Entry := ⟨((0,711,-948),(-1185,0,0),(0,-948,-711)),0,6,0⟩
/-- Rotation entry 2443 in the panel certificates modulo 79. -/
noncomputable def e79x2443 : Entry := ⟨((990,315,570),(405,-1110,-90),(510,270,-1035)),0,0,9⟩
/-- Rotation entry 2444 in the panel certificates modulo 79. -/
noncomputable def e79x2444 : Entry := ⟨((405,-510,-990),(-90,1035,-570),(-1110,-270,-315)),0,0,11⟩
/-- Rotation entry 2445 in the panel certificates modulo 79. -/
noncomputable def e79x2445 : Entry := ⟨((405,90,-1110),(-510,-1035,-270),(-990,570,-315)),0,0,13⟩
/-- Rotation entry 2446 in the panel certificates modulo 79. -/
noncomputable def e79x2446 : Entry := ⟨((1110,-270,-315),(405,510,990),(-90,-1035,570)),0,0,14⟩
/-- Rotation entry 2447 in the panel certificates modulo 79. -/
noncomputable def e79x2447 : Entry := ⟨((-270,-1110,-315),(510,-405,990),(1035,-90,-570)),0,0,30⟩
/-- Rotation entry 2448 in the panel certificates modulo 79. -/
noncomputable def e79x2448 : Entry := ⟨((1035,-570,90),(510,990,405),(270,315,-1110)),0,0,31⟩
/-- Rotation entry 2449 in the panel certificates modulo 79. -/
noncomputable def e79x2449 : Entry := ⟨((1035,-270,-510),(-90,-1110,405),(570,315,990)),0,0,32⟩
/-- Rotation entry 2450 in the panel certificates modulo 79. -/
noncomputable def e79x2450 : Entry := ⟨((510,-270,-1035),(405,1110,-90),(990,-315,570)),0,0,34⟩
/-- Rotation entry 2451 in the panel certificates modulo 79. -/
noncomputable def e79x2451 : Entry := ⟨((990,315,-570),(510,270,1035),(405,-1110,90)),0,0,39⟩
/-- Rotation entry 2452 in the panel certificates modulo 79. -/
noncomputable def e79x2452 : Entry := ⟨((990,-510,405),(570,1035,-90),(-315,270,1110)),0,0,43⟩
/-- Rotation entry 2453 in the panel certificates modulo 79. -/
noncomputable def e79x2453 : Entry := ⟨((-270,-1035,-510),(-315,570,-990),(1110,-90,-405)),0,0,44⟩
/-- Rotation entry 2454 in the panel certificates modulo 79. -/
noncomputable def e79x2454 : Entry := ⟨((1050,-450,315),(-450,-315,1050),(315,1050,450)),0,0,52⟩
/-- Rotation entry 2455 in the panel certificates modulo 79. -/
noncomputable def e79x2455 : Entry := ⟨((-165,-1170,-90),(630,-165,990),(990,-90,-645)),0,0,57⟩
/-- Rotation entry 2456 in the panel certificates modulo 79. -/
noncomputable def e79x2456 : Entry := ⟨((1170,165,90),(90,-990,645),(165,-630,-990)),0,0,80⟩
/-- Rotation entry 2457 in the panel certificates modulo 79. -/
noncomputable def e79x2457 : Entry := ⟨((500,-815,-700),(-1060,-500,-175),(-175,700,-940)),3,0,1⟩
/-- Rotation entry 2458 in the panel certificates modulo 79. -/
noncomputable def e79x2458 : Entry := ⟨((1025,400,440),(440,-1100,-25),(400,185,-1100)),3,0,2⟩
/-- Rotation entry 2459 in the panel certificates modulo 79. -/
noncomputable def e79x2459 : Entry := ⟨((-185,-640,-980),(340,920,-665),(1120,-385,40)),3,0,26⟩
/-- Rotation entry 2460 in the panel certificates modulo 79. -/
noncomputable def e79x2460 : Entry := ⟨((-295,-440,-1060),(-860,-640,505),(760,-895,160)),3,0,68⟩
/-- Rotation entry 2461 in the panel certificates modulo 79. -/
noncomputable def e79x2461 : Entry := ⟨((775,-700,-560),(560,-200,1025),(-700,-935,200)),3,0,79⟩
/-- Rotation entry 2462 in the panel certificates modulo 79. -/
noncomputable def e79x2462 : Entry := ⟨((405,-486,-1002),(-90,-1077,486),(-1110,-90,-405)),0,6,45⟩
/-- Rotation entry 2463 in the panel certificates modulo 79. -/
noncomputable def e79x2463 : Entry := ⟨((158,-790,-869),(-1106,-395,158),(395,-790,790)),2,3,0⟩
/-- Rotation entry 2464 in the panel certificates modulo 79. -/
noncomputable def e79x2464 : Entry := ⟨((315,990,-570),(-1110,405,90),(270,510,1035)),0,0,2⟩
/-- Rotation entry 2465 in the panel certificates modulo 79. -/
noncomputable def e79x2465 : Entry := ⟨((1110,90,-405),(270,-1035,510),(-315,-570,-990)),0,0,3⟩
/-- Rotation entry 2466 in the panel certificates modulo 79. -/
noncomputable def e79x2466 : Entry := ⟨((-315,270,-1110),(-990,510,405),(-570,-1035,-90)),0,0,5⟩
/-- Rotation entry 2467 in the panel certificates modulo 79. -/
noncomputable def e79x2467 : Entry := ⟨((-570,90,-1035),(315,-1110,-270),(990,405,-510)),0,0,8⟩
/-- Rotation entry 2468 in the panel certificates modulo 79. -/
noncomputable def e79x2468 : Entry := ⟨((-90,-570,-1035),(-1110,-315,270),(405,-990,510)),0,0,10⟩
/-- Rotation entry 2469 in the panel certificates modulo 79. -/
noncomputable def e79x2469 : Entry := ⟨((-405,90,-1110),(-990,-570,315),(510,-1035,-270)),0,0,12⟩
/-- Rotation entry 2470 in the panel certificates modulo 79. -/
noncomputable def e79x2470 : Entry := ⟨((90,1035,-570),(-1110,270,315),(-405,-510,-990)),0,0,14⟩
/-- Rotation entry 2471 in the panel certificates modulo 79. -/
noncomputable def e79x2471 : Entry := ⟨((90,-570,-1035),(-405,-990,510),(-1110,315,-270)),0,0,15⟩
/-- Rotation entry 2472 in the panel certificates modulo 79. -/
noncomputable def e79x2472 : Entry := ⟨((-270,-315,-1110),(-1035,570,90),(510,990,-405)),0,0,17⟩
/-- Rotation entry 2473 in the panel certificates modulo 79. -/
noncomputable def e79x2473 : Entry := ⟨((570,990,-315),(1035,-510,270),(90,-405,-1110)),0,0,29⟩
/-- Rotation entry 2474 in the panel certificates modulo 79. -/
noncomputable def e79x2474 : Entry := ⟨((510,-270,-1035),(405,1110,-90),(-990,315,-570)),0,0,34⟩
/-- Rotation entry 2475 in the panel certificates modulo 79. -/
noncomputable def e79x2475 : Entry := ⟨((90,570,-1035),(1110,315,270),(405,-990,-510)),0,0,40⟩
/-- Rotation entry 2476 in the panel certificates modulo 79. -/
noncomputable def e79x2476 : Entry := ⟨((570,1035,-90),(990,-510,405),(315,-270,-1110)),0,0,43⟩
/-- Rotation entry 2477 in the panel certificates modulo 79. -/
noncomputable def e79x2477 : Entry := ⟨((270,510,-1035),(315,990,570),(-1110,405,-90)),0,0,48⟩
/-- Rotation entry 2478 in the panel certificates modulo 79. -/
noncomputable def e79x2478 : Entry := ⟨((-450,315,-1050),(-1050,-450,315),(315,-1050,-450)),0,0,49⟩
/-- Rotation entry 2479 in the panel certificates modulo 79. -/
noncomputable def e79x2479 : Entry := ⟨((-315,450,-1050),(-1050,315,450),(-450,-1050,-315)),0,0,50⟩
/-- Rotation entry 2480 in the panel certificates modulo 79. -/
noncomputable def e79x2480 : Entry := ⟨((1050,315,450),(450,-1050,-315),(315,450,-1050)),0,0,51⟩
/-- Rotation entry 2481 in the panel certificates modulo 79. -/
noncomputable def e79x2481 : Entry := ⟨((450,-1050,315),(315,450,1050),(1050,315,-450)),0,0,53⟩
/-- Rotation entry 2482 in the panel certificates modulo 79. -/
noncomputable def e79x2482 : Entry := ⟨((315,1050,-450),(-1050,450,315),(-450,-315,-1050)),0,0,54⟩
/-- Rotation entry 2483 in the panel certificates modulo 79. -/
noncomputable def e79x2483 : Entry := ⟨((990,90,-645),(165,-1170,90),(630,165,990)),0,0,65⟩
/-- Rotation entry 2484 in the panel certificates modulo 79. -/
noncomputable def e79x2484 : Entry := ⟨((-90,-165,-1170),(-990,-630,165),(-645,990,-90)),0,0,69⟩
/-- Rotation entry 2485 in the panel certificates modulo 79. -/
noncomputable def e79x2485 : Entry := ⟨((990,-630,-165),(645,990,90),(-90,165,-1170)),0,0,74⟩
/-- Rotation entry 2486 in the panel certificates modulo 79. -/
noncomputable def e79x2486 : Entry := ⟨((90,-165,-1170),(-645,-990,90),(-990,630,-165)),0,0,76⟩
/-- Rotation entry 2487 in the panel certificates modulo 79. -/
noncomputable def e79x2487 : Entry := ⟨((-165,-630,-990),(-1170,165,90),(-90,-990,645)),0,0,77⟩
/-- Rotation entry 2488 in the panel certificates modulo 79. -/
noncomputable def e79x2488 : Entry := ⟨((-90,-645,-990),(-1170,-90,165),(165,-990,630)),0,0,79⟩
/-- Rotation entry 2489 in the panel certificates modulo 79. -/
noncomputable def e79x2489 : Entry := ⟨((-280,-665,-940),(-760,-620,665),(865,-760,280)),3,0,16⟩
/-- Rotation entry 2490 in the panel certificates modulo 79. -/
noncomputable def e79x2490 : Entry := ⟨((940,665,280),(-665,620,760),(-280,760,-865)),3,0,18⟩
/-- Rotation entry 2491 in the panel certificates modulo 79. -/
noncomputable def e79x2491 : Entry := ⟨((760,665,-620),(-280,940,665),(865,-280,760)),3,0,38⟩
/-- Rotation entry 2492 in the panel certificates modulo 79. -/
noncomputable def e79x2492 : Entry := ⟨((700,200,-935),(775,560,700),(-560,1025,-200)),3,0,63⟩
/-- Rotation entry 2493 in the panel certificates modulo 79. -/
noncomputable def e79x2493 : Entry := ⟨((1060,440,295),(-505,640,860),(-160,895,-760)),3,0,70⟩
/-- Rotation entry 2494 in the panel certificates modulo 79. -/
noncomputable def e79x2494 : Entry := ⟨((-200,560,-1025),(-700,775,560),(935,700,200)),3,0,75⟩
/-- Rotation entry 2495 in the panel certificates modulo 79. -/
noncomputable def e79x2495 : Entry := ⟨((1145,160,-260),(260,-1040,505),(160,545,1040)),4,0,1⟩
/-- Rotation entry 2496 in the panel certificates modulo 79. -/
noncomputable def e79x2496 : Entry := ⟨((455,340,-1040),(940,455,560),(-560,1040,95)),4,0,16⟩
/-- Rotation entry 2497 in the panel certificates modulo 79. -/
noncomputable def e79x2497 : Entry := ⟨((260,160,-1145),(-505,-1040,-260),(1040,-545,160)),4,0,21⟩
/-- Rotation entry 2498 in the panel certificates modulo 79. -/
noncomputable def e79x2498 : Entry := ⟨((340,20,-1135),(-785,860,-220),(820,815,260)),4,0,23⟩
/-- Rotation entry 2499 in the panel certificates modulo 79. -/
noncomputable def e79x2499 : Entry := ⟨((935,-680,-260),(-440,-865,680),(-580,-440,-935)),4,0,37⟩
/-- Rotation entry 2500 in the panel certificates modulo 79. -/
noncomputable def e79x2500 : Entry := ⟨((260,820,-815),(220,785,860),(1135,-340,20)),4,0,38⟩
/-- Rotation entry 2501 in the panel certificates modulo 79. -/
noncomputable def e79x2501 : Entry := ⟨((-340,-455,-1040),(455,940,-560),(1040,-560,-95)),4,0,41⟩
/-- Rotation entry 2502 in the panel certificates modulo 79. -/
noncomputable def e79x2502 : Entry := ⟨((935,580,-440),(680,-440,865),(260,-935,-680)),4,0,42⟩
/-- Rotation entry 2503 in the panel certificates modulo 79. -/
noncomputable def e79x2503 : Entry := ⟨((760,-280,-865),(-620,665,-760),(-665,-940,-280)),4,0,45⟩
/-- Rotation entry 2504 in the panel certificates modulo 79. -/
noncomputable def e79x2504 : Entry := ⟨((895,440,-640),(760,-295,860),(-160,1060,505)),4,0,55⟩
/-- Rotation entry 2505 in the panel certificates modulo 79. -/
noncomputable def e79x2505 : Entry := ⟨((-440,-295,-1060),(640,860,-505),(895,-760,-160)),4,0,63⟩
/-- Rotation entry 2506 in the panel certificates modulo 79. -/
noncomputable def e79x2506 : Entry := ⟨((200,700,-935),(-1025,560,200),(560,775,700)),4,0,68⟩
/-- Rotation entry 2507 in the panel certificates modulo 79. -/
noncomputable def e79x2507 : Entry := ⟨((-40,-665,-980),(-1120,340,-185),(-385,-920,640)),4,0,70⟩
/-- Rotation entry 2508 in the panel certificates modulo 79. -/
noncomputable def e79x2508 : Entry := ⟨((815,-860,-20),(-820,-785,340),(260,220,1135)),4,0,75⟩
/-- Rotation entry 2509 in the panel certificates modulo 79. -/
noncomputable def e79x2509 : Entry := ⟨((1077,90,-486),(90,1110,405),(-486,405,-1002)),0,3,18⟩
/-- Rotation entry 2510 in the panel certificates modulo 79. -/
noncomputable def e79x2510 : Entry := ⟨((549,1050,18),(-570,315,-990),(882,-450,-651)),0,3,23⟩
/-- Rotation entry 2511 in the panel certificates modulo 79. -/
noncomputable def e79x2511 : Entry := ⟨((510,-990,-405),(837,90,834),(666,645,-738)),0,3,26⟩
/-- Rotation entry 2512 in the panel certificates modulo 79. -/
noncomputable def e79x2512 : Entry := ⟨((1131,-90,342),(-342,-570,981),(-90,1035,570)),0,3,37⟩
/-- Rotation entry 2513 in the panel certificates modulo 79. -/
noncomputable def e79x2513 : Entry := ⟨((315,-990,-570),(-726,-630,693),(882,-165,774)),0,3,41⟩
/-- Rotation entry 2514 in the panel certificates modulo 79. -/
noncomputable def e79x2514 : Entry := ⟨((570,-90,-1035),(-603,-990,-246),(846,-645,522)),0,3,42⟩
/-- Rotation entry 2515 in the panel certificates modulo 79. -/
noncomputable def e79x2515 : Entry := ⟨((918,510,-549),(699,-270,918),(-270,1035,510)),0,3,45⟩
/-- Rotation entry 2516 in the panel certificates modulo 79. -/
noncomputable def e79x2516 : Entry := ⟨((630,165,-990),(-891,630,-462),(462,990,459)),0,3,64⟩
/-- Rotation entry 2517 in the panel certificates modulo 79. -/
noncomputable def e79x2517 : Entry := ⟨((496,545,-928),(-95,1040,560),(1072,-160,479)),4,3,25⟩
/-- Rotation entry 2518 in the panel certificates modulo 79. -/
noncomputable def e79x2518 : Entry := ⟨((940,560,455),(-721,700,628),(-28,775,-896)),4,3,35⟩
/-- Rotation entry 2519 in the panel certificates modulo 79. -/
noncomputable def e79x2519 : Entry := ⟨((0,0,-1185),(-711,948,0),(948,711,0)),0,4,0⟩
/-- Rotation entry 2520 in the panel certificates modulo 79. -/
noncomputable def e79x2520 : Entry := ⟨((1185,0,0),(0,-948,-711),(0,711,-948)),0,6,0⟩
/-- Rotation entry 2521 in the panel certificates modulo 79. -/
noncomputable def e79x2521 : Entry := ⟨((869,790,158),(158,-395,1106),(-790,790,395)),3,3,0⟩
/-- Rotation entry 2522 in the panel certificates modulo 79. -/
noncomputable def e79x2522 : Entry := ⟨((395,790,790),(-158,-790,869),(1106,-395,-158)),4,3,0⟩
/-- Rotation entry 2523 in the panel certificates modulo 79. -/
noncomputable def e79x2523 : Entry := ⟨((315,1110,270),(-990,405,-510),(570,90,-1035)),0,0,1⟩
/-- Rotation entry 2524 in the panel certificates modulo 79. -/
noncomputable def e79x2524 : Entry := ⟨((-315,990,-570),(-1110,-405,-90),(270,-510,-1035)),0,0,7⟩
/-- Rotation entry 2525 in the panel certificates modulo 79. -/
noncomputable def e79x2525 : Entry := ⟨((990,405,-510),(315,-1110,-270),(-570,90,-1035)),0,0,8⟩
/-- Rotation entry 2526 in the panel certificates modulo 79. -/
noncomputable def e79x2526 : Entry := ⟨((-90,1035,-570),(405,-510,-990),(1110,270,315)),0,0,11⟩
/-- Rotation entry 2527 in the panel certificates modulo 79. -/
noncomputable def e79x2527 : Entry := ⟨((990,-315,-570),(-510,270,-1035),(405,1110,90)),0,0,16⟩
/-- Rotation entry 2528 in the panel certificates modulo 79. -/
noncomputable def e79x2528 : Entry := ⟨((1035,270,-510),(90,-1110,-405),(570,-315,990)),0,0,23⟩
/-- Rotation entry 2529 in the panel certificates modulo 79. -/
noncomputable def e79x2529 : Entry := ⟨((-90,1110,-405),(-570,315,990),(1035,270,510)),0,0,25⟩
/-- Rotation entry 2530 in the panel certificates modulo 79. -/
noncomputable def e79x2530 : Entry := ⟨((90,570,-1035),(405,-990,-510),(1110,315,270)),0,0,40⟩
/-- Rotation entry 2531 in the panel certificates modulo 79. -/
noncomputable def e79x2531 : Entry := ⟨((450,1050,315),(-1050,315,450),(315,-450,1050)),0,0,50⟩
/-- Rotation entry 2532 in the panel certificates modulo 79. -/
noncomputable def e79x2532 : Entry := ⟨((315,1050,-450),(-1050,450,315),(450,315,1050)),0,0,54⟩
/-- Rotation entry 2533 in the panel certificates modulo 79. -/
noncomputable def e79x2533 : Entry := ⟨((-315,1050,-450),(-450,315,1050),(1050,450,315)),0,0,55⟩
/-- Rotation entry 2534 in the panel certificates modulo 79. -/
noncomputable def e79x2534 : Entry := ⟨((1050,-315,450),(315,-450,-1050),(450,1050,-315)),0,0,56⟩
/-- Rotation entry 2535 in the panel certificates modulo 79. -/
noncomputable def e79x2535 : Entry := ⟨((990,645,-90),(630,-990,-165),(165,-90,1170)),0,0,61⟩
/-- Rotation entry 2536 in the panel certificates modulo 79. -/
noncomputable def e79x2536 : Entry := ⟨((990,-630,-165),(-90,165,-1170),(645,990,90)),0,0,74⟩
/-- Rotation entry 2537 in the panel certificates modulo 79. -/
noncomputable def e79x2537 : Entry := ⟨((90,1170,165),(-990,165,-630),(645,90,-990)),0,0,75⟩
/-- Rotation entry 2538 in the panel certificates modulo 79. -/
noncomputable def e79x2538 : Entry := ⟨((1170,90,-165),(165,-990,630),(-90,-645,-990)),0,0,79⟩
/-- Rotation entry 2539 in the panel certificates modulo 79. -/
noncomputable def e79x2539 : Entry := ⟨((980,-640,-185),(665,920,340),(40,385,-1120)),2,0,10⟩
/-- Rotation entry 2540 in the panel certificates modulo 79. -/
noncomputable def e79x2540 : Entry := ⟨((500,-1060,175),(-815,-500,-700),(700,175,-940)),2,0,15⟩
/-- Rotation entry 2541 in the panel certificates modulo 79. -/
noncomputable def e79x2541 : Entry := ⟨((95,560,-1040),(560,-940,-455),(1040,455,340)),2,0,29⟩
/-- Rotation entry 2542 in the panel certificates modulo 79. -/
noncomputable def e79x2542 : Entry := ⟨((280,940,665),(760,-665,620),(865,280,-760)),2,0,35⟩
/-- Rotation entry 2543 in the panel certificates modulo 79. -/
noncomputable def e79x2543 : Entry := ⟨((665,-340,-920),(-40,-1120,385),(980,185,640)),2,0,37⟩
/-- Rotation entry 2544 in the panel certificates modulo 79. -/
noncomputable def e79x2544 : Entry := ⟨((860,-220,-785),(20,-1135,340),(815,260,820)),2,0,41⟩
/-- Rotation entry 2545 in the panel certificates modulo 79. -/
noncomputable def e79x2545 : Entry := ⟨((1145,-160,-260),(260,1040,505),(-160,545,-1040)),2,0,42⟩
/-- Rotation entry 2546 in the panel certificates modulo 79. -/
noncomputable def e79x2546 : Entry := ⟨((440,-25,-1100),(-1025,-440,-400),(-400,1100,-185)),2,0,44⟩
/-- Rotation entry 2547 in the panel certificates modulo 79. -/
noncomputable def e79x2547 : Entry := ⟨((505,160,-1060),(860,-760,295),(-640,-895,-440)),2,0,49⟩
/-- Rotation entry 2548 in the panel certificates modulo 79. -/
noncomputable def e79x2548 : Entry := ⟨((340,-785,-820),(20,860,-815),(1135,220,260)),2,0,57⟩
/-- Rotation entry 2549 in the panel certificates modulo 79. -/
noncomputable def e79x2549 : Entry := ⟨((785,-820,340),(-860,-815,20),(220,-260,-1135)),2,0,59⟩
/-- Rotation entry 2550 in the panel certificates modulo 79. -/
noncomputable def e79x2550 : Entry := ⟨((340,-185,-1120),(-665,-980,-40),(-920,640,-385)),2,0,63⟩
/-- Rotation entry 2551 in the panel certificates modulo 79. -/
noncomputable def e79x2551 : Entry := ⟨((-185,340,-1120),(-640,920,385),(980,665,40)),2,0,68⟩
/-- Rotation entry 2552 in the panel certificates modulo 79. -/
noncomputable def e79x2552 : Entry := ⟨((-440,295,-1060),(-895,-760,160),(640,-860,-505)),2,0,77⟩
/-- Rotation entry 2553 in the panel certificates modulo 79. -/
noncomputable def e79x2553 : Entry := ⟨((1098,-165,-414),(-186,-1170,-27),(-405,90,-1110)),0,3,12⟩
/-- Rotation entry 2554 in the panel certificates modulo 79. -/
noncomputable def e79x2554 : Entry := ⟨((1134,315,138),(270,-1110,315),(-213,270,1134)),0,3,21⟩
/-- Rotation entry 2555 in the panel certificates modulo 79. -/
noncomputable def e79x2555 : Entry := ⟨((270,1110,315),(-213,-270,1134),(1134,-315,138)),0,3,30⟩
/-- Rotation entry 2556 in the panel certificates modulo 79. -/
noncomputable def e79x2556 : Entry := ⟨((1002,-405,-486),(-405,-1110,90),(-486,90,-1077)),0,3,34⟩
/-- Rotation entry 2557 in the panel certificates modulo 79. -/
noncomputable def e79x2557 : Entry := ⟨((-699,270,-918),(-270,1035,510),(918,510,-549)),0,3,45⟩
/-- Rotation entry 2558 in the panel certificates modulo 79. -/
noncomputable def e79x2558 : Entry := ⟨((158,790,-869),(395,790,790),(-1106,395,158)),4,3,0⟩
/-- Rotation entry 2559 in the panel certificates modulo 79. -/
noncomputable def e79x2559 : Entry := ⟨((-510,405,-990),(-1035,90,570),(270,1110,315)),0,0,30⟩
/-- Rotation entry 2560 in the panel certificates modulo 79. -/
noncomputable def e79x2560 : Entry := ⟨((865,280,-760),(760,-665,620),(280,940,665)),2,0,35⟩
/-- Rotation entry 2561 in the panel certificates modulo 79. -/
noncomputable def e79x2561 : Entry := ⟨((640,-440,-895),(-860,295,-760),(-505,-1060,160)),2,0,53⟩
/-- Rotation entry 2562 in the panel certificates modulo 79. -/
noncomputable def e79x2562 : Entry := ⟨((820,-785,-340),(-260,220,-1135),(815,860,-20)),2,0,73⟩
/-- Rotation entry 2563 in the panel certificates modulo 79. -/
noncomputable def e79x2563 : Entry := ⟨((594,-405,-942),(-990,-510,-405),(267,-990,594)),0,3,4⟩
/-- Rotation entry 2564 in the panel certificates modulo 79. -/
noncomputable def e79x2564 : Entry := ⟨((570,-990,315),(-693,-630,-726),(774,165,-882)),0,3,28⟩
/-- Rotation entry 2565 in the panel certificates modulo 79. -/
noncomputable def e79x2565 : Entry := ⟨((549,510,918),(510,-1035,270),(918,270,-699)),0,3,38⟩
/-- Rotation entry 2566 in the panel certificates modulo 79. -/
noncomputable def e79x2566 : Entry := ⟨((522,-1035,-246),(-645,-90,-990),(846,570,-603)),0,3,72⟩
/-- Rotation entry 2567 in the panel certificates modulo 79. -/
noncomputable def e79x2567 : Entry := ⟨((175,-940,-700),(1060,-175,500),(500,700,-815)),4,0,5⟩
/-- Rotation entry 2568 in the panel certificates modulo 79. -/
noncomputable def e79x2568 : Entry := ⟨((760,665,620),(280,-940,665),(865,-280,-760)),4,0,12⟩
/-- Rotation entry 2569 in the panel certificates modulo 79. -/
noncomputable def e79x2569 : Entry := ⟨((940,455,560),(-455,-340,1040),(560,-1040,-95)),4,0,16⟩
/-- Rotation entry 2570 in the panel certificates modulo 79. -/
noncomputable def e79x2570 : Entry := ⟨((340,20,-1135),(785,-860,220),(820,815,260)),4,0,23⟩
/-- Rotation entry 2571 in the panel certificates modulo 79. -/
noncomputable def e79x2571 : Entry := ⟨((785,220,-860),(-340,1135,-20),(-820,-260,-815)),4,0,29⟩
/-- Rotation entry 2572 in the panel certificates modulo 79. -/
noncomputable def e79x2572 : Entry := ⟨((680,-935,-260),(-440,-580,935),(865,440,680)),4,0,30⟩
/-- Rotation entry 2573 in the panel certificates modulo 79. -/
noncomputable def e79x2573 : Entry := ⟨((505,-1060,-160),(-860,-295,-760),(640,440,-895)),4,0,50⟩
/-- Rotation entry 2574 in the panel certificates modulo 79. -/
noncomputable def e79x2574 : Entry := ⟨((640,860,-505),(-440,-295,-1060),(895,-760,-160)),4,0,63⟩
/-- Rotation entry 2575 in the panel certificates modulo 79. -/
noncomputable def e79x2575 : Entry := ⟨((665,-980,40),(920,640,385),(340,185,-1120)),4,0,77⟩
/-- Rotation entry 2576 in the panel certificates modulo 79. -/
noncomputable def e79x2576 : Entry := ⟨((738,645,666),(405,-990,510),(834,-90,-837)),0,3,10⟩
/-- Rotation entry 2577 in the panel certificates modulo 79. -/
noncomputable def e79x2577 : Entry := ⟨((378,1110,171),(450,-315,1050),(1029,-270,-522)),0,3,49⟩
/-- Rotation entry 2578 in the panel certificates modulo 79. -/
noncomputable def e79x2578 : Entry := ⟨((738,-405,-834),(-645,-990,-90),(666,-510,837)),0,3,74⟩
/-- Rotation entry 2579 in the panel certificates modulo 79. -/
noncomputable def e79x2579 : Entry := ⟨((0,0,-1185),(1185,0,0),(0,1185,0)),0,0,0⟩
/-- Rotation entry 2580 in the panel certificates modulo 79. -/
noncomputable def e79x2580 : Entry := ⟨((948,-711,0),(0,0,1185),(711,948,0)),0,1,0⟩
/-- Rotation entry 2581 in the panel certificates modulo 79. -/
noncomputable def e79x2581 : Entry := ⟨((0,1185,0),(-948,0,711),(711,0,948)),0,2,0⟩
/-- Rotation entry 2582 in the panel certificates modulo 79. -/
noncomputable def e79x2582 : Entry := ⟨((0,948,-711),(0,711,948),(-1185,0,0)),0,5,0⟩
/-- Rotation entry 2583 in the panel certificates modulo 79. -/
noncomputable def e79x2583 : Entry := ⟨((-405,90,-1110),(-990,-570,315),(-510,1035,270)),0,0,12⟩
/-- Rotation entry 2584 in the panel certificates modulo 79. -/
noncomputable def e79x2584 : Entry := ⟨((-510,1035,-270),(990,570,315),(405,-90,-1110)),0,0,38⟩
/-- Rotation entry 2585 in the panel certificates modulo 79. -/
noncomputable def e79x2585 : Entry := ⟨((165,990,-630),(90,-645,-990),(-1170,90,-165)),0,0,78⟩
/-- Rotation entry 2586 in the panel certificates modulo 79. -/
noncomputable def e79x2586 : Entry := ⟨((175,-500,-1060),(700,-815,500),(940,700,-175)),2,0,27⟩
/-- Rotation entry 2587 in the panel certificates modulo 79. -/
noncomputable def e79x2587 : Entry := ⟨((1110,-315,270),(-378,-450,1029),(171,1050,522)),0,3,15⟩
/-- Rotation entry 2588 in the panel certificates modulo 79. -/
noncomputable def e79x2588 : Entry := ⟨((165,990,630),(774,-570,693),(882,315,-726)),0,3,59⟩
/-- Rotation entry 2589 in the panel certificates modulo 79. -/
noncomputable def e79x2589 : Entry := ⟨((630,990,-165),(-726,315,-882),(693,-570,-774)),0,3,66⟩
/-- Rotation entry 2590 in the panel certificates modulo 79. -/
noncomputable def e79x2590 : Entry := ⟨((846,-570,-603),(-522,-1035,246),(-645,90,-990)),0,3,70⟩
/-- Rotation entry 2591 in the panel certificates modulo 79. -/
noncomputable def e79x2591 : Entry := ⟨((270,1110,-315),(-1035,90,-570),(-510,405,990)),0,0,20⟩
/-- Rotation entry 2592 in the panel certificates modulo 79. -/
noncomputable def e79x2592 : Entry := ⟨((270,510,-1035),(315,990,570),(1110,-405,90)),0,0,48⟩
/-- Rotation entry 2593 in the panel certificates modulo 79. -/
noncomputable def e79x2593 : Entry := ⟨((1050,450,-315),(315,-1050,-450),(-450,315,-1050)),0,0,49⟩
/-- Rotation entry 2594 in the panel certificates modulo 79. -/
noncomputable def e79x2594 : Entry := ⟨((-90,990,645),(165,-630,990),(1170,165,-90)),0,0,63⟩
/-- Rotation entry 2595 in the panel certificates modulo 79. -/
noncomputable def e79x2595 : Entry := ⟨((165,1170,-90),(-990,90,-645),(-630,165,990)),0,0,68⟩
/-- Rotation entry 2596 in the panel certificates modulo 79. -/
noncomputable def e79x2596 : Entry := ⟨((990,165,630),(-645,90,990),(90,-1170,165)),0,0,73⟩
/-- Rotation entry 2597 in the panel certificates modulo 79. -/
noncomputable def e79x2597 : Entry := ⟨((440,935,580),(-680,-260,935),(-865,680,-440)),2,0,26⟩
/-- Rotation entry 2598 in the panel certificates modulo 79. -/
noncomputable def e79x2598 : Entry := ⟨((940,280,665),(-280,-865,760),(-665,760,620)),2,0,28⟩
/-- Rotation entry 2599 in the panel certificates modulo 79. -/
noncomputable def e79x2599 : Entry := ⟨((90,990,-645),(-834,-405,-738),(-837,510,666)),0,3,77⟩
/-- Rotation entry 2600 in the panel certificates modulo 79. -/
noncomputable def e79x2600 : Entry := ⟨((790,790,395),(-790,869,-158),(395,158,-1106)),2,5,0⟩
/-- Rotation entry 2601 in the panel certificates modulo 79. -/
noncomputable def e79x2601 : Entry := ⟨((790,869,-158),(-790,790,395),(-395,158,-1106)),3,5,0⟩
/-- Rotation entry 2602 in the panel certificates modulo 79. -/
noncomputable def e79x2602 : Entry := ⟨((790,395,-790),(-790,-158,-869),(-395,1106,158)),4,5,0⟩
/-- Rotation entry 2603 in the panel certificates modulo 79. -/
noncomputable def e79x2603 : Entry := ⟨((-1185,0,0),(0,-1185,0),(0,0,1185)),0,0,0⟩
/-- Rotation entry 2604 in the panel certificates modulo 79. -/
noncomputable def e79x2604 : Entry := ⟨((395,-790,-790),(790,790,-395),(-790,395,-790)),1,0,0⟩
/-- Rotation entry 2605 in the panel certificates modulo 79. -/
noncomputable def e79x2605 : Entry := ⟨((-790,395,790),(395,-790,790),(-790,-790,-395)),2,0,0⟩
/-- Rotation entry 2606 in the panel certificates modulo 79. -/
noncomputable def e79x2606 : Entry := ⟨((-790,790,-395),(-790,-395,790),(-395,-790,-790)),4,0,0⟩
/-- Rotation entry 2607 in the panel certificates modulo 79. -/
noncomputable def e79x2607 : Entry := ⟨((-948,0,711),(0,1185,0),(-711,0,-948)),0,2,0⟩
/-- Rotation entry 2608 in the panel certificates modulo 79. -/
noncomputable def e79x2608 : Entry := ⟨((-711,948,0),(0,0,-1185),(-948,-711,0)),0,4,0⟩
/-- Rotation entry 2609 in the panel certificates modulo 79. -/
noncomputable def e79x2609 : Entry := ⟨((-1185,0,0),(0,711,-948),(0,948,711)),0,6,0⟩
/-- Rotation entry 2610 in the panel certificates modulo 79. -/
noncomputable def e79x2610 : Entry := ⟨((-158,395,-1106),(790,-790,-395),(-869,-790,-158)),3,3,0⟩
/-- Rotation entry 2611 in the panel certificates modulo 79. -/
noncomputable def e79x2611 : Entry := ⟨((-990,405,-510),(315,1110,270),(-570,-90,1035)),0,0,1⟩
/-- Rotation entry 2612 in the panel certificates modulo 79. -/
noncomputable def e79x2612 : Entry := ⟨((-1110,405,90),(315,990,-570),(-270,-510,-1035)),0,0,2⟩
/-- Rotation entry 2613 in the panel certificates modulo 79. -/
noncomputable def e79x2613 : Entry := ⟨((-1110,-90,405),(270,-1035,510),(-315,-570,-990)),0,0,3⟩
/-- Rotation entry 2614 in the panel certificates modulo 79. -/
noncomputable def e79x2614 : Entry := ⟨((-315,-270,1110),(570,-1035,-90),(-990,-510,-405)),0,0,4⟩
/-- Rotation entry 2615 in the panel certificates modulo 79. -/
noncomputable def e79x2615 : Entry := ⟨((-1110,-405,-90),(-315,990,-570),(-270,510,1035)),0,0,7⟩
/-- Rotation entry 2616 in the panel certificates modulo 79. -/
noncomputable def e79x2616 : Entry := ⟨((315,-1110,-270),(-570,90,-1035),(-990,-405,510)),0,0,8⟩
/-- Rotation entry 2617 in the panel certificates modulo 79. -/
noncomputable def e79x2617 : Entry := ⟨((-90,-570,-1035),(1110,315,-270),(405,-990,510)),0,0,10⟩
/-- Rotation entry 2618 in the panel certificates modulo 79. -/
noncomputable def e79x2618 : Entry := ⟨((-510,-1035,-270),(405,90,-1110),(990,-570,315)),0,0,13⟩
/-- Rotation entry 2619 in the panel certificates modulo 79. -/
noncomputable def e79x2619 : Entry := ⟨((-1110,270,315),(90,1035,-570),(405,510,990)),0,0,14⟩
/-- Rotation entry 2620 in the panel certificates modulo 79. -/
noncomputable def e79x2620 : Entry := ⟨((-510,270,-1035),(990,-315,-570),(-405,-1110,-90)),0,0,16⟩
/-- Rotation entry 2621 in the panel certificates modulo 79. -/
noncomputable def e79x2621 : Entry := ⟨((-1035,570,90),(-270,-315,-1110),(-510,-990,405)),0,0,17⟩
/-- Rotation entry 2622 in the panel certificates modulo 79. -/
noncomputable def e79x2622 : Entry := ⟨((-1035,270,-510),(90,1110,405),(570,315,-990)),0,0,18⟩
/-- Rotation entry 2623 in the panel certificates modulo 79. -/
noncomputable def e79x2623 : Entry := ⟨((-570,-990,-315),(1035,-510,-270),(-90,405,-1110)),0,0,19⟩
/-- Rotation entry 2624 in the panel certificates modulo 79. -/
noncomputable def e79x2624 : Entry := ⟨((-1035,90,-570),(270,1110,-315),(510,-405,-990)),0,0,20⟩
/-- Rotation entry 2625 in the panel certificates modulo 79. -/
noncomputable def e79x2625 : Entry := ⟨((-1035,-90,570),(510,405,990),(270,-1110,315)),0,0,21⟩
/-- Rotation entry 2626 in the panel certificates modulo 79. -/
noncomputable def e79x2626 : Entry := ⟨((-1035,-510,-270),(-90,-405,1110),(-570,990,315)),0,0,22⟩
/-- Rotation entry 2627 in the panel certificates modulo 79. -/
noncomputable def e79x2627 : Entry := ⟨((-1035,-270,510),(570,-315,990),(-90,1110,405)),0,0,23⟩
/-- Rotation entry 2628 in the panel certificates modulo 79. -/
noncomputable def e79x2628 : Entry := ⟨((-570,315,990),(-90,1110,-405),(-1035,-270,-510)),0,0,25⟩
/-- Rotation entry 2629 in the panel certificates modulo 79. -/
noncomputable def e79x2629 : Entry := ⟨((-510,990,405),(270,-315,1110),(-1035,-570,90)),0,0,26⟩
/-- Rotation entry 2630 in the panel certificates modulo 79. -/
noncomputable def e79x2630 : Entry := ⟨((-1035,-510,270),(90,405,1110),(-570,990,-315)),0,0,28⟩
/-- Rotation entry 2631 in the panel certificates modulo 79. -/
noncomputable def e79x2631 : Entry := ⟨((-570,-990,315),(-90,405,1110),(1035,-510,270)),0,0,29⟩
/-- Rotation entry 2632 in the panel certificates modulo 79. -/
noncomputable def e79x2632 : Entry := ⟨((-1035,90,570),(-510,405,-990),(-270,-1110,-315)),0,0,30⟩
/-- Rotation entry 2633 in the panel certificates modulo 79. -/
noncomputable def e79x2633 : Entry := ⟨((-90,-1110,405),(1035,-270,-510),(-570,-315,-990)),0,0,32⟩
/-- Rotation entry 2634 in the panel certificates modulo 79. -/
noncomputable def e79x2634 : Entry := ⟨((-405,-990,-510),(-90,570,-1035),(-1110,315,270)),0,0,33⟩
/-- Rotation entry 2635 in the panel certificates modulo 79. -/
noncomputable def e79x2635 : Entry := ⟨((-990,570,315),(-510,-1035,270),(-405,-90,-1110)),0,0,35⟩
/-- Rotation entry 2636 in the panel certificates modulo 79. -/
noncomputable def e79x2636 : Entry := ⟨((-405,-510,990),(1110,-270,315),(-90,-1035,-570)),0,0,36⟩
/-- Rotation entry 2637 in the panel certificates modulo 79. -/
noncomputable def e79x2637 : Entry := ⟨((90,-1035,-570),(405,-510,990),(-1110,-270,315)),0,0,37⟩
/-- Rotation entry 2638 in the panel certificates modulo 79. -/
noncomputable def e79x2638 : Entry := ⟨((-510,1035,-270),(-405,90,1110),(-990,-570,-315)),0,0,38⟩
/-- Rotation entry 2639 in the panel certificates modulo 79. -/
noncomputable def e79x2639 : Entry := ⟨((-990,-315,570),(510,270,1035),(405,-1110,90)),0,0,39⟩
/-- Rotation entry 2640 in the panel certificates modulo 79. -/
noncomputable def e79x2640 : Entry := ⟨((405,-990,-510),(90,570,-1035),(-1110,-315,-270)),0,0,40⟩
/-- Rotation entry 2641 in the panel certificates modulo 79. -/
noncomputable def e79x2641 : Entry := ⟨((-1110,-405,90),(-315,990,570),(270,-510,1035)),0,0,41⟩
/-- Rotation entry 2642 in the panel certificates modulo 79. -/
noncomputable def e79x2642 : Entry := ⟨((-990,-405,-510),(-570,90,1035),(-315,1110,-270)),0,0,42⟩
/-- Rotation entry 2643 in the panel certificates modulo 79. -/
noncomputable def e79x2643 : Entry := ⟨((-570,-1035,90),(-315,270,1110),(990,-510,405)),0,0,43⟩
/-- Rotation entry 2644 in the panel certificates modulo 79. -/
noncomputable def e79x2644 : Entry := ⟨((-315,570,-990),(-270,-1035,-510),(-1110,90,405)),0,0,44⟩
/-- Rotation entry 2645 in the panel certificates modulo 79. -/
noncomputable def e79x2645 : Entry := ⟨((-990,405,510),(-315,-1110,270),(-570,-90,-1035)),0,0,47⟩
/-- Rotation entry 2646 in the panel certificates modulo 79. -/
noncomputable def e79x2646 : Entry := ⟨((-315,-450,1050),(450,-1050,-315),(-1050,-315,-450)),0,0,51⟩
/-- Rotation entry 2647 in the panel certificates modulo 79. -/
noncomputable def e79x2647 : Entry := ⟨((-450,-315,1050),(315,1050,450),(-1050,450,-315)),0,0,52⟩
/-- Rotation entry 2648 in the panel certificates modulo 79. -/
noncomputable def e79x2648 : Entry := ⟨((-315,-450,-1050),(1050,315,-450),(450,-1050,315)),0,0,53⟩
/-- Rotation entry 2649 in the panel certificates modulo 79. -/
noncomputable def e79x2649 : Entry := ⟨((-1050,450,315),(315,1050,-450),(450,315,1050)),0,0,54⟩
/-- Rotation entry 2650 in the panel certificates modulo 79. -/
noncomputable def e79x2650 : Entry := ⟨((-450,315,1050),(-315,1050,-450),(-1050,-450,-315)),0,0,55⟩
/-- Rotation entry 2651 in the panel certificates modulo 79. -/
noncomputable def e79x2651 : Entry := ⟨((315,-450,-1050),(1050,-315,450),(-450,-1050,315)),0,0,56⟩
/-- Rotation entry 2652 in the panel certificates modulo 79. -/
noncomputable def e79x2652 : Entry := ⟨((-90,-990,-645),(165,630,-990),(-1170,165,-90)),0,0,58⟩
/-- Rotation entry 2653 in the panel certificates modulo 79. -/
noncomputable def e79x2653 : Entry := ⟨((-165,-990,-630),(90,-645,990),(-1170,90,165)),0,0,59⟩
/-- Rotation entry 2654 in the panel certificates modulo 79. -/
noncomputable def e79x2654 : Entry := ⟨((-990,645,-90),(630,990,165),(-165,-90,1170)),0,0,60⟩
/-- Rotation entry 2655 in the panel certificates modulo 79. -/
noncomputable def e79x2655 : Entry := ⟨((-1170,-90,-165),(-90,-645,990),(165,-990,-630)),0,0,62⟩
/-- Rotation entry 2656 in the panel certificates modulo 79. -/
noncomputable def e79x2656 : Entry := ⟨((-1170,-165,90),(165,-630,990),(90,-990,-645)),0,0,63⟩
/-- Rotation entry 2657 in the panel certificates modulo 79. -/
noncomputable def e79x2657 : Entry := ⟨((165,-1170,-90),(630,165,-990),(-990,-90,-645)),0,0,64⟩
/-- Rotation entry 2658 in the panel certificates modulo 79. -/
noncomputable def e79x2658 : Entry := ⟨((165,-1170,90),(990,90,-645),(-630,-165,-990)),0,0,65⟩
/-- Rotation entry 2659 in the panel certificates modulo 79. -/
noncomputable def e79x2659 : Entry := ⟨((-990,645,90),(165,90,1170),(-630,-990,165)),0,0,66⟩
/-- Rotation entry 2660 in the panel certificates modulo 79. -/
noncomputable def e79x2660 : Entry := ⟨((-990,-645,-90),(-165,90,1170),(-630,990,-165)),0,0,67⟩
/-- Rotation entry 2661 in the panel certificates modulo 79. -/
noncomputable def e79x2661 : Entry := ⟨((-990,90,-645),(165,1170,-90),(630,-165,-990)),0,0,68⟩
/-- Rotation entry 2662 in the panel certificates modulo 79. -/
noncomputable def e79x2662 : Entry := ⟨((-990,-630,165),(645,-990,90),(-90,-165,-1170)),0,0,69⟩
/-- Rotation entry 2663 in the panel certificates modulo 79. -/
noncomputable def e79x2663 : Entry := ⟨((-645,990,90),(90,165,-1170),(-990,-630,-165)),0,0,71⟩
/-- Rotation entry 2664 in the panel certificates modulo 79. -/
noncomputable def e79x2664 : Entry := ⟨((-90,165,-1170),(990,-630,-165),(-645,-990,-90)),0,0,74⟩
/-- Rotation entry 2665 in the panel certificates modulo 79. -/
noncomputable def e79x2665 : Entry := ⟨((-990,165,-630),(90,1170,165),(645,90,-990)),0,0,75⟩
/-- Rotation entry 2666 in the panel certificates modulo 79. -/
noncomputable def e79x2666 : Entry := ⟨((-645,-990,90),(90,-165,-1170),(990,-630,165)),0,0,76⟩
/-- Rotation entry 2667 in the panel certificates modulo 79. -/
noncomputable def e79x2667 : Entry := ⟨((-165,-630,-990),(-90,-990,645),(-1170,165,90)),0,0,77⟩
/-- Rotation entry 2668 in the panel certificates modulo 79. -/
noncomputable def e79x2668 : Entry := ⟨((90,-645,-990),(165,990,-630),(-1170,90,-165)),0,0,78⟩
/-- Rotation entry 2669 in the panel certificates modulo 79. -/
noncomputable def e79x2669 : Entry := ⟨((-400,-1025,440),(185,400,1100),(1100,-440,-25)),3,0,9⟩
/-- Rotation entry 2670 in the panel certificates modulo 79. -/
noncomputable def e79x2670 : Entry := ⟨((-505,-1040,260),(1040,-545,-160),(260,160,1145)),3,0,27⟩
/-- Rotation entry 2671 in the panel certificates modulo 79. -/
noncomputable def e79x2671 : Entry := ⟨((-865,-680,440),(440,-935,-580),(680,-260,935)),3,0,31⟩
/-- Rotation entry 2672 in the panel certificates modulo 79. -/
noncomputable def e79x2672 : Entry := ⟨((-940,-455,560),(455,340,1040),(560,-1040,95)),3,0,34⟩
/-- Rotation entry 2673 in the panel certificates modulo 79. -/
noncomputable def e79x2673 : Entry := ⟨((-1025,440,400),(440,25,1100),(-400,-1100,185)),3,0,45⟩
/-- Rotation entry 2674 in the panel certificates modulo 79. -/
noncomputable def e79x2674 : Entry := ⟨((-20,-1135,340),(-815,260,820),(-860,-220,-785)),3,0,48⟩
/-- Rotation entry 2675 in the panel certificates modulo 79. -/
noncomputable def e79x2675 : Entry := ⟨((-760,295,860),(-160,1060,-505),(-895,-440,-640)),3,0,49⟩
/-- Rotation entry 2676 in the panel certificates modulo 79. -/
noncomputable def e79x2676 : Entry := ⟨((-385,-920,-640),(-40,-665,980),(1120,-340,-185)),3,0,73⟩
/-- Rotation entry 2677 in the panel certificates modulo 79. -/
noncomputable def e79x2677 : Entry := ⟨((-895,760,-160),(440,295,-1060),(-640,-860,-505)),3,0,80⟩
/-- Rotation entry 2678 in the panel certificates modulo 79. -/
noncomputable def e79x2678 : Entry := ⟨((-1077,414,270),(270,1035,-510),(414,402,1035)),0,1,6⟩
/-- Rotation entry 2679 in the panel certificates modulo 79. -/
noncomputable def e79x2679 : Entry := ⟨((-18,-549,-1050),(990,570,-315),(-651,882,-450)),0,1,12⟩
/-- Rotation entry 2680 in the panel certificates modulo 79. -/
noncomputable def e79x2680 : Entry := ⟨((-1134,138,-315),(213,1134,-270),(-270,315,1110)),0,1,24⟩
/-- Rotation entry 2681 in the panel certificates modulo 79. -/
noncomputable def e79x2681 : Entry := ⟨((-315,-270,-1110),(1134,-213,-270),(-138,-1134,315)),0,1,46⟩
/-- Rotation entry 2682 in the panel certificates modulo 79. -/
noncomputable def e79x2682 : Entry := ⟨((246,-522,-1035),(-603,846,-570),(-990,-645,90)),0,1,61⟩
/-- Rotation entry 2683 in the panel certificates modulo 79. -/
noncomputable def e79x2683 : Entry := ⟨((-645,90,-990),(-666,837,510),(-738,-834,405)),0,1,70⟩
/-- Rotation entry 2684 in the panel certificates modulo 79. -/
noncomputable def e79x2684 : Entry := ⟨((-1179,78,-90),(78,-171,-1170),(90,1170,-165)),0,1,72⟩
/-- Rotation entry 2685 in the panel certificates modulo 79. -/
noncomputable def e79x2685 : Entry := ⟨((-405,-486,1002),(90,-1077,-486),(-1110,90,-405)),0,5,6⟩
/-- Rotation entry 2686 in the panel certificates modulo 79. -/
noncomputable def e79x2686 : Entry := ⟨((-630,693,-726),(990,570,-315),(165,-774,-882)),0,5,12⟩
/-- Rotation entry 2687 in the panel certificates modulo 79. -/
noncomputable def e79x2687 : Entry := ⟨((-990,-267,594),(405,594,942),(-510,990,-405)),0,5,24⟩
/-- Rotation entry 2688 in the panel certificates modulo 79. -/
noncomputable def e79x2688 : Entry := ⟨((-450,-1029,378),(315,270,1110),(1050,-522,-171)),0,5,46⟩
/-- Rotation entry 2689 in the panel certificates modulo 79. -/
noncomputable def e79x2689 : Entry := ⟨((-570,774,-693),(990,165,-630),(-315,-882,-726)),0,5,70⟩
/-- Rotation entry 2690 in the panel certificates modulo 79. -/
noncomputable def e79x2690 : Entry := ⟨((-90,-1170,165),(405,-186,-1098),(-1110,27,-414)),0,5,72⟩
/-- Rotation entry 2691 in the panel certificates modulo 79. -/
noncomputable def e79x2691 : Entry := ⟨((-990,-459,-462),(630,-462,-891),(165,-990,630)),0,5,79⟩
/-- Rotation entry 2692 in the panel certificates modulo 79. -/
noncomputable def e79x2692 : Entry := ⟨((-711,0,948),(948,0,711),(0,1185,0)),0,3,0⟩
/-- Rotation entry 2693 in the panel certificates modulo 79. -/
noncomputable def e79x2693 : Entry := ⟨((-158,-869,790),(1106,158,395),(-395,790,790)),1,1,0⟩
/-- Rotation entry 2694 in the panel certificates modulo 79. -/
noncomputable def e79x2694 : Entry := ⟨((-395,-1106,-158),(790,-395,790),(790,-158,-869)),1,5,0⟩
/-- Rotation entry 2695 in the panel certificates modulo 79. -/
noncomputable def e79x2695 : Entry := ⟨((158,-1106,395),(790,395,790),(-869,158,790)),3,1,0⟩
/-- Rotation entry 2696 in the panel certificates modulo 79. -/
noncomputable def e79x2696 : Entry := ⟨((-790,790,395),(790,869,-158),(395,-158,1106)),3,5,0⟩
/-- Rotation entry 2697 in the panel certificates modulo 79. -/
noncomputable def e79x2697 : Entry := ⟨((165,-630,990),(-90,990,645),(-1170,-165,90)),0,0,63⟩
/-- Rotation entry 2698 in the panel certificates modulo 79. -/
noncomputable def e79x2698 : Entry := ⟨((-455,340,-1040),(560,1040,95),(-940,455,560)),1,0,9⟩
/-- Rotation entry 2699 in the panel certificates modulo 79. -/
noncomputable def e79x2699 : Entry := ⟨((-175,-1060,500),(-700,500,815),(-940,-175,-700)),1,0,31⟩
/-- Rotation entry 2700 in the panel certificates modulo 79. -/
noncomputable def e79x2700 : Entry := ⟨((-860,-785,220),(-20,340,1135),(-815,820,-260)),1,0,45⟩
/-- Rotation entry 2701 in the panel certificates modulo 79. -/
noncomputable def e79x2701 : Entry := ⟨((-1135,260,-220),(20,815,860),(-340,-820,785)),1,0,61⟩
/-- Rotation entry 2702 in the panel certificates modulo 79. -/
noncomputable def e79x2702 : Entry := ⟨((-920,385,640),(-340,-1120,185),(-665,40,-980)),1,0,62⟩
/-- Rotation entry 2703 in the panel certificates modulo 79. -/
noncomputable def e79x2703 : Entry := ⟨((-505,-640,860),(-160,-895,-760),(-1060,440,-295)),1,0,72⟩
/-- Rotation entry 2704 in the panel certificates modulo 79. -/
noncomputable def e79x2704 : Entry := ⟨((-935,700,-200),(-200,-560,-1025),(-700,-775,560)),1,0,73⟩
/-- Rotation entry 2705 in the panel certificates modulo 79. -/
noncomputable def e79x2705 : Entry := ⟨((-920,640,385),(665,980,-40),(340,-185,1120)),1,0,80⟩
/-- Rotation entry 2706 in the panel certificates modulo 79. -/
noncomputable def e79x2706 : Entry := ⟨((-640,-440,-895),(860,295,-760),(-505,1060,-160)),3,0,56⟩
/-- Rotation entry 2707 in the panel certificates modulo 79. -/
noncomputable def e79x2707 : Entry := ⟨((-220,-260,-1135),(785,820,-340),(-860,815,-20)),3,0,62⟩
/-- Rotation entry 2708 in the panel certificates modulo 79. -/
noncomputable def e79x2708 : Entry := ⟨((-510,-405,990),(-837,834,-90),(-666,-738,-645)),0,1,27⟩
/-- Rotation entry 2709 in the panel certificates modulo 79. -/
noncomputable def e79x2709 : Entry := ⟨((-918,-699,-270),(-549,918,-510),(510,-270,-1035)),0,1,34⟩
/-- Rotation entry 2710 in the panel certificates modulo 79. -/
noncomputable def e79x2710 : Entry := ⟨((-981,342,-570),(570,-90,-1035),(-342,-1131,-90)),0,1,42⟩
/-- Rotation entry 2711 in the panel certificates modulo 79. -/
noncomputable def e79x2711 : Entry := ⟨((-918,-549,-510),(-699,918,270),(270,510,-1035)),0,1,48⟩
/-- Rotation entry 2712 in the panel certificates modulo 79. -/
noncomputable def e79x2712 : Entry := ⟨((-171,-378,-1110),(1050,450,-315),(-522,1029,-270)),0,1,49⟩
/-- Rotation entry 2713 in the panel certificates modulo 79. -/
noncomputable def e79x2713 : Entry := ⟨((-651,-18,-990),(450,1050,-315),(882,-549,-570)),0,1,56⟩
/-- Rotation entry 2714 in the panel certificates modulo 79. -/
noncomputable def e79x2714 : Entry := ⟨((-834,738,-405),(837,666,-510),(90,645,990)),0,1,79⟩
/-- Rotation entry 2715 in the panel certificates modulo 79. -/
noncomputable def e79x2715 : Entry := ⟨((-1035,402,-414),(510,1035,-270),(-270,414,1077)),0,5,35⟩
/-- Rotation entry 2716 in the panel certificates modulo 79. -/
noncomputable def e79x2716 : Entry := ⟨((-860,431,-692),(505,-508,-944),(640,980,-185)),3,5,42⟩
/-- Rotation entry 2717 in the panel certificates modulo 79. -/
noncomputable def e79x2717 : Entry := ⟨((-405,-90,-1110),(-510,-1035,270),(-990,570,315)),0,0,35⟩
/-- Rotation entry 2718 in the panel certificates modulo 79. -/
noncomputable def e79x2718 : Entry := ⟨((-270,1035,510),(-315,-570,990),(-1110,-90,-405)),0,0,45⟩
/-- Rotation entry 2719 in the panel certificates modulo 79. -/
noncomputable def e79x2719 : Entry := ⟨((-90,990,-645),(-165,630,990),(-1170,-165,-90)),0,0,80⟩
/-- Rotation entry 2720 in the panel certificates modulo 79. -/
noncomputable def e79x2720 : Entry := ⟨((-1060,500,-175),(-500,-815,700),(-175,-700,-940)),1,0,42⟩
/-- Rotation entry 2721 in the panel certificates modulo 79. -/
noncomputable def e79x2721 : Entry := ⟨((-640,-980,185),(-920,665,340),(-385,40,-1120)),3,0,42⟩
/-- Rotation entry 2722 in the panel certificates modulo 79. -/
noncomputable def e79x2722 : Entry := ⟨((-837,834,-90),(510,405,-990),(666,738,645)),0,1,27⟩
/-- Rotation entry 2723 in the panel certificates modulo 79. -/
noncomputable def e79x2723 : Entry := ⟨((-90,-645,-990),(-837,-666,510),(-834,738,-405)),0,1,79⟩
/-- Rotation entry 2724 in the panel certificates modulo 79. -/
noncomputable def e79x2724 : Entry := ⟨((-990,-645,90),(405,-738,-834),(-510,666,-837)),0,5,61⟩
/-- Rotation entry 2725 in the panel certificates modulo 79. -/
noncomputable def e79x2725 : Entry := ⟨((-645,90,990),(990,165,630),(-90,1170,-165)),0,0,73⟩
/-- Rotation entry 2726 in the panel certificates modulo 79. -/
noncomputable def e79x2726 : Entry := ⟨((270,-315,1110),(-510,990,405),(-1035,-570,90)),0,0,26⟩
/-- Rotation entry 2727 in the panel certificates modulo 79. -/
noncomputable def e79x2727 : Entry := ⟨((-1050,315,450),(-315,450,-1050),(450,1050,315)),0,0,50⟩
/-- Rotation entry 2728 in the panel certificates modulo 79. -/
noncomputable def e79x2728 : Entry := ⟨((165,-90,1170),(-630,990,165),(-990,-645,90)),0,0,61⟩
/-- Rotation entry 2729 in the panel certificates modulo 79. -/
noncomputable def e79x2729 : Entry := ⟨((-500,-1060,175),(-815,500,700),(-700,175,-940)),3,0,10⟩
/-- Rotation entry 2730 in the panel certificates modulo 79. -/
noncomputable def e79x2730 : Entry := ⟨((-440,-400,-1025),(25,1100,-440),(-1100,185,400)),3,0,22⟩
/-- Rotation entry 2731 in the panel certificates modulo 79. -/
noncomputable def e79x2731 : Entry := ⟨((-1040,95,-560),(455,-560,-940),(-340,-1040,455)),3,0,44⟩
/-- Rotation entry 2732 in the panel certificates modulo 79. -/
noncomputable def e79x2732 : Entry := ⟨((-1050,171,-522),(450,-378,-1029),(315,1110,-270)),0,5,47⟩
/-- Rotation entry 2733 in the panel certificates modulo 79. -/
noncomputable def e79x2733 : Entry := ⟨((-869,790,-158),(-158,-395,-1106),(-790,-790,395)),1,3,0⟩
/-- Rotation entry 2734 in the panel certificates modulo 79. -/
noncomputable def e79x2734 : Entry := ⟨((-869,158,-790),(790,395,-790),(-158,1106,395)),4,1,0⟩
/-- Rotation entry 2735 in the panel certificates modulo 79. -/
noncomputable def e79x2735 : Entry := ⟨((-158,-790,869),(395,790,790),(-1106,395,158)),4,3,0⟩
/-- Rotation entry 2736 in the panel certificates modulo 79. -/
noncomputable def e79x2736 : Entry := ⟨((-790,-158,-869),(790,395,-790),(395,-1106,-158)),4,5,0⟩
/-- Rotation entry 2737 in the panel certificates modulo 79. -/
noncomputable def e79x2737 : Entry := ⟨((-1050,315,450),(450,1050,315),(-315,450,-1050)),0,0,50⟩
/-- Rotation entry 2738 in the panel certificates modulo 79. -/
noncomputable def e79x2738 : Entry := ⟨((-980,-640,-185),(665,-920,-340),(40,-385,1120)),3,0,15⟩
/-- Rotation entry 2739 in the panel certificates modulo 79. -/
noncomputable def e79x2739 : Entry := ⟨((-185,-640,-980),(1120,-385,40),(340,920,-665)),3,0,26⟩
/-- Rotation entry 2740 in the panel certificates modulo 79. -/
noncomputable def e79x2740 : Entry := ⟨((-40,-665,980),(385,920,640),(-1120,340,185)),3,0,73⟩
/-- Rotation entry 2741 in the panel certificates modulo 79. -/
noncomputable def e79x2741 : Entry := ⟨((-340,-1127,-136),(1135,-340,-20),(20,136,-1177)),3,5,12⟩
/-- Rotation entry 2742 in the panel certificates modulo 79. -/
noncomputable def e79x2742 : Entry := ⟨((-185,-1120,340),(-400,-263,-1084),(-1100,284,337)),3,5,61⟩
/-- Rotation entry 2743 in the panel certificates modulo 79. -/
noncomputable def e79x2743 : Entry := ⟨((-175,-332,1124),(500,-1049,-232),(-1060,-440,-295)),3,5,70⟩
/-- Rotation entry 2744 in the panel certificates modulo 79. -/
noncomputable def e79x2744 : Entry := ⟨((790,-790,-395),(395,790,-790),(-790,-395,-790)),3,0,0⟩
/-- Rotation entry 2745 in the panel certificates modulo 79. -/
noncomputable def e79x2745 : Entry := ⟨((315,-570,-990),(1110,-90,405),(-270,-1035,510)),0,0,6⟩
/-- Rotation entry 2746 in the panel certificates modulo 79. -/
noncomputable def e79x2746 : Entry := ⟨((158,-1106,395),(790,395,790),(869,-158,-790)),3,1,0⟩
/-- Rotation entry 2747 in the panel certificates modulo 79. -/
noncomputable def e79x2747 : Entry := ⟨((-790,-395,790),(-790,790,-395),(395,790,790)),4,0,0⟩
/-- Rotation entry 2748 in the panel certificates modulo 79. -/
noncomputable def e79x2748 : Entry := ⟨((0,0,1185),(948,-711,0),(-711,-948,0)),0,1,0⟩
/-- Rotation entry 2749 in the panel certificates modulo 79. -/
noncomputable def e79x2749 : Entry := ⟨((395,-158,1106),(-790,790,395),(-790,-869,158)),3,5,0⟩
/-- Rotation entry 2750 in the panel certificates modulo 79. -/
noncomputable def e79x2750 : Entry := ⟨((-315,270,-1110),(990,-510,-405),(-570,-1035,-90)),0,0,5⟩
/-- Rotation entry 2751 in the panel certificates modulo 79. -/
noncomputable def e79x2751 : Entry := ⟨((405,-1110,-90),(990,315,570),(-510,-270,1035)),0,0,9⟩
/-- Rotation entry 2752 in the panel certificates modulo 79. -/
noncomputable def e79x2752 : Entry := ⟨((90,-1035,570),(1110,270,315),(-405,510,990)),0,0,11⟩
/-- Rotation entry 2753 in the panel certificates modulo 79. -/
noncomputable def e79x2753 : Entry := ⟨((-405,-990,510),(90,-570,-1035),(1110,-315,270)),0,0,15⟩
/-- Rotation entry 2754 in the panel certificates modulo 79. -/
noncomputable def e79x2754 : Entry := ⟨((-510,-405,990),(-270,1110,315),(1035,90,570)),0,0,27⟩
/-- Rotation entry 2755 in the panel certificates modulo 79. -/
noncomputable def e79x2755 : Entry := ⟨((-510,-1035,270),(-405,-90,-1110),(990,-570,-315)),0,0,35⟩
/-- Rotation entry 2756 in the panel certificates modulo 79. -/
noncomputable def e79x2756 : Entry := ⟨((-1050,-450,315),(-450,315,-1050),(-315,1050,450)),0,0,49⟩
/-- Rotation entry 2757 in the panel certificates modulo 79. -/
noncomputable def e79x2757 : Entry := ⟨((-315,450,1050),(1050,-315,450),(-450,-1050,315)),0,0,56⟩
/-- Rotation entry 2758 in the panel certificates modulo 79. -/
noncomputable def e79x2758 : Entry := ⟨((-1170,-90,165),(-90,-645,-990),(-165,990,-630)),0,0,79⟩
/-- Rotation entry 2759 in the panel certificates modulo 79. -/
noncomputable def e79x2759 : Entry := ⟨((90,-990,645),(1170,165,90),(-165,630,990)),0,0,80⟩
/-- Rotation entry 2760 in the panel certificates modulo 79. -/
noncomputable def e79x2760 : Entry := ⟨((-1135,340,20),(-260,-820,-815),(-220,-785,860)),3,0,12⟩
/-- Rotation entry 2761 in the panel certificates modulo 79. -/
noncomputable def e79x2761 : Entry := ⟨((160,-895,760),(1060,440,295),(-505,640,860)),3,0,70⟩
/-- Rotation entry 2762 in the panel certificates modulo 79. -/
noncomputable def e79x2762 : Entry := ⟨((-1120,-185,-340),(-385,640,920),(-40,-980,665)),3,0,74⟩
/-- Rotation entry 2763 in the panel certificates modulo 79. -/
noncomputable def e79x2763 : Entry := ⟨((-990,603,-246),(645,846,-522),(90,570,1035)),0,5,10⟩
/-- Rotation entry 2764 in the panel certificates modulo 79. -/
noncomputable def e79x2764 : Entry := ⟨((-90,-645,990),(-1035,522,246),(-570,-846,-603)),0,5,62⟩
/-- Rotation entry 2765 in the panel certificates modulo 79. -/
noncomputable def e79x2765 : Entry := ⟨((-395,790,790),(790,790,-395),(-790,395,-790)),1,0,0⟩
/-- Rotation entry 2766 in the panel certificates modulo 79. -/
noncomputable def e79x2766 : Entry := ⟨((-790,-395,-790),(-395,-790,790),(-790,790,395)),3,0,0⟩
/-- Rotation entry 2767 in the panel certificates modulo 79. -/
noncomputable def e79x2767 : Entry := ⟨((-790,-395,790),(-395,-790,-790),(790,-790,395)),4,0,0⟩
/-- Rotation entry 2768 in the panel certificates modulo 79. -/
noncomputable def e79x2768 : Entry := ⟨((-790,395,-790),(790,-158,-869),(-395,-1106,-158)),1,5,0⟩
/-- Rotation entry 2769 in the panel certificates modulo 79. -/
noncomputable def e79x2769 : Entry := ⟨((-948,-711,0),(711,-948,0),(0,0,-1185)),0,4,0⟩
/-- Rotation entry 2770 in the panel certificates modulo 79. -/
noncomputable def e79x2770 : Entry := ⟨((270,-1035,510),(1110,90,-405),(315,570,990)),0,0,3⟩
/-- Rotation entry 2771 in the panel certificates modulo 79. -/
noncomputable def e79x2771 : Entry := ⟨((-315,-270,1110),(570,-1035,-90),(990,510,405)),0,0,4⟩
/-- Rotation entry 2772 in the panel certificates modulo 79. -/
noncomputable def e79x2772 : Entry := ⟨((-990,510,405),(-315,270,-1110),(570,1035,90)),0,0,5⟩
/-- Rotation entry 2773 in the panel certificates modulo 79. -/
noncomputable def e79x2773 : Entry := ⟨((-315,570,990),(1110,-90,405),(-270,-1035,510)),0,0,6⟩
/-- Rotation entry 2774 in the panel certificates modulo 79. -/
noncomputable def e79x2774 : Entry := ⟨((-1110,-315,270),(-90,-570,-1035),(-405,990,-510)),0,0,10⟩
/-- Rotation entry 2775 in the panel certificates modulo 79. -/
noncomputable def e79x2775 : Entry := ⟨((-990,-570,315),(-405,90,-1110),(-510,1035,270)),0,0,12⟩
/-- Rotation entry 2776 in the panel certificates modulo 79. -/
noncomputable def e79x2776 : Entry := ⟨((-90,-1110,-405),(570,315,-990),(-1035,270,-510)),0,0,18⟩
/-- Rotation entry 2777 in the panel certificates modulo 79. -/
noncomputable def e79x2777 : Entry := ⟨((-90,-405,1110),(1035,510,270),(570,-990,-315)),0,0,22⟩
/-- Rotation entry 2778 in the panel certificates modulo 79. -/
noncomputable def e79x2778 : Entry := ⟨((-270,315,1110),(1035,570,90),(510,-990,405)),0,0,24⟩
/-- Rotation entry 2779 in the panel certificates modulo 79. -/
noncomputable def e79x2779 : Entry := ⟨((90,405,1110),(570,-990,315),(-1035,-510,270)),0,0,28⟩
/-- Rotation entry 2780 in the panel certificates modulo 79. -/
noncomputable def e79x2780 : Entry := ⟨((-405,-510,990),(-90,-1035,-570),(1110,-270,315)),0,0,36⟩
/-- Rotation entry 2781 in the panel certificates modulo 79. -/
noncomputable def e79x2781 : Entry := ⟨((-405,90,1110),(-510,1035,-270),(990,570,315)),0,0,38⟩
/-- Rotation entry 2782 in the panel certificates modulo 79. -/
noncomputable def e79x2782 : Entry := ⟨((315,-570,990),(-270,-1035,-510),(-1110,90,405)),0,0,44⟩
/-- Rotation entry 2783 in the panel certificates modulo 79. -/
noncomputable def e79x2783 : Entry := ⟨((-315,-570,990),(-270,1035,510),(1110,90,405)),0,0,45⟩
/-- Rotation entry 2784 in the panel certificates modulo 79. -/
noncomputable def e79x2784 : Entry := ⟨((315,450,1050),(450,-1050,315),(-1050,-315,450)),0,0,53⟩
/-- Rotation entry 2785 in the panel certificates modulo 79. -/
noncomputable def e79x2785 : Entry := ⟨((-165,90,1170),(990,645,90),(630,-990,165)),0,0,67⟩
/-- Rotation entry 2786 in the panel certificates modulo 79. -/
noncomputable def e79x2786 : Entry := ⟨((-165,-1170,90),(-990,90,-645),(-630,165,990)),0,0,68⟩
/-- Rotation entry 2787 in the panel certificates modulo 79. -/
noncomputable def e79x2787 : Entry := ⟨((-990,-165,630),(-645,90,-990),(90,-1170,-165)),0,0,70⟩
/-- Rotation entry 2788 in the panel certificates modulo 79. -/
noncomputable def e79x2788 : Entry := ⟨((-990,165,-630),(90,1170,165),(-645,-90,990)),0,0,75⟩
/-- Rotation entry 2789 in the panel certificates modulo 79. -/
noncomputable def e79x2789 : Entry := ⟨((-1170,165,90),(-165,-630,-990),(90,990,-645)),0,0,77⟩
/-- Rotation entry 2790 in the panel certificates modulo 79. -/
noncomputable def e79x2790 : Entry := ⟨((165,-990,630),(1170,90,-165),(90,645,990)),0,0,79⟩
/-- Rotation entry 2791 in the panel certificates modulo 79. -/
noncomputable def e79x2791 : Entry := ⟨((-505,1040,260),(-260,160,-1145),(-1040,-545,160)),1,0,20⟩
/-- Rotation entry 2792 in the panel certificates modulo 79. -/
noncomputable def e79x2792 : Entry := ⟨((-1100,-185,400),(-440,400,-1025),(25,-1100,-440)),1,0,29⟩
/-- Rotation entry 2793 in the panel certificates modulo 79. -/
noncomputable def e79x2793 : Entry := ⟨((-940,-175,-700),(-700,500,815),(-175,-1060,500)),1,0,31⟩
/-- Rotation entry 2794 in the panel certificates modulo 79. -/
noncomputable def e79x2794 : Entry := ⟨((-1145,-260,160),(-260,505,-1040),(160,-1040,-545)),1,0,43⟩
/-- Rotation entry 2795 in the panel certificates modulo 79. -/
noncomputable def e79x2795 : Entry := ⟨((-1060,-295,440),(-160,-760,-895),(-505,860,-640)),1,0,74⟩
/-- Rotation entry 2796 in the panel certificates modulo 79. -/
noncomputable def e79x2796 : Entry := ⟨((220,-260,1135),(-785,820,340),(-860,-815,-20)),1,0,78⟩
/-- Rotation entry 2797 in the panel certificates modulo 79. -/
noncomputable def e79x2797 : Entry := ⟨((-990,315,570),(630,726,693),(165,-882,774)),0,5,16⟩
/-- Rotation entry 2798 in the panel certificates modulo 79. -/
noncomputable def e79x2798 : Entry := ⟨((-510,270,1035),(-270,1077,-414),(-1035,-414,-402)),0,5,34⟩
/-- Rotation entry 2799 in the panel certificates modulo 79. -/
noncomputable def e79x2799 : Entry := ⟨((-1110,-315,-270),(315,-138,-1134),(270,-1134,213)),0,5,40⟩
/-- Rotation entry 2800 in the panel certificates modulo 79. -/
noncomputable def e79x2800 : Entry := ⟨((-450,378,1029),(-1050,171,-522),(-315,-1110,270)),0,5,47⟩
/-- Rotation entry 2801 in the panel certificates modulo 79. -/
noncomputable def e79x2801 : Entry := ⟨((-315,-990,-570),(-450,651,-882),(-1050,18,549)),0,5,48⟩
/-- Rotation entry 2802 in the panel certificates modulo 79. -/
noncomputable def e79x2802 : Entry := ⟨((-510,-837,-666),(405,-834,738),(-990,90,645)),0,5,57⟩
/-- Rotation entry 2803 in the panel certificates modulo 79. -/
noncomputable def e79x2803 : Entry := ⟨((-570,-846,-603),(1035,-522,-246),(90,645,-990)),0,5,62⟩
/-- Rotation entry 2804 in the panel certificates modulo 79. -/
noncomputable def e79x2804 : Entry := ⟨((-405,186,1098),(1110,-27,414),(90,1170,-165)),0,5,72⟩
/-- Rotation entry 2805 in the panel certificates modulo 79. -/
noncomputable def e79x2805 : Entry := ⟨((395,790,-790),(790,-790,-395),(790,395,790)),3,0,0⟩
/-- Rotation entry 2806 in the panel certificates modulo 79. -/
noncomputable def e79x2806 : Entry := ⟨((0,948,-711),(0,-711,-948),(-1185,0,0)),0,5,0⟩
/-- Rotation entry 2807 in the panel certificates modulo 79. -/
noncomputable def e79x2807 : Entry := ⟨((-158,790,869),(395,-790,790),(1106,395,-158)),2,3,0⟩
/-- Rotation entry 2808 in the panel certificates modulo 79. -/
noncomputable def e79x2808 : Entry := ⟨((158,1106,-395),(-869,-158,-790),(-790,395,790)),2,4,0⟩
/-- Rotation entry 2809 in the panel certificates modulo 79. -/
noncomputable def e79x2809 : Entry := ⟨((-405,1110,90),(510,270,-1035),(990,315,570)),0,0,9⟩
/-- Rotation entry 2810 in the panel certificates modulo 79. -/
noncomputable def e79x2810 : Entry := ⟨((405,510,990),(1110,-270,-315),(90,1035,-570)),0,0,14⟩
/-- Rotation entry 2811 in the panel certificates modulo 79. -/
noncomputable def e79x2811 : Entry := ⟨((510,990,-405),(1035,-570,-90),(270,315,1110)),0,0,17⟩
/-- Rotation entry 2812 in the panel certificates modulo 79. -/
noncomputable def e79x2812 : Entry := ⟨((510,405,990),(-1035,-90,570),(-270,1110,-315)),0,0,21⟩
/-- Rotation entry 2813 in the panel certificates modulo 79. -/
noncomputable def e79x2813 : Entry := ⟨((-510,990,405),(270,-315,1110),(1035,570,-90)),0,0,26⟩
/-- Rotation entry 2814 in the panel certificates modulo 79. -/
noncomputable def e79x2814 : Entry := ⟨((-270,1110,315),(-510,-405,990),(-1035,-90,-570)),0,0,27⟩
/-- Rotation entry 2815 in the panel certificates modulo 79. -/
noncomputable def e79x2815 : Entry := ⟨((90,405,1110),(-1035,-510,270),(570,-990,315)),0,0,28⟩
/-- Rotation entry 2816 in the panel certificates modulo 79. -/
noncomputable def e79x2816 : Entry := ⟨((510,990,405),(1035,-570,90),(-270,-315,1110)),0,0,31⟩
/-- Rotation entry 2817 in the panel certificates modulo 79. -/
noncomputable def e79x2817 : Entry := ⟨((405,990,510),(-1110,315,270),(90,-570,1035)),0,0,33⟩
/-- Rotation entry 2818 in the panel certificates modulo 79. -/
noncomputable def e79x2818 : Entry := ⟨((-90,1035,570),(-1110,-270,315),(-405,510,-990)),0,0,37⟩
/-- Rotation entry 2819 in the panel certificates modulo 79. -/
noncomputable def e79x2819 : Entry := ⟨((510,270,1035),(-990,-315,570),(-405,1110,-90)),0,0,39⟩
/-- Rotation entry 2820 in the panel certificates modulo 79. -/
noncomputable def e79x2820 : Entry := ⟨((-315,990,570),(-1110,-405,90),(-270,510,-1035)),0,0,41⟩
/-- Rotation entry 2821 in the panel certificates modulo 79. -/
noncomputable def e79x2821 : Entry := ⟨((990,510,-405),(570,-1035,90),(315,270,1110)),0,0,46⟩
/-- Rotation entry 2822 in the panel certificates modulo 79. -/
noncomputable def e79x2822 : Entry := ⟨((165,90,1170),(-990,645,90),(630,990,-165)),0,0,66⟩
/-- Rotation entry 2823 in the panel certificates modulo 79. -/
noncomputable def e79x2823 : Entry := ⟨((-90,1170,165),(645,-90,990),(-990,-165,630)),0,0,70⟩
/-- Rotation entry 2824 in the panel certificates modulo 79. -/
noncomputable def e79x2824 : Entry := ⟨((990,630,165),(-90,-165,1170),(-645,990,90)),0,0,71⟩
/-- Rotation entry 2825 in the panel certificates modulo 79. -/
noncomputable def e79x2825 : Entry := ⟨((90,1170,-165),(990,-165,-630),(-645,-90,-990)),0,0,72⟩
/-- Rotation entry 2826 in the panel certificates modulo 79. -/
noncomputable def e79x2826 : Entry := ⟨((645,990,90),(990,-630,-165),(90,-165,1170)),0,0,74⟩
/-- Rotation entry 2827 in the panel certificates modulo 79. -/
noncomputable def e79x2827 : Entry := ⟨((-90,165,1170),(-990,630,-165),(645,990,-90)),0,0,76⟩
/-- Rotation entry 2828 in the panel certificates modulo 79. -/
noncomputable def e79x2828 : Entry := ⟨((-165,630,990),(-90,990,-645),(1170,165,90)),0,0,80⟩
/-- Rotation entry 2829 in the panel certificates modulo 79. -/
noncomputable def e79x2829 : Entry := ⟨((760,665,620),(865,-280,-760),(280,-940,665)),4,0,12⟩
/-- Rotation entry 2830 in the panel certificates modulo 79. -/
noncomputable def e79x2830 : Entry := ⟨((665,760,-620),(-940,280,-665),(-280,865,760)),4,0,19⟩
/-- Rotation entry 2831 in the panel certificates modulo 79. -/
noncomputable def e79x2831 : Entry := ⟨((185,640,-980),(-340,-920,-665),(1120,-385,-40)),4,0,24⟩
/-- Rotation entry 2832 in the panel certificates modulo 79. -/
noncomputable def e79x2832 : Entry := ⟨((220,785,860),(-1135,340,-20),(260,820,-815)),4,0,38⟩
/-- Rotation entry 2833 in the panel certificates modulo 79. -/
noncomputable def e79x2833 : Entry := ⟨((935,580,-440),(260,-935,-680),(680,-440,865)),4,0,42⟩
/-- Rotation entry 2834 in the panel certificates modulo 79. -/
noncomputable def e79x2834 : Entry := ⟨((20,340,1135),(860,-785,220),(815,820,-260)),4,0,44⟩
/-- Rotation entry 2835 in the panel certificates modulo 79. -/
noncomputable def e79x2835 : Entry := ⟨((-340,1120,-185),(665,40,-980),(920,385,640)),4,0,59⟩
/-- Rotation entry 2836 in the panel certificates modulo 79. -/
noncomputable def e79x2836 : Entry := ⟨((185,1120,340),(640,-385,920),(-980,-40,665)),4,0,67⟩
/-- Rotation entry 2837 in the panel certificates modulo 79. -/
noncomputable def e79x2837 : Entry := ⟨((260,1135,220),(-820,340,-785),(815,-20,-860)),4,0,69⟩
/-- Rotation entry 2838 in the panel certificates modulo 79. -/
noncomputable def e79x2838 : Entry := ⟨((920,640,385),(665,-980,40),(-340,-185,1120)),4,0,77⟩
/-- Rotation entry 2839 in the panel certificates modulo 79. -/
noncomputable def e79x2839 : Entry := ⟨((-570,1035,90),(-846,-522,645),(-603,-246,-990)),0,4,4⟩
/-- Rotation entry 2840 in the panel certificates modulo 79. -/
noncomputable def e79x2840 : Entry := ⟨((-90,570,1035),(-342,981,-570),(1131,342,-90)),0,4,15⟩
/-- Rotation entry 2841 in the panel certificates modulo 79. -/
noncomputable def e79x2841 : Entry := ⟨((837,834,-90),(666,-738,-645),(510,-405,990)),0,4,30⟩
/-- Rotation entry 2842 in the panel certificates modulo 79. -/
noncomputable def e79x2842 : Entry := ⟨((651,882,450),(18,-549,1050),(-990,570,315)),0,4,35⟩
/-- Rotation entry 2843 in the panel certificates modulo 79. -/
noncomputable def e79x2843 : Entry := ⟨((981,342,-570),(342,-1131,-90),(-570,-90,-1035)),0,4,47⟩
/-- Rotation entry 2844 in the panel certificates modulo 79. -/
noncomputable def e79x2844 : Entry := ⟨((-27,186,1170),(-1110,405,-90),(414,1098,-165)),0,4,48⟩
/-- Rotation entry 2845 in the panel certificates modulo 79. -/
noncomputable def e79x2845 : Entry := ⟨((790,790,395),(790,-395,-790),(-395,790,-790)),2,0,0⟩
/-- Rotation entry 2846 in the panel certificates modulo 79. -/
noncomputable def e79x2846 : Entry := ⟨((0,0,1185),(948,-711,0),(711,948,0)),0,1,0⟩
/-- Rotation entry 2847 in the panel certificates modulo 79. -/
noncomputable def e79x2847 : Entry := ⟨((90,1110,405),(-1035,270,-510),(-570,-315,990)),0,0,18⟩
/-- Rotation entry 2848 in the panel certificates modulo 79. -/
noncomputable def e79x2848 : Entry := ⟨((-570,315,990),(-1035,-270,-510),(-90,1110,-405)),0,0,25⟩
/-- Rotation entry 2849 in the panel certificates modulo 79. -/
noncomputable def e79x2849 : Entry := ⟨((-90,405,1110),(-570,-990,315),(-1035,510,-270)),0,0,29⟩
/-- Rotation entry 2850 in the panel certificates modulo 79. -/
noncomputable def e79x2850 : Entry := ⟨((315,990,570),(270,510,-1035),(-1110,405,-90)),0,0,48⟩
/-- Rotation entry 2851 in the panel certificates modulo 79. -/
noncomputable def e79x2851 : Entry := ⟨((630,-165,990),(-165,-1170,-90),(-990,90,645)),0,0,57⟩
/-- Rotation entry 2852 in the panel certificates modulo 79. -/
noncomputable def e79x2852 : Entry := ⟨((90,1170,-165),(990,-165,-630),(645,90,990)),0,0,72⟩
/-- Rotation entry 2853 in the panel certificates modulo 79. -/
noncomputable def e79x2853 : Entry := ⟨((935,-440,580),(-680,-865,440),(-260,680,935)),4,0,4⟩
/-- Rotation entry 2854 in the panel certificates modulo 79. -/
noncomputable def e79x2854 : Entry := ⟨((-760,865,280),(-665,-280,-940),(620,760,-665)),4,0,7⟩
/-- Rotation entry 2855 in the panel certificates modulo 79. -/
noncomputable def e79x2855 : Entry := ⟨((580,935,440),(-440,680,-865),(-935,260,680)),4,0,15⟩
/-- Rotation entry 2856 in the panel certificates modulo 79. -/
noncomputable def e79x2856 : Entry := ⟨((-680,935,260),(-865,-440,-680),(-440,-580,935)),4,0,30⟩
/-- Rotation entry 2857 in the panel certificates modulo 79. -/
noncomputable def e79x2857 : Entry := ⟨((1060,500,-175),(-500,815,-700),(175,-700,-940)),4,0,47⟩
/-- Rotation entry 2858 in the panel certificates modulo 79. -/
noncomputable def e79x2858 : Entry := ⟨((1120,-340,185),(385,920,-640),(40,665,980)),4,0,70⟩
/-- Rotation entry 2859 in the panel certificates modulo 79. -/
noncomputable def e79x2859 : Entry := ⟨((-270,1035,-510),(-1077,-414,-270),(414,-402,-1035)),0,4,3⟩
/-- Rotation entry 2860 in the panel certificates modulo 79. -/
noncomputable def e79x2860 : Entry := ⟨((-882,726,315),(-165,-630,990),(774,693,570)),0,4,58⟩
/-- Rotation entry 2861 in the panel certificates modulo 79. -/
noncomputable def e79x2861 : Entry := ⟨((-78,1179,-90),(-1170,-90,-165),(-171,78,1170)),0,4,62⟩
/-- Rotation entry 2862 in the panel certificates modulo 79. -/
noncomputable def e79x2862 : Entry := ⟨((1120,-385,-40),(-352,-1064,385),(161,352,1120)),4,4,24⟩
/-- Rotation entry 2863 in the panel certificates modulo 79. -/
noncomputable def e79x2863 : Entry := ⟨((405,1110,90),(990,-315,-570),(510,-270,1035)),0,0,16⟩
/-- Rotation entry 2864 in the panel certificates modulo 79. -/
noncomputable def e79x2864 : Entry := ⟨((-270,1110,315),(510,405,-990),(-1035,-90,-570)),0,0,27⟩
/-- Rotation entry 2865 in the panel certificates modulo 79. -/
noncomputable def e79x2865 : Entry := ⟨((-570,90,1035),(-990,-405,-510),(-315,1110,-270)),0,0,42⟩
/-- Rotation entry 2866 in the panel certificates modulo 79. -/
noncomputable def e79x2866 : Entry := ⟨((-315,270,1110),(-570,-1035,90),(-990,510,-405)),0,0,43⟩
/-- Rotation entry 2867 in the panel certificates modulo 79. -/
noncomputable def e79x2867 : Entry := ⟨((315,270,1110),(990,510,-405),(-570,1035,-90)),0,0,46⟩
/-- Rotation entry 2868 in the panel certificates modulo 79. -/
noncomputable def e79x2868 : Entry := ⟨((-165,1170,-90),(990,90,-645),(-630,-165,-990)),0,0,65⟩
/-- Rotation entry 2869 in the panel certificates modulo 79. -/
noncomputable def e79x2869 : Entry := ⟨((-90,1170,-165),(645,-90,-990),(990,165,630)),0,0,73⟩
/-- Rotation entry 2870 in the panel certificates modulo 79. -/
noncomputable def e79x2870 : Entry := ⟨((-1025,440,-400),(-440,-25,1100),(400,1100,185)),4,0,3⟩
/-- Rotation entry 2871 in the panel certificates modulo 79. -/
noncomputable def e79x2871 : Entry := ⟨((-500,815,-700),(1060,500,-175),(-175,700,940)),4,0,47⟩
/-- Rotation entry 2872 in the panel certificates modulo 79. -/
noncomputable def e79x2872 : Entry := ⟨((-440,1100,-25),(1025,400,-440),(400,185,1100)),4,0,48⟩
/-- Rotation entry 2873 in the panel certificates modulo 79. -/
noncomputable def e79x2873 : Entry := ⟨((-980,665,-40),(-640,-920,385),(185,340,1120)),4,0,64⟩
/-- Rotation entry 2874 in the panel certificates modulo 79. -/
noncomputable def e79x2874 : Entry := ⟨((385,920,-640),(1120,-340,185),(-40,-665,-980)),4,0,70⟩
/-- Rotation entry 2875 in the panel certificates modulo 79. -/
noncomputable def e79x2875 : Entry := ⟨((693,726,-630),(-570,-315,-990),(-774,882,165)),0,4,32⟩
/-- Rotation entry 2876 in the panel certificates modulo 79. -/
noncomputable def e79x2876 : Entry := ⟨((1100,25,-440),(185,-1100,400),(400,440,1025)),4,0,13⟩
/-- Rotation entry 2877 in the panel certificates modulo 79. -/
noncomputable def e79x2877 : Entry := ⟨((785,820,340),(860,-815,-20),(-220,-260,1135)),4,0,79⟩
/-- Rotation entry 2878 in the panel certificates modulo 79. -/
noncomputable def e79x2878 : Entry := ⟨((603,246,990),(846,522,-645),(-570,1035,90)),0,4,4⟩
/-- Rotation entry 2879 in the panel certificates modulo 79. -/
noncomputable def e79x2879 : Entry := ⟨((603,846,-570),(990,-645,90),(246,522,1035)),0,4,60⟩
/-- Rotation entry 2880 in the panel certificates modulo 79. -/
noncomputable def e79x2880 : Entry := ⟨((-560,95,1040),(-940,-560,-455),(-455,1040,-340)),4,0,35⟩
/-- Rotation entry 2881 in the panel certificates modulo 79. -/
noncomputable def e79x2881 : Entry := ⟨((-775,700,-560),(-700,-935,-200),(-560,200,1025)),4,0,62⟩
/-- Rotation entry 2882 in the panel certificates modulo 79. -/
noncomputable def e79x2882 : Entry := ⟨((700,200,935),(560,-1025,-200),(775,560,-700)),4,0,80⟩
/-- Rotation entry 2883 in the panel certificates modulo 79. -/
noncomputable def e79x2883 : Entry := ⟨((315,270,-1110),(1050,-522,171),(450,1029,378)),0,6,4⟩
/-- Rotation entry 2884 in the panel certificates modulo 79. -/
noncomputable def e79x2884 : Entry := ⟨((-1110,315,-270),(-315,-138,1134),(270,1134,213)),0,6,15⟩
/-- Rotation entry 2885 in the panel certificates modulo 79. -/
noncomputable def e79x2885 : Entry := ⟨((-165,414,1098),(-90,-1110,405),(1170,-27,186)),0,6,32⟩
/-- Rotation entry 2886 in the panel certificates modulo 79. -/
noncomputable def e79x2886 : Entry := ⟨((-90,1179,78),(-1170,-78,-171),(-165,-90,1170)),0,6,60⟩
/-- Rotation entry 2887 in the panel certificates modulo 79. -/
noncomputable def e79x2887 : Entry := ⟨((-340,337,1084),(185,-1100,400),(1120,284,263)),4,6,13⟩
/-- Rotation entry 2888 in the panel certificates modulo 79. -/
noncomputable def e79x2888 : Entry := ⟨((-1120,199,-332),(-340,-20,1135),(185,1168,76)),4,6,23⟩
/-- Rotation entry 2889 in the panel certificates modulo 79. -/
noncomputable def e79x2889 : Entry := ⟨((270,1110,-315),(1035,-90,570),(-510,405,990)),0,0,20⟩
/-- Rotation entry 2890 in the panel certificates modulo 79. -/
noncomputable def e79x2890 : Entry := ⟨((90,990,645),(1170,-165,90),(165,630,-990)),0,0,58⟩
/-- Rotation entry 2891 in the panel certificates modulo 79. -/
noncomputable def e79x2891 : Entry := ⟨((-165,90,1170),(-990,-645,-90),(630,-990,165)),0,0,67⟩
/-- Rotation entry 2892 in the panel certificates modulo 79. -/
noncomputable def e79x2892 : Entry := ⟨((-935,260,680),(-580,-935,-440),(-440,680,-865)),4,0,15⟩
/-- Rotation entry 2893 in the panel certificates modulo 79. -/
noncomputable def e79x2893 : Entry := ⟨((-315,1110,270),(450,378,-1029),(-1050,-171,-522)),0,6,8⟩
/-- Rotation entry 2894 in the panel certificates modulo 79. -/
noncomputable def e79x2894 : Entry := ⟨((-630,891,462),(-990,-462,-459),(165,630,-990)),0,6,58⟩
/-- Rotation entry 2895 in the panel certificates modulo 79. -/
noncomputable def e79x2895 : Entry := ⟨((-790,790,-395),(-158,395,1106),(869,790,-158)),4,2,0⟩
/-- Rotation entry 2896 in the panel certificates modulo 79. -/
noncomputable def e79x2896 : Entry := ⟨((0,1185,0),(711,0,948),(-948,0,711)),0,2,0⟩
/-- Rotation entry 2897 in the panel certificates modulo 79. -/
noncomputable def e79x2897 : Entry := ⟨((790,395,-790),(-869,158,-790),(158,-1106,-395)),4,1,0⟩
/-- Rotation entry 2898 in the panel certificates modulo 79. -/
noncomputable def e79x2898 : Entry := ⟨((-260,820,815),(220,-785,860),(1135,340,20)),2,0,13⟩
/-- Rotation entry 2899 in the panel certificates modulo 79. -/
noncomputable def e79x2899 : Entry := ⟨((185,1100,400),(-1100,25,440),(-400,440,-1025)),2,0,38⟩
/-- Rotation entry 2900 in the panel certificates modulo 79. -/
noncomputable def e79x2900 : Entry := ⟨((1145,-160,-260),(-160,545,-1040),(260,1040,505)),2,0,42⟩
/-- Rotation entry 2901 in the panel certificates modulo 79. -/
noncomputable def e79x2901 : Entry := ⟨((260,680,-935),(680,-865,-440),(935,440,580)),2,0,43⟩
/-- Rotation entry 2902 in the panel certificates modulo 79. -/
noncomputable def e79x2902 : Entry := ⟨((455,560,940),(-1040,-95,560),(-340,1040,-455)),2,0,45⟩
/-- Rotation entry 2903 in the panel certificates modulo 79. -/
noncomputable def e79x2903 : Entry := ⟨((385,40,-1120),(-920,-665,-340),(-640,980,-185)),2,0,47⟩
/-- Rotation entry 2904 in the panel certificates modulo 79. -/
noncomputable def e79x2904 : Entry := ⟨((980,-40,-665),(185,-1120,340),(640,385,920)),2,0,60⟩
/-- Rotation entry 2905 in the panel certificates modulo 79. -/
noncomputable def e79x2905 : Entry := ⟨((200,935,700),(-1025,-200,560),(-560,700,-775)),2,0,66⟩
/-- Rotation entry 2906 in the panel certificates modulo 79. -/
noncomputable def e79x2906 : Entry := ⟨((20,815,-860),(-340,-820,-785),(1135,-260,-220)),2,0,67⟩
/-- Rotation entry 2907 in the panel certificates modulo 79. -/
noncomputable def e79x2907 : Entry := ⟨((315,270,-1110),(-138,-1134,-315),(-1134,213,-270)),0,1,4⟩
/-- Rotation entry 2908 in the panel certificates modulo 79. -/
noncomputable def e79x2908 : Entry := ⟨((-651,882,-450),(18,549,1050),(990,570,-315)),0,1,12⟩
/-- Rotation entry 2909 in the panel certificates modulo 79. -/
noncomputable def e79x2909 : Entry := ⟨((405,990,-510),(-594,-267,-990),(-942,594,405)),0,1,15⟩
/-- Rotation entry 2910 in the panel certificates modulo 79. -/
noncomputable def e79x2910 : Entry := ⟨((522,846,645),(-246,-603,990),(-1035,570,90)),0,1,17⟩
/-- Rotation entry 2911 in the panel certificates modulo 79. -/
noncomputable def e79x2911 : Entry := ⟨((-90,405,-1110),(-1077,-486,-90),(-486,1002,405)),0,1,19⟩
/-- Rotation entry 2912 in the panel certificates modulo 79. -/
noncomputable def e79x2912 : Entry := ⟨((918,699,270),(-510,270,1035),(-549,918,-510)),0,1,34⟩
/-- Rotation entry 2913 in the panel certificates modulo 79. -/
noncomputable def e79x2913 : Entry := ⟨((1098,414,165),(405,-1110,90),(-186,27,1170)),0,1,39⟩
/-- Rotation entry 2914 in the panel certificates modulo 79. -/
noncomputable def e79x2914 : Entry := ⟨((918,549,510),(-270,-510,1035),(-699,918,270)),0,1,48⟩
/-- Rotation entry 2915 in the panel certificates modulo 79. -/
noncomputable def e79x2915 : Entry := ⟨((1170,-90,-165),(-171,-78,-1170),(78,1179,-90)),0,1,59⟩
/-- Rotation entry 2916 in the panel certificates modulo 79. -/
noncomputable def e79x2916 : Entry := ⟨((90,645,-990),(-837,-666,-510),(834,-738,-405)),0,1,62⟩
/-- Rotation entry 2917 in the panel certificates modulo 79. -/
noncomputable def e79x2917 : Entry := ⟨((-645,990,-90),(-846,-603,-570),(522,246,-1035)),0,1,69⟩
/-- Rotation entry 2918 in the panel certificates modulo 79. -/
noncomputable def e79x2918 : Entry := ⟨((-666,837,510),(-645,90,-990),(738,834,-405)),0,1,70⟩
/-- Rotation entry 2919 in the panel certificates modulo 79. -/
noncomputable def e79x2919 : Entry := ⟨((1179,-78,90),(-90,-1170,165),(78,-171,-1170)),0,1,72⟩
/-- Rotation entry 2920 in the panel certificates modulo 79. -/
noncomputable def e79x2920 : Entry := ⟨((738,834,405),(666,-837,510),(-645,90,990)),0,1,73⟩
/-- Rotation entry 2921 in the panel certificates modulo 79. -/
noncomputable def e79x2921 : Entry := ⟨((1170,-165,-90),(-27,414,-1110),(186,1098,405)),0,1,77⟩
/-- Rotation entry 2922 in the panel certificates modulo 79. -/
noncomputable def e79x2922 : Entry := ⟨((0,711,948),(0,948,-711),(1185,0,0)),0,5,0⟩
/-- Rotation entry 2923 in the panel certificates modulo 79. -/
noncomputable def e79x2923 : Entry := ⟨((-315,1050,-450),(-1050,-450,-315),(450,-315,-1050)),0,0,55⟩
/-- Rotation entry 2924 in the panel certificates modulo 79. -/
noncomputable def e79x2924 : Entry := ⟨((-165,990,630),(1170,90,165),(90,645,-990)),0,0,62⟩
/-- Rotation entry 2925 in the panel certificates modulo 79. -/
noncomputable def e79x2925 : Entry := ⟨((165,-630,990),(-1170,-165,90),(-90,990,645)),0,0,63⟩
/-- Rotation entry 2926 in the panel certificates modulo 79. -/
noncomputable def e79x2926 : Entry := ⟨((980,640,-185),(-40,385,1120),(-665,920,-340)),4,0,33⟩
/-- Rotation entry 2927 in the panel certificates modulo 79. -/
noncomputable def e79x2927 : Entry := ⟨((160,260,1145),(545,-1040,160),(-1040,-505,260)),4,0,36⟩
/-- Rotation entry 2928 in the panel certificates modulo 79. -/
noncomputable def e79x2928 : Entry := ⟨((-1060,505,160),(-295,-860,760),(440,640,895)),4,0,49⟩
/-- Rotation entry 2929 in the panel certificates modulo 79. -/
noncomputable def e79x2929 : Entry := ⟨((860,640,505),(-295,-440,1060),(760,-895,-160)),4,0,57⟩
/-- Rotation entry 2930 in the panel certificates modulo 79. -/
noncomputable def e79x2930 : Entry := ⟨((-1120,340,-185),(-40,-665,-980),(385,920,-640)),4,0,70⟩
/-- Rotation entry 2931 in the panel certificates modulo 79. -/
noncomputable def e79x2931 : Entry := ⟨((-846,645,522),(-603,-990,246),(-570,90,-1035)),0,2,8⟩
/-- Rotation entry 2932 in the panel certificates modulo 79. -/
noncomputable def e79x2932 : Entry := ⟨((-405,-90,1110),(186,-1170,-27),(1098,165,414)),0,2,13⟩
/-- Rotation entry 2933 in the panel certificates modulo 79. -/
noncomputable def e79x2933 : Entry := ⟨((-486,405,1002),(-1077,-90,-486),(-90,-1110,405)),0,2,32⟩
/-- Rotation entry 2934 in the panel certificates modulo 79. -/
noncomputable def e79x2934 : Entry := ⟨((-1098,165,-414),(-405,90,1110),(186,1170,-27)),0,2,38⟩
/-- Rotation entry 2935 in the panel certificates modulo 79. -/
noncomputable def e79x2935 : Entry := ⟨((-726,315,882),(693,-570,774),(-630,-990,-165)),0,2,60⟩
/-- Rotation entry 2936 in the panel certificates modulo 79. -/
noncomputable def e79x2936 : Entry := ⟨((869,790,-158),(-158,395,1106),(-790,790,-395)),4,2,0⟩
/-- Rotation entry 2937 in the panel certificates modulo 79. -/
noncomputable def e79x2937 : Entry := ⟨((790,-395,-790),(790,790,395),(395,-790,790)),2,0,0⟩
/-- Rotation entry 2938 in the panel certificates modulo 79. -/
noncomputable def e79x2938 : Entry := ⟨((-395,-790,790),(-790,-395,-790),(790,-790,-395)),3,0,0⟩
/-- Rotation entry 2939 in the panel certificates modulo 79. -/
noncomputable def e79x2939 : Entry := ⟨((0,-948,-711),(1185,0,0),(0,-711,948)),0,6,0⟩
/-- Rotation entry 2940 in the panel certificates modulo 79. -/
noncomputable def e79x2940 : Entry := ⟨((-270,-510,-1035),(-1110,405,90),(-315,-990,570)),0,0,2⟩
/-- Rotation entry 2941 in the panel certificates modulo 79. -/
noncomputable def e79x2941 : Entry := ⟨((270,-1035,510),(-1110,-90,405),(315,570,990)),0,0,3⟩
/-- Rotation entry 2942 in the panel certificates modulo 79. -/
noncomputable def e79x2942 : Entry := ⟨((315,-1110,-270),(990,405,-510),(570,-90,1035)),0,0,8⟩
/-- Rotation entry 2943 in the panel certificates modulo 79. -/
noncomputable def e79x2943 : Entry := ⟨((-990,-570,315),(-405,90,-1110),(510,-1035,-270)),0,0,12⟩
/-- Rotation entry 2944 in the panel certificates modulo 79. -/
noncomputable def e79x2944 : Entry := ⟨((-405,-990,510),(-1110,315,-270),(-90,570,1035)),0,0,15⟩
/-- Rotation entry 2945 in the panel certificates modulo 79. -/
noncomputable def e79x2945 : Entry := ⟨((1035,-570,-90),(510,990,-405),(-270,-315,-1110)),0,0,17⟩
/-- Rotation entry 2946 in the panel certificates modulo 79. -/
noncomputable def e79x2946 : Entry := ⟨((-570,-990,-315),(90,-405,1110),(-1035,510,270)),0,0,19⟩
/-- Rotation entry 2947 in the panel certificates modulo 79. -/
noncomputable def e79x2947 : Entry := ⟨((-1035,-270,-510),(-570,315,990),(90,-1110,405)),0,0,25⟩
/-- Rotation entry 2948 in the panel certificates modulo 79. -/
noncomputable def e79x2948 : Entry := ⟨((-510,-1035,270),(-990,570,315),(405,90,1110)),0,0,35⟩
/-- Rotation entry 2949 in the panel certificates modulo 79. -/
noncomputable def e79x2949 : Entry := ⟨((-990,-405,-510),(-570,90,1035),(315,-1110,270)),0,0,42⟩
/-- Rotation entry 2950 in the panel certificates modulo 79. -/
noncomputable def e79x2950 : Entry := ⟨((570,-1035,90),(990,510,-405),(-315,-270,-1110)),0,0,46⟩
/-- Rotation entry 2951 in the panel certificates modulo 79. -/
noncomputable def e79x2951 : Entry := ⟨((-315,-1110,270),(-990,405,510),(570,90,1035)),0,0,47⟩
/-- Rotation entry 2952 in the panel certificates modulo 79. -/
noncomputable def e79x2952 : Entry := ⟨((315,-1050,-450),(1050,450,-315),(450,-315,1050)),0,0,49⟩
/-- Rotation entry 2953 in the panel certificates modulo 79. -/
noncomputable def e79x2953 : Entry := ⟨((450,-1050,-315),(1050,315,450),(-315,-450,1050)),0,0,51⟩
/-- Rotation entry 2954 in the panel certificates modulo 79. -/
noncomputable def e79x2954 : Entry := ⟨((-450,-315,1050),(1050,-450,315),(-315,-1050,-450)),0,0,52⟩
/-- Rotation entry 2955 in the panel certificates modulo 79. -/
noncomputable def e79x2955 : Entry := ⟨((-1050,-450,-315),(-315,1050,-450),(-450,315,1050)),0,0,55⟩
/-- Rotation entry 2956 in the panel certificates modulo 79. -/
noncomputable def e79x2956 : Entry := ⟨((-630,-990,-165),(-165,-90,1170),(-990,645,-90)),0,0,60⟩
/-- Rotation entry 2957 in the panel certificates modulo 79. -/
noncomputable def e79x2957 : Entry := ⟨((630,-990,-165),(990,645,-90),(-165,90,-1170)),0,0,61⟩
/-- Rotation entry 2958 in the panel certificates modulo 79. -/
noncomputable def e79x2958 : Entry := ⟨((-990,-630,165),(-90,-165,-1170),(645,-990,90)),0,0,69⟩
/-- Rotation entry 2959 in the panel certificates modulo 79. -/
noncomputable def e79x2959 : Entry := ⟨((-160,-545,-1040),(1145,160,-260),(260,-1040,505)),4,0,1⟩
/-- Rotation entry 2960 in the panel certificates modulo 79. -/
noncomputable def e79x2960 : Entry := ⟨((185,-1100,400),(1100,25,-440),(-400,-440,-1025)),4,0,13⟩
/-- Rotation entry 2961 in the panel certificates modulo 79. -/
noncomputable def e79x2961 : Entry := ⟨((-700,-815,-500),(-940,700,175),(-175,-500,1060)),4,0,20⟩
/-- Rotation entry 2962 in the panel certificates modulo 79. -/
noncomputable def e79x2962 : Entry := ⟨((-340,-920,-665),(185,640,-980),(-1120,385,40)),4,0,24⟩
/-- Rotation entry 2963 in the panel certificates modulo 79. -/
noncomputable def e79x2963 : Entry := ⟨((185,-980,640),(-1120,40,385),(-340,-665,-920)),4,0,27⟩
/-- Rotation entry 2964 in the panel certificates modulo 79. -/
noncomputable def e79x2964 : Entry := ⟨((-280,-665,940),(-865,760,280),(-760,-620,-665)),4,0,34⟩
/-- Rotation entry 2965 in the panel certificates modulo 79. -/
noncomputable def e79x2965 : Entry := ⟨((935,-680,-260),(440,865,-680),(-580,-440,-935)),4,0,37⟩
/-- Rotation entry 2966 in the panel certificates modulo 79. -/
noncomputable def e79x2966 : Entry := ⟨((-860,-295,-760),(-505,1060,160),(-640,-440,895)),4,0,50⟩
/-- Rotation entry 2967 in the panel certificates modulo 79. -/
noncomputable def e79x2967 : Entry := ⟨((640,-895,440),(505,-160,-1060),(-860,-760,-295)),4,0,54⟩
/-- Rotation entry 2968 in the panel certificates modulo 79. -/
noncomputable def e79x2968 : Entry := ⟨((-935,-700,200),(-200,560,1025),(700,-775,560)),4,0,72⟩
/-- Rotation entry 2969 in the panel certificates modulo 79. -/
noncomputable def e79x2969 : Entry := ⟨((505,-640,860),(-160,895,760),(-1060,-440,295)),4,0,73⟩
/-- Rotation entry 2970 in the panel certificates modulo 79. -/
noncomputable def e79x2970 : Entry := ⟨((815,-860,-20),(260,220,1135),(-820,-785,340)),4,0,75⟩
/-- Rotation entry 2971 in the panel certificates modulo 79. -/
noncomputable def e79x2971 : Entry := ⟨((385,-640,920),(40,980,665),(-1120,-185,340)),4,0,76⟩
/-- Rotation entry 2972 in the panel certificates modulo 79. -/
noncomputable def e79x2972 : Entry := ⟨((-405,-1110,-90),(486,-90,-1077),(-1002,405,-486)),0,2,16⟩
/-- Rotation entry 2973 in the panel certificates modulo 79. -/
noncomputable def e79x2973 : Entry := ⟨((837,-90,-834),(-666,645,-738),(-510,-990,-405)),0,2,31⟩
/-- Rotation entry 2974 in the panel certificates modulo 79. -/
noncomputable def e79x2974 : Entry := ⟨((-186,-1170,27),(-1098,165,-414),(-405,90,1110)),0,2,38⟩
/-- Rotation entry 2975 in the panel certificates modulo 79. -/
noncomputable def e79x2975 : Entry := ⟨((-315,-990,-570),(882,165,-774),(726,-630,693)),0,2,48⟩
/-- Rotation entry 2976 in the panel certificates modulo 79. -/
noncomputable def e79x2976 : Entry := ⟨((645,-990,-90),(666,510,-837),(-738,-405,-834)),0,2,71⟩
/-- Rotation entry 2977 in the panel certificates modulo 79. -/
noncomputable def e79x2977 : Entry := ⟨((186,27,-1170),(-1098,414,-165),(-405,-1110,-90)),0,4,16⟩
/-- Rotation entry 2978 in the panel certificates modulo 79. -/
noncomputable def e79x2978 : Entry := ⟨((-1035,-570,90),(-522,846,-645),(246,-603,-990)),0,4,26⟩
/-- Rotation entry 2979 in the panel certificates modulo 79. -/
noncomputable def e79x2979 : Entry := ⟨((213,-1134,-270),(-270,-315,1110),(1134,138,315)),0,4,31⟩
/-- Rotation entry 2980 in the panel certificates modulo 79. -/
noncomputable def e79x2980 : Entry := ⟨((-570,-315,-990),(693,726,-630),(774,-882,-165)),0,4,32⟩
/-- Rotation entry 2981 in the panel certificates modulo 79. -/
noncomputable def e79x2981 : Entry := ⟨((405,-90,-1110),(-1002,486,-405),(-486,-1077,-90)),0,4,38⟩
/-- Rotation entry 2982 in the panel certificates modulo 79. -/
noncomputable def e79x2982 : Entry := ⟨((1110,-405,90),(-27,186,1170),(-414,-1098,165)),0,4,48⟩
/-- Rotation entry 2983 in the panel certificates modulo 79. -/
noncomputable def e79x2983 : Entry := ⟨((837,-666,-510),(834,738,405),(-90,645,-990)),0,4,59⟩
/-- Rotation entry 2984 in the panel certificates modulo 79. -/
noncomputable def e79x2984 : Entry := ⟨((-940,-665,280),(-623,980,236),(-364,40,-1127)),4,2,32⟩
/-- Rotation entry 2985 in the panel certificates modulo 79. -/
noncomputable def e79x2985 : Entry := ⟨((824,-665,532),(532,980,401),(665,40,-980)),4,2,59⟩
/-- Rotation entry 2986 in the panel certificates modulo 79. -/
noncomputable def e79x2986 : Entry := ⟨((-395,-790,-790),(-790,-395,790),(-790,790,-395)),4,0,0⟩
/-- Rotation entry 2987 in the panel certificates modulo 79. -/
noncomputable def e79x2987 : Entry := ⟨((90,-1110,-405),(1035,270,-510),(-570,315,-990)),0,0,23⟩
/-- Rotation entry 2988 in the panel certificates modulo 79. -/
noncomputable def e79x2988 : Entry := ⟨((40,-1120,-385),(-980,185,-640),(665,340,-920)),4,0,14⟩
/-- Rotation entry 2989 in the panel certificates modulo 79. -/
noncomputable def e79x2989 : Entry := ⟨((-1060,295,-440),(505,860,-640),(160,-760,-895)),4,0,71⟩
/-- Rotation entry 2990 in the panel certificates modulo 79. -/
noncomputable def e79x2990 : Entry := ⟨((-935,-700,200),(700,-775,560),(-200,560,1025)),4,0,72⟩
/-- Rotation entry 2991 in the panel certificates modulo 79. -/
noncomputable def e79x2991 : Entry := ⟨((-1120,-185,340),(40,980,665),(385,-640,920)),4,0,76⟩
/-- Rotation entry 2992 in the panel certificates modulo 79. -/
noncomputable def e79x2992 : Entry := ⟨((-270,315,-1110),(-1029,450,378),(-522,-1050,-171)),0,2,26⟩
/-- Rotation entry 2993 in the panel certificates modulo 79. -/
noncomputable def e79x2993 : Entry := ⟨((-980,185,-640),(-40,1120,385),(-665,-340,920)),4,0,14⟩
/-- Rotation entry 2994 in the panel certificates modulo 79. -/
noncomputable def e79x2994 : Entry := ⟨((395,-790,790),(-158,790,869),(-1106,-395,158)),2,3,0⟩
/-- Rotation entry 2995 in the panel certificates modulo 79. -/
noncomputable def e79x2995 : Entry := ⟨((-869,-158,-790),(158,1106,-395),(790,-395,-790)),2,4,0⟩
/-- Rotation entry 2996 in the panel certificates modulo 79. -/
noncomputable def e79x2996 : Entry := ⟨((570,-1035,-90),(-315,-270,1110),(-990,-510,-405)),0,0,4⟩
/-- Rotation entry 2997 in the panel certificates modulo 79. -/
noncomputable def e79x2997 : Entry := ⟨((-580,440,-935),(-440,865,680),(-935,-680,260)),2,0,14⟩
/-- Rotation entry 2998 in the panel certificates modulo 79. -/
noncomputable def e79x2998 : Entry := ⟨((-260,-1145,-160),(505,-260,1040),(-1040,160,545)),2,0,24⟩
/-- Rotation entry 2999 in the panel certificates modulo 79. -/
noncomputable def e79x2999 : Entry := ⟨((700,-815,500),(175,-500,-1060),(-940,-700,175)),2,0,27⟩
/-- Rotation entry 3000 in the panel certificates modulo 79. -/
noncomputable def e79x3000 : Entry := ⟨((-185,-1100,-400),(400,-440,1025),(-1100,25,440)),2,0,38⟩
/-- Rotation entry 3001 in the panel certificates modulo 79. -/
noncomputable def e79x3001 : Entry := ⟨((-455,-560,-940),(-1040,-95,560),(-340,1040,-455)),2,0,45⟩
/-- Rotation entry 3002 in the panel certificates modulo 79. -/
noncomputable def e79x3002 : Entry := ⟨((-760,-865,280),(665,-280,940),(620,-760,-665)),2,0,48⟩
/-- Rotation entry 3003 in the panel certificates modulo 79. -/
noncomputable def e79x3003 : Entry := ⟨((-385,-640,-920),(-40,980,-665),(-1120,185,340)),2,0,71⟩
/-- Rotation entry 3004 in the panel certificates modulo 79. -/
noncomputable def e79x3004 : Entry := ⟨((-260,220,-1135),(820,-785,-340),(-815,-860,20)),2,0,73⟩
/-- Rotation entry 3005 in the panel certificates modulo 79. -/
noncomputable def e79x3005 : Entry := ⟨((505,-860,-640),(1060,295,440),(160,760,-895)),2,0,76⟩
/-- Rotation entry 3006 in the panel certificates modulo 79. -/
noncomputable def e79x3006 : Entry := ⟨((-315,-1110,-270),(-1134,270,213),(138,-315,1134)),0,2,1⟩
/-- Rotation entry 3007 in the panel certificates modulo 79. -/
noncomputable def e79x3007 : Entry := ⟨((-450,-315,-1050),(-882,-570,549),(651,-990,18)),0,2,54⟩
/-- Rotation entry 3008 in the panel certificates modulo 79. -/
noncomputable def e79x3008 : Entry := ⟨((185,-640,-980),(-1120,-385,40),(340,-920,665)),2,0,31⟩
/-- Rotation entry 3009 in the panel certificates modulo 79. -/
noncomputable def e79x3009 : Entry := ⟨((-1105,-340,-260),(-260,1105,-340),(-340,260,1105)),2,0,50⟩
/-- Rotation entry 3010 in the panel certificates modulo 79. -/
noncomputable def e79x3010 : Entry := ⟨((185,-340,1120),(980,665,40),(640,-920,-385)),2,0,68⟩
/-- Rotation entry 3011 in the panel certificates modulo 79. -/
noncomputable def e79x3011 : Entry := ⟨((594,-990,267),(-942,-405,594),(-405,-510,-990)),0,2,14⟩
/-- Rotation entry 3012 in the panel certificates modulo 79. -/
noncomputable def e79x3012 : Entry := ⟨((-270,-315,-1110),(-522,1050,-171),(-1029,-450,378)),0,2,17⟩
/-- Rotation entry 3013 in the panel certificates modulo 79. -/
noncomputable def e79x3013 : Entry := ⟨((-213,-270,-1134),(1134,-315,-138),(-270,-1110,315)),0,2,20⟩
/-- Rotation entry 3014 in the panel certificates modulo 79. -/
noncomputable def e79x3014 : Entry := ⟨((-18,-1050,-549),(990,-315,570),(651,450,-882)),0,2,34⟩
/-- Rotation entry 3015 in the panel certificates modulo 79. -/
noncomputable def e79x3015 : Entry := ⟨((-405,90,1110),(-1098,165,-414),(-186,-1170,27)),0,2,38⟩
/-- Rotation entry 3016 in the panel certificates modulo 79. -/
noncomputable def e79x3016 : Entry := ⟨((-459,-990,-462),(-462,630,-891),(990,-165,-630)),0,2,72⟩
/-- Rotation entry 3017 in the panel certificates modulo 79. -/
noncomputable def e79x3017 : Entry := ⟨((645,-90,-990),(846,-570,603),(-522,-1035,-246)),0,2,73⟩
/-- Rotation entry 3018 in the panel certificates modulo 79. -/
noncomputable def e79x3018 : Entry := ⟨((-645,-90,990),(846,570,603),(522,-1035,246)),0,2,75⟩
/-- Rotation entry 3019 in the panel certificates modulo 79. -/
noncomputable def e79x3019 : Entry := ⟨((-603,-570,846),(-246,1035,522),(990,-90,645)),0,2,68⟩
/-- Rotation entry 3020 in the panel certificates modulo 79. -/
noncomputable def e79x3020 : Entry := ⟨((-1110,405,-90),(-27,186,1170),(-414,-1098,165)),0,4,48⟩
/-- Rotation entry 3021 in the panel certificates modulo 79. -/
noncomputable def e79x3021 : Entry := ⟨((-865,-680,-440),(-440,935,-580),(680,-260,-935)),4,0,17⟩
/-- Rotation entry 3022 in the panel certificates modulo 79. -/
noncomputable def e79x3022 : Entry := ⟨((-990,630,-165),(-90,165,1170),(-645,-990,90)),0,0,76⟩
/-- Rotation entry 3023 in the panel certificates modulo 79. -/
noncomputable def e79x3023 : Entry := ⟨((-940,175,700),(700,500,815),(175,-1060,500)),4,0,26⟩
/-- Rotation entry 3024 in the panel certificates modulo 79. -/
noncomputable def e79x3024 : Entry := ⟨((-1135,340,-20),(220,785,860),(-260,-820,815)),4,0,38⟩
/-- Rotation entry 3025 in the panel certificates modulo 79. -/
noncomputable def e79x3025 : Entry := ⟨((-260,-1135,-220),(-820,340,-785),(815,-20,-860)),4,0,69⟩
/-- Rotation entry 3026 in the panel certificates modulo 79. -/
noncomputable def e79x3026 : Entry := ⟨((90,-1170,165),(-78,-171,-1170),(-1179,-78,90)),0,4,73⟩
/-- Rotation entry 3027 in the panel certificates modulo 79. -/
noncomputable def e79x3027 : Entry := ⟨((-1050,450,315),(315,1050,-450),(-450,-315,-1050)),0,0,54⟩
/-- Rotation entry 3028 in the panel certificates modulo 79. -/
noncomputable def e79x3028 : Entry := ⟨((-820,340,-785),(260,1135,220),(-815,20,860)),4,0,69⟩
/-- Rotation entry 3029 in the panel certificates modulo 79. -/
noncomputable def e79x3029 : Entry := ⟨((-395,-790,-790),(158,-869,790),(1106,-158,-395)),4,4,0⟩
/-- Rotation entry 3030 in the panel certificates modulo 79. -/
noncomputable def e79x3030 : Entry := ⟨((-1135,-260,220),(340,-820,785),(-20,815,860)),4,0,60⟩
/-- Rotation entry 3031 in the panel certificates modulo 79. -/
noncomputable def e79x3031 : Entry := ⟨((342,-981,570),(-90,570,1035),(-1131,-342,90)),0,4,15⟩
/-- Rotation entry 3032 in the panel certificates modulo 79. -/
noncomputable def e79x3032 : Entry := ⟨((-270,-315,1110),(213,-1134,-270),(-1134,-138,-315)),0,4,31⟩
/-- Rotation entry 3033 in the panel certificates modulo 79. -/
noncomputable def e79x3033 : Entry := ⟨((-570,-90,1035),(315,1110,270),(-990,405,-510)),0,0,1⟩
/-- Rotation entry 3034 in the panel certificates modulo 79. -/
noncomputable def e79x3034 : Entry := ⟨((-90,-165,1170),(990,630,165),(645,-990,-90)),0,0,71⟩
/-- Rotation entry 3035 in the panel certificates modulo 79. -/
noncomputable def e79x3035 : Entry := ⟨((-1145,-260,-160),(-160,1040,-545),(-260,505,1040)),2,0,5⟩
/-- Rotation entry 3036 in the panel certificates modulo 79. -/
noncomputable def e79x3036 : Entry := ⟨((-1100,-440,-25),(-185,400,1100),(-400,1025,-440)),2,0,16⟩
/-- Rotation entry 3037 in the panel certificates modulo 79. -/
noncomputable def e79x3037 : Entry := ⟨((-1100,25,440),(185,1100,400),(400,-440,1025)),2,0,38⟩
/-- Rotation entry 3038 in the panel certificates modulo 79. -/
noncomputable def e79x3038 : Entry := ⟨((185,-1120,340),(980,-40,-665),(-640,-385,-920)),2,0,60⟩
/-- Rotation entry 3039 in the panel certificates modulo 79. -/
noncomputable def e79x3039 : Entry := ⟨((-405,-510,-990),(834,-837,90),(-738,-666,645)),0,4,14⟩
/-- Rotation entry 3040 in the panel certificates modulo 79. -/
noncomputable def e79x3040 : Entry := ⟨((-837,-834,-90),(-510,405,990),(-666,738,-645)),0,4,20⟩
/-- Rotation entry 3041 in the panel certificates modulo 79. -/
noncomputable def e79x3041 : Entry := ⟨((-1035,-570,-90),(-246,603,-990),(522,-846,-645)),0,4,24⟩
/-- Rotation entry 3042 in the panel certificates modulo 79. -/
noncomputable def e79x3042 : Entry := ⟨((-405,-1110,90),(-186,-27,-1170),(-1098,414,165)),0,4,34⟩
/-- Rotation entry 3043 in the panel certificates modulo 79. -/
noncomputable def e79x3043 : Entry := ⟨((-522,-1029,-270),(-171,378,-1110),(-1050,450,315)),0,4,54⟩
/-- Rotation entry 3044 in the panel certificates modulo 79. -/
noncomputable def e79x3044 : Entry := ⟨((-834,-738,-405),(-90,645,-990),(837,-666,-510)),0,4,59⟩
/-- Rotation entry 3045 in the panel certificates modulo 79. -/
noncomputable def e79x3045 : Entry := ⟨((-645,-90,-990),(-738,834,405),(-666,-837,510)),0,4,72⟩
/-- Rotation entry 3046 in the panel certificates modulo 79. -/
noncomputable def e79x3046 : Entry := ⟨((-666,-837,-510),(645,90,-990),(-738,834,-405)),0,4,75⟩
/-- Rotation entry 3047 in the panel certificates modulo 79. -/
noncomputable def e79x3047 : Entry := ⟨((0,-1185,0),(-948,0,-711),(-711,0,948)),0,3,0⟩
/-- Rotation entry 3048 in the panel certificates modulo 79. -/
noncomputable def e79x3048 : Entry := ⟨((790,-395,790),(-869,-158,790),(-158,-1106,-395)),1,4,0⟩
/-- Rotation entry 3049 in the panel certificates modulo 79. -/
noncomputable def e79x3049 : Entry := ⟨((790,-869,158),(-395,-158,1106),(-790,-790,-395)),2,5,0⟩
/-- Rotation entry 3050 in the panel certificates modulo 79. -/
noncomputable def e79x3050 : Entry := ⟨((680,-865,-440),(260,680,-935),(-935,-440,-580)),2,0,43⟩
/-- Rotation entry 3051 in the panel certificates modulo 79. -/
noncomputable def e79x3051 : Entry := ⟨((-640,-505,-860),(440,-1060,295),(-895,-160,760)),2,0,62⟩
/-- Rotation entry 3052 in the panel certificates modulo 79. -/
noncomputable def e79x3052 : Entry := ⟨((-815,-20,860),(820,340,785),(-260,1135,-220)),2,0,74⟩
/-- Rotation entry 3053 in the panel certificates modulo 79. -/
noncomputable def e79x3053 : Entry := ⟨((700,-935,200),(-560,-200,1025),(-775,-700,-560)),2,0,78⟩
/-- Rotation entry 3054 in the panel certificates modulo 79. -/
noncomputable def e79x3054 : Entry := ⟨((-640,-185,980),(920,340,665),(-385,1120,-40)),3,0,5⟩
/-- Rotation entry 3055 in the panel certificates modulo 79. -/
noncomputable def e79x3055 : Entry := ⟨((-1040,-505,-260),(-545,1040,160),(160,260,-1145)),3,0,14⟩
/-- Rotation entry 3056 in the panel certificates modulo 79. -/
noncomputable def e79x3056 : Entry := ⟨((-280,-665,-940),(760,620,-665),(865,-760,280)),3,0,16⟩
/-- Rotation entry 3057 in the panel certificates modulo 79. -/
noncomputable def e79x3057 : Entry := ⟨((680,-935,260),(440,580,935),(-865,-440,680)),3,0,20⟩
/-- Rotation entry 3058 in the panel certificates modulo 79. -/
noncomputable def e79x3058 : Entry := ⟨((680,-260,935),(865,680,-440),(440,-935,-580)),3,0,31⟩
/-- Rotation entry 3059 in the panel certificates modulo 79. -/
noncomputable def e79x3059 : Entry := ⟨((295,-760,-860),(1060,-160,505),(-440,-895,640)),3,0,50⟩
/-- Rotation entry 3060 in the panel certificates modulo 79. -/
noncomputable def e79x3060 : Entry := ⟨((340,-1105,-260),(1105,260,340),(-260,-340,1105)),3,0,54⟩
/-- Rotation entry 3061 in the panel certificates modulo 79. -/
noncomputable def e79x3061 : Entry := ⟨((-385,640,920),(-1120,-185,-340),(-40,-980,665)),3,0,74⟩
/-- Rotation entry 3062 in the panel certificates modulo 79. -/
noncomputable def e79x3062 : Entry := ⟨((138,-1134,315),(315,-270,-1110),(-1134,-213,-270)),0,4,43⟩
/-- Rotation entry 3063 in the panel certificates modulo 79. -/
noncomputable def e79x3063 : Entry := ⟨((342,-1131,-90),(981,342,-570),(570,90,1035)),0,4,47⟩
/-- Rotation entry 3064 in the panel certificates modulo 79. -/
noncomputable def e79x3064 : Entry := ⟨((-246,-522,-1035),(990,-645,90),(-603,-846,570)),0,4,60⟩
/-- Rotation entry 3065 in the panel certificates modulo 79. -/
noncomputable def e79x3065 : Entry := ⟨((-171,78,1170),(1170,90,165),(78,-1179,90)),0,4,62⟩
/-- Rotation entry 3066 in the panel certificates modulo 79. -/
noncomputable def e79x3066 : Entry := ⟨((-260,-680,-935),(935,440,-580),(680,-865,440)),1,0,5⟩
/-- Rotation entry 3067 in the panel certificates modulo 79. -/
noncomputable def e79x3067 : Entry := ⟨((815,-700,500),(500,-175,-1060),(-700,-940,-175)),1,0,14⟩
/-- Rotation entry 3068 in the panel certificates modulo 79. -/
noncomputable def e79x3068 : Entry := ⟨((-455,-1040,340),(-560,-95,-1040),(940,-560,-455)),1,0,38⟩
/-- Rotation entry 3069 in the panel certificates modulo 79. -/
noncomputable def e79x3069 : Entry := ⟨((-20,-860,-815),(340,-785,820),(-1135,-220,260)),1,0,68⟩
/-- Rotation entry 3070 in the panel certificates modulo 79. -/
noncomputable def e79x3070 : Entry := ⟨((-505,-640,860),(-1060,440,-295),(-160,-895,-760)),1,0,72⟩
/-- Rotation entry 3071 in the panel certificates modulo 79. -/
noncomputable def e79x3071 : Entry := ⟨((-700,-775,560),(200,560,1025),(935,-700,200)),1,0,73⟩
/-- Rotation entry 3072 in the panel certificates modulo 79. -/
noncomputable def e79x3072 : Entry := ⟨((-160,-760,-895),(1060,295,-440),(505,-860,640)),1,0,74⟩
/-- Rotation entry 3073 in the panel certificates modulo 79. -/
noncomputable def e79x3073 : Entry := ⟨((385,-920,640),(1120,340,-185),(40,-665,-980)),1,0,75⟩
/-- Rotation entry 3074 in the panel certificates modulo 79. -/
noncomputable def e79x3074 : Entry := ⟨((865,-280,760),(280,-940,-665),(-760,-665,620)),3,0,38⟩
/-- Rotation entry 3075 in the panel certificates modulo 79. -/
noncomputable def e79x3075 : Entry := ⟨((-270,-315,1110),(-213,1134,270),(-1134,-138,-315)),0,4,31⟩
/-- Rotation entry 3076 in the panel certificates modulo 79. -/
noncomputable def e79x3076 : Entry := ⟨((-450,-1050,-315),(-1029,522,-270),(378,171,-1110)),0,4,50⟩
/-- Rotation entry 3077 in the panel certificates modulo 79. -/
noncomputable def e79x3077 : Entry := ⟨((-1106,158,-395),(395,790,-790),(158,-869,-790)),3,4,0⟩
/-- Rotation entry 3078 in the panel certificates modulo 79. -/
noncomputable def e79x3078 : Entry := ⟨((220,-860,-785),(260,815,-820),(1135,-20,340)),1,0,16⟩
/-- Rotation entry 3079 in the panel certificates modulo 79. -/
noncomputable def e79x3079 : Entry := ⟨((940,-560,-455),(-560,-95,-1040),(-455,-1040,340)),1,0,38⟩
/-- Rotation entry 3080 in the panel certificates modulo 79. -/
noncomputable def e79x3080 : Entry := ⟨((-522,-645,846),(-246,990,603),(-1035,90,-570)),0,3,20⟩
/-- Rotation entry 3081 in the panel certificates modulo 79. -/
noncomputable def e79x3081 : Entry := ⟨((270,-315,-1110),(1029,-450,378),(-522,-1050,171)),0,3,24⟩
/-- Rotation entry 3082 in the panel certificates modulo 79. -/
noncomputable def e79x3082 : Entry := ⟨((-1029,-450,-378),(-522,1050,171),(270,315,-1110)),0,3,31⟩
/-- Rotation entry 3083 in the panel certificates modulo 79. -/
noncomputable def e79x3083 : Entry := ⟨((-405,-1110,90),(1002,-405,-486),(486,-90,1077)),0,3,34⟩
/-- Rotation entry 3084 in the panel certificates modulo 79. -/
noncomputable def e79x3084 : Entry := ⟨((510,-1035,270),(549,510,918),(-918,-270,699)),0,3,38⟩
/-- Rotation entry 3085 in the panel certificates modulo 79. -/
noncomputable def e79x3085 : Entry := ⟨((414,-1035,-402),(1077,270,414),(270,510,-1035)),0,3,48⟩
/-- Rotation entry 3086 in the panel certificates modulo 79. -/
noncomputable def e79x3086 : Entry := ⟨((-171,-1110,378),(522,270,1029),(-1050,315,450)),0,3,50⟩
/-- Rotation entry 3087 in the panel certificates modulo 79. -/
noncomputable def e79x3087 : Entry := ⟨((-450,-315,-1050),(1029,270,-522),(378,-1110,171)),0,3,54⟩
/-- Rotation entry 3088 in the panel certificates modulo 79. -/
noncomputable def e79x3088 : Entry := ⟨((-882,-315,726),(-774,570,-693),(165,990,630)),0,3,59⟩
/-- Rotation entry 3089 in the panel certificates modulo 79. -/
noncomputable def e79x3089 : Entry := ⟨((-1098,-405,-186),(165,90,-1170),(414,-1110,-27)),0,3,60⟩
/-- Rotation entry 3090 in the panel certificates modulo 79. -/
noncomputable def e79x3090 : Entry := ⟨((-645,-90,-990),(522,-1035,-246),(-846,-570,603)),0,3,72⟩
/-- Rotation entry 3091 in the panel certificates modulo 79. -/
noncomputable def e79x3091 : Entry := ⟨((-869,-158,790),(790,-395,790),(158,1106,395)),1,4,0⟩
/-- Rotation entry 3092 in the panel certificates modulo 79. -/
noncomputable def e79x3092 : Entry := ⟨((1110,-90,405),(315,-570,-990),(270,1035,-510)),0,0,6⟩
/-- Rotation entry 3093 in the panel certificates modulo 79. -/
noncomputable def e79x3093 : Entry := ⟨((90,-405,1110),(-570,-990,-315),(1035,-510,-270)),0,0,19⟩
/-- Rotation entry 3094 in the panel certificates modulo 79. -/
noncomputable def e79x3094 : Entry := ⟨((-90,-405,1110),(-1035,-510,-270),(570,-990,-315)),0,0,22⟩
/-- Rotation entry 3095 in the panel certificates modulo 79. -/
noncomputable def e79x3095 : Entry := ⟨((1035,570,90),(-510,990,-405),(-270,315,1110)),0,0,24⟩
/-- Rotation entry 3096 in the panel certificates modulo 79. -/
noncomputable def e79x3096 : Entry := ⟨((1035,-510,270),(570,990,-315),(-90,405,1110)),0,0,29⟩
/-- Rotation entry 3097 in the panel certificates modulo 79. -/
noncomputable def e79x3097 : Entry := ⟨((510,-405,990),(-270,-1110,-315),(-1035,90,570)),0,0,30⟩
/-- Rotation entry 3098 in the panel certificates modulo 79. -/
noncomputable def e79x3098 : Entry := ⟨((90,-645,990),(-165,-990,-630),(-1170,90,165)),0,0,59⟩
/-- Rotation entry 3099 in the panel certificates modulo 79. -/
noncomputable def e79x3099 : Entry := ⟨((-165,-90,1170),(-630,-990,-165),(990,-645,90)),0,0,60⟩
/-- Rotation entry 3100 in the panel certificates modulo 79. -/
noncomputable def e79x3100 : Entry := ⟨((-90,-645,990),(-1170,-90,-165),(-165,990,630)),0,0,62⟩
/-- Rotation entry 3101 in the panel certificates modulo 79. -/
noncomputable def e79x3101 : Entry := ⟨((-630,-165,990),(-990,-90,-645),(165,-1170,-90)),0,0,64⟩
/-- Rotation entry 3102 in the panel certificates modulo 79. -/
noncomputable def e79x3102 : Entry := ⟨((1040,-560,95),(-340,-455,1040),(455,940,560)),3,0,7⟩
/-- Rotation entry 3103 in the panel certificates modulo 79. -/
noncomputable def e79x3103 : Entry := ⟨((-680,440,865),(-260,935,-680),(-935,-580,-440)),3,0,8⟩
/-- Rotation entry 3104 in the panel certificates modulo 79. -/
noncomputable def e79x3104 : Entry := ⟨((-815,500,700),(-500,-1060,175),(700,-175,940)),3,0,10⟩
/-- Rotation entry 3105 in the panel certificates modulo 79. -/
noncomputable def e79x3105 : Entry := ⟨((980,640,185),(-40,385,-1120),(665,-920,-340)),3,0,15⟩
/-- Rotation entry 3106 in the panel certificates modulo 79. -/
noncomputable def e79x3106 : Entry := ⟨((-185,980,640),(-340,-665,920),(-1120,40,-385)),3,0,21⟩
/-- Rotation entry 3107 in the panel certificates modulo 79. -/
noncomputable def e79x3107 : Entry := ⟨((-440,1025,400),(-1100,-400,-185),(25,440,-1100)),3,0,32⟩
/-- Rotation entry 3108 in the panel certificates modulo 79. -/
noncomputable def e79x3108 : Entry := ⟨((-400,-440,1025),(-1100,-25,-440),(-185,1100,400)),3,0,35⟩
/-- Rotation entry 3109 in the panel certificates modulo 79. -/
noncomputable def e79x3109 : Entry := ⟨((-260,815,820),(-220,-860,785),(-1135,-20,-340)),3,0,39⟩
/-- Rotation entry 3110 in the panel certificates modulo 79. -/
noncomputable def e79x3110 : Entry := ⟨((-160,-545,1040),(-1145,-160,-260),(-260,1040,505)),3,0,47⟩
/-- Rotation entry 3111 in the panel certificates modulo 79. -/
noncomputable def e79x3111 : Entry := ⟨((895,440,640),(760,-295,-860),(160,-1060,505)),3,0,49⟩
/-- Rotation entry 3112 in the panel certificates modulo 79. -/
noncomputable def e79x3112 : Entry := ⟨((640,920,385),(185,340,-1120),(-980,665,40)),3,0,65⟩
/-- Rotation entry 3113 in the panel certificates modulo 79. -/
noncomputable def e79x3113 : Entry := ⟨((160,-760,895),(-505,-860,-640),(-1060,295,440)),3,0,69⟩
/-- Rotation entry 3114 in the panel certificates modulo 79. -/
noncomputable def e79x3114 : Entry := ⟨((260,1135,-220),(-815,20,-860),(-820,340,785)),3,0,71⟩
/-- Rotation entry 3115 in the panel certificates modulo 79. -/
noncomputable def e79x3115 : Entry := ⟨((405,-90,1110),(-1098,165,414),(186,1170,27)),0,3,12⟩
/-- Rotation entry 3116 in the panel certificates modulo 79. -/
noncomputable def e79x3116 : Entry := ⟨((837,90,834),(510,-990,-405),(-666,-645,738)),0,3,26⟩
/-- Rotation entry 3117 in the panel certificates modulo 79. -/
noncomputable def e79x3117 : Entry := ⟨((27,1110,414),(-1170,90,-165),(186,405,-1098)),0,3,78⟩
/-- Rotation entry 3118 in the panel certificates modulo 79. -/
noncomputable def e79x3118 : Entry := ⟨((-171,-522,1050),(-1110,-270,-315),(378,-1029,-450)),0,4,11⟩
/-- Rotation entry 3119 in the panel certificates modulo 79. -/
noncomputable def e79x3119 : Entry := ⟨((405,-90,1110),(-486,-1077,90),(1002,-486,-405)),0,4,12⟩
/-- Rotation entry 3120 in the panel certificates modulo 79. -/
noncomputable def e79x3120 : Entry := ⟨((165,630,990),(-882,726,-315),(774,693,-570)),0,4,77⟩
/-- Rotation entry 3121 in the panel certificates modulo 79. -/
noncomputable def e79x3121 : Entry := ⟨((-315,1134,138),(-270,-213,1134),(1110,270,315)),0,6,11⟩
/-- Rotation entry 3122 in the panel certificates modulo 79. -/
noncomputable def e79x3122 : Entry := ⟨((-510,1035,270),(-270,-414,1077),(1035,402,414)),0,6,12⟩
/-- Rotation entry 3123 in the panel certificates modulo 79. -/
noncomputable def e79x3123 : Entry := ⟨((-405,-594,942),(510,-990,-405),(990,267,594)),0,6,26⟩
/-- Rotation entry 3124 in the panel certificates modulo 79. -/
noncomputable def e79x3124 : Entry := ⟨((1110,27,414),(90,-1170,-165),(-405,-186,1098)),0,6,70⟩
/-- Rotation entry 3125 in the panel certificates modulo 79. -/
noncomputable def e79x3125 : Entry := ⟨((-570,603,846),(-1035,-246,-522),(-90,-990,645)),0,6,77⟩
/-- Rotation entry 3126 in the panel certificates modulo 79. -/
noncomputable def e79x3126 : Entry := ⟨((-431,1100,-92),(-308,-25,1144),(1060,440,295)),3,3,70⟩
/-- Rotation entry 3127 in the panel certificates modulo 79. -/
noncomputable def e79x3127 : Entry := ⟨((217,-220,1144),(220,-1135,-260),(1144,260,-167)),3,3,77⟩
/-- Rotation entry 3128 in the panel certificates modulo 79. -/
noncomputable def e79x3128 : Entry := ⟨((352,1064,385),(161,352,-1120),(1120,-385,40)),3,4,26⟩
/-- Rotation entry 3129 in the panel certificates modulo 79. -/
noncomputable def e79x3129 : Entry := ⟨((752,889,-220),(505,-640,-860),(764,-452,785)),3,4,70⟩
/-- Rotation entry 3130 in the panel certificates modulo 79. -/
noncomputable def e79x3130 : Entry := ⟨((-395,1106,-158),(-790,-395,-790),(790,158,-869)),3,6,0⟩
/-- Rotation entry 3131 in the panel certificates modulo 79. -/
noncomputable def e79x3131 : Entry := ⟨((1110,90,405),(315,570,-990),(-270,1035,510)),0,0,45⟩
/-- Rotation entry 3132 in the panel certificates modulo 79. -/
noncomputable def e79x3132 : Entry := ⟨((-560,455,940),(95,-1040,560),(1040,340,455)),3,0,23⟩
/-- Rotation entry 3133 in the panel certificates modulo 79. -/
noncomputable def e79x3133 : Entry := ⟨((505,860,640),(160,-760,895),(1060,-295,-440)),3,0,69⟩
/-- Rotation entry 3134 in the panel certificates modulo 79. -/
noncomputable def e79x3134 : Entry := ⟨((315,-990,570),(-1050,-18,549),(450,651,882)),0,6,7⟩
/-- Rotation entry 3135 in the panel certificates modulo 79. -/
noncomputable def e79x3135 : Entry := ⟨((1110,270,315),(315,-1134,-138),(-270,-213,1134)),0,6,11⟩
/-- Rotation entry 3136 in the panel certificates modulo 79. -/
noncomputable def e79x3136 : Entry := ⟨((-340,-455,1040),(559,-1012,-260),(988,416,505)),3,4,7⟩
/-- Rotation entry 3137 in the panel certificates modulo 79. -/
noncomputable def e79x3137 : Entry := ⟨((510,270,1035),(990,315,-570),(-405,1110,-90)),0,0,39⟩
/-- Rotation entry 3138 in the panel certificates modulo 79. -/
noncomputable def e79x3138 : Entry := ⟨((165,90,1170),(990,-645,-90),(630,990,-165)),0,0,66⟩
/-- Rotation entry 3139 in the panel certificates modulo 79. -/
noncomputable def e79x3139 : Entry := ⟨((1120,-40,385),(340,665,-920),(-185,980,640)),3,0,21⟩
/-- Rotation entry 3140 in the panel certificates modulo 79. -/
noncomputable def e79x3140 : Entry := ⟨((1077,-270,414),(270,-510,-1035),(414,1035,-402)),0,3,7⟩
/-- Rotation entry 3141 in the panel certificates modulo 79. -/
noncomputable def e79x3141 : Entry := ⟨((-405,510,990),(594,990,-267),(-942,405,-594)),0,3,11⟩
/-- Rotation entry 3142 in the panel certificates modulo 79. -/
noncomputable def e79x3142 : Entry := ⟨((570,315,990),(90,1110,-405),(-1035,270,510)),0,0,32⟩
/-- Rotation entry 3143 in the panel certificates modulo 79. -/
noncomputable def e79x3143 : Entry := ⟨((570,90,1035),(315,1110,-270),(-990,405,510)),0,0,47⟩
/-- Rotation entry 3144 in the panel certificates modulo 79. -/
noncomputable def e79x3144 : Entry := ⟨((-980,665,40),(640,920,385),(-185,-340,1120)),3,0,65⟩
/-- Rotation entry 3145 in the panel certificates modulo 79. -/
noncomputable def e79x3145 : Entry := ⟨((-837,666,-510),(-834,-738,405),(-90,645,990)),0,4,78⟩
/-- Rotation entry 3146 in the panel certificates modulo 79. -/
noncomputable def e79x3146 : Entry := ⟨((-559,1012,260),(988,416,505),(-340,-455,1040)),3,4,7⟩
/-- Rotation entry 3147 in the panel certificates modulo 79. -/
noncomputable def e79x3147 : Entry := ⟨((1145,160,260),(-260,1040,505),(-160,-545,1040)),3,0,47⟩
/-- Rotation entry 3148 in the panel certificates modulo 79. -/
noncomputable def e79x3148 : Entry := ⟨((340,185,1120),(-920,-640,385),(-665,980,40)),3,0,58⟩
/-- Rotation entry 3149 in the panel certificates modulo 79. -/
noncomputable def e79x3149 : Entry := ⟨((1135,260,220),(340,-820,-785),(20,-815,860)),3,0,66⟩
/-- Rotation entry 3150 in the panel certificates modulo 79. -/
noncomputable def e79x3150 : Entry := ⟨((570,1035,90),(-981,570,-342),(-342,90,1131)),0,3,5⟩
/-- Rotation entry 3151 in the panel certificates modulo 79. -/
noncomputable def e79x3151 : Entry := ⟨((-405,510,990),(594,990,-267),(942,-405,594)),0,3,11⟩
/-- Rotation entry 3152 in the panel certificates modulo 79. -/
noncomputable def e79x3152 : Entry := ⟨((315,-270,1110),(1134,213,-270),(-138,1134,315)),0,4,5⟩
/-- Rotation entry 3153 in the panel certificates modulo 79. -/
noncomputable def e79x3153 : Entry := ⟨((1050,522,-171),(-450,1029,378),(315,-270,1110)),0,6,5⟩
/-- Rotation entry 3154 in the panel certificates modulo 79. -/
noncomputable def e79x3154 : Entry := ⟨((405,1098,186),(90,165,-1170),(1110,-414,27)),0,6,71⟩
/-- Rotation entry 3155 in the panel certificates modulo 79. -/
noncomputable def e79x3155 : Entry := ⟨((-473,860,664),(220,785,-860),(-1064,-220,-473)),3,3,12⟩
/-- Rotation entry 3156 in the panel certificates modulo 79. -/
noncomputable def e79x3156 : Entry := ⟨((808,665,556),(820,-340,-785),(-281,920,-692)),3,3,71⟩
/-- Rotation entry 3157 in the panel certificates modulo 79. -/
noncomputable def e79x3157 : Entry := ⟨((-812,-409,760),(-284,1112,295),(815,-20,860)),3,4,71⟩
/-- Rotation entry 3158 in the panel certificates modulo 79. -/
noncomputable def e79x3158 : Entry := ⟨((-790,869,158),(-790,-790,395),(395,158,1106)),1,6,0⟩
/-- Rotation entry 3159 in the panel certificates modulo 79. -/
noncomputable def e79x3159 : Entry := ⟨((1170,-165,90),(90,990,645),(-165,-630,990)),0,0,58⟩
/-- Rotation entry 3160 in the panel certificates modulo 79. -/
noncomputable def e79x3160 : Entry := ⟨((90,1170,165),(-990,165,-630),(-645,-90,990)),0,0,75⟩
/-- Rotation entry 3161 in the panel certificates modulo 79. -/
noncomputable def e79x3161 : Entry := ⟨((620,-760,665),(-760,-865,-280),(665,-280,-940)),1,0,2⟩
/-- Rotation entry 3162 in the panel certificates modulo 79. -/
noncomputable def e79x3162 : Entry := ⟨((860,-220,785),(815,260,-820),(20,-1135,-340)),1,0,7⟩
/-- Rotation entry 3163 in the panel certificates modulo 79. -/
noncomputable def e79x3163 : Entry := ⟨((1145,-160,260),(160,-545,-1040),(260,1040,-505)),1,0,8⟩
/-- Rotation entry 3164 in the panel certificates modulo 79. -/
noncomputable def e79x3164 : Entry := ⟨((935,260,680),(-580,935,440),(440,680,-865)),1,0,10⟩
/-- Rotation entry 3165 in the panel certificates modulo 79. -/
noncomputable def e79x3165 : Entry := ⟨((1100,-25,440),(185,1100,-400),(-400,440,1025)),1,0,12⟩
/-- Rotation entry 3166 in the panel certificates modulo 79. -/
noncomputable def e79x3166 : Entry := ⟨((-760,665,620),(280,940,-665),(865,280,760)),1,0,13⟩
/-- Rotation entry 3167 in the panel certificates modulo 79. -/
noncomputable def e79x3167 : Entry := ⟨((1100,440,-25),(-185,400,-1100),(-400,1025,440)),1,0,34⟩
/-- Rotation entry 3168 in the panel certificates modulo 79. -/
noncomputable def e79x3168 : Entry := ⟨((-400,185,1100),(-1025,400,-440),(440,1100,-25)),1,0,41⟩
/-- Rotation entry 3169 in the panel certificates modulo 79. -/
noncomputable def e79x3169 : Entry := ⟨((1105,-260,340),(260,-340,-1105),(340,1105,-260)),1,0,49⟩
/-- Rotation entry 3170 in the panel certificates modulo 79. -/
noncomputable def e79x3170 : Entry := ⟨((1025,560,200),(-200,700,-935),(-560,775,700)),1,0,65⟩
/-- Rotation entry 3171 in the panel certificates modulo 79. -/
noncomputable def e79x3171 : Entry := ⟨((340,-785,820),(-20,-860,-815),(1135,220,-260)),1,0,68⟩
/-- Rotation entry 3172 in the panel certificates modulo 79. -/
noncomputable def e79x3172 : Entry := ⟨((200,560,1025),(-700,-775,560),(-935,700,-200)),1,0,73⟩
/-- Rotation entry 3173 in the panel certificates modulo 79. -/
noncomputable def e79x3173 : Entry := ⟨((882,570,549),(-651,990,18),(450,315,-1050)),0,3,52⟩
/-- Rotation entry 3174 in the panel certificates modulo 79. -/
noncomputable def e79x3174 : Entry := ⟨((-171,1110,378),(1050,315,-450),(522,-270,1029)),0,3,53⟩
/-- Rotation entry 3175 in the panel certificates modulo 79. -/
noncomputable def e79x3175 : Entry := ⟨((-401,700,868),(-700,560,-775),(868,775,-224)),1,3,71⟩
/-- Rotation entry 3176 in the panel certificates modulo 79. -/
noncomputable def e79x3176 : Entry := ⟨((1025,400,440),(440,-1100,-25),(-400,-185,1100)),3,0,2⟩
/-- Rotation entry 3177 in the panel certificates modulo 79. -/
noncomputable def e79x3177 : Entry := ⟨((700,560,775),(-200,1025,-560),(-935,200,700)),3,0,76⟩
/-- Rotation entry 3178 in the panel certificates modulo 79. -/
noncomputable def e79x3178 : Entry := ⟨((-918,270,699),(-549,510,-918),(-510,-1035,-270)),0,3,13⟩
/-- Rotation entry 3179 in the panel certificates modulo 79. -/
noncomputable def e79x3179 : Entry := ⟨((882,570,549),(450,315,-1050),(-651,990,18)),0,3,52⟩
/-- Rotation entry 3180 in the panel certificates modulo 79. -/
noncomputable def e79x3180 : Entry := ⟨((651,882,-450),(990,-570,315),(-18,549,1050)),0,4,13⟩
/-- Rotation entry 3181 in the panel certificates modulo 79. -/
noncomputable def e79x3181 : Entry := ⟨((-270,-414,1077),(510,-1035,-270),(-1035,-402,-414)),0,6,12⟩
/-- Rotation entry 3182 in the panel certificates modulo 79. -/
noncomputable def e79x3182 : Entry := ⟨((510,1035,270),(-270,414,-1077),(-1035,402,414)),0,6,13⟩
/-- Rotation entry 3183 in the panel certificates modulo 79. -/
noncomputable def e79x3183 : Entry := ⟨((-990,18,651),(-315,-1050,-450),(570,-549,882)),0,6,52⟩
/-- Rotation entry 3184 in the panel certificates modulo 79. -/
noncomputable def e79x3184 : Entry := ⟨((-112,-584,1025),(640,-895,-440),(991,512,400)),3,4,52⟩
/-- Rotation entry 3185 in the panel certificates modulo 79. -/
noncomputable def e79x3185 : Entry := ⟨((-1106,-158,395),(-395,790,-790),(158,869,790)),2,1,0⟩
/-- Rotation entry 3186 in the panel certificates modulo 79. -/
noncomputable def e79x3186 : Entry := ⟨((790,-158,869),(790,-395,-790),(-395,-1106,158)),2,6,0⟩
/-- Rotation entry 3187 in the panel certificates modulo 79. -/
noncomputable def e79x3187 : Entry := ⟨((-270,510,1035),(1110,405,90),(-315,990,-570)),0,0,7⟩
/-- Rotation entry 3188 in the panel certificates modulo 79. -/
noncomputable def e79x3188 : Entry := ⟨((-1035,-90,570),(-510,-405,-990),(270,-1110,315)),0,0,21⟩
/-- Rotation entry 3189 in the panel certificates modulo 79. -/
noncomputable def e79x3189 : Entry := ⟨((1100,-400,185),(25,-440,-1100),(-440,-1025,400)),1,0,23⟩
/-- Rotation entry 3190 in the panel certificates modulo 79. -/
noncomputable def e79x3190 : Entry := ⟨((-185,340,1120),(-980,-665,40),(640,-920,385)),1,0,57⟩
/-- Rotation entry 3191 in the panel certificates modulo 79. -/
noncomputable def e79x3191 : Entry := ⟨((700,-560,775),(200,1025,560),(935,200,-700)),1,0,71⟩
/-- Rotation entry 3192 in the panel certificates modulo 79. -/
noncomputable def e79x3192 : Entry := ⟨((385,-920,640),(40,-665,-980),(1120,340,-185)),1,0,75⟩
/-- Rotation entry 3193 in the panel certificates modulo 79. -/
noncomputable def e79x3193 : Entry := ⟨((846,-522,645),(-570,-1035,-90),(603,-246,-990)),0,1,5⟩
/-- Rotation entry 3194 in the panel certificates modulo 79. -/
noncomputable def e79x3194 : Entry := ⟨((522,846,645),(246,603,-990),(-1035,570,90)),0,1,17⟩
/-- Rotation entry 3195 in the panel certificates modulo 79. -/
noncomputable def e79x3195 : Entry := ⟨((-510,270,1035),(918,699,270),(549,-918,510)),0,1,34⟩
/-- Rotation entry 3196 in the panel certificates modulo 79. -/
noncomputable def e79x3196 : Entry := ⟨((-378,171,1110),(-450,1050,-315),(1029,522,270)),0,1,53⟩
/-- Rotation entry 3197 in the panel certificates modulo 79. -/
noncomputable def e79x3197 : Entry := ⟨((315,-270,1110),(-450,1029,378),(1050,522,-171)),0,6,5⟩
/-- Rotation entry 3198 in the panel certificates modulo 79. -/
noncomputable def e79x3198 : Entry := ⟨((-165,882,774),(-990,315,-570),(630,726,-693)),0,6,34⟩
/-- Rotation entry 3199 in the panel certificates modulo 79. -/
noncomputable def e79x3199 : Entry := ⟨((-570,774,693),(-990,-165,-630),(-315,-882,726)),0,6,73⟩
/-- Rotation entry 3200 in the panel certificates modulo 79. -/
noncomputable def e79x3200 : Entry := ⟨((-1025,-584,112),(-440,895,640),(400,-512,991)),1,6,53⟩
/-- Rotation entry 3201 in the panel certificates modulo 79. -/
noncomputable def e79x3201 : Entry := ⟨((1135,-20,340),(260,815,-820),(220,-860,-785)),1,0,16⟩
/-- Rotation entry 3202 in the panel certificates modulo 79. -/
noncomputable def e79x3202 : Entry := ⟨((-1120,-385,-40),(-340,920,665),(185,-640,980)),1,0,17⟩
/-- Rotation entry 3203 in the panel certificates modulo 79. -/
noncomputable def e79x3203 : Entry := ⟨((160,1060,505),(-895,440,-640),(-760,-295,860)),1,0,54⟩
/-- Rotation entry 3204 in the panel certificates modulo 79. -/
noncomputable def e79x3204 : Entry := ⟨((90,570,1035),(-1131,342,-90),(342,981,-570)),0,1,10⟩
/-- Rotation entry 3205 in the panel certificates modulo 79. -/
noncomputable def e79x3205 : Entry := ⟨((666,-837,510),(-738,-834,-405),(645,-90,-990)),0,1,73⟩
/-- Rotation entry 3206 in the panel certificates modulo 79. -/
noncomputable def e79x3206 : Entry := ⟨((315,-138,1134),(270,-1134,-213),(1110,315,-270)),0,6,10⟩
/-- Rotation entry 3207 in the panel certificates modulo 79. -/
noncomputable def e79x3207 : Entry := ⟨((990,-315,570),(-165,882,774),(-630,-726,693)),0,6,34⟩
/-- Rotation entry 3208 in the panel certificates modulo 79. -/
noncomputable def e79x3208 : Entry := ⟨((-990,-90,645),(-510,837,-666),(-405,-834,-738)),0,6,65⟩
/-- Rotation entry 3209 in the panel certificates modulo 79. -/
noncomputable def e79x3209 : Entry := ⟨((-790,395,790),(395,1106,-158),(-790,158,-869)),2,6,0⟩
/-- Rotation entry 3210 in the panel certificates modulo 79. -/
noncomputable def e79x3210 : Entry := ⟨((340,-20,1135),(820,-815,-260),(785,860,-220)),1,0,18⟩
/-- Rotation entry 3211 in the panel certificates modulo 79. -/
noncomputable def e79x3211 : Entry := ⟨((40,385,1120),(-665,-920,340),(980,-640,185)),1,0,40⟩
/-- Rotation entry 3212 in the panel certificates modulo 79. -/
noncomputable def e79x3212 : Entry := ⟨((1110,-405,90),(-90,-486,-1077),(-405,-1002,486)),0,6,48⟩
/-- Rotation entry 3213 in the panel certificates modulo 79. -/
noncomputable def e79x3213 : Entry := ⟨((175,940,700),(-500,700,-815),(-1060,-175,500)),1,0,4⟩
/-- Rotation entry 3214 in the panel certificates modulo 79. -/
noncomputable def e79x3214 : Entry := ⟨((820,-815,-260),(-340,20,-1135),(-785,-860,220)),1,0,18⟩
/-- Rotation entry 3215 in the panel certificates modulo 79. -/
noncomputable def e79x3215 : Entry := ⟨((18,-651,990),(549,882,570),(-1050,450,315)),0,1,54⟩
/-- Rotation entry 3216 in the panel certificates modulo 79. -/
noncomputable def e79x3216 : Entry := ⟨((988,-416,505),(340,-455,-1040),(559,1012,-260)),1,1,48⟩
/-- Rotation entry 3217 in the panel certificates modulo 79. -/
noncomputable def e79x3217 : Entry := ⟨((-790,-790,395),(-790,869,158),(-395,-158,-1106)),1,6,0⟩
/-- Rotation entry 3218 in the panel certificates modulo 79. -/
noncomputable def e79x3218 : Entry := ⟨((-158,-869,790),(1106,158,395),(395,-790,-790)),1,1,0⟩
/-- Rotation entry 3219 in the panel certificates modulo 79. -/
noncomputable def e79x3219 : Entry := ⟨((790,-395,790),(-395,-1106,-158),(-790,158,869)),1,5,0⟩
/-- Rotation entry 3220 in the panel certificates modulo 79. -/
noncomputable def e79x3220 : Entry := ⟨((-1040,-560,95),(-340,455,-1040),(-455,940,560)),2,0,2⟩
/-- Rotation entry 3221 in the panel certificates modulo 79. -/
noncomputable def e79x3221 : Entry := ⟨((-260,505,1040),(-1145,-260,-160),(160,-1040,545)),2,0,5⟩
/-- Rotation entry 3222 in the panel certificates modulo 79. -/
noncomputable def e79x3222 : Entry := ⟨((580,-440,935),(935,680,-260),(-440,865,680)),2,0,14⟩
/-- Rotation entry 3223 in the panel certificates modulo 79. -/
noncomputable def e79x3223 : Entry := ⟨((-185,400,1100),(-1100,-440,-25),(400,-1025,440)),2,0,16⟩
/-- Rotation entry 3224 in the panel certificates modulo 79. -/
noncomputable def e79x3224 : Entry := ⟨((700,-500,815),(940,175,-700),(175,1060,500)),2,0,17⟩
/-- Rotation entry 3225 in the panel certificates modulo 79. -/
noncomputable def e79x3225 : Entry := ⟨((185,980,640),(1120,40,-385),(340,-665,920)),2,0,20⟩
/-- Rotation entry 3226 in the panel certificates modulo 79. -/
noncomputable def e79x3226 : Entry := ⟨((-940,665,280),(665,620,760),(-280,-760,865)),2,0,23⟩
/-- Rotation entry 3227 in the panel certificates modulo 79. -/
noncomputable def e79x3227 : Entry := ⟨((-935,-260,680),(-440,-680,-865),(580,-935,440)),2,0,40⟩
/-- Rotation entry 3228 in the panel certificates modulo 79. -/
noncomputable def e79x3228 : Entry := ⟨((-760,-865,280),(620,-760,-665),(665,-280,940)),2,0,48⟩
/-- Rotation entry 3229 in the panel certificates modulo 79. -/
noncomputable def e79x3229 : Entry := ⟨((-340,260,1105),(-260,1105,-340),(-1105,-340,-260)),2,0,50⟩
/-- Rotation entry 3230 in the panel certificates modulo 79. -/
noncomputable def e79x3230 : Entry := ⟨((-640,440,895),(-505,-1060,160),(860,-295,760)),2,0,53⟩
/-- Rotation entry 3231 in the panel certificates modulo 79. -/
noncomputable def e79x3231 : Entry := ⟨((-665,-980,-40),(340,-185,-1120),(920,-640,385)),2,0,63⟩
/-- Rotation entry 3232 in the panel certificates modulo 79. -/
noncomputable def e79x3232 : Entry := ⟨((820,340,785),(-815,-20,860),(260,-1135,220)),2,0,74⟩
/-- Rotation entry 3233 in the panel certificates modulo 79. -/
noncomputable def e79x3233 : Entry := ⟨((-560,-200,1025),(775,700,560),(700,-935,200)),2,0,78⟩
/-- Rotation entry 3234 in the panel certificates modulo 79. -/
noncomputable def e79x3234 : Entry := ⟨((-645,666,738),(-990,-510,-405),(90,-837,834)),0,5,4⟩
/-- Rotation entry 3235 in the panel certificates modulo 79. -/
noncomputable def e79x3235 : Entry := ⟨((90,570,1035),(645,846,-522),(-990,603,-246)),0,5,10⟩
/-- Rotation entry 3236 in the panel certificates modulo 79. -/
noncomputable def e79x3236 : Entry := ⟨((165,-414,1098),(1170,-27,-186),(-90,-1110,-405)),0,5,18⟩
/-- Rotation entry 3237 in the panel certificates modulo 79. -/
noncomputable def e79x3237 : Entry := ⟨((270,-1077,414),(1035,414,402),(510,-270,-1035)),0,5,34⟩
/-- Rotation entry 3238 in the panel certificates modulo 79. -/
noncomputable def e79x3238 : Entry := ⟨((-315,-1134,138),(270,-213,-1134),(-1110,270,-315)),0,5,36⟩
/-- Rotation entry 3239 in the panel certificates modulo 79. -/
noncomputable def e79x3239 : Entry := ⟨((315,-570,990),(450,-882,-651),(1050,549,-18)),0,5,44⟩
/-- Rotation entry 3240 in the panel certificates modulo 79. -/
noncomputable def e79x3240 : Entry := ⟨((405,-834,738),(-510,-837,-666),(990,-90,-645)),0,5,57⟩
/-- Rotation entry 3241 in the panel certificates modulo 79. -/
noncomputable def e79x3241 : Entry := ⟨((990,-165,630),(-315,882,726),(-570,-774,693)),0,5,75⟩
/-- Rotation entry 3242 in the panel certificates modulo 79. -/
noncomputable def e79x3242 : Entry := ⟨((340,-920,665),(785,692,556),(-820,281,808)),2,5,31⟩
/-- Rotation entry 3243 in the panel certificates modulo 79. -/
noncomputable def e79x3243 : Entry := ⟨((175,4,1172),(1060,505,-160),(-500,1072,71)),2,5,54⟩
/-- Rotation entry 3244 in the panel certificates modulo 79. -/
noncomputable def e79x3244 : Entry := ⟨((-645,90,-990),(-990,-165,630),(-90,1170,165)),0,0,70⟩
/-- Rotation entry 3245 in the panel certificates modulo 79. -/
noncomputable def e79x3245 : Entry := ⟨((20,860,-815),(-340,785,820),(-1135,-220,-260)),2,0,57⟩
/-- Rotation entry 3246 in the panel certificates modulo 79. -/
noncomputable def e79x3246 : Entry := ⟨((775,700,560),(-560,-200,1025),(-700,935,-200)),2,0,78⟩
/-- Rotation entry 3247 in the panel certificates modulo 79. -/
noncomputable def e79x3247 : Entry := ⟨((1050,315,-450),(-171,1110,378),(-522,270,-1029)),0,3,53⟩
/-- Rotation entry 3248 in the panel certificates modulo 79. -/
noncomputable def e79x3248 : Entry := ⟨((-27,1110,-414),(-186,405,1098),(-1170,-90,-165)),0,3,62⟩
/-- Rotation entry 3249 in the panel certificates modulo 79. -/
noncomputable def e79x3249 : Entry := ⟨((665,-760,-620),(-788,-860,209),(-584,295,-988)),2,3,28⟩
/-- Rotation entry 3250 in the panel certificates modulo 79. -/
noncomputable def e79x3250 : Entry := ⟨((-948,0,-711),(0,-1185,0),(711,0,-948)),0,3,0⟩
/-- Rotation entry 3251 in the panel certificates modulo 79. -/
noncomputable def e79x3251 : Entry := ⟨((-869,158,-790),(-158,1106,395),(790,395,-790)),4,1,0⟩
/-- Rotation entry 3252 in the panel certificates modulo 79. -/
noncomputable def e79x3252 : Entry := ⟨((-510,-405,-990),(-1035,-90,570),(-270,1110,-315)),0,0,21⟩
/-- Rotation entry 3253 in the panel certificates modulo 79. -/
noncomputable def e79x3253 : Entry := ⟨((-990,90,-645),(-165,-1170,90),(630,-165,-990)),0,0,68⟩
/-- Rotation entry 3254 in the panel certificates modulo 79. -/
noncomputable def e79x3254 : Entry := ⟨((160,1040,-545),(-1145,260,160),(-260,-505,-1040)),3,0,4⟩
/-- Rotation entry 3255 in the panel certificates modulo 79. -/
noncomputable def e79x3255 : Entry := ⟨((1040,-545,-160),(-505,-1040,260),(-260,-160,-1145)),3,0,27⟩
/-- Rotation entry 3256 in the panel certificates modulo 79. -/
noncomputable def e79x3256 : Entry := ⟨((-95,560,-1040),(-1040,455,340),(-560,-940,-455)),3,0,28⟩
/-- Rotation entry 3257 in the panel certificates modulo 79. -/
noncomputable def e79x3257 : Entry := ⟨((-40,1120,-385),(665,340,920),(980,-185,-640)),3,0,36⟩
/-- Rotation entry 3258 in the panel certificates modulo 79. -/
noncomputable def e79x3258 : Entry := ⟨((-700,940,-175),(815,700,500),(500,175,-1060)),3,0,37⟩
/-- Rotation entry 3259 in the panel certificates modulo 79. -/
noncomputable def e79x3259 : Entry := ⟨((-545,-160,-1040),(1040,-260,-505),(160,1145,-260)),3,0,40⟩
/-- Rotation entry 3260 in the panel certificates modulo 79. -/
noncomputable def e79x3260 : Entry := ⟨((400,1100,-185),(1025,-440,-400),(-440,-25,-1100)),3,0,45⟩
/-- Rotation entry 3261 in the panel certificates modulo 79. -/
noncomputable def e79x3261 : Entry := ⟨((-160,505,-1060),(-895,640,440),(-760,-860,-295)),3,0,53⟩
/-- Rotation entry 3262 in the panel certificates modulo 79. -/
noncomputable def e79x3262 : Entry := ⟨((860,295,-760),(505,-1060,160),(-640,-440,-895)),3,0,56⟩
/-- Rotation entry 3263 in the panel certificates modulo 79. -/
noncomputable def e79x3263 : Entry := ⟨((440,1060,-295),(-895,160,-760),(-640,505,860)),3,0,59⟩
/-- Rotation entry 3264 in the panel certificates modulo 79. -/
noncomputable def e79x3264 : Entry := ⟨((785,820,-340),(220,260,1135),(860,-815,20)),3,0,62⟩
/-- Rotation entry 3265 in the panel certificates modulo 79. -/
noncomputable def e79x3265 : Entry := ⟨((1135,260,220),(20,-815,860),(340,-820,-785)),3,0,66⟩
/-- Rotation entry 3266 in the panel certificates modulo 79. -/
noncomputable def e79x3266 : Entry := ⟨((-220,1135,260),(860,-20,815),(785,340,-820)),3,0,77⟩
/-- Rotation entry 3267 in the panel certificates modulo 79. -/
noncomputable def e79x3267 : Entry := ⟨((-549,918,-510),(-918,-699,-270),(-510,270,1035)),0,1,34⟩
/-- Rotation entry 3268 in the panel certificates modulo 79. -/
noncomputable def e79x3268 : Entry := ⟨((1110,405,-90),(414,-1098,165),(-27,-186,-1170)),0,1,41⟩
/-- Rotation entry 3269 in the panel certificates modulo 79. -/
noncomputable def e79x3269 : Entry := ⟨((570,-90,-1035),(-981,342,-570),(342,1131,90)),0,1,42⟩
/-- Rotation entry 3270 in the panel certificates modulo 79. -/
noncomputable def e79x3270 : Entry := ⟨((549,882,-570),(-1050,450,-315),(-18,651,990)),0,1,52⟩
/-- Rotation entry 3271 in the panel certificates modulo 79. -/
noncomputable def e79x3271 : Entry := ⟨((1098,-186,405),(-165,-1170,-90),(414,27,-1110)),0,1,57⟩
/-- Rotation entry 3272 in the panel certificates modulo 79. -/
noncomputable def e79x3272 : Entry := ⟨((-165,630,-990),(-882,-726,-315),(774,-693,-570)),0,1,63⟩
/-- Rotation entry 3273 in the panel certificates modulo 79. -/
noncomputable def e79x3273 : Entry := ⟨((263,1084,-400),(-1120,340,185),(284,337,1100)),3,1,73⟩
/-- Rotation entry 3274 in the panel certificates modulo 79. -/
noncomputable def e79x3274 : Entry := ⟨((869,-790,-158),(-790,-790,-395),(158,395,-1106)),2,2,0⟩
/-- Rotation entry 3275 in the panel certificates modulo 79. -/
noncomputable def e79x3275 : Entry := ⟨((-260,-505,-1040),(160,1040,-545),(1145,-260,-160)),3,0,4⟩
/-- Rotation entry 3276 in the panel certificates modulo 79. -/
noncomputable def e79x3276 : Entry := ⟨((440,1060,-295),(-640,505,860),(-895,160,-760)),3,0,59⟩
/-- Rotation entry 3277 in the panel certificates modulo 79. -/
noncomputable def e79x3277 : Entry := ⟨((1002,-405,486),(-405,-1110,-90),(486,-90,-1077)),0,2,16⟩
/-- Rotation entry 3278 in the panel certificates modulo 79. -/
noncomputable def e79x3278 : Entry := ⟨((-270,510,-1035),(-414,-1035,-402),(1077,-270,-414)),0,2,41⟩
/-- Rotation entry 3279 in the panel certificates modulo 79. -/
noncomputable def e79x3279 : Entry := ⟨((-315,1110,-270),(-138,-315,-1134),(1134,270,-213)),0,2,42⟩
/-- Rotation entry 3280 in the panel certificates modulo 79. -/
noncomputable def e79x3280 : Entry := ⟨((414,-165,-1098),(-1110,-90,-405),(-27,1170,-186)),0,2,45⟩
/-- Rotation entry 3281 in the panel certificates modulo 79. -/
noncomputable def e79x3281 : Entry := ⟨((1029,270,522),(378,-1110,-171),(450,315,-1050)),0,2,52⟩
/-- Rotation entry 3282 in the panel certificates modulo 79. -/
noncomputable def e79x3282 : Entry := ⟨((891,630,-462),(630,-165,990),(462,-990,-459)),0,2,57⟩
/-- Rotation entry 3283 in the panel certificates modulo 79. -/
noncomputable def e79x3283 : Entry := ⟨((774,-570,-693),(-165,-990,630),(-882,-315,-726)),0,2,78⟩
/-- Rotation entry 3284 in the panel certificates modulo 79. -/
noncomputable def e79x3284 : Entry := ⟨((-270,-1035,-510),(315,-570,990),(1110,-90,-405)),0,0,44⟩
/-- Rotation entry 3285 in the panel certificates modulo 79. -/
noncomputable def e79x3285 : Entry := ⟨((1135,-220,-260),(-340,-785,-820),(20,-860,815)),3,0,64⟩
/-- Rotation entry 3286 in the panel certificates modulo 79. -/
noncomputable def e79x3286 : Entry := ⟨((-405,510,-990),(-594,-990,-267),(942,-405,-594)),0,2,37⟩
/-- Rotation entry 3287 in the panel certificates modulo 79. -/
noncomputable def e79x3287 : Entry := ⟨((738,645,-666),(-405,990,510),(-834,90,-837)),0,2,40⟩
/-- Rotation entry 3288 in the panel certificates modulo 79. -/
noncomputable def e79x3288 : Entry := ⟨((-138,-315,-1134),(315,-1110,270),(-1134,-270,213)),0,2,42⟩
/-- Rotation entry 3289 in the panel certificates modulo 79. -/
noncomputable def e79x3289 : Entry := ⟨((865,440,-680),(440,580,935),(-680,935,-260)),3,0,20⟩
/-- Rotation entry 3290 in the panel certificates modulo 79. -/
noncomputable def e79x3290 : Entry := ⟨((25,1100,-440),(-440,-400,-1025),(1100,-185,-400)),3,0,22⟩
/-- Rotation entry 3291 in the panel certificates modulo 79. -/
noncomputable def e79x3291 : Entry := ⟨((920,640,-385),(340,185,1120),(665,-980,-40)),3,0,58⟩
/-- Rotation entry 3292 in the panel certificates modulo 79. -/
noncomputable def e79x3292 : Entry := ⟨((1035,-510,-270),(-414,-270,-1077),(402,1035,-414)),0,2,19⟩
/-- Rotation entry 3293 in the panel certificates modulo 79. -/
noncomputable def e79x3293 : Entry := ⟨((402,1035,-414),(-414,-270,-1077),(1035,-510,-270)),0,2,19⟩
/-- Rotation entry 3294 in the panel certificates modulo 79. -/
noncomputable def e79x3294 : Entry := ⟨((-395,790,-790),(-1106,-158,395),(-158,-869,-790)),2,1,0⟩
/-- Rotation entry 3295 in the panel certificates modulo 79. -/
noncomputable def e79x3295 : Entry := ⟨((160,1145,-260),(1040,-260,-505),(-545,-160,-1040)),3,0,40⟩
/-- Rotation entry 3296 in the panel certificates modulo 79. -/
noncomputable def e79x3296 : Entry := ⟨((-895,160,-760),(440,1060,-295),(640,-505,-860)),3,0,59⟩
/-- Rotation entry 3297 in the panel certificates modulo 79. -/
noncomputable def e79x3297 : Entry := ⟨((340,-820,-785),(1135,260,220),(-20,815,-860)),3,0,66⟩
/-- Rotation entry 3298 in the panel certificates modulo 79. -/
noncomputable def e79x3298 : Entry := ⟨((-815,20,-860),(-260,-1135,220),(820,-340,-785)),3,0,71⟩
/-- Rotation entry 3299 in the panel certificates modulo 79. -/
noncomputable def e79x3299 : Entry := ⟨((693,630,-726),(570,-990,-315),(774,165,882)),0,2,22⟩
/-- Rotation entry 3300 in the panel certificates modulo 79. -/
noncomputable def e79x3300 : Entry := ⟨((-462,630,-891),(-459,-990,-462),(-990,165,630)),0,2,72⟩
/-- Rotation entry 3301 in the panel certificates modulo 79. -/
noncomputable def e79x3301 : Entry := ⟨((281,808,-820),(-692,-556,-785),(-920,665,340)),3,1,42⟩
/-- Rotation entry 3302 in the panel certificates modulo 79. -/
noncomputable def e79x3302 : Entry := ⟨((-484,913,-580),(-1063,-284,440),(200,700,935)),3,1,57⟩
/-- Rotation entry 3303 in the panel certificates modulo 79. -/
noncomputable def e79x3303 : Entry := ⟨((-328,-704,-895),(-920,-385,640),(-671,872,-440)),3,1,78⟩
/-- Rotation entry 3304 in the panel certificates modulo 79. -/
noncomputable def e79x3304 : Entry := ⟨((-510,990,-405),(1035,570,90),(270,-315,-1110)),0,0,24⟩
/-- Rotation entry 3305 in the panel certificates modulo 79. -/
noncomputable def e79x3305 : Entry := ⟨((260,1105,-340),(-1105,340,260),(-340,-260,-1105)),3,0,51⟩
/-- Rotation entry 3306 in the panel certificates modulo 79. -/
noncomputable def e79x3306 : Entry := ⟨((560,700,-775),(1025,-200,560),(200,-935,-700)),3,0,67⟩
/-- Rotation entry 3307 in the panel certificates modulo 79. -/
noncomputable def e79x3307 : Entry := ⟨((-78,-1179,-90),(1170,-90,165),(171,78,-1170)),0,1,78⟩
/-- Rotation entry 3308 in the panel certificates modulo 79. -/
noncomputable def e79x3308 : Entry := ⟨((90,-1110,-405),(-1077,90,-486),(486,405,-1002)),0,2,23⟩
/-- Rotation entry 3309 in the panel certificates modulo 79. -/
noncomputable def e79x3309 : Entry := ⟨((-95,1040,-560),(176,568,1025),(1168,-1,-200)),3,1,23⟩
/-- Rotation entry 3310 in the panel certificates modulo 79. -/
noncomputable def e79x3310 : Entry := ⟨((-455,-340,-1040),(-1012,559,260),(416,988,-505)),3,1,34⟩
/-- Rotation entry 3311 in the panel certificates modulo 79. -/
noncomputable def e79x3311 : Entry := ⟨((158,1106,-395),(869,158,790),(-790,395,790)),2,4,0⟩
/-- Rotation entry 3312 in the panel certificates modulo 79. -/
noncomputable def e79x3312 : Entry := ⟨((-990,570,-315),(510,1035,270),(-405,-90,1110)),0,0,13⟩
/-- Rotation entry 3313 in the panel certificates modulo 79. -/
noncomputable def e79x3313 : Entry := ⟨((-90,-1035,-570),(-405,-510,990),(-1110,270,-315)),0,0,36⟩
/-- Rotation entry 3314 in the panel certificates modulo 79. -/
noncomputable def e79x3314 : Entry := ⟨((-630,165,-990),(990,-90,-645),(-165,-1170,-90)),0,0,57⟩
/-- Rotation entry 3315 in the panel certificates modulo 79. -/
noncomputable def e79x3315 : Entry := ⟨((-1145,260,160),(160,1040,-545),(260,505,1040)),3,0,4⟩
/-- Rotation entry 3316 in the panel certificates modulo 79. -/
noncomputable def e79x3316 : Entry := ⟨((-935,-580,-440),(680,-440,-865),(-260,935,-680)),3,0,8⟩
/-- Rotation entry 3317 in the panel certificates modulo 79. -/
noncomputable def e79x3317 : Entry := ⟨((-1100,440,25),(400,1025,-440),(-185,-400,-1100)),3,0,9⟩
/-- Rotation entry 3318 in the panel certificates modulo 79. -/
noncomputable def e79x3318 : Entry := ⟨((-935,680,-260),(580,440,-935),(-440,-865,-680)),3,0,11⟩
/-- Rotation entry 3319 in the panel certificates modulo 79. -/
noncomputable def e79x3319 : Entry := ⟨((-1040,545,160),(260,160,1145),(-505,-1040,260)),3,0,27⟩
/-- Rotation entry 3320 in the panel certificates modulo 79. -/
noncomputable def e79x3320 : Entry := ⟨((-940,280,665),(280,-865,760),(-665,-760,-620)),3,0,29⟩
/-- Rotation entry 3321 in the panel certificates modulo 79. -/
noncomputable def e79x3321 : Entry := ⟨((-700,-815,500),(940,-700,175),(-175,-500,-1060)),3,0,30⟩
/-- Rotation entry 3322 in the panel certificates modulo 79. -/
noncomputable def e79x3322 : Entry := ⟨((-1060,175,500),(175,-940,700),(-500,-700,-815)),3,0,43⟩
/-- Rotation entry 3323 in the panel certificates modulo 79. -/
noncomputable def e79x3323 : Entry := ⟨((-160,505,-1060),(895,-640,-440),(-760,-860,-295)),3,0,53⟩
/-- Rotation entry 3324 in the panel certificates modulo 79. -/
noncomputable def e79x3324 : Entry := ⟨((-1060,505,-160),(295,860,760),(440,640,-895)),3,0,55⟩
/-- Rotation entry 3325 in the panel certificates modulo 79. -/
noncomputable def e79x3325 : Entry := ⟨((-700,-200,935),(775,560,700),(-560,1025,-200)),3,0,63⟩
/-- Rotation entry 3326 in the panel certificates modulo 79. -/
noncomputable def e79x3326 : Entry := ⟨((-340,-785,-820),(1135,-220,-260),(-20,860,-815)),3,0,64⟩
/-- Rotation entry 3327 in the panel certificates modulo 79. -/
noncomputable def e79x3327 : Entry := ⟨((-1035,570,-90),(246,603,990),(-522,-846,645)),0,1,31⟩
/-- Rotation entry 3328 in the panel certificates modulo 79. -/
noncomputable def e79x3328 : Entry := ⟨((-990,405,510),(-267,594,-990),(-594,-942,-405)),0,1,47⟩
/-- Rotation entry 3329 in the panel certificates modulo 79. -/
noncomputable def e79x3329 : Entry := ⟨((-990,-645,-90),(246,-522,1035),(603,-846,-570)),0,1,67⟩
/-- Rotation entry 3330 in the panel certificates modulo 79. -/
noncomputable def e79x3330 : Entry := ⟨((-738,-834,-405),(666,-837,510),(-645,90,990)),0,1,73⟩
/-- Rotation entry 3331 in the panel certificates modulo 79. -/
noncomputable def e79x3331 : Entry := ⟨((-990,267,-594),(405,-594,-942),(510,990,-405)),0,5,17⟩
/-- Rotation entry 3332 in the panel certificates modulo 79. -/
noncomputable def e79x3332 : Entry := ⟨((-1035,-570,90),(570,-981,342),(90,-342,-1131)),0,5,26⟩
/-- Rotation entry 3333 in the panel certificates modulo 79. -/
noncomputable def e79x3333 : Entry := ⟨((-510,-918,-549),(-270,699,-918),(-1035,270,510)),0,5,32⟩
/-- Rotation entry 3334 in the panel certificates modulo 79. -/
noncomputable def e79x3334 : Entry := ⟨((-455,-940,-560),(896,28,-775),(-628,721,-700)),3,1,7⟩
/-- Rotation entry 3335 in the panel certificates modulo 79. -/
noncomputable def e79x3335 : Entry := ⟨((-980,-40,-665),(623,364,-940),(-236,1127,280)),3,1,61⟩
/-- Rotation entry 3336 in the panel certificates modulo 79. -/
noncomputable def e79x3336 : Entry := ⟨((-790,395,-790),(158,1106,395),(-869,-158,790)),1,4,0⟩
/-- Rotation entry 3337 in the panel certificates modulo 79. -/
noncomputable def e79x3337 : Entry := ⟨((-395,-790,790),(158,-869,-790),(-1106,158,-395)),3,4,0⟩
/-- Rotation entry 3338 in the panel certificates modulo 79. -/
noncomputable def e79x3338 : Entry := ⟨((160,-545,-1040),(1145,-160,260),(-260,-1040,505)),1,0,8⟩
/-- Rotation entry 3339 in the panel certificates modulo 79. -/
noncomputable def e79x3339 : Entry := ⟨((-620,-665,760),(665,-940,-280),(-760,-280,-865)),1,0,44⟩
/-- Rotation entry 3340 in the panel certificates modulo 79. -/
noncomputable def e79x3340 : Entry := ⟨((-385,-640,920),(40,-980,-665),(-1120,185,-340)),1,0,69⟩
/-- Rotation entry 3341 in the panel certificates modulo 79. -/
noncomputable def e79x3341 : Entry := ⟨((440,-1060,-295),(895,160,760),(-640,-505,860)),1,0,79⟩
/-- Rotation entry 3342 in the panel certificates modulo 79. -/
noncomputable def e79x3342 : Entry := ⟨((-820,-815,260),(-785,860,220),(340,20,1135)),3,0,25⟩
/-- Rotation entry 3343 in the panel certificates modulo 79. -/
noncomputable def e79x3343 : Entry := ⟨((-760,160,-895),(860,505,-640),(295,-1060,-440)),3,0,60⟩
/-- Rotation entry 3344 in the panel certificates modulo 79. -/
noncomputable def e79x3344 : Entry := ⟨((-815,20,-860),(260,1135,-220),(820,-340,-785)),3,0,71⟩
/-- Rotation entry 3345 in the panel certificates modulo 79. -/
noncomputable def e79x3345 : Entry := ⟨((-270,-1035,510),(414,402,1035),(-1077,414,270)),0,1,6⟩
/-- Rotation entry 3346 in the panel certificates modulo 79. -/
noncomputable def e79x3346 : Entry := ⟨((405,-1110,-90),(-186,27,-1170),(-1098,-414,165)),0,1,9⟩
/-- Rotation entry 3347 in the panel certificates modulo 79. -/
noncomputable def e79x3347 : Entry := ⟨((-594,-267,-990),(405,990,-510),(942,-594,-405)),0,1,15⟩
/-- Rotation entry 3348 in the panel certificates modulo 79. -/
noncomputable def e79x3348 : Entry := ⟨((-549,18,-1050),(570,-990,-315),(-882,-651,450)),0,1,22⟩
/-- Rotation entry 3349 in the panel certificates modulo 79. -/
noncomputable def e79x3349 : Entry := ⟨((-837,-666,-510),(90,645,-990),(-834,738,405)),0,1,62⟩
/-- Rotation entry 3350 in the panel certificates modulo 79. -/
noncomputable def e79x3350 : Entry := ⟨((-522,-246,1035),(-645,990,-90),(-846,-603,-570)),0,1,69⟩
/-- Rotation entry 3351 in the panel certificates modulo 79. -/
noncomputable def e79x3351 : Entry := ⟨((-90,-1170,165),(1179,-78,90),(-78,171,1170)),0,1,72⟩
/-- Rotation entry 3352 in the panel certificates modulo 79. -/
noncomputable def e79x3352 : Entry := ⟨((165,-630,-990),(-774,693,-570),(-882,-726,315)),0,1,80⟩
/-- Rotation entry 3353 in the panel certificates modulo 79. -/
noncomputable def e79x3353 : Entry := ⟨((186,-1170,27),(405,90,1110),(-1098,-165,414)),0,3,35⟩
/-- Rotation entry 3354 in the panel certificates modulo 79. -/
noncomputable def e79x3354 : Entry := ⟨((-1098,-405,-186),(165,90,-1170),(-414,1110,27)),0,3,60⟩
/-- Rotation entry 3355 in the panel certificates modulo 79. -/
noncomputable def e79x3355 : Entry := ⟨((-1179,90,-78),(78,1170,171),(-90,-165,1170)),0,3,71⟩
/-- Rotation entry 3356 in the panel certificates modulo 79. -/
noncomputable def e79x3356 : Entry := ⟨((-1035,-402,414),(270,414,1077),(-510,1035,-270)),0,5,38⟩
/-- Rotation entry 3357 in the panel certificates modulo 79. -/
noncomputable def e79x3357 : Entry := ⟨((416,-1012,455),(-505,260,1040),(-988,-559,-340)),1,1,26⟩
/-- Rotation entry 3358 in the panel certificates modulo 79. -/
noncomputable def e79x3358 : Entry := ⟨((-1012,260,-559),(455,1040,-340),(416,-505,-988)),1,3,38⟩
/-- Rotation entry 3359 in the panel certificates modulo 79. -/
noncomputable def e79x3359 : Entry := ⟨((-1120,340,185),(263,1084,-400),(-284,-337,-1100)),3,1,73⟩
/-- Rotation entry 3360 in the panel certificates modulo 79. -/
noncomputable def e79x3360 : Entry := ⟨((260,340,1105),(340,-1105,260),(-1105,-260,340)),4,0,52⟩
/-- Rotation entry 3361 in the panel certificates modulo 79. -/
noncomputable def e79x3361 : Entry := ⟨((-560,200,1025),(-700,-935,-200),(-775,700,-560)),4,0,62⟩
/-- Rotation entry 3362 in the panel certificates modulo 79. -/
noncomputable def e79x3362 : Entry := ⟨((505,860,-640),(-1060,295,-440),(-160,760,895)),4,0,71⟩
/-- Rotation entry 3363 in the panel certificates modulo 79. -/
noncomputable def e79x3363 : Entry := ⟨((-405,990,-510),(-942,-594,-405),(-594,267,990)),0,4,10⟩
/-- Rotation entry 3364 in the panel certificates modulo 79. -/
noncomputable def e79x3364 : Entry := ⟨((-90,570,1035),(342,-981,570),(1131,342,-90)),0,4,15⟩
/-- Rotation entry 3365 in the panel certificates modulo 79. -/
noncomputable def e79x3365 : Entry := ⟨((-414,1077,-270),(-402,-414,-1035),(1035,270,-510)),0,4,23⟩
/-- Rotation entry 3366 in the panel certificates modulo 79. -/
noncomputable def e79x3366 : Entry := ⟨((-522,846,-645),(-1035,-570,90),(-246,603,990)),0,4,26⟩
/-- Rotation entry 3367 in the panel certificates modulo 79. -/
noncomputable def e79x3367 : Entry := ⟨((1131,342,90),(-90,570,-1035),(-342,981,570)),0,4,33⟩
/-- Rotation entry 3368 in the panel certificates modulo 79. -/
noncomputable def e79x3368 : Entry := ⟨((378,171,1110),(-450,-1050,315),(1029,-522,-270)),0,4,56⟩
/-- Rotation entry 3369 in the panel certificates modulo 79. -/
noncomputable def e79x3369 : Entry := ⟨((-414,27,1110),(1098,186,405),(-165,1170,-90)),0,4,65⟩
/-- Rotation entry 3370 in the panel certificates modulo 79. -/
noncomputable def e79x3370 : Entry := ⟨((990,405,-510),(645,-738,666),(90,834,837)),0,5,8⟩
/-- Rotation entry 3371 in the panel certificates modulo 79. -/
noncomputable def e79x3371 : Entry := ⟨((315,138,1134),(-270,-1134,213),(1110,-315,-270)),0,5,33⟩
/-- Rotation entry 3372 in the panel certificates modulo 79. -/
noncomputable def e79x3372 : Entry := ⟨((990,651,18),(-570,882,-549),(-315,450,1050)),0,5,56⟩
/-- Rotation entry 3373 in the panel certificates modulo 79. -/
noncomputable def e79x3373 : Entry := ⟨((1035,246,-522),(570,-603,846),(90,990,645)),0,5,58⟩
/-- Rotation entry 3374 in the panel certificates modulo 79. -/
noncomputable def e79x3374 : Entry := ⟨((-570,774,-693),(990,165,-630),(315,882,726)),0,5,70⟩
/-- Rotation entry 3375 in the panel certificates modulo 79. -/
noncomputable def e79x3375 : Entry := ⟨((630,462,891),(990,-459,-462),(165,990,-630)),0,5,78⟩
/-- Rotation entry 3376 in the panel certificates modulo 79. -/
noncomputable def e79x3376 : Entry := ⟨((-510,837,-666),(-990,-90,645),(405,834,738)),0,6,65⟩
/-- Rotation entry 3377 in the panel certificates modulo 79. -/
noncomputable def e79x3377 : Entry := ⟨((1035,522,-246),(570,-846,603),(-90,645,990)),0,6,78⟩
/-- Rotation entry 3378 in the panel certificates modulo 79. -/
noncomputable def e79x3378 : Entry := ⟨((-1084,337,340),(-263,284,-1120),(400,1100,185)),4,4,3⟩
/-- Rotation entry 3379 in the panel certificates modulo 79. -/
noncomputable def e79x3379 : Entry := ⟨((328,671,920),(704,-872,385),(895,440,-640)),4,4,55⟩
/-- Rotation entry 3380 in the panel certificates modulo 79. -/
noncomputable def e79x3380 : Entry := ⟨((935,616,388),(580,-1012,209),(-440,-25,1100)),4,5,3⟩
/-- Rotation entry 3381 in the panel certificates modulo 79. -/
noncomputable def e79x3381 : Entry := ⟨((700,17,956),(935,-260,-680),(200,1156,-167)),4,5,15⟩
/-- Rotation entry 3382 in the panel certificates modulo 79. -/
noncomputable def e79x3382 : Entry := ⟨((665,-236,952),(940,-175,-700),(280,1148,89)),4,5,26⟩
/-- Rotation entry 3383 in the panel certificates modulo 79. -/
noncomputable def e79x3383 : Entry := ⟨((-160,1060,505),(260,529,-1028),(-1145,-28,-304)),4,5,55⟩
/-- Rotation entry 3384 in the panel certificates modulo 79. -/
noncomputable def e79x3384 : Entry := ⟨((20,1135,340),(815,-260,820),(-860,-220,785)),4,0,2⟩
/-- Rotation entry 3385 in the panel certificates modulo 79. -/
noncomputable def e79x3385 : Entry := ⟨((500,700,-815),(175,-940,-700),(-1060,175,-500)),4,0,5⟩
/-- Rotation entry 3386 in the panel certificates modulo 79. -/
noncomputable def e79x3386 : Entry := ⟨((-280,865,760),(-940,280,-665),(665,760,-620)),4,0,19⟩
/-- Rotation entry 3387 in the panel certificates modulo 79. -/
noncomputable def e79x3387 : Entry := ⟨((175,500,-1060),(-940,700,175),(700,815,500)),4,0,20⟩
/-- Rotation entry 3388 in the panel certificates modulo 79. -/
noncomputable def e79x3388 : Entry := ⟨((1040,340,-455),(95,-1040,-560),(-560,455,-940)),4,0,25⟩
/-- Rotation entry 3389 in the panel certificates modulo 79. -/
noncomputable def e79x3389 : Entry := ⟨((-865,760,280),(-280,-665,940),(760,620,665)),4,0,34⟩
/-- Rotation entry 3390 in the panel certificates modulo 79. -/
noncomputable def e79x3390 : Entry := ⟨((185,400,-1100),(-400,-1025,-440),(1100,-440,25)),4,0,39⟩
/-- Rotation entry 3391 in the panel certificates modulo 79. -/
noncomputable def e79x3391 : Entry := ⟨((440,895,640),(295,-760,860),(-1060,160,505)),4,0,56⟩
/-- Rotation entry 3392 in the panel certificates modulo 79. -/
noncomputable def e79x3392 : Entry := ⟨((-160,895,760),(505,-640,860),(1060,440,-295)),4,0,73⟩
/-- Rotation entry 3393 in the panel certificates modulo 79. -/
noncomputable def e79x3393 : Entry := ⟨((40,980,665),(385,-640,920),(1120,185,-340)),4,0,76⟩
/-- Rotation entry 3394 in the panel certificates modulo 79. -/
noncomputable def e79x3394 : Entry := ⟨((834,837,-90),(738,-666,645),(-405,510,990)),0,1,11⟩
/-- Rotation entry 3395 in the panel certificates modulo 79. -/
noncomputable def e79x3395 : Entry := ⟨((1002,486,405),(486,-1077,90),(405,90,-1110)),0,1,13⟩
/-- Rotation entry 3396 in the panel certificates modulo 79. -/
noncomputable def e79x3396 : Entry := ⟨((-402,414,-1035),(-1035,270,510),(414,1077,270)),0,1,32⟩
/-- Rotation entry 3397 in the panel certificates modulo 79. -/
noncomputable def e79x3397 : Entry := ⟨((1002,486,-405),(486,-1077,-90),(-405,-90,-1110)),0,1,35⟩
/-- Rotation entry 3398 in the panel certificates modulo 79. -/
noncomputable def e79x3398 : Entry := ⟨((-267,594,-990),(-990,405,510),(594,942,405)),0,1,47⟩
/-- Rotation entry 3399 in the panel certificates modulo 79. -/
noncomputable def e79x3399 : Entry := ⟨((549,882,570),(18,-651,990),(1050,-450,-315)),0,1,54⟩
/-- Rotation entry 3400 in the panel certificates modulo 79. -/
noncomputable def e79x3400 : Entry := ⟨((630,990,165),(462,-459,990),(891,-462,-630)),0,1,60⟩
/-- Rotation entry 3401 in the panel certificates modulo 79. -/
noncomputable def e79x3401 : Entry := ⟨((-726,882,-315),(-693,-774,-570),(630,165,-990)),0,1,64⟩
/-- Rotation entry 3402 in the panel certificates modulo 79. -/
noncomputable def e79x3402 : Entry := ⟨((-774,693,-570),(165,-630,-990),(882,726,-315)),0,1,80⟩
/-- Rotation entry 3403 in the panel certificates modulo 79. -/
noncomputable def e79x3403 : Entry := ⟨((549,918,510),(918,-699,270),(-510,-270,1035)),0,4,9⟩
/-- Rotation entry 3404 in the panel certificates modulo 79. -/
noncomputable def e79x3404 : Entry := ⟨((-378,1029,450),(-1110,-270,-315),(171,522,-1050)),0,4,11⟩
/-- Rotation entry 3405 in the panel certificates modulo 79. -/
noncomputable def e79x3405 : Entry := ⟨((651,882,-450),(990,-570,315),(18,-549,-1050)),0,4,13⟩
/-- Rotation entry 3406 in the panel certificates modulo 79. -/
noncomputable def e79x3406 : Entry := ⟨((405,510,-990),(-738,-666,-645),(-834,837,90)),0,4,36⟩
/-- Rotation entry 3407 in the panel certificates modulo 79. -/
noncomputable def e79x3407 : Entry := ⟨((-90,645,-990),(-834,-738,-405),(-837,666,510)),0,4,59⟩
/-- Rotation entry 3408 in the panel certificates modulo 79. -/
noncomputable def e79x3408 : Entry := ⟨((1098,186,405),(-414,27,1110),(-165,1170,-90)),0,4,65⟩
/-- Rotation entry 3409 in the panel certificates modulo 79. -/
noncomputable def e79x3409 : Entry := ⟨((-738,834,405),(-645,-90,-990),(666,837,-510)),0,4,72⟩
/-- Rotation entry 3410 in the panel certificates modulo 79. -/
noncomputable def e79x3410 : Entry := ⟨((270,1077,414),(-510,-270,1035),(-1035,414,-402)),0,6,9⟩
/-- Rotation entry 3411 in the panel certificates modulo 79. -/
noncomputable def e79x3411 : Entry := ⟨((270,1134,213),(-315,-138,1134),(-1110,315,-270)),0,6,15⟩
/-- Rotation entry 3412 in the panel certificates modulo 79. -/
noncomputable def e79x3412 : Entry := ⟨((-270,699,918),(1035,-270,510),(510,918,-549)),0,6,18⟩
/-- Rotation entry 3413 in the panel certificates modulo 79. -/
noncomputable def e79x3413 : Entry := ⟨((1170,171,-78),(90,-78,1179),(-165,1170,90)),0,6,64⟩
/-- Rotation entry 3414 in the panel certificates modulo 79. -/
noncomputable def e79x3414 : Entry := ⟨((-510,837,-666),(-405,-834,-738),(990,90,-645)),0,6,65⟩
/-- Rotation entry 3415 in the panel certificates modulo 79. -/
noncomputable def e79x3415 : Entry := ⟨((-570,693,-774),(-315,726,882),(990,630,-165)),0,6,69⟩
/-- Rotation entry 3416 in the panel certificates modulo 79. -/
noncomputable def e79x3416 : Entry := ⟨((-315,882,-726),(-990,165,630),(570,774,693)),0,6,72⟩
/-- Rotation entry 3417 in the panel certificates modulo 79. -/
noncomputable def e79x3417 : Entry := ⟨((-90,990,-645),(1035,-246,-522),(-570,-603,-846)),0,6,80⟩
/-- Rotation entry 3418 in the panel certificates modulo 79. -/
noncomputable def e79x3418 : Entry := ⟨((-97,904,760),(440,-680,865),(1096,353,-280)),4,1,15⟩
/-- Rotation entry 3419 in the panel certificates modulo 79. -/
noncomputable def e79x3419 : Entry := ⟨((25,1100,440),(-1144,-92,295),(-308,431,-1060)),4,1,28⟩
/-- Rotation entry 3420 in the panel certificates modulo 79. -/
noncomputable def e79x3420 : Entry := ⟨((-545,1040,-160),(-736,-248,895),(752,511,760)),4,1,36⟩
/-- Rotation entry 3421 in the panel certificates modulo 79. -/
noncomputable def e79x3421 : Entry := ⟨((-692,944,185),(-431,-508,980),(860,505,640)),4,1,66⟩
/-- Rotation entry 3422 in the panel certificates modulo 79. -/
noncomputable def e79x3422 : Entry := ⟨((-112,991,640),(-1025,-400,440),(-584,512,-895)),4,4,48⟩
/-- Rotation entry 3423 in the panel certificates modulo 79. -/
noncomputable def e79x3423 : Entry := ⟨((991,512,-400),(112,584,1025),(-640,895,-440)),4,4,54⟩
/-- Rotation entry 3424 in the panel certificates modulo 79. -/
noncomputable def e79x3424 : Entry := ⟨((280,1151,32),(-760,160,895),(865,-232,776)),4,6,66⟩
/-- Rotation entry 3425 in the panel certificates modulo 79. -/
noncomputable def e79x3425 : Entry := ⟨((-20,1135,340),(860,-220,785),(815,260,-820)),1,0,7⟩
/-- Rotation entry 3426 in the panel certificates modulo 79. -/
noncomputable def e79x3426 : Entry := ⟨((-400,440,1025),(1100,-25,440),(-185,-1100,400)),1,0,12⟩
/-- Rotation entry 3427 in the panel certificates modulo 79. -/
noncomputable def e79x3427 : Entry := ⟨((700,175,940),(-815,-500,700),(-500,1060,175)),1,0,33⟩
/-- Rotation entry 3428 in the panel certificates modulo 79. -/
noncomputable def e79x3428 : Entry := ⟨((-260,340,1105),(1105,-260,340),(-340,-1105,260)),1,0,49⟩
/-- Rotation entry 3429 in the panel certificates modulo 79. -/
noncomputable def e79x3429 : Entry := ⟨((-860,760,295),(-505,-160,-1060),(640,895,-440)),1,0,55⟩
/-- Rotation entry 3430 in the panel certificates modulo 79. -/
noncomputable def e79x3430 : Entry := ⟨((-860,640,505),(-760,-895,-160),(295,-440,1060)),1,0,64⟩
/-- Rotation entry 3431 in the panel certificates modulo 79. -/
noncomputable def e79x3431 : Entry := ⟨((-860,505,640),(-295,-1060,440),(760,160,895)),1,0,67⟩
/-- Rotation entry 3432 in the panel certificates modulo 79. -/
noncomputable def e79x3432 : Entry := ⟨((-820,785,-340),(-815,-860,-20),(-260,220,1135)),1,0,70⟩
/-- Rotation entry 3433 in the panel certificates modulo 79. -/
noncomputable def e79x3433 : Entry := ⟨((560,1025,200),(-775,560,-700),(-700,200,935)),1,0,77⟩
/-- Rotation entry 3434 in the panel certificates modulo 79. -/
noncomputable def e79x3434 : Entry := ⟨((220,-260,1135),(-860,-815,-20),(-785,820,340)),1,0,78⟩
/-- Rotation entry 3435 in the panel certificates modulo 79. -/
noncomputable def e79x3435 : Entry := ⟨((340,-185,1120),(920,-640,-385),(665,980,-40)),1,0,80⟩
/-- Rotation entry 3436 in the panel certificates modulo 79. -/
noncomputable def e79x3436 : Entry := ⟨((-1040,560,-95),(-455,-940,-560),(-340,-455,1040)),3,0,7⟩
/-- Rotation entry 3437 in the panel certificates modulo 79. -/
noncomputable def e79x3437 : Entry := ⟨((-665,620,760),(-280,760,-865),(-940,-665,-280)),3,0,18⟩
/-- Rotation entry 3438 in the panel certificates modulo 79. -/
noncomputable def e79x3438 : Entry := ⟨((-820,-260,815),(340,-1135,-20),(785,220,860)),3,0,19⟩
/-- Rotation entry 3439 in the panel certificates modulo 79. -/
noncomputable def e79x3439 : Entry := ⟨((-175,1060,500),(700,500,-815),(-940,175,-700)),3,0,24⟩
/-- Rotation entry 3440 in the panel certificates modulo 79. -/
noncomputable def e79x3440 : Entry := ⟨((665,340,920),(40,-1120,385),(-980,185,640)),3,0,36⟩
/-- Rotation entry 3441 in the panel certificates modulo 79. -/
noncomputable def e79x3441 : Entry := ⟨((-280,940,665),(760,665,-620),(-865,280,-760)),3,0,38⟩
/-- Rotation entry 3442 in the panel certificates modulo 79. -/
noncomputable def e79x3442 : Entry := ⟨((-200,935,700),(1025,-200,560),(-560,-700,775)),3,0,67⟩
/-- Rotation entry 3443 in the panel certificates modulo 79. -/
noncomputable def e79x3443 : Entry := ⟨((-440,-25,1100),(-400,-1100,-185),(-1025,440,-400)),4,0,3⟩
/-- Rotation entry 3444 in the panel certificates modulo 79. -/
noncomputable def e79x3444 : Entry := ⟨((25,440,1100),(-1100,-400,185),(-440,1025,-400)),4,0,18⟩
/-- Rotation entry 3445 in the panel certificates modulo 79. -/
noncomputable def e79x3445 : Entry := ⟨((340,920,665),(185,640,-980),(-1120,385,40)),4,0,24⟩
/-- Rotation entry 3446 in the panel certificates modulo 79. -/
noncomputable def e79x3446 : Entry := ⟨((-895,640,-440),(-760,-860,295),(-160,505,1060)),4,0,51⟩
/-- Rotation entry 3447 in the panel certificates modulo 79. -/
noncomputable def e79x3447 : Entry := ⟨((-1025,200,560),(-560,-700,-775),(-200,935,-700)),4,0,61⟩
/-- Rotation entry 3448 in the panel certificates modulo 79. -/
noncomputable def e79x3448 : Entry := ⟨((-738,645,666),(-834,-90,-837),(-405,-990,510)),0,2,15⟩
/-- Rotation entry 3449 in the panel certificates modulo 79. -/
noncomputable def e79x3449 : Entry := ⟨((666,645,738),(510,-990,405),(837,90,-834)),0,2,24⟩
/-- Rotation entry 3450 in the panel certificates modulo 79. -/
noncomputable def e79x3450 : Entry := ⟨((-1029,450,378),(-270,315,-1110),(522,1050,171)),0,2,26⟩
/-- Rotation entry 3451 in the panel certificates modulo 79. -/
noncomputable def e79x3451 : Entry := ⟨((522,645,846),(1035,-90,-570),(246,-990,603)),0,2,30⟩
/-- Rotation entry 3452 in the panel certificates modulo 79. -/
noncomputable def e79x3452 : Entry := ⟨((378,450,1029),(1110,-315,-270),(171,1050,-522)),0,2,33⟩
/-- Rotation entry 3453 in the panel certificates modulo 79. -/
noncomputable def e79x3453 : Entry := ⟨((90,1035,570),(342,-570,981),(1131,90,-342)),0,2,36⟩
/-- Rotation entry 3454 in the panel certificates modulo 79. -/
noncomputable def e79x3454 : Entry := ⟨((-699,-270,918),(-918,510,-549),(270,1035,510)),0,2,44⟩
/-- Rotation entry 3455 in the panel certificates modulo 79. -/
noncomputable def e79x3455 : Entry := ⟨((378,1110,-171),(450,-315,-1050),(-1029,270,-522)),0,2,55⟩
/-- Rotation entry 3456 in the panel certificates modulo 79. -/
noncomputable def e79x3456 : Entry := ⟨((630,-165,990),(891,630,-462),(-462,990,459)),0,2,57⟩
/-- Rotation entry 3457 in the panel certificates modulo 79. -/
noncomputable def e79x3457 : Entry := ⟨((186,405,1098),(1170,-90,-165),(-27,-1110,414)),0,2,59⟩
/-- Rotation entry 3458 in the panel certificates modulo 79. -/
noncomputable def e79x3458 : Entry := ⟨((165,-90,1170),(-414,-1110,-27),(-1098,405,186)),0,2,61⟩
/-- Rotation entry 3459 in the panel certificates modulo 79. -/
noncomputable def e79x3459 : Entry := ⟨((-666,510,837),(-738,405,-834),(-645,-990,90)),0,2,76⟩
/-- Rotation entry 3460 in the panel certificates modulo 79. -/
noncomputable def e79x3460 : Entry := ⟨((78,-90,1179),(-171,-1170,-78),(-1170,165,90)),0,2,77⟩
/-- Rotation entry 3461 in the panel certificates modulo 79. -/
noncomputable def e79x3461 : Entry := ⟨((-774,570,693),(-882,-315,-726),(165,990,-630)),0,2,78⟩
/-- Rotation entry 3462 in the panel certificates modulo 79. -/
noncomputable def e79x3462 : Entry := ⟨((-1170,-90,165),(186,-405,1098),(-27,1110,414)),0,2,79⟩
/-- Rotation entry 3463 in the panel certificates modulo 79. -/
noncomputable def e79x3463 : Entry := ⟨((645,738,-666),(-990,405,-510),(-90,834,837)),0,5,1⟩
/-- Rotation entry 3464 in the panel certificates modulo 79. -/
noncomputable def e79x3464 : Entry := ⟨((-1110,-90,405),(405,-486,1002),(90,1077,486)),0,5,3⟩
/-- Rotation entry 3465 in the panel certificates modulo 79. -/
noncomputable def e79x3465 : Entry := ⟨((90,-405,1110),(-1170,-186,27),(-165,1098,414)),0,5,19⟩
/-- Rotation entry 3466 in the panel certificates modulo 79. -/
noncomputable def e79x3466 : Entry := ⟨((-315,1134,-138),(1110,270,-315),(270,213,1134)),0,5,37⟩
/-- Rotation entry 3467 in the panel certificates modulo 79. -/
noncomputable def e79x3467 : Entry := ⟨((270,414,1077),(510,-1035,270),(-1035,-402,414)),0,5,38⟩
/-- Rotation entry 3468 in the panel certificates modulo 79. -/
noncomputable def e79x3468 : Entry := ⟨((270,1029,522),(1110,-378,171),(-315,-450,1050)),0,5,51⟩
/-- Rotation entry 3469 in the panel certificates modulo 79. -/
noncomputable def e79x3469 : Entry := ⟨((-570,549,882),(-315,-1050,450),(-990,18,-651)),0,5,54⟩
/-- Rotation entry 3470 in the panel certificates modulo 79. -/
noncomputable def e79x3470 : Entry := ⟨((990,90,645),(-405,-834,738),(-510,837,666)),0,5,64⟩
/-- Rotation entry 3471 in the panel certificates modulo 79. -/
noncomputable def e79x3471 : Entry := ⟨((90,165,1170),(-405,-1098,186),(1110,-414,-27)),0,5,69⟩
/-- Rotation entry 3472 in the panel certificates modulo 79. -/
noncomputable def e79x3472 : Entry := ⟨((76,185,1168),(-332,-1120,199),(-1135,340,20)),3,2,12⟩
/-- Rotation entry 3473 in the panel certificates modulo 79. -/
noncomputable def e79x3473 : Entry := ⟨((-788,665,-584),(-860,-760,295),(-209,620,988)),3,2,52⟩
/-- Rotation entry 3474 in the panel certificates modulo 79. -/
noncomputable def e79x3474 : Entry := ⟨((776,865,-232),(895,-760,160),(32,280,1151)),3,2,80⟩
/-- Rotation entry 3475 in the panel certificates modulo 79. -/
noncomputable def e79x3475 : Entry := ⟨((-673,640,736),(-736,-920,127),(-640,385,-920)),4,2,67⟩
/-- Rotation entry 3476 in the panel certificates modulo 79. -/
noncomputable def e79x3476 : Entry := ⟨((-700,-935,-200),(-775,700,-560),(560,-200,-1025)),4,0,62⟩
/-- Rotation entry 3477 in the panel certificates modulo 79. -/
noncomputable def e79x3477 : Entry := ⟨((630,-990,165),(726,315,-882),(-693,-570,-774)),0,2,67⟩
/-- Rotation entry 3478 in the panel certificates modulo 79. -/
noncomputable def e79x3478 : Entry := ⟨((-400,-1100,-185),(-440,-25,1100),(1025,-440,400)),4,0,3⟩
/-- Rotation entry 3479 in the panel certificates modulo 79. -/
noncomputable def e79x3479 : Entry := ⟨((-580,-935,-440),(-935,260,680),(440,-680,865)),4,0,15⟩
/-- Rotation entry 3480 in the panel certificates modulo 79. -/
noncomputable def e79x3480 : Entry := ⟨((570,-990,-315),(693,630,-726),(-774,-165,-882)),0,2,22⟩
/-- Rotation entry 3481 in the panel certificates modulo 79. -/
noncomputable def e79x3481 : Entry := ⟨((-78,-1170,171),(1179,-90,-78),(90,165,1170)),0,2,69⟩
/-- Rotation entry 3482 in the panel certificates modulo 79. -/
noncomputable def e79x3482 : Entry := ⟨((-645,-990,90),(738,-405,834),(666,-510,-837)),0,2,76⟩
/-- Rotation entry 3483 in the panel certificates modulo 79. -/
noncomputable def e79x3483 : Entry := ⟨((200,-1025,-560),(700,560,-775),(935,-200,700)),4,0,74⟩
/-- Rotation entry 3484 in the panel certificates modulo 79. -/
noncomputable def e79x3484 : Entry := ⟨((-510,-990,-405),(837,-90,-834),(666,-645,738)),0,2,31⟩
/-- Rotation entry 3485 in the panel certificates modulo 79. -/
noncomputable def e79x3485 : Entry := ⟨((-158,-869,-790),(-395,790,-790),(1106,158,-395)),2,1,0⟩
/-- Rotation entry 3486 in the panel certificates modulo 79. -/
noncomputable def e79x3486 : Entry := ⟨((440,-580,-935),(680,935,-260),(-865,440,-680)),2,0,21⟩
/-- Rotation entry 3487 in the panel certificates modulo 79. -/
noncomputable def e79x3487 : Entry := ⟨((-500,175,-1060),(700,940,-175),(-815,700,500)),2,0,36⟩
/-- Rotation entry 3488 in the panel certificates modulo 79. -/
noncomputable def e79x3488 : Entry := ⟨((-920,-665,-340),(-385,-40,1120),(640,-980,185)),2,0,47⟩
/-- Rotation entry 3489 in the panel certificates modulo 79. -/
noncomputable def e79x3489 : Entry := ⟨((-160,-1060,505),(760,295,860),(895,-440,-640)),2,0,52⟩
/-- Rotation entry 3490 in the panel certificates modulo 79. -/
noncomputable def e79x3490 : Entry := ⟨((-200,-935,-700),(-560,700,-775),(1025,200,-560)),2,0,66⟩
/-- Rotation entry 3491 in the panel certificates modulo 79. -/
noncomputable def e79x3491 : Entry := ⟨((-700,-775,-560),(-935,700,200),(200,560,-1025)),2,0,70⟩
/-- Rotation entry 3492 in the panel certificates modulo 79. -/
noncomputable def e79x3492 : Entry := ⟨((-220,-1135,-260),(785,-340,820),(860,20,-815)),2,0,80⟩
/-- Rotation entry 3493 in the panel certificates modulo 79. -/
noncomputable def e79x3493 : Entry := ⟨((-940,-560,-455),(-560,95,1040),(455,-1040,340)),4,0,35⟩
/-- Rotation entry 3494 in the panel certificates modulo 79. -/
noncomputable def e79x3494 : Entry := ⟨((-260,-340,-1105),(1105,260,-340),(340,-1105,260)),4,0,52⟩
/-- Rotation entry 3495 in the panel certificates modulo 79. -/
noncomputable def e79x3495 : Entry := ⟨((-860,-760,-295),(640,-895,440),(-505,160,1060)),4,0,54⟩
/-- Rotation entry 3496 in the panel certificates modulo 79. -/
noncomputable def e79x3496 : Entry := ⟨((-785,-340,-820),(860,-20,-815),(-220,1135,-260)),4,0,58⟩
/-- Rotation entry 3497 in the panel certificates modulo 79. -/
noncomputable def e79x3497 : Entry := ⟨((560,-1025,-200),(700,200,935),(-775,-560,700)),4,0,80⟩
/-- Rotation entry 3498 in the panel certificates modulo 79. -/
noncomputable def e79x3498 : Entry := ⟨((186,-1170,-27),(-405,-90,1110),(-1098,-165,-414)),0,2,13⟩
/-- Rotation entry 3499 in the panel certificates modulo 79. -/
noncomputable def e79x3499 : Entry := ⟨((-834,-90,-837),(405,990,-510),(-738,645,666)),0,2,15⟩
/-- Rotation entry 3500 in the panel certificates modulo 79. -/
noncomputable def e79x3500 : Entry := ⟨((510,-990,405),(837,90,-834),(-666,-645,-738)),0,2,24⟩
/-- Rotation entry 3501 in the panel certificates modulo 79. -/
noncomputable def e79x3501 : Entry := ⟨((270,-1110,-315),(213,-270,1134),(1134,315,-138)),0,2,27⟩
/-- Rotation entry 3502 in the panel certificates modulo 79. -/
noncomputable def e79x3502 : Entry := ⟨((-171,-1050,522),(1110,-315,-270),(-378,-450,-1029)),0,2,33⟩
/-- Rotation entry 3503 in the panel certificates modulo 79. -/
noncomputable def e79x3503 : Entry := ⟨((549,-510,-918),(-918,270,-699),(-510,-1035,270)),0,2,35⟩
/-- Rotation entry 3504 in the panel certificates modulo 79. -/
noncomputable def e79x3504 : Entry := ⟨((-1110,-90,-405),(414,-165,-1098),(27,-1170,186)),0,2,45⟩
/-- Rotation entry 3505 in the panel certificates modulo 79. -/
noncomputable def e79x3505 : Entry := ⟨((-570,-90,-1035),(846,645,-522),(603,-990,-246)),0,2,47⟩
/-- Rotation entry 3506 in the panel certificates modulo 79. -/
noncomputable def e79x3506 : Entry := ⟨((-90,-990,-645),(837,-510,666),(-834,-405,738)),0,2,58⟩
/-- Rotation entry 3507 in the panel certificates modulo 79. -/
noncomputable def e79x3507 : Entry := ⟨((-1098,-405,186),(414,-1110,27),(-165,-90,-1170)),0,2,66⟩
/-- Rotation entry 3508 in the panel certificates modulo 79. -/
noncomputable def e79x3508 : Entry := ⟨((-990,-165,630),(459,-990,462),(-462,-630,-891)),0,2,70⟩
/-- Rotation entry 3509 in the panel certificates modulo 79. -/
noncomputable def e79x3509 : Entry := ⟨((-171,-1170,-78),(78,-90,1179),(1170,-165,-90)),0,2,77⟩
/-- Rotation entry 3510 in the panel certificates modulo 79. -/
noncomputable def e79x3510 : Entry := ⟨((27,-1110,-414),(1170,90,-165),(-186,405,-1098)),0,2,79⟩
/-- Rotation entry 3511 in the panel certificates modulo 79. -/
noncomputable def e79x3511 : Entry := ⟨((-186,-1170,-27),(1098,-165,-414),(405,-90,1110)),0,3,12⟩
/-- Rotation entry 3512 in the panel certificates modulo 79. -/
noncomputable def e79x3512 : Entry := ⟨((270,-1110,315),(1134,315,138),(213,-270,-1134)),0,3,21⟩
/-- Rotation entry 3513 in the panel certificates modulo 79. -/
noncomputable def e79x3513 : Entry := ⟨((-942,-405,-594),(-594,990,267),(405,510,-990)),0,3,36⟩
/-- Rotation entry 3514 in the panel certificates modulo 79. -/
noncomputable def e79x3514 : Entry := ⟨((522,-1035,-246),(645,90,990),(846,570,-603)),0,3,72⟩
/-- Rotation entry 3515 in the panel certificates modulo 79. -/
noncomputable def e79x3515 : Entry := ⟨((-1100,-440,-25),(-185,400,1100),(400,-1025,440)),2,0,16⟩
/-- Rotation entry 3516 in the panel certificates modulo 79. -/
noncomputable def e79x3516 : Entry := ⟨((-1060,-295,-440),(505,-860,-640),(-160,-760,895)),2,0,76⟩
/-- Rotation entry 3517 in the panel certificates modulo 79. -/
noncomputable def e79x3517 : Entry := ⟨((-1134,270,213),(-138,315,-1134),(-315,-1110,-270)),0,2,1⟩
/-- Rotation entry 3518 in the panel certificates modulo 79. -/
noncomputable def e79x3518 : Entry := ⟨((-882,-570,549),(450,315,1050),(-651,990,-18)),0,2,54⟩
/-- Rotation entry 3519 in the panel certificates modulo 79. -/
noncomputable def e79x3519 : Entry := ⟨((165,-990,-630),(882,-315,726),(-774,-570,693)),0,2,62⟩
/-- Rotation entry 3520 in the panel certificates modulo 79. -/
noncomputable def e79x3520 : Entry := ⟨((78,-1170,-171),(90,-165,1170),(1179,90,-78)),0,2,74⟩
/-- Rotation entry 3521 in the panel certificates modulo 79. -/
noncomputable def e79x3521 : Entry := ⟨((-1120,185,-340),(40,-980,-665),(-385,-640,920)),1,0,69⟩
/-- Rotation entry 3522 in the panel certificates modulo 79. -/
noncomputable def e79x3522 : Entry := ⟨((-315,-1110,270),(-138,315,1134),(-1134,270,-213)),0,3,47⟩
/-- Rotation entry 3523 in the panel certificates modulo 79. -/
noncomputable def e79x3523 : Entry := ⟨((-270,-510,1035),(-414,1035,402),(-1077,-270,-414)),0,3,48⟩
/-- Rotation entry 3524 in the panel certificates modulo 79. -/
noncomputable def e79x3524 : Entry := ⟨((158,1106,395),(-790,395,-790),(869,158,-790)),1,4,0⟩
/-- Rotation entry 3525 in the panel certificates modulo 79. -/
noncomputable def e79x3525 : Entry := ⟨((760,-280,865),(620,-665,-760),(665,940,-280)),3,0,3⟩
/-- Rotation entry 3526 in the panel certificates modulo 79. -/
noncomputable def e79x3526 : Entry := ⟨((935,-260,680),(440,-680,-865),(580,935,-440)),3,0,33⟩
/-- Rotation entry 3527 in the panel certificates modulo 79. -/
noncomputable def e79x3527 : Entry := ⟨((560,-200,1025),(775,-700,-560),(700,935,-200)),3,0,79⟩
/-- Rotation entry 3528 in the panel certificates modulo 79. -/
noncomputable def e79x3528 : Entry := ⟨((-315,1110,270),(138,315,-1134),(1134,270,213)),0,3,8⟩
/-- Rotation entry 3529 in the panel certificates modulo 79. -/
noncomputable def e79x3529 : Entry := ⟨((549,-510,918),(-918,270,699),(510,1035,270)),0,3,13⟩
/-- Rotation entry 3530 in the panel certificates modulo 79. -/
noncomputable def e79x3530 : Entry := ⟨((-630,-165,990),(-462,-990,-459),(-891,630,-462)),0,3,64⟩
/-- Rotation entry 3531 in the panel certificates modulo 79. -/
noncomputable def e79x3531 : Entry := ⟨((-1029,522,270),(450,1050,-315),(378,171,1110)),0,4,56⟩
/-- Rotation entry 3532 in the panel certificates modulo 79. -/
noncomputable def e79x3532 : Entry := ⟨((-165,1170,90),(1098,186,-405),(414,-27,1110)),0,4,64⟩
/-- Rotation entry 3533 in the panel certificates modulo 79. -/
noncomputable def e79x3533 : Entry := ⟨((990,630,-165),(-459,462,-990),(-462,891,630)),0,4,69⟩
/-- Rotation entry 3534 in the panel certificates modulo 79. -/
noncomputable def e79x3534 : Entry := ⟨((-27,-414,1110),(-1170,-165,-90),(-186,1098,405)),0,4,80⟩
/-- Rotation entry 3535 in the panel certificates modulo 79. -/
noncomputable def e79x3535 : Entry := ⟨((-1050,-18,549),(315,-990,570),(450,651,882)),0,6,7⟩
/-- Rotation entry 3536 in the panel certificates modulo 79. -/
noncomputable def e79x3536 : Entry := ⟨((1110,378,171),(315,-450,-1050),(270,-1029,522)),0,6,56⟩
/-- Rotation entry 3537 in the panel certificates modulo 79. -/
noncomputable def e79x3537 : Entry := ⟨((-315,726,882),(-570,693,-774),(-990,-630,165)),0,6,69⟩
/-- Rotation entry 3538 in the panel certificates modulo 79. -/
noncomputable def e79x3538 : Entry := ⟨((-308,-25,1144),(-1060,-440,-295),(-431,1100,-92)),3,3,70⟩
/-- Rotation entry 3539 in the panel certificates modulo 79. -/
noncomputable def e79x3539 : Entry := ⟨((1025,112,584),(440,640,-895),(-400,991,512)),3,6,55⟩
/-- Rotation entry 3540 in the panel certificates modulo 79. -/
noncomputable def e79x3540 : Entry := ⟨((-990,-405,510),(-594,942,-405),(267,594,990)),0,4,8⟩
/-- Rotation entry 3541 in the panel certificates modulo 79. -/
noncomputable def e79x3541 : Entry := ⟨((-500,815,700),(-175,700,-940),(1060,500,175)),3,0,1⟩
/-- Rotation entry 3542 in the panel certificates modulo 79. -/
noncomputable def e79x3542 : Entry := ⟨((990,-570,315),(651,882,-450),(-18,549,1050)),0,4,13⟩
/-- Rotation entry 3543 in the panel certificates modulo 79. -/
noncomputable def e79x3543 : Entry := ⟨((665,40,980),(532,980,-401),(-824,665,532)),3,3,78⟩
/-- Rotation entry 3544 in the panel certificates modulo 79. -/
noncomputable def e79x3544 : Entry := ⟨((-160,545,1040),(260,1040,-505),(1145,-160,260)),1,0,8⟩
/-- Rotation entry 3545 in the panel certificates modulo 79. -/
noncomputable def e79x3545 : Entry := ⟨((455,-340,1040),(940,-455,-560),(560,1040,95)),1,0,9⟩
/-- Rotation entry 3546 in the panel certificates modulo 79. -/
noncomputable def e79x3546 : Entry := ⟨((-260,-1145,160),(505,-260,-1040),(1040,-160,545)),1,0,26⟩
/-- Rotation entry 3547 in the panel certificates modulo 79. -/
noncomputable def e79x3547 : Entry := ⟨((-440,295,1060),(895,760,160),(640,-860,505)),1,0,58⟩
/-- Rotation entry 3548 in the panel certificates modulo 79. -/
noncomputable def e79x3548 : Entry := ⟨((-549,18,1050),(-570,990,-315),(882,651,450)),0,1,28⟩
/-- Rotation entry 3549 in the panel certificates modulo 79. -/
noncomputable def e79x3549 : Entry := ⟨((342,981,570),(-1131,342,90),(-90,-570,1035)),0,1,40⟩
/-- Rotation entry 3550 in the panel certificates modulo 79. -/
noncomputable def e79x3550 : Entry := ⟨((-1050,-450,315),(522,-1029,270),(171,378,1110)),0,1,49⟩
/-- Rotation entry 3551 in the panel certificates modulo 79. -/
noncomputable def e79x3551 : Entry := ⟨((-549,-882,570),(-1050,450,-315),(-18,651,990)),0,1,52⟩
/-- Rotation entry 3552 in the panel certificates modulo 79. -/
noncomputable def e79x3552 : Entry := ⟨((-846,-603,570),(-645,990,90),(522,246,1035)),0,1,71⟩
/-- Rotation entry 3553 in the panel certificates modulo 79. -/
noncomputable def e79x3553 : Entry := ⟨((-342,90,1131),(-570,-1035,-90),(-981,570,-342)),0,3,5⟩
/-- Rotation entry 3554 in the panel certificates modulo 79. -/
noncomputable def e79x3554 : Entry := ⟨((405,-990,510),(738,645,666),(-834,90,837)),0,3,10⟩
/-- Rotation entry 3555 in the panel certificates modulo 79. -/
noncomputable def e79x3555 : Entry := ⟨((-990,315,570),(-651,-450,-882),(-18,-1050,549)),0,3,16⟩
/-- Rotation entry 3556 in the panel certificates modulo 79. -/
noncomputable def e79x3556 : Entry := ⟨((-510,-990,405),(666,-645,-738),(837,-90,834)),0,3,17⟩
/-- Rotation entry 3557 in the panel certificates modulo 79. -/
noncomputable def e79x3557 : Entry := ⟨((-522,-645,846),(-246,990,603),(1035,-90,570)),0,3,20⟩
/-- Rotation entry 3558 in the panel certificates modulo 79. -/
noncomputable def e79x3558 : Entry := ⟨((-774,-165,882),(-693,-630,-726),(-570,990,-315)),0,3,28⟩
/-- Rotation entry 3559 in the panel certificates modulo 79. -/
noncomputable def e79x3559 : Entry := ⟨((171,-1050,522),(378,-450,-1029),(1110,315,270)),0,3,40⟩
/-- Rotation entry 3560 in the panel certificates modulo 79. -/
noncomputable def e79x3560 : Entry := ⟨((990,165,630),(459,-990,-462),(-462,-630,891)),0,3,73⟩
/-- Rotation entry 3561 in the panel certificates modulo 79. -/
noncomputable def e79x3561 : Entry := ⟨((510,-270,1035),(1035,414,-402),(-270,1077,414)),0,6,16⟩
/-- Rotation entry 3562 in the panel certificates modulo 79. -/
noncomputable def e79x3562 : Entry := ⟨((1035,-90,570),(-90,1131,342),(-570,-342,981)),0,6,20⟩
/-- Rotation entry 3563 in the panel certificates modulo 79. -/
noncomputable def e79x3563 : Entry := ⟨((-315,1050,450),(570,549,-882),(990,18,651)),0,6,49⟩
/-- Rotation entry 3564 in the panel certificates modulo 79. -/
noncomputable def e79x3564 : Entry := ⟨((-90,-165,1170),(-1110,414,-27),(-405,-1098,-186)),0,6,71⟩
/-- Rotation entry 3565 in the panel certificates modulo 79. -/
noncomputable def e79x3565 : Entry := ⟨((167,956,680),(-1156,17,260),(200,-700,935)),1,1,65⟩
/-- Rotation entry 3566 in the panel certificates modulo 79. -/
noncomputable def e79x3566 : Entry := ⟨((-340,665,920),(185,980,-640),(1120,40,385)),1,0,30⟩
/-- Rotation entry 3567 in the panel certificates modulo 79. -/
noncomputable def e79x3567 : Entry := ⟨((160,505,1060),(-760,860,-295),(-895,-640,440)),1,0,50⟩
/-- Rotation entry 3568 in the panel certificates modulo 79. -/
noncomputable def e79x3568 : Entry := ⟨((1025,200,560),(200,935,-700),(-560,700,775)),1,0,60⟩
/-- Rotation entry 3569 in the panel certificates modulo 79. -/
noncomputable def e79x3569 : Entry := ⟨((-220,-1135,260),(-785,340,820),(860,20,815)),1,0,63⟩
/-- Rotation entry 3570 in the panel certificates modulo 79. -/
noncomputable def e79x3570 : Entry := ⟨((-315,-1050,450),(-1110,171,-378),(270,-522,-1029)),0,6,54⟩
/-- Rotation entry 3571 in the panel certificates modulo 79. -/
noncomputable def e79x3571 : Entry := ⟨((160,760,895),(545,752,-736),(-1040,511,-248)),1,6,74⟩
/-- Rotation entry 3572 in the panel certificates modulo 79. -/
noncomputable def e79x3572 : Entry := ⟨((-570,90,1035),(-990,-405,-510),(315,-1110,270)),0,0,42⟩
/-- Rotation entry 3573 in the panel certificates modulo 79. -/
noncomputable def e79x3573 : Entry := ⟨((680,-865,440),(260,680,935),(935,440,-580)),1,0,5⟩
/-- Rotation entry 3574 in the panel certificates modulo 79. -/
noncomputable def e79x3574 : Entry := ⟨((580,-935,-440),(440,680,-865),(935,260,680)),1,0,10⟩
/-- Rotation entry 3575 in the panel certificates modulo 79. -/
noncomputable def e79x3575 : Entry := ⟨((-980,-185,640),(-665,340,-920),(-40,-1120,-385)),1,0,11⟩
/-- Rotation entry 3576 in the panel certificates modulo 79. -/
noncomputable def e79x3576 : Entry := ⟨((500,-1060,-175),(-700,-175,-940),(815,500,-700)),1,0,33⟩
/-- Rotation entry 3577 in the panel certificates modulo 79. -/
noncomputable def e79x3577 : Entry := ⟨((440,-865,680),(-935,-680,-260),(580,-440,-935)),1,0,36⟩
/-- Rotation entry 3578 in the panel certificates modulo 79. -/
noncomputable def e79x3578 : Entry := ⟨((760,280,865),(-665,940,280),(-620,-665,760)),1,0,44⟩
/-- Rotation entry 3579 in the panel certificates modulo 79. -/
noncomputable def e79x3579 : Entry := ⟨((400,-185,1100),(440,1100,25),(-1025,400,440)),2,0,7⟩
/-- Rotation entry 3580 in the panel certificates modulo 79. -/
noncomputable def e79x3580 : Entry := ⟨((160,-260,1145),(1040,-505,-260),(545,1040,160)),2,0,11⟩
/-- Rotation entry 3581 in the panel certificates modulo 79. -/
noncomputable def e79x3581 : Entry := ⟨((-175,-1060,-500),(-940,-175,700),(700,-500,815)),2,0,17⟩
/-- Rotation entry 3582 in the panel certificates modulo 79. -/
noncomputable def e79x3582 : Entry := ⟨((-545,160,1040),(-160,1145,-260),(-1040,-260,-505)),2,0,33⟩
/-- Rotation entry 3583 in the panel certificates modulo 79. -/
noncomputable def e79x3583 : Entry := ⟨((-860,-20,815),(-785,340,-820),(-220,-1135,-260)),2,0,80⟩
/-- Rotation entry 3584 in the panel certificates modulo 79. -/
noncomputable def e79x3584 : Entry := ⟨((270,510,1035),(-918,-549,510),(699,-918,270)),0,1,2⟩
/-- Rotation entry 3585 in the panel certificates modulo 79. -/
noncomputable def e79x3585 : Entry := ⟨((-138,-1134,-315),(315,270,-1110),(1134,-213,270)),0,1,4⟩
/-- Rotation entry 3586 in the panel certificates modulo 79. -/
noncomputable def e79x3586 : Entry := ⟨((-171,522,1050),(-1110,270,-315),(-378,-1029,450)),0,1,36⟩
/-- Rotation entry 3587 in the panel certificates modulo 79. -/
noncomputable def e79x3587 : Entry := ⟨((-90,-570,1035),(-342,-981,-570),(-1131,342,90)),0,1,40⟩
/-- Rotation entry 3588 in the panel certificates modulo 79. -/
noncomputable def e79x3588 : Entry := ⟨((-414,-402,1035),(-1077,414,-270),(-270,-1035,-510)),0,1,44⟩
/-- Rotation entry 3589 in the panel certificates modulo 79. -/
noncomputable def e79x3589 : Entry := ⟨((-270,-510,1035),(918,549,510),(699,-918,-270)),0,1,48⟩
/-- Rotation entry 3590 in the panel certificates modulo 79. -/
noncomputable def e79x3590 : Entry := ⟨((-165,-1170,-90),(1098,-186,405),(-414,-27,1110)),0,1,57⟩
/-- Rotation entry 3591 in the panel certificates modulo 79. -/
noncomputable def e79x3591 : Entry := ⟨((462,-459,990),(630,990,165),(-891,462,630)),0,1,60⟩
/-- Rotation entry 3592 in the panel certificates modulo 79. -/
noncomputable def e79x3592 : Entry := ⟨((-90,-1170,-165),(-1179,78,90),(78,-171,1170)),0,1,75⟩
/-- Rotation entry 3593 in the panel certificates modulo 79. -/
noncomputable def e79x3593 : Entry := ⟨((165,-882,774),(-630,-726,-693),(990,-315,-570)),0,5,16⟩
/-- Rotation entry 3594 in the panel certificates modulo 79. -/
noncomputable def e79x3594 : Entry := ⟨((1170,27,186),(-90,1110,405),(-165,-414,1098)),0,5,23⟩
/-- Rotation entry 3595 in the panel certificates modulo 79. -/
noncomputable def e79x3595 : Entry := ⟨((1035,-570,90),(90,342,1131),(-570,-981,342)),0,5,31⟩
/-- Rotation entry 3596 in the panel certificates modulo 79. -/
noncomputable def e79x3596 : Entry := ⟨((556,-692,785),(-665,-920,-340),(808,-281,-820)),2,1,10⟩
/-- Rotation entry 3597 in the panel certificates modulo 79. -/
noncomputable def e79x3597 : Entry := ⟨((270,1035,-510),(-1077,414,270),(-414,-402,-1035)),0,1,6⟩
/-- Rotation entry 3598 in the panel certificates modulo 79. -/
noncomputable def e79x3598 : Entry := ⟨((774,882,-165),(-693,726,630),(570,-315,990)),0,1,23⟩
/-- Rotation entry 3599 in the panel certificates modulo 79. -/
noncomputable def e79x3599 : Entry := ⟨((990,-165,-630),(90,1170,-165),(-645,-90,-990)),0,0,72⟩
/-- Rotation entry 3600 in the panel certificates modulo 79. -/
noncomputable def e79x3600 : Entry := ⟨((-175,700,-940),(-500,815,700),(-1060,-500,-175)),3,0,1⟩
/-- Rotation entry 3601 in the panel certificates modulo 79. -/
noncomputable def e79x3601 : Entry := ⟨((450,315,-1050),(1029,270,522),(-378,1110,171)),0,2,52⟩
/-- Rotation entry 3602 in the panel certificates modulo 79. -/
noncomputable def e79x3602 : Entry := ⟨((1185,0,0),(0,-1185,0),(0,0,-1185)),0,0,0⟩
/-- Rotation entry 3603 in the panel certificates modulo 79. -/
noncomputable def e79x3603 : Entry := ⟨((790,-395,790),(395,-790,-790),(790,790,-395)),1,0,0⟩
/-- Rotation entry 3604 in the panel certificates modulo 79. -/
noncomputable def e79x3604 : Entry := ⟨((395,790,-790),(-790,790,395),(790,395,790)),3,0,0⟩
/-- Rotation entry 3605 in the panel certificates modulo 79. -/
noncomputable def e79x3605 : Entry := ⟨((711,948,0),(0,0,1185),(948,-711,0)),0,1,0⟩
/-- Rotation entry 3606 in the panel certificates modulo 79. -/
noncomputable def e79x3606 : Entry := ⟨((711,0,-948),(-948,0,-711),(0,1185,0)),0,3,0⟩
/-- Rotation entry 3607 in the panel certificates modulo 79. -/
noncomputable def e79x3607 : Entry := ⟨((395,-1106,-158),(-790,-158,-869),(-790,-395,790)),4,5,0⟩
/-- Rotation entry 3608 in the panel certificates modulo 79. -/
noncomputable def e79x3608 : Entry := ⟨((395,-158,-1106),(-790,-869,-158),(-790,790,-395)),4,6,0⟩
/-- Rotation entry 3609 in the panel certificates modulo 79. -/
noncomputable def e79x3609 : Entry := ⟨((-270,-510,-1035),(315,990,-570),(1110,-405,-90)),0,0,2⟩
/-- Rotation entry 3610 in the panel certificates modulo 79. -/
noncomputable def e79x3610 : Entry := ⟨((1110,315,-270),(-405,990,-510),(90,570,1035)),0,0,10⟩
/-- Rotation entry 3611 in the panel certificates modulo 79. -/
noncomputable def e79x3611 : Entry := ⟨((510,-1035,-270),(405,-90,1110),(-990,-570,315)),0,0,12⟩
/-- Rotation entry 3612 in the panel certificates modulo 79. -/
noncomputable def e79x3612 : Entry := ⟨((-90,-1035,570),(-405,-510,-990),(1110,-270,-315)),0,0,14⟩
/-- Rotation entry 3613 in the panel certificates modulo 79. -/
noncomputable def e79x3613 : Entry := ⟨((-270,-315,-1110),(510,990,-405),(1035,-570,-90)),0,0,17⟩
/-- Rotation entry 3614 in the panel certificates modulo 79. -/
noncomputable def e79x3614 : Entry := ⟨((570,315,-990),(90,1110,405),(1035,-270,510)),0,0,18⟩
/-- Rotation entry 3615 in the panel certificates modulo 79. -/
noncomputable def e79x3615 : Entry := ⟨((1035,90,-570),(510,405,990),(270,-1110,315)),0,0,21⟩
/-- Rotation entry 3616 in the panel certificates modulo 79. -/
noncomputable def e79x3616 : Entry := ⟨((1035,270,510),(-90,1110,-405),(-570,315,990)),0,0,25⟩
/-- Rotation entry 3617 in the panel certificates modulo 79. -/
noncomputable def e79x3617 : Entry := ⟨((1035,570,-90),(270,-315,1110),(510,-990,-405)),0,0,26⟩
/-- Rotation entry 3618 in the panel certificates modulo 79. -/
noncomputable def e79x3618 : Entry := ⟨((1035,90,570),(-270,1110,315),(-510,-405,990)),0,0,27⟩
/-- Rotation entry 3619 in the panel certificates modulo 79. -/
noncomputable def e79x3619 : Entry := ⟨((1035,-270,-510),(-570,-315,-990),(90,1110,-405)),0,0,32⟩
/-- Rotation entry 3620 in the panel certificates modulo 79. -/
noncomputable def e79x3620 : Entry := ⟨((990,-570,-315),(405,90,1110),(-510,-1035,270)),0,0,35⟩
/-- Rotation entry 3621 in the panel certificates modulo 79. -/
noncomputable def e79x3621 : Entry := ⟨((-90,-1035,-570),(-1110,270,-315),(405,510,-990)),0,0,36⟩
/-- Rotation entry 3622 in the panel certificates modulo 79. -/
noncomputable def e79x3622 : Entry := ⟨((510,-1035,270),(-405,90,1110),(-990,-570,-315)),0,0,38⟩
/-- Rotation entry 3623 in the panel certificates modulo 79. -/
noncomputable def e79x3623 : Entry := ⟨((405,-990,-510),(-90,-570,1035),(-1110,-315,-270)),0,0,40⟩
/-- Rotation entry 3624 in the panel certificates modulo 79. -/
noncomputable def e79x3624 : Entry := ⟨((1110,405,-90),(-315,990,570),(270,-510,1035)),0,0,41⟩
/-- Rotation entry 3625 in the panel certificates modulo 79. -/
noncomputable def e79x3625 : Entry := ⟨((570,-90,-1035),(-315,1110,-270),(990,405,510)),0,0,42⟩
/-- Rotation entry 3626 in the panel certificates modulo 79. -/
noncomputable def e79x3626 : Entry := ⟨((315,-270,-1110),(-570,-1035,90),(-990,510,-405)),0,0,43⟩
/-- Rotation entry 3627 in the panel certificates modulo 79. -/
noncomputable def e79x3627 : Entry := ⟨((1050,450,-315),(-315,1050,450),(450,-315,1050)),0,0,49⟩
/-- Rotation entry 3628 in the panel certificates modulo 79. -/
noncomputable def e79x3628 : Entry := ⟨((450,315,-1050),(315,1050,450),(1050,-450,315)),0,0,52⟩
/-- Rotation entry 3629 in the panel certificates modulo 79. -/
noncomputable def e79x3629 : Entry := ⟨((1050,315,-450),(-450,1050,-315),(315,450,1050)),0,0,53⟩
/-- Rotation entry 3630 in the panel certificates modulo 79. -/
noncomputable def e79x3630 : Entry := ⟨((450,-315,-1050),(-315,1050,-450),(1050,450,315)),0,0,55⟩
/-- Rotation entry 3631 in the panel certificates modulo 79. -/
noncomputable def e79x3631 : Entry := ⟨((165,-630,990),(90,-990,-645),(1170,165,-90)),0,0,63⟩
/-- Rotation entry 3632 in the panel certificates modulo 79. -/
noncomputable def e79x3632 : Entry := ⟨((630,165,990),(-990,-90,645),(165,-1170,90)),0,0,65⟩
/-- Rotation entry 3633 in the panel certificates modulo 79. -/
noncomputable def e79x3633 : Entry := ⟨((-165,-90,-1170),(630,990,-165),(990,-645,-90)),0,0,66⟩
/-- Rotation entry 3634 in the panel certificates modulo 79. -/
noncomputable def e79x3634 : Entry := ⟨((645,-990,-90),(-90,-165,1170),(-990,-630,-165)),0,0,71⟩
/-- Rotation entry 3635 in the panel certificates modulo 79. -/
noncomputable def e79x3635 : Entry := ⟨((990,-630,-165),(90,-165,1170),(-645,-990,-90)),0,0,74⟩
/-- Rotation entry 3636 in the panel certificates modulo 79. -/
noncomputable def e79x3636 : Entry := ⟨((645,90,-990),(-990,165,-630),(90,1170,165)),0,0,75⟩
/-- Rotation entry 3637 in the panel certificates modulo 79. -/
noncomputable def e79x3637 : Entry := ⟨((645,990,-90),(-90,165,1170),(990,-630,165)),0,0,76⟩
/-- Rotation entry 3638 in the panel certificates modulo 79. -/
noncomputable def e79x3638 : Entry := ⟨((-165,-630,-990),(90,990,-645),(1170,-165,-90)),0,0,77⟩
/-- Rotation entry 3639 in the panel certificates modulo 79. -/
noncomputable def e79x3639 : Entry := ⟨((165,-990,630),(-90,-645,-990),(1170,90,-165)),0,0,79⟩
/-- Rotation entry 3640 in the panel certificates modulo 79. -/
noncomputable def e79x3640 : Entry := ⟨((640,-980,-185),(-920,-665,340),(385,40,1120)),1,0,1⟩
/-- Rotation entry 3641 in the panel certificates modulo 79. -/
noncomputable def e79x3641 : Entry := ⟨((1040,95,560),(-455,-560,940),(340,-1040,-455)),1,0,3⟩
/-- Rotation entry 3642 in the panel certificates modulo 79. -/
noncomputable def e79x3642 : Entry := ⟨((815,260,-820),(20,-1135,-340),(-860,220,-785)),1,0,7⟩
/-- Rotation entry 3643 in the panel certificates modulo 79. -/
noncomputable def e79x3643 : Entry := ⟨((1040,260,-505),(545,-160,1040),(-160,1145,260)),1,0,15⟩
/-- Rotation entry 3644 in the panel certificates modulo 79. -/
noncomputable def e79x3644 : Entry := ⟨((1040,-505,260),(545,1040,-160),(-160,260,1145)),1,0,37⟩
/-- Rotation entry 3645 in the panel certificates modulo 79. -/
noncomputable def e79x3645 : Entry := ⟨((815,-820,260),(20,-340,-1135),(-860,-785,220)),1,0,45⟩
/-- Rotation entry 3646 in the panel certificates modulo 79. -/
noncomputable def e79x3646 : Entry := ⟨((640,-185,-980),(-920,340,-665),(385,1120,40)),1,0,46⟩
/-- Rotation entry 3647 in the panel certificates modulo 79. -/
noncomputable def e79x3647 : Entry := ⟨((680,440,-865),(260,935,680),(935,-580,440)),1,0,47⟩
/-- Rotation entry 3648 in the panel certificates modulo 79. -/
noncomputable def e79x3648 : Entry := ⟨((1040,560,95),(-455,940,-560),(340,-455,-1040)),1,0,48⟩
/-- Rotation entry 3649 in the panel certificates modulo 79. -/
noncomputable def e79x3649 : Entry := ⟨((760,-860,295),(160,505,1060),(895,640,-440)),1,0,50⟩
/-- Rotation entry 3650 in the panel certificates modulo 79. -/
noncomputable def e79x3650 : Entry := ⟨((760,295,-860),(160,1060,505),(895,-440,640)),1,0,54⟩
/-- Rotation entry 3651 in the panel certificates modulo 79. -/
noncomputable def e79x3651 : Entry := ⟨((-20,-815,-860),(-1135,260,-220),(340,820,-785)),1,0,61⟩
/-- Rotation entry 3652 in the panel certificates modulo 79. -/
noncomputable def e79x3652 : Entry := ⟨((-20,-860,-815),(-1135,-220,260),(340,-785,820)),1,0,68⟩
/-- Rotation entry 3653 in the panel certificates modulo 79. -/
noncomputable def e79x3653 : Entry := ⟨((630,693,-726),(-165,-774,-882),(990,-570,315)),0,5,13⟩
/-- Rotation entry 3654 in the panel certificates modulo 79. -/
noncomputable def e79x3654 : Entry := ⟨((1170,27,186),(-90,1110,405),(165,414,-1098)),0,5,23⟩
/-- Rotation entry 3655 in the panel certificates modulo 79. -/
noncomputable def e79x3655 : Entry := ⟨((-270,-918,-699),(-1035,510,-270),(510,549,-918)),0,5,29⟩
/-- Rotation entry 3656 in the panel certificates modulo 79. -/
noncomputable def e79x3656 : Entry := ⟨((1035,-414,-402),(-270,-1077,414),(510,270,1035)),0,5,39⟩
/-- Rotation entry 3657 in the panel certificates modulo 79. -/
noncomputable def e79x3657 : Entry := ⟨((1035,-522,-246),(-570,-846,-603),(-90,-645,990)),0,5,62⟩
/-- Rotation entry 3658 in the panel certificates modulo 79. -/
noncomputable def e79x3658 : Entry := ⟨((1035,-402,-414),(-270,414,-1077),(510,1035,270)),0,6,13⟩
/-- Rotation entry 3659 in the panel certificates modulo 79. -/
noncomputable def e79x3659 : Entry := ⟨((-270,-699,-918),(-1035,-270,510),(510,-918,549)),0,6,23⟩
/-- Rotation entry 3660 in the panel certificates modulo 79. -/
noncomputable def e79x3660 : Entry := ⟨((90,-405,-1110),(165,-1098,414),(1170,186,27)),0,6,29⟩
/-- Rotation entry 3661 in the panel certificates modulo 79. -/
noncomputable def e79x3661 : Entry := ⟨((990,315,-570),(165,882,774),(-630,726,-693)),0,6,39⟩
/-- Rotation entry 3662 in the panel certificates modulo 79. -/
noncomputable def e79x3662 : Entry := ⟨((1035,-246,-522),(-570,-603,-846),(-90,990,-645)),0,6,80⟩
/-- Rotation entry 3663 in the panel certificates modulo 79. -/
noncomputable def e79x3663 : Entry := ⟨((-395,-158,-1106),(790,790,-395),(790,-869,-158)),1,6,0⟩
/-- Rotation entry 3664 in the panel certificates modulo 79. -/
noncomputable def e79x3664 : Entry := ⟨((790,-395,-790),(395,-790,790),(-790,-790,-395)),2,0,0⟩
/-- Rotation entry 3665 in the panel certificates modulo 79. -/
noncomputable def e79x3665 : Entry := ⟨((790,395,-790),(-395,1106,158),(790,158,869)),4,5,0⟩
/-- Rotation entry 3666 in the panel certificates modulo 79. -/
noncomputable def e79x3666 : Entry := ⟨((0,-948,711),(-1185,0,0),(0,-711,-948)),0,5,0⟩
/-- Rotation entry 3667 in the panel certificates modulo 79. -/
noncomputable def e79x3667 : Entry := ⟨((-790,790,395),(395,790,-790),(-790,-395,-790)),3,0,0⟩
/-- Rotation entry 3668 in the panel certificates modulo 79. -/
noncomputable def e79x3668 : Entry := ⟨((0,0,1185),(711,948,0),(-948,711,0)),0,1,0⟩
/-- Rotation entry 3669 in the panel certificates modulo 79. -/
noncomputable def e79x3669 : Entry := ⟨((-1185,0,0),(0,-948,711),(0,711,948)),0,5,0⟩
/-- Rotation entry 3670 in the panel certificates modulo 79. -/
noncomputable def e79x3670 : Entry := ⟨((-790,-790,395),(158,395,1106),(-869,790,-158)),1,3,0⟩
/-- Rotation entry 3671 in the panel certificates modulo 79. -/
noncomputable def e79x3671 : Entry := ⟨((-1110,405,90),(-270,-510,-1035),(315,990,-570)),0,0,2⟩
/-- Rotation entry 3672 in the panel certificates modulo 79. -/
noncomputable def e79x3672 : Entry := ⟨((-315,1110,270),(-570,90,-1035),(-990,-405,510)),0,0,8⟩
/-- Rotation entry 3673 in the panel certificates modulo 79. -/
noncomputable def e79x3673 : Entry := ⟨((-990,315,570),(-510,270,-1035),(-405,-1110,-90)),0,0,16⟩
/-- Rotation entry 3674 in the panel certificates modulo 79. -/
noncomputable def e79x3674 : Entry := ⟨((90,1110,405),(570,315,-990),(-1035,270,-510)),0,0,18⟩
/-- Rotation entry 3675 in the panel certificates modulo 79. -/
noncomputable def e79x3675 : Entry := ⟨((510,405,990),(1035,90,-570),(-270,1110,-315)),0,0,21⟩
/-- Rotation entry 3676 in the panel certificates modulo 79. -/
noncomputable def e79x3676 : Entry := ⟨((-90,1110,405),(-570,315,-990),(-1035,-270,510)),0,0,23⟩
/-- Rotation entry 3677 in the panel certificates modulo 79. -/
noncomputable def e79x3677 : Entry := ⟨((270,-315,1110),(1035,570,-90),(-510,990,405)),0,0,26⟩
/-- Rotation entry 3678 in the panel certificates modulo 79. -/
noncomputable def e79x3678 : Entry := ⟨((-270,1110,315),(1035,90,570),(510,405,-990)),0,0,27⟩
/-- Rotation entry 3679 in the panel certificates modulo 79. -/
noncomputable def e79x3679 : Entry := ⟨((-990,315,-570),(-405,-1110,90),(-510,270,1035)),0,0,34⟩
/-- Rotation entry 3680 in the panel certificates modulo 79. -/
noncomputable def e79x3680 : Entry := ⟨((-1110,270,-315),(-90,-1035,-570),(-405,-510,990)),0,0,36⟩
/-- Rotation entry 3681 in the panel certificates modulo 79. -/
noncomputable def e79x3681 : Entry := ⟨((-405,90,1110),(510,-1035,270),(990,570,315)),0,0,38⟩
/-- Rotation entry 3682 in the panel certificates modulo 79. -/
noncomputable def e79x3682 : Entry := ⟨((-990,-315,570),(510,270,1035),(-405,1110,-90)),0,0,39⟩
/-- Rotation entry 3683 in the panel certificates modulo 79. -/
noncomputable def e79x3683 : Entry := ⟨((-315,990,570),(1110,405,-90),(-270,510,-1035)),0,0,41⟩
/-- Rotation entry 3684 in the panel certificates modulo 79. -/
noncomputable def e79x3684 : Entry := ⟨((-315,1110,-270),(570,-90,-1035),(-990,-405,-510)),0,0,42⟩
/-- Rotation entry 3685 in the panel certificates modulo 79. -/
noncomputable def e79x3685 : Entry := ⟨((-1110,90,405),(-270,-1035,-510),(315,-570,990)),0,0,44⟩
/-- Rotation entry 3686 in the panel certificates modulo 79. -/
noncomputable def e79x3686 : Entry := ⟨((-1110,-90,-405),(-315,-570,990),(-270,1035,510)),0,0,45⟩
/-- Rotation entry 3687 in the panel certificates modulo 79. -/
noncomputable def e79x3687 : Entry := ⟨((-990,-510,405),(315,270,1110),(-570,1035,-90)),0,0,46⟩
/-- Rotation entry 3688 in the panel certificates modulo 79. -/
noncomputable def e79x3688 : Entry := ⟨((-990,405,510),(-315,-1110,270),(570,90,1035)),0,0,47⟩
/-- Rotation entry 3689 in the panel certificates modulo 79. -/
noncomputable def e79x3689 : Entry := ⟨((-1110,405,-90),(270,510,-1035),(-315,-990,-570)),0,0,48⟩
/-- Rotation entry 3690 in the panel certificates modulo 79. -/
noncomputable def e79x3690 : Entry := ⟨((-315,1050,450),(1050,450,-315),(-450,315,-1050)),0,0,49⟩
/-- Rotation entry 3691 in the panel certificates modulo 79. -/
noncomputable def e79x3691 : Entry := ⟨((315,1050,450),(450,315,-1050),(-1050,450,-315)),0,0,52⟩
/-- Rotation entry 3692 in the panel certificates modulo 79. -/
noncomputable def e79x3692 : Entry := ⟨((-315,1050,-450),(450,-315,-1050),(-1050,-450,-315)),0,0,55⟩
/-- Rotation entry 3693 in the panel certificates modulo 79. -/
noncomputable def e79x3693 : Entry := ⟨((-1170,165,-90),(-90,-990,-645),(-165,-630,990)),0,0,58⟩
/-- Rotation entry 3694 in the panel certificates modulo 79. -/
noncomputable def e79x3694 : Entry := ⟨((-1170,90,165),(-165,-990,-630),(90,-645,990)),0,0,59⟩
/-- Rotation entry 3695 in the panel certificates modulo 79. -/
noncomputable def e79x3695 : Entry := ⟨((-165,990,630),(-90,-645,990),(1170,90,165)),0,0,62⟩
/-- Rotation entry 3696 in the panel certificates modulo 79. -/
noncomputable def e79x3696 : Entry := ⟨((-990,-90,645),(630,165,990),(-165,1170,-90)),0,0,65⟩
/-- Rotation entry 3697 in the panel certificates modulo 79. -/
noncomputable def e79x3697 : Entry := ⟨((-990,-630,165),(90,165,1170),(-645,990,-90)),0,0,69⟩
/-- Rotation entry 3698 in the panel certificates modulo 79. -/
noncomputable def e79x3698 : Entry := ⟨((-90,-165,1170),(645,-990,-90),(990,630,165)),0,0,71⟩
/-- Rotation entry 3699 in the panel certificates modulo 79. -/
noncomputable def e79x3699 : Entry := ⟨((90,-165,1170),(990,-630,-165),(645,990,90)),0,0,74⟩
/-- Rotation entry 3700 in the panel certificates modulo 79. -/
noncomputable def e79x3700 : Entry := ⟨((-90,165,1170),(645,990,-90),(-990,630,-165)),0,0,76⟩
/-- Rotation entry 3701 in the panel certificates modulo 79. -/
noncomputable def e79x3701 : Entry := ⟨((-700,940,175),(500,175,1060),(815,700,-500)),4,0,11⟩
/-- Rotation entry 3702 in the panel certificates modulo 79. -/
noncomputable def e79x3702 : Entry := ⟨((-40,1120,385),(980,-185,640),(665,340,-920)),4,0,14⟩
/-- Rotation entry 3703 in the panel certificates modulo 79. -/
noncomputable def e79x3703 : Entry := ⟨((-95,560,1040),(1040,-455,340),(-560,-940,455)),4,0,22⟩
/-- Rotation entry 3704 in the panel certificates modulo 79. -/
noncomputable def e79x3704 : Entry := ⟨((-95,1040,560),(1040,340,-455),(-560,455,-940)),4,0,25⟩
/-- Rotation entry 3705 in the panel certificates modulo 79. -/
noncomputable def e79x3705 : Entry := ⟨((-40,385,1120),(980,640,-185),(665,-920,340)),4,0,33⟩
/-- Rotation entry 3706 in the panel certificates modulo 79. -/
noncomputable def e79x3706 : Entry := ⟨((-935,680,260),(-580,-440,-935),(-440,-865,680)),4,0,37⟩
/-- Rotation entry 3707 in the panel certificates modulo 79. -/
noncomputable def e79x3707 : Entry := ⟨((-700,175,940),(500,1060,175),(815,-500,700)),4,0,40⟩
/-- Rotation entry 3708 in the panel certificates modulo 79. -/
noncomputable def e79x3708 : Entry := ⟨((-505,1060,160),(-860,-295,-760),(640,440,-895)),4,0,50⟩
/-- Rotation entry 3709 in the panel certificates modulo 79. -/
noncomputable def e79x3709 : Entry := ⟨((-505,160,1060),(-860,-760,-295),(640,-895,440)),4,0,54⟩
/-- Rotation entry 3710 in the panel certificates modulo 79. -/
noncomputable def e79x3710 : Entry := ⟨((185,340,1120),(640,920,-385),(-980,665,-40)),4,0,64⟩
/-- Rotation entry 3711 in the panel certificates modulo 79. -/
noncomputable def e79x3711 : Entry := ⟨((-1025,560,200),(-560,-775,-700),(-200,-700,935)),4,0,68⟩
/-- Rotation entry 3712 in the panel certificates modulo 79. -/
noncomputable def e79x3712 : Entry := ⟨((-774,165,882),(693,-630,726),(-570,-990,-315)),0,3,19⟩
/-- Rotation entry 3713 in the panel certificates modulo 79. -/
noncomputable def e79x3713 : Entry := ⟨((270,1110,315),(213,270,-1134),(-1134,315,-138)),0,3,30⟩
/-- Rotation entry 3714 in the panel certificates modulo 79. -/
noncomputable def e79x3714 : Entry := ⟨((570,315,990),(882,450,-651),(-549,1050,-18)),0,3,32⟩
/-- Rotation entry 3715 in the panel certificates modulo 79. -/
noncomputable def e79x3715 : Entry := ⟨((-990,90,645),(-603,-570,-846),(-246,1035,-522)),0,3,57⟩
/-- Rotation entry 3716 in the panel certificates modulo 79. -/
noncomputable def e79x3716 : Entry := ⟨((-90,990,645),(834,-405,738),(837,510,-666)),0,3,63⟩
/-- Rotation entry 3717 in the panel certificates modulo 79. -/
noncomputable def e79x3717 : Entry := ⟨((-726,315,-882),(630,990,-165),(-693,570,774)),0,3,66⟩
/-- Rotation entry 3718 in the panel certificates modulo 79. -/
noncomputable def e79x3718 : Entry := ⟨((-186,-405,1098),(27,1110,414),(-1170,90,-165)),0,3,78⟩
/-- Rotation entry 3719 in the panel certificates modulo 79. -/
noncomputable def e79x3719 : Entry := ⟨((270,315,1110),(213,-1134,270),(-1134,-138,315)),0,4,17⟩
/-- Rotation entry 3720 in the panel certificates modulo 79. -/
noncomputable def e79x3720 : Entry := ⟨((570,990,315),(882,-651,450),(-549,-18,1050)),0,4,19⟩
/-- Rotation entry 3721 in the panel certificates modulo 79. -/
noncomputable def e79x3721 : Entry := ⟨((-774,882,165),(693,726,-630),(-570,-315,-990)),0,4,32⟩
/-- Rotation entry 3722 in the panel certificates modulo 79. -/
noncomputable def e79x3722 : Entry := ⟨((-726,-882,315),(630,-165,990),(-693,774,570)),0,4,57⟩
/-- Rotation entry 3723 in the panel certificates modulo 79. -/
noncomputable def e79x3723 : Entry := ⟨((-186,1098,-405),(27,414,1110),(-1170,-165,90)),0,4,63⟩
/-- Rotation entry 3724 in the panel certificates modulo 79. -/
noncomputable def e79x3724 : Entry := ⟨((-990,645,90),(-603,-846,-570),(-246,-522,1035)),0,4,66⟩
/-- Rotation entry 3725 in the panel certificates modulo 79. -/
noncomputable def e79x3725 : Entry := ⟨((-90,645,990),(834,738,-405),(837,-666,510)),0,4,78⟩
/-- Rotation entry 3726 in the panel certificates modulo 79. -/
noncomputable def e79x3726 : Entry := ⟨((-948,0,-711),(711,0,-948),(0,-1185,0)),0,3,0⟩
/-- Rotation entry 3727 in the panel certificates modulo 79. -/
noncomputable def e79x3727 : Entry := ⟨((-790,158,869),(-395,-1106,-158),(790,-395,790)),1,5,0⟩
/-- Rotation entry 3728 in the panel certificates modulo 79. -/
noncomputable def e79x3728 : Entry := ⟨((-790,869,158),(-395,-158,-1106),(790,790,-395)),1,6,0⟩
/-- Rotation entry 3729 in the panel certificates modulo 79. -/
noncomputable def e79x3729 : Entry := ⟨((-395,1106,158),(790,395,-790),(-790,-158,-869)),4,5,0⟩
/-- Rotation entry 3730 in the panel certificates modulo 79. -/
noncomputable def e79x3730 : Entry := ⟨((-395,158,1106),(790,-790,395),(-790,-869,-158)),4,6,0⟩
/-- Rotation entry 3731 in the panel certificates modulo 79. -/
noncomputable def e79x3731 : Entry := ⟨((315,990,-570),(-270,-510,-1035),(-1110,405,90)),0,0,2⟩
/-- Rotation entry 3732 in the panel certificates modulo 79. -/
noncomputable def e79x3732 : Entry := ⟨((-990,510,405),(-315,270,-1110),(-570,-1035,-90)),0,0,5⟩
/-- Rotation entry 3733 in the panel certificates modulo 79. -/
noncomputable def e79x3733 : Entry := ⟨((-405,990,-510),(1110,315,-270),(-90,-570,-1035)),0,0,10⟩
/-- Rotation entry 3734 in the panel certificates modulo 79. -/
noncomputable def e79x3734 : Entry := ⟨((-990,570,-315),(510,1035,270),(405,90,-1110)),0,0,13⟩
/-- Rotation entry 3735 in the panel certificates modulo 79. -/
noncomputable def e79x3735 : Entry := ⟨((-1110,315,-270),(-405,-990,510),(90,-570,-1035)),0,0,15⟩
/-- Rotation entry 3736 in the panel certificates modulo 79. -/
noncomputable def e79x3736 : Entry := ⟨((510,990,-405),(-270,-315,-1110),(-1035,570,90)),0,0,17⟩
/-- Rotation entry 3737 in the panel certificates modulo 79. -/
noncomputable def e79x3737 : Entry := ⟨((-510,405,990),(270,1110,-315),(-1035,90,-570)),0,0,20⟩
/-- Rotation entry 3738 in the panel certificates modulo 79. -/
noncomputable def e79x3738 : Entry := ⟨((-1110,315,270),(90,-570,1035),(405,990,510)),0,0,33⟩
/-- Rotation entry 3739 in the panel certificates modulo 79. -/
noncomputable def e79x3739 : Entry := ⟨((-405,510,-990),(-1110,-270,315),(-90,1035,570)),0,0,37⟩
/-- Rotation entry 3740 in the panel certificates modulo 79. -/
noncomputable def e79x3740 : Entry := ⟨((-1050,315,450),(315,-450,1050),(450,1050,315)),0,0,50⟩
/-- Rotation entry 3741 in the panel certificates modulo 79. -/
noncomputable def e79x3741 : Entry := ⟨((-1050,-315,-450),(-315,-450,1050),(-450,1050,315)),0,0,51⟩
/-- Rotation entry 3742 in the panel certificates modulo 79. -/
noncomputable def e79x3742 : Entry := ⟨((-1050,450,315),(-315,-1050,450),(450,315,1050)),0,0,54⟩
/-- Rotation entry 3743 in the panel certificates modulo 79. -/
noncomputable def e79x3743 : Entry := ⟨((-165,1170,90),(990,90,645),(630,165,-990)),0,0,64⟩
/-- Rotation entry 3744 in the panel certificates modulo 79. -/
noncomputable def e79x3744 : Entry := ⟨((630,990,-165),(-165,-90,-1170),(-990,645,90)),0,0,66⟩
/-- Rotation entry 3745 in the panel certificates modulo 79. -/
noncomputable def e79x3745 : Entry := ⟨((-990,165,-630),(645,90,-990),(-90,-1170,-165)),0,0,75⟩
/-- Rotation entry 3746 in the panel certificates modulo 79. -/
noncomputable def e79x3746 : Entry := ⟨((-1170,90,-165),(165,990,-630),(90,-645,-990)),0,0,78⟩
/-- Rotation entry 3747 in the panel certificates modulo 79. -/
noncomputable def e79x3747 : Entry := ⟨((-1145,-160,260),(160,545,1040),(-260,1040,-505)),4,0,1⟩
/-- Rotation entry 3748 in the panel certificates modulo 79. -/
noncomputable def e79x3748 : Entry := ⟨((-280,760,865),(-940,-665,280),(665,-620,760)),4,0,32⟩
/-- Rotation entry 3749 in the panel certificates modulo 79. -/
noncomputable def e79x3749 : Entry := ⟨((-340,820,-785),(-20,815,860),(-1135,-260,220)),4,0,60⟩
/-- Rotation entry 3750 in the panel certificates modulo 79. -/
noncomputable def e79x3750 : Entry := ⟨((-160,760,895),(1060,-295,440),(-505,-860,640)),4,0,71⟩
/-- Rotation entry 3751 in the panel certificates modulo 79. -/
noncomputable def e79x3751 : Entry := ⟨((-882,651,-450),(570,990,315),(549,18,-1050)),0,4,19⟩
/-- Rotation entry 3752 in the panel certificates modulo 79. -/
noncomputable def e79x3752 : Entry := ⟨((645,990,90),(522,-246,-1035),(-846,603,-570)),0,4,74⟩
/-- Rotation entry 3753 in the panel certificates modulo 79. -/
noncomputable def e79x3753 : Entry := ⟨((-1106,158,-395),(158,-869,-790),(-395,-790,790)),3,4,0⟩
/-- Rotation entry 3754 in the panel certificates modulo 79. -/
noncomputable def e79x3754 : Entry := ⟨((-270,510,1035),(-315,990,-570),(-1110,-405,-90)),0,0,7⟩
/-- Rotation entry 3755 in the panel certificates modulo 79. -/
noncomputable def e79x3755 : Entry := ⟨((-90,1110,-405),(1035,270,510),(570,-315,-990)),0,0,25⟩
/-- Rotation entry 3756 in the panel certificates modulo 79. -/
noncomputable def e79x3756 : Entry := ⟨((-1035,570,-90),(510,990,405),(270,315,-1110)),0,0,31⟩
/-- Rotation entry 3757 in the panel certificates modulo 79. -/
noncomputable def e79x3757 : Entry := ⟨((-450,1050,-315),(1050,315,-450),(-315,-450,-1050)),0,0,53⟩
/-- Rotation entry 3758 in the panel certificates modulo 79. -/
noncomputable def e79x3758 : Entry := ⟨((-940,-665,280),(-280,760,865),(-665,620,-760)),4,0,32⟩
/-- Rotation entry 3759 in the panel certificates modulo 79. -/
noncomputable def e79x3759 : Entry := ⟨((-1134,-213,270),(315,-270,1110),(-138,1134,315)),0,4,5⟩
/-- Rotation entry 3760 in the panel certificates modulo 79. -/
noncomputable def e79x3760 : Entry := ⟨((-186,-27,1170),(405,1110,90),(-1098,414,-165)),0,4,16⟩
/-- Rotation entry 3761 in the panel certificates modulo 79. -/
noncomputable def e79x3761 : Entry := ⟨((-510,405,-990),(666,-738,-645),(-837,-834,90)),0,4,30⟩
/-- Rotation entry 3762 in the panel certificates modulo 79. -/
noncomputable def e79x3762 : Entry := ⟨((-378,1029,-450),(-171,-522,-1050),(1110,270,-315)),0,4,37⟩
/-- Rotation entry 3763 in the panel certificates modulo 79. -/
noncomputable def e79x3763 : Entry := ⟨((-405,990,510),(594,-267,990),(942,594,-405)),0,4,40⟩
/-- Rotation entry 3764 in the panel certificates modulo 79. -/
noncomputable def e79x3764 : Entry := ⟨((-846,603,-570),(522,-246,-1035),(645,990,90)),0,4,74⟩
/-- Rotation entry 3765 in the panel certificates modulo 79. -/
noncomputable def e79x3765 : Entry := ⟨((-260,680,935),(1156,167,200),(-17,956,-700)),4,4,4⟩
/-- Rotation entry 3766 in the panel certificates modulo 79. -/
noncomputable def e79x3766 : Entry := ⟨((0,0,-1185),(-948,-711,0),(-711,948,0)),0,4,0⟩
/-- Rotation entry 3767 in the panel certificates modulo 79. -/
noncomputable def e79x3767 : Entry := ⟨((-405,1110,90),(-510,-270,1035),(990,315,570)),0,0,9⟩
/-- Rotation entry 3768 in the panel certificates modulo 79. -/
noncomputable def e79x3768 : Entry := ⟨((-165,90,-1170),(-990,-645,90),(-630,990,165)),0,0,61⟩
/-- Rotation entry 3769 in the panel certificates modulo 79. -/
noncomputable def e79x3769 : Entry := ⟨((500,1060,175),(-700,175,940),(-815,500,-700)),4,0,40⟩
/-- Rotation entry 3770 in the panel certificates modulo 79. -/
noncomputable def e79x3770 : Entry := ⟨((-500,-175,-1060),(815,700,-500),(-700,940,175)),4,0,11⟩
/-- Rotation entry 3771 in the panel certificates modulo 79. -/
noncomputable def e79x3771 : Entry := ⟨((-570,-315,-990),(693,726,-630),(-774,882,165)),0,4,32⟩
/-- Rotation entry 3772 in the panel certificates modulo 79. -/
noncomputable def e79x3772 : Entry := ⟨((-1110,-270,315),(-405,510,-990),(90,-1035,-570)),0,0,37⟩
/-- Rotation entry 3773 in the panel certificates modulo 79. -/
noncomputable def e79x3773 : Entry := ⟨((-90,-570,1035),(405,-990,-510),(1110,315,270)),0,0,40⟩
/-- Rotation entry 3774 in the panel certificates modulo 79. -/
noncomputable def e79x3774 : Entry := ⟨((-990,-645,90),(-165,90,-1170),(630,-990,-165)),0,0,61⟩
/-- Rotation entry 3775 in the panel certificates modulo 79. -/
noncomputable def e79x3775 : Entry := ⟨((-90,-645,990),(-165,990,630),(-1170,-90,-165)),0,0,62⟩
/-- Rotation entry 3776 in the panel certificates modulo 79. -/
noncomputable def e79x3776 : Entry := ⟨((-1145,260,-160),(160,1040,545),(-260,-505,1040)),4,0,46⟩
/-- Rotation entry 3777 in the panel certificates modulo 79. -/
noncomputable def e79x3777 : Entry := ⟨((-340,-785,820),(-20,860,815),(-1135,220,-260)),4,0,65⟩
/-- Rotation entry 3778 in the panel certificates modulo 79. -/
noncomputable def e79x3778 : Entry := ⟨((-160,895,760),(1060,440,-295),(-505,640,-860)),4,0,73⟩
/-- Rotation entry 3779 in the panel certificates modulo 79. -/
noncomputable def e79x3779 : Entry := ⟨((645,90,990),(522,-1035,-246),(-846,-570,603)),0,3,72⟩
/-- Rotation entry 3780 in the panel certificates modulo 79. -/
noncomputable def e79x3780 : Entry := ⟨((-1106,-395,158),(158,-790,-869),(-395,790,-790)),2,3,0⟩
/-- Rotation entry 3781 in the panel certificates modulo 79. -/
noncomputable def e79x3781 : Entry := ⟨((270,-1035,510),(315,570,990),(-1110,-90,405)),0,0,3⟩
/-- Rotation entry 3782 in the panel certificates modulo 79. -/
noncomputable def e79x3782 : Entry := ⟨((-940,280,-665),(-280,865,760),(-665,-760,620)),4,0,19⟩
/-- Rotation entry 3783 in the panel certificates modulo 79. -/
noncomputable def e79x3783 : Entry := ⟨((-378,-450,1029),(-171,-1050,-522),(1110,-315,270)),0,3,15⟩
/-- Rotation entry 3784 in the panel certificates modulo 79. -/
noncomputable def e79x3784 : Entry := ⟨((-510,-990,405),(666,-645,-738),(-837,90,-834)),0,3,17⟩
/-- Rotation entry 3785 in the panel certificates modulo 79. -/
noncomputable def e79x3785 : Entry := ⟨((-882,-450,651),(570,315,990),(549,-1050,18)),0,3,32⟩
/-- Rotation entry 3786 in the panel certificates modulo 79. -/
noncomputable def e79x3786 : Entry := ⟨((-1098,-165,414),(186,-1170,27),(405,90,1110)),0,3,35⟩
/-- Rotation entry 3787 in the panel certificates modulo 79. -/
noncomputable def e79x3787 : Entry := ⟨((-138,315,1134),(1134,-270,213),(315,1110,-270)),0,3,47⟩
/-- Rotation entry 3788 in the panel certificates modulo 79. -/
noncomputable def e79x3788 : Entry := ⟨((-846,-570,603),(522,-1035,-246),(645,90,990)),0,3,72⟩
/-- Rotation entry 3789 in the panel certificates modulo 79. -/
noncomputable def e79x3789 : Entry := ⟨((-260,935,680),(1156,200,167),(-17,-700,956)),4,3,42⟩
/-- Rotation entry 3790 in the panel certificates modulo 79. -/
noncomputable def e79x3790 : Entry := ⟨((500,175,1060),(-700,940,175),(-815,-700,500)),4,0,11⟩
/-- Rotation entry 3791 in the panel certificates modulo 79. -/
noncomputable def e79x3791 : Entry := ⟨((-790,-395,790),(-790,790,-395),(-395,-790,-790)),4,0,0⟩
/-- Rotation entry 3792 in the panel certificates modulo 79. -/
noncomputable def e79x3792 : Entry := ⟨((-869,-790,158),(790,-790,395),(-158,395,1106)),4,2,0⟩
/-- Rotation entry 3793 in the panel certificates modulo 79. -/
noncomputable def e79x3793 : Entry := ⟨((-1110,90,-405),(-315,570,990),(270,1035,-510)),0,0,6⟩
/-- Rotation entry 3794 in the panel certificates modulo 79. -/
noncomputable def e79x3794 : Entry := ⟨((-510,-270,1035),(-405,1110,90),(-990,-315,-570)),0,0,9⟩
/-- Rotation entry 3795 in the panel certificates modulo 79. -/
noncomputable def e79x3795 : Entry := ⟨((-405,-510,-990),(-90,-1035,570),(-1110,270,315)),0,0,14⟩
/-- Rotation entry 3796 in the panel certificates modulo 79. -/
noncomputable def e79x3796 : Entry := ⟨((-1110,315,-270),(-90,570,1035),(405,990,-510)),0,0,15⟩
/-- Rotation entry 3797 in the panel certificates modulo 79. -/
noncomputable def e79x3797 : Entry := ⟨((-270,315,1110),(-510,990,-405),(-1035,-570,-90)),0,0,24⟩
/-- Rotation entry 3798 in the panel certificates modulo 79. -/
noncomputable def e79x3798 : Entry := ⟨((-90,-405,-1110),(570,-990,315),(-1035,-510,270)),0,0,28⟩
/-- Rotation entry 3799 in the panel certificates modulo 79. -/
noncomputable def e79x3799 : Entry := ⟨((-570,-315,-990),(1035,-270,-510),(-90,-1110,405)),0,0,32⟩
/-- Rotation entry 3800 in the panel certificates modulo 79. -/
noncomputable def e79x3800 : Entry := ⟨((-1110,-270,315),(-90,1035,570),(405,-510,990)),0,0,37⟩
/-- Rotation entry 3801 in the panel certificates modulo 79. -/
noncomputable def e79x3801 : Entry := ⟨((-990,90,645),(165,1170,90),(-630,165,-990)),0,0,57⟩
/-- Rotation entry 3802 in the panel certificates modulo 79. -/
noncomputable def e79x3802 : Entry := ⟨((-990,-165,630),(-90,1170,165),(-645,90,-990)),0,0,70⟩
/-- Rotation entry 3803 in the panel certificates modulo 79. -/
noncomputable def e79x3803 : Entry := ⟨((-90,-645,-990),(165,-990,630),(-1170,-90,165)),0,0,79⟩
/-- Rotation entry 3804 in the panel certificates modulo 79. -/
noncomputable def e79x3804 : Entry := ⟨((-1170,-165,-90),(-90,990,-645),(165,-630,-990)),0,0,80⟩
/-- Rotation entry 3805 in the panel certificates modulo 79. -/
noncomputable def e79x3805 : Entry := ⟨((-620,760,-665),(665,-280,-940),(-760,-865,-280)),1,0,2⟩
/-- Rotation entry 3806 in the panel certificates modulo 79. -/
noncomputable def e79x3806 : Entry := ⟨((-1145,160,-260),(260,1040,-505),(160,-545,-1040)),1,0,8⟩
/-- Rotation entry 3807 in the panel certificates modulo 79. -/
noncomputable def e79x3807 : Entry := ⟨((-580,935,440),(935,260,680),(-440,-680,865)),1,0,10⟩
/-- Rotation entry 3808 in the panel certificates modulo 79. -/
noncomputable def e79x3808 : Entry := ⟨((-665,340,-920),(980,185,-640),(40,1120,385)),1,0,11⟩
/-- Rotation entry 3809 in the panel certificates modulo 79. -/
noncomputable def e79x3809 : Entry := ⟨((-1100,400,-185),(440,1025,-400),(25,-440,-1100)),1,0,23⟩
/-- Rotation entry 3810 in the panel certificates modulo 79. -/
noncomputable def e79x3810 : Entry := ⟨((-1100,-185,400),(440,-400,1025),(25,-1100,-440)),1,0,29⟩
/-- Rotation entry 3811 in the panel certificates modulo 79. -/
noncomputable def e79x3811 : Entry := ⟨((-1120,-40,-385),(-340,665,920),(185,980,-640)),1,0,30⟩
/-- Rotation entry 3812 in the panel certificates modulo 79. -/
noncomputable def e79x3812 : Entry := ⟨((-580,440,935),(935,680,260),(-440,865,-680)),1,0,36⟩
/-- Rotation entry 3813 in the panel certificates modulo 79. -/
noncomputable def e79x3813 : Entry := ⟨((-665,-920,340),(40,385,1120),(980,-640,185)),1,0,40⟩
/-- Rotation entry 3814 in the panel certificates modulo 79. -/
noncomputable def e79x3814 : Entry := ⟨((-1145,-260,160),(260,-505,1040),(160,-1040,-545)),1,0,43⟩
/-- Rotation entry 3815 in the panel certificates modulo 79. -/
noncomputable def e79x3815 : Entry := ⟨((-775,-700,560),(700,-935,-200),(-560,-200,-1025)),1,0,59⟩
/-- Rotation entry 3816 in the panel certificates modulo 79. -/
noncomputable def e79x3816 : Entry := ⟨((-860,640,505),(760,895,160),(295,-440,1060)),1,0,64⟩
/-- Rotation entry 3817 in the panel certificates modulo 79. -/
noncomputable def e79x3817 : Entry := ⟨((-860,505,640),(760,160,895),(295,1060,-440)),1,0,67⟩
/-- Rotation entry 3818 in the panel certificates modulo 79. -/
noncomputable def e79x3818 : Entry := ⟨((-700,560,-775),(200,1025,560),(935,200,-700)),1,0,71⟩
/-- Rotation entry 3819 in the panel certificates modulo 79. -/
noncomputable def e79x3819 : Entry := ⟨((-505,860,-640),(-160,-760,-895),(-1060,-295,440)),1,0,74⟩
/-- Rotation entry 3820 in the panel certificates modulo 79. -/
noncomputable def e79x3820 : Entry := ⟨((-775,560,-700),(700,-200,-935),(-560,-1025,-200)),1,0,77⟩
/-- Rotation entry 3821 in the panel certificates modulo 79. -/
noncomputable def e79x3821 : Entry := ⟨((-918,-699,270),(549,-918,-510),(510,-270,1035)),0,1,16⟩
/-- Rotation entry 3822 in the panel certificates modulo 79. -/
noncomputable def e79x3822 : Entry := ⟨((-549,18,-1050),(882,651,-450),(570,-990,-315)),0,1,22⟩
/-- Rotation entry 3823 in the panel certificates modulo 79. -/
noncomputable def e79x3823 : Entry := ⟨((-774,-882,-165),(570,-315,-990),(-693,726,-630)),0,1,25⟩
/-- Rotation entry 3824 in the panel certificates modulo 79. -/
noncomputable def e79x3824 : Entry := ⟨((-405,-90,-1110),(486,-1077,-90),(-1002,-486,405)),0,1,35⟩
/-- Rotation entry 3825 in the panel certificates modulo 79. -/
noncomputable def e79x3825 : Entry := ⟨((-882,549,570),(651,18,990),(450,1050,-315)),0,1,56⟩
/-- Rotation entry 3826 in the panel certificates modulo 79. -/
noncomputable def e79x3826 : Entry := ⟨((-774,-165,-882),(570,-990,-315),(-693,-630,726)),0,2,22⟩
/-- Rotation entry 3827 in the panel certificates modulo 79. -/
noncomputable def e79x3827 : Entry := ⟨((-549,-1050,18),(882,-450,651),(570,-315,-990)),0,2,25⟩
/-- Rotation entry 3828 in the panel certificates modulo 79. -/
noncomputable def e79x3828 : Entry := ⟨((-510,-1035,270),(-549,510,918),(-918,270,-699)),0,2,35⟩
/-- Rotation entry 3829 in the panel certificates modulo 79. -/
noncomputable def e79x3829 : Entry := ⟨((-450,315,-1050),(882,-570,-549),(-651,-990,-18)),0,2,49⟩
/-- Rotation entry 3830 in the panel certificates modulo 79. -/
noncomputable def e79x3830 : Entry := ⟨((-171,-1110,-378),(1050,-315,450),(-522,-270,1029)),0,2,56⟩
/-- Rotation entry 3831 in the panel certificates modulo 79. -/
noncomputable def e79x3831 : Entry := ⟨((-431,-308,1060),(-92,1144,295),(-1100,25,-440)),1,1,12⟩
/-- Rotation entry 3832 in the panel certificates modulo 79. -/
noncomputable def e79x3832 : Entry := ⟨((-769,680,-592),(808,865,-56),(-400,440,1025)),1,2,12⟩
/-- Rotation entry 3833 in the panel certificates modulo 79. -/
noncomputable def e79x3833 : Entry := ⟨((395,-790,-790),(790,-395,790),(-790,-790,395)),1,0,0⟩
/-- Rotation entry 3834 in the panel certificates modulo 79. -/
noncomputable def e79x3834 : Entry := ⟨((-570,90,-1035),(-315,1110,270),(990,405,-510)),0,0,8⟩
/-- Rotation entry 3835 in the panel certificates modulo 79. -/
noncomputable def e79x3835 : Entry := ⟨((-90,405,-1110),(1035,-510,-270),(-570,-990,-315)),0,0,19⟩
/-- Rotation entry 3836 in the panel certificates modulo 79. -/
noncomputable def e79x3836 : Entry := ⟨((-570,315,-990),(-90,1110,405),(1035,270,-510)),0,0,23⟩
/-- Rotation entry 3837 in the panel certificates modulo 79. -/
noncomputable def e79x3837 : Entry := ⟨((90,-405,-1110),(1035,-510,270),(-570,-990,315)),0,0,29⟩
/-- Rotation entry 3838 in the panel certificates modulo 79. -/
noncomputable def e79x3838 : Entry := ⟨((-315,-1110,270),(-990,405,510),(-570,-90,-1035)),0,0,47⟩
/-- Rotation entry 3839 in the panel certificates modulo 79. -/
noncomputable def e79x3839 : Entry := ⟨((165,90,-1170),(990,-645,90),(-630,-990,-165)),0,0,60⟩
/-- Rotation entry 3840 in the panel certificates modulo 79. -/
noncomputable def e79x3840 : Entry := ⟨((165,-90,-1170),(630,-990,165),(-990,-645,-90)),0,0,67⟩
/-- Rotation entry 3841 in the panel certificates modulo 79. -/
noncomputable def e79x3841 : Entry := ⟨((90,990,-645),(-165,-630,-990),(-1170,165,90)),0,0,77⟩
/-- Rotation entry 3842 in the panel certificates modulo 79. -/
noncomputable def e79x3842 : Entry := ⟨((-680,-260,-935),(-440,-935,580),(865,-680,-440)),1,0,24⟩
/-- Rotation entry 3843 in the panel certificates modulo 79. -/
noncomputable def e79x3843 : Entry := ⟨((185,980,-640),(-340,665,920),(-1120,-40,-385)),1,0,30⟩
/-- Rotation entry 3844 in the panel certificates modulo 79. -/
noncomputable def e79x3844 : Entry := ⟨((-185,400,-1100),(1100,440,-25),(-400,1025,440)),1,0,34⟩
/-- Rotation entry 3845 in the panel certificates modulo 79. -/
noncomputable def e79x3845 : Entry := ⟨((-295,860,-760),(1060,505,160),(440,-640,-895)),1,0,52⟩
/-- Rotation entry 3846 in the panel certificates modulo 79. -/
noncomputable def e79x3846 : Entry := ⟨((-315,-1050,450),(-1050,450,315),(-450,-315,-1050)),0,0,54⟩
/-- Rotation entry 3847 in the panel certificates modulo 79. -/
noncomputable def e79x3847 : Entry := ⟨((-940,-280,665),(-665,760,-620),(-280,-865,-760)),1,0,22⟩
/-- Rotation entry 3848 in the panel certificates modulo 79. -/
noncomputable def e79x3848 : Entry := ⟨((-1135,-220,260),(20,860,815),(-340,785,-820)),1,0,68⟩
/-- Rotation entry 3849 in the panel certificates modulo 79. -/
noncomputable def e79x3849 : Entry := ⟨((-1131,-90,342),(90,1035,570),(342,-570,981)),0,2,36⟩
/-- Rotation entry 3850 in the panel certificates modulo 79. -/
noncomputable def e79x3850 : Entry := ⟨((-450,-315,1050),(-378,1110,171),(-1029,-270,-522)),0,2,52⟩
/-- Rotation entry 3851 in the panel certificates modulo 79. -/
noncomputable def e79x3851 : Entry := ⟨((-1060,-505,-160),(28,304,-1145),(529,-1028,-260)),1,1,52⟩
/-- Rotation entry 3852 in the panel certificates modulo 79. -/
noncomputable def e79x3852 : Entry := ⟨((405,-510,-990),(90,-1035,570),(-1110,-270,-315)),0,0,11⟩
/-- Rotation entry 3853 in the panel certificates modulo 79. -/
noncomputable def e79x3853 : Entry := ⟨((-1035,-510,-270),(-570,990,315),(90,405,-1110)),0,0,22⟩
/-- Rotation entry 3854 in the panel certificates modulo 79. -/
noncomputable def e79x3854 : Entry := ⟨((-185,-1100,400),(1100,-25,440),(-400,440,1025)),1,0,12⟩
/-- Rotation entry 3855 in the panel certificates modulo 79. -/
noncomputable def e79x3855 : Entry := ⟨((185,-640,980),(-340,920,665),(-1120,-385,-40)),1,0,17⟩
/-- Rotation entry 3856 in the panel certificates modulo 79. -/
noncomputable def e79x3856 : Entry := ⟨((-680,-935,-260),(-440,580,-935),(865,-440,-680)),1,0,27⟩
/-- Rotation entry 3857 in the panel certificates modulo 79. -/
noncomputable def e79x3857 : Entry := ⟨((-295,-760,860),(1060,160,505),(440,-895,-640)),1,0,53⟩
/-- Rotation entry 3858 in the panel certificates modulo 79. -/
noncomputable def e79x3858 : Entry := ⟨((-18,-1050,-549),(990,-315,570),(-651,-450,882)),0,2,34⟩
/-- Rotation entry 3859 in the panel certificates modulo 79. -/
noncomputable def e79x3859 : Entry := ⟨((0,-1185,0),(1185,0,0),(0,0,1185)),0,0,0⟩
/-- Rotation entry 3860 in the panel certificates modulo 79. -/
noncomputable def e79x3860 : Entry := ⟨((-940,665,-280),(-665,-620,760),(-280,-760,-865)),1,0,25⟩
/-- Rotation entry 3861 in the panel certificates modulo 79. -/
noncomputable def e79x3861 : Entry := ⟨((-1131,342,-90),(90,570,1035),(342,981,-570)),0,1,10⟩
/-- Rotation entry 3862 in the panel certificates modulo 79. -/
noncomputable def e79x3862 : Entry := ⟨((-450,1050,-315),(-378,171,1110),(-1029,-522,-270)),0,1,53⟩
/-- Rotation entry 3863 in the panel certificates modulo 79. -/
noncomputable def e79x3863 : Entry := ⟨((-1060,-160,-505),(28,-1145,304),(529,-260,-1028)),1,2,53⟩
/-- Rotation entry 3864 in the panel certificates modulo 79. -/
noncomputable def e79x3864 : Entry := ⟨((0,948,711),(0,-711,948),(1185,0,0)),0,6,0⟩
/-- Rotation entry 3865 in the panel certificates modulo 79. -/
noncomputable def e79x3865 : Entry := ⟨((-395,790,790),(1106,158,395),(158,869,-790)),1,1,0⟩
/-- Rotation entry 3866 in the panel certificates modulo 79. -/
noncomputable def e79x3866 : Entry := ⟨((-510,990,-405),(-270,315,1110),(1035,570,90)),0,0,24⟩
/-- Rotation entry 3867 in the panel certificates modulo 79. -/
noncomputable def e79x3867 : Entry := ⟨((-1050,315,-450),(-450,-1050,315),(-315,450,1050)),0,0,56⟩
/-- Rotation entry 3868 in the panel certificates modulo 79. -/
noncomputable def e79x3868 : Entry := ⟨((-920,-665,340),(640,-980,-185),(-385,-40,-1120)),1,0,1⟩
/-- Rotation entry 3869 in the panel certificates modulo 79. -/
noncomputable def e79x3869 : Entry := ⟨((-500,700,-815),(1060,175,-500),(175,940,700)),1,0,4⟩
/-- Rotation entry 3870 in the panel certificates modulo 79. -/
noncomputable def e79x3870 : Entry := ⟨((-1025,-440,400),(-440,25,-1100),(-400,1100,185)),1,0,6⟩
/-- Rotation entry 3871 in the panel certificates modulo 79. -/
noncomputable def e79x3871 : Entry := ⟨((260,815,-820),(1135,-20,340),(-220,860,785)),1,0,16⟩
/-- Rotation entry 3872 in the panel certificates modulo 79. -/
noncomputable def e79x3872 : Entry := ⟨((-785,220,-860),(820,-260,-815),(340,1135,-20)),1,0,28⟩
/-- Rotation entry 3873 in the panel certificates modulo 79. -/
noncomputable def e79x3873 : Entry := ⟨((40,385,1120),(-665,-920,340),(-980,640,-185)),1,0,40⟩
/-- Rotation entry 3874 in the panel certificates modulo 79. -/
noncomputable def e79x3874 : Entry := ⟨((200,1025,560),(700,-560,775),(-935,-200,700)),1,0,71⟩
/-- Rotation entry 3875 in the panel certificates modulo 79. -/
noncomputable def e79x3875 : Entry := ⟨((340,1040,455),(455,-560,940),(-1040,95,560)),4,0,6⟩
/-- Rotation entry 3876 in the panel certificates modulo 79. -/
noncomputable def e79x3876 : Entry := ⟨((-640,505,-860),(895,-160,-760),(440,1060,295)),4,0,78⟩
/-- Rotation entry 3877 in the panel certificates modulo 79. -/
noncomputable def e79x3877 : Entry := ⟨((450,1029,378),(315,270,-1110),(-1050,522,-171)),0,6,4⟩
/-- Rotation entry 3878 in the panel certificates modulo 79. -/
noncomputable def e79x3878 : Entry := ⟨((-450,1029,378),(315,-270,1110),(-1050,-522,171)),0,6,5⟩
/-- Rotation entry 3879 in the panel certificates modulo 79. -/
noncomputable def e79x3879 : Entry := ⟨((-1035,-414,402),(510,-270,1035),(-270,1077,414)),0,6,16⟩
/-- Rotation entry 3880 in the panel certificates modulo 79. -/
noncomputable def e79x3880 : Entry := ⟨((-510,-549,-918),(-270,-918,699),(-1035,510,270)),0,6,19⟩
/-- Rotation entry 3881 in the panel certificates modulo 79. -/
noncomputable def e79x3881 : Entry := ⟨((-1035,-510,-270),(270,-918,699),(510,-549,-918)),0,6,22⟩
/-- Rotation entry 3882 in the panel certificates modulo 79. -/
noncomputable def e79x3882 : Entry := ⟨((-1035,-270,510),(-270,-699,-918),(-510,918,-549)),0,6,23⟩
/-- Rotation entry 3883 in the panel certificates modulo 79. -/
noncomputable def e79x3883 : Entry := ⟨((165,1098,-414),(1170,-186,-27),(-90,-405,-1110)),0,6,28⟩
/-- Rotation entry 3884 in the panel certificates modulo 79. -/
noncomputable def e79x3884 : Entry := ⟨((-510,405,-990),(405,-942,-594),(990,594,-267)),0,6,30⟩
/-- Rotation entry 3885 in the panel certificates modulo 79. -/
noncomputable def e79x3885 : Entry := ⟨((90,1110,-405),(1170,-27,186),(-165,414,1098)),0,6,32⟩
/-- Rotation entry 3886 in the panel certificates modulo 79. -/
noncomputable def e79x3886 : Entry := ⟨((-990,603,246),(-645,-846,-522),(-90,-570,1035)),0,6,40⟩
/-- Rotation entry 3887 in the panel certificates modulo 79. -/
noncomputable def e79x3887 : Entry := ⟨((90,165,-1170),(405,1098,186),(-1110,414,-27)),0,6,71⟩
/-- Rotation entry 3888 in the panel certificates modulo 79. -/
noncomputable def e79x3888 : Entry := ⟨((-90,1170,-165),(990,165,630),(645,-90,-990)),0,0,73⟩
/-- Rotation entry 3889 in the panel certificates modulo 79. -/
noncomputable def e79x3889 : Entry := ⟨((-200,560,1025),(-935,-700,200),(-700,775,-560)),4,0,72⟩
/-- Rotation entry 3890 in the panel certificates modulo 79. -/
noncomputable def e79x3890 : Entry := ⟨((-450,882,-651),(1050,549,18),(315,-570,-990)),0,6,6⟩
/-- Rotation entry 3891 in the panel certificates modulo 79. -/
noncomputable def e79x3891 : Entry := ⟨((0,-711,948),(0,948,711),(-1185,0,0)),0,6,0⟩
/-- Rotation entry 3892 in the panel certificates modulo 79. -/
noncomputable def e79x3892 : Entry := ⟨((0,1185,0),(948,0,-711),(-711,0,-948)),0,2,0⟩
/-- Rotation entry 3893 in the panel certificates modulo 79. -/
noncomputable def e79x3893 : Entry := ⟨((-665,-920,340),(980,-640,185),(40,385,1120)),1,0,40⟩
/-- Rotation entry 3894 in the panel certificates modulo 79. -/
noncomputable def e79x3894 : Entry := ⟨((-260,1105,340),(1105,340,-260),(-340,260,-1105)),1,0,56⟩
/-- Rotation entry 3895 in the panel certificates modulo 79. -/
noncomputable def e79x3895 : Entry := ⟨((-295,440,-1060),(-760,-895,-160),(-860,640,505)),1,0,64⟩
/-- Rotation entry 3896 in the panel certificates modulo 79. -/
noncomputable def e79x3896 : Entry := ⟨((-570,-1035,-90),(603,-246,-990),(846,-522,645)),0,1,5⟩
/-- Rotation entry 3897 in the panel certificates modulo 79. -/
noncomputable def e79x3897 : Entry := ⟨((-510,1035,270),(918,270,699),(549,510,-918)),0,2,12⟩
/-- Rotation entry 3898 in the panel certificates modulo 79. -/
noncomputable def e79x3898 : Entry := ⟨((-260,820,-815),(1135,340,-20),(-220,785,860)),1,0,35⟩
/-- Rotation entry 3899 in the panel certificates modulo 79. -/
noncomputable def e79x3899 : Entry := ⟨((-395,790,790),(1106,395,158),(158,-790,869)),1,2,0⟩
/-- Rotation entry 3900 in the panel certificates modulo 79. -/
noncomputable def e79x3900 : Entry := ⟨((-90,570,1035),(-1110,315,-270),(-405,-990,510)),0,0,15⟩
/-- Rotation entry 3901 in the panel certificates modulo 79. -/
noncomputable def e79x3901 : Entry := ⟨((-570,-1035,90),(315,-270,-1110),(990,-510,405)),0,0,43⟩
/-- Rotation entry 3902 in the panel certificates modulo 79. -/
noncomputable def e79x3902 : Entry := ⟨((40,1120,385),(-665,340,-920),(-980,-185,640)),1,0,11⟩
/-- Rotation entry 3903 in the panel certificates modulo 79. -/
noncomputable def e79x3903 : Entry := ⟨((-785,-860,220),(820,-815,-260),(340,-20,1135)),1,0,18⟩
/-- Rotation entry 3904 in the panel certificates modulo 79. -/
noncomputable def e79x3904 : Entry := ⟨((260,-820,815),(1135,340,-20),(-220,785,860)),1,0,35⟩
/-- Rotation entry 3905 in the panel certificates modulo 79. -/
noncomputable def e79x3905 : Entry := ⟨((-1025,400,-440),(-440,-1100,25),(-400,185,1100)),1,0,41⟩
/-- Rotation entry 3906 in the panel certificates modulo 79. -/
noncomputable def e79x3906 : Entry := ⟨((-500,-815,700),(1060,-500,175),(175,700,940)),1,0,42⟩
/-- Rotation entry 3907 in the panel certificates modulo 79. -/
noncomputable def e79x3907 : Entry := ⟨((-920,340,-665),(640,-185,-980),(-385,-1120,-40)),1,0,46⟩
/-- Rotation entry 3908 in the panel certificates modulo 79. -/
noncomputable def e79x3908 : Entry := ⟨((-760,-895,-160),(-295,440,-1060),(860,-640,-505)),1,0,64⟩
/-- Rotation entry 3909 in the panel certificates modulo 79. -/
noncomputable def e79x3909 : Entry := ⟨((340,455,1040),(455,940,-560),(-1040,560,95)),4,0,41⟩
/-- Rotation entry 3910 in the panel certificates modulo 79. -/
noncomputable def e79x3910 : Entry := ⟨((-640,-860,505),(895,-760,-160),(440,295,1060)),4,0,63⟩
/-- Rotation entry 3911 in the panel certificates modulo 79. -/
noncomputable def e79x3911 : Entry := ⟨((-990,246,603),(-645,-522,-846),(-90,1035,-570)),0,5,11⟩
/-- Rotation entry 3912 in the panel certificates modulo 79. -/
noncomputable def e79x3912 : Entry := ⟨((-510,-990,405),(405,-594,-942),(990,-267,594)),0,5,17⟩
/-- Rotation entry 3913 in the panel certificates modulo 79. -/
noncomputable def e79x3913 : Entry := ⟨((165,-414,1098),(1170,-27,-186),(90,1110,405)),0,5,18⟩
/-- Rotation entry 3914 in the panel certificates modulo 79. -/
noncomputable def e79x3914 : Entry := ⟨((90,-405,1110),(1170,186,-27),(-165,1098,414)),0,5,19⟩
/-- Rotation entry 3915 in the panel certificates modulo 79. -/
noncomputable def e79x3915 : Entry := ⟨((-1035,-270,-510),(270,699,-918),(510,-918,-549)),0,5,25⟩
/-- Rotation entry 3916 in the panel certificates modulo 79. -/
noncomputable def e79x3916 : Entry := ⟨((-1035,510,-270),(-270,-918,-699),(-510,-549,918)),0,5,29⟩
/-- Rotation entry 3917 in the panel certificates modulo 79. -/
noncomputable def e79x3917 : Entry := ⟨((450,378,1029),(315,-1110,270),(-1050,-171,522)),0,5,42⟩
/-- Rotation entry 3918 in the panel certificates modulo 79. -/
noncomputable def e79x3918 : Entry := ⟨((-405,186,1098),(-90,-1170,165),(1110,-27,414)),0,5,72⟩
/-- Rotation entry 3919 in the panel certificates modulo 79. -/
noncomputable def e79x3919 : Entry := ⟨((90,-990,-645),(165,-630,990),(-1170,-165,90)),0,0,63⟩
/-- Rotation entry 3920 in the panel certificates modulo 79. -/
noncomputable def e79x3920 : Entry := ⟨((-200,1025,560),(-935,200,-700),(-700,-560,775)),4,0,74⟩
/-- Rotation entry 3921 in the panel certificates modulo 79. -/
noncomputable def e79x3921 : Entry := ⟨((-450,-651,882),(1050,18,549),(315,-990,-570)),0,5,41⟩
/-- Rotation entry 3922 in the panel certificates modulo 79. -/
noncomputable def e79x3922 : Entry := ⟨((-90,-1170,165),(-405,186,1098),(-1110,27,-414)),0,5,72⟩
/-- Rotation entry 3923 in the panel certificates modulo 79. -/
noncomputable def e79x3923 : Entry := ⟨((-295,-1060,440),(-760,-160,-895),(-860,505,640)),1,0,67⟩
/-- Rotation entry 3924 in the panel certificates modulo 79. -/
noncomputable def e79x3924 : Entry := ⟨((-260,-815,820),(1135,-20,340),(-220,860,785)),1,0,16⟩
/-- Rotation entry 3925 in the panel certificates modulo 79. -/
noncomputable def e79x3925 : Entry := ⟨((-400,1025,440),(1100,440,-25),(-185,400,-1100)),1,0,34⟩
/-- Rotation entry 3926 in the panel certificates modulo 79. -/
noncomputable def e79x3926 : Entry := ⟨((-790,790,-395),(-790,-395,790),(395,790,790)),4,0,0⟩
/-- Rotation entry 3927 in the panel certificates modulo 79. -/
noncomputable def e79x3927 : Entry := ⟨((315,570,990),(270,-1035,510),(1110,90,-405)),0,0,3⟩
/-- Rotation entry 3928 in the panel certificates modulo 79. -/
noncomputable def e79x3928 : Entry := ⟨((-570,1035,90),(-990,-510,-405),(-315,-270,1110)),0,0,4⟩
/-- Rotation entry 3929 in the panel certificates modulo 79. -/
noncomputable def e79x3929 : Entry := ⟨((-315,570,990),(-1110,90,-405),(-270,-1035,510)),0,0,6⟩
/-- Rotation entry 3930 in the panel certificates modulo 79. -/
noncomputable def e79x3930 : Entry := ⟨((405,-90,1110),(510,-1035,-270),(990,570,-315)),0,0,12⟩
/-- Rotation entry 3931 in the panel certificates modulo 79. -/
noncomputable def e79x3931 : Entry := ⟨((510,-405,990),(1035,-90,-570),(270,1110,315)),0,0,30⟩
/-- Rotation entry 3932 in the panel certificates modulo 79. -/
noncomputable def e79x3932 : Entry := ⟨((405,90,1110),(990,-570,-315),(510,1035,-270)),0,0,35⟩
/-- Rotation entry 3933 in the panel certificates modulo 79. -/
noncomputable def e79x3933 : Entry := ⟨((510,270,1035),(-990,-315,570),(405,-1110,90)),0,0,39⟩
/-- Rotation entry 3934 in the panel certificates modulo 79. -/
noncomputable def e79x3934 : Entry := ⟨((315,270,1110),(-990,-510,405),(570,-1035,90)),0,0,46⟩
/-- Rotation entry 3935 in the panel certificates modulo 79. -/
noncomputable def e79x3935 : Entry := ⟨((270,510,-1035),(-1110,405,-90),(315,990,570)),0,0,48⟩
/-- Rotation entry 3936 in the panel certificates modulo 79. -/
noncomputable def e79x3936 : Entry := ⟨((990,-90,645),(630,-165,-990),(165,1170,-90)),0,0,68⟩
/-- Rotation entry 3937 in the panel certificates modulo 79. -/
noncomputable def e79x3937 : Entry := ⟨((90,165,1170),(-990,-630,165),(645,-990,90)),0,0,69⟩
/-- Rotation entry 3938 in the panel certificates modulo 79. -/
noncomputable def e79x3938 : Entry := ⟨((-90,1170,165),(-990,-165,630),(645,-90,990)),0,0,70⟩
/-- Rotation entry 3939 in the panel certificates modulo 79. -/
noncomputable def e79x3939 : Entry := ⟨((645,90,990),(990,-165,-630),(90,1170,-165)),0,0,72⟩
/-- Rotation entry 3940 in the panel certificates modulo 79. -/
noncomputable def e79x3940 : Entry := ⟨((-90,990,-645),(-1170,-165,-90),(-165,630,990)),0,0,80⟩
/-- Rotation entry 3941 in the panel certificates modulo 79. -/
noncomputable def e79x3941 : Entry := ⟨((-440,865,680),(-580,440,-935),(935,680,-260)),2,0,14⟩
/-- Rotation entry 3942 in the panel certificates modulo 79. -/
noncomputable def e79x3942 : Entry := ⟨((785,860,220),(-340,20,1135),(820,-815,260)),2,0,32⟩
/-- Rotation entry 3943 in the panel certificates modulo 79. -/
noncomputable def e79x3943 : Entry := ⟨((1025,440,400),(440,-25,-1100),(-400,1100,-185)),2,0,44⟩
/-- Rotation entry 3944 in the panel certificates modulo 79. -/
noncomputable def e79x3944 : Entry := ⟨((-440,895,-640),(1060,160,-505),(295,760,860)),2,0,51⟩
/-- Rotation entry 3945 in the panel certificates modulo 79. -/
noncomputable def e79x3945 : Entry := ⟨((1135,220,260),(340,-785,-820),(20,860,-815)),2,0,57⟩
/-- Rotation entry 3946 in the panel certificates modulo 79. -/
noncomputable def e79x3946 : Entry := ⟨((-200,700,935),(-1025,-560,200),(-560,775,-700)),2,0,64⟩
/-- Rotation entry 3947 in the panel certificates modulo 79. -/
noncomputable def e79x3947 : Entry := ⟨((340,1120,185),(-920,385,-640),(-665,40,980)),2,0,79⟩
/-- Rotation entry 3948 in the panel certificates modulo 79. -/
noncomputable def e79x3948 : Entry := ⟨((1077,486,90),(-90,405,-1110),(486,-1002,-405)),0,1,19⟩
/-- Rotation entry 3949 in the panel certificates modulo 79. -/
noncomputable def e79x3949 : Entry := ⟨((594,942,405),(267,-594,990),(-990,405,510)),0,1,47⟩
/-- Rotation entry 3950 in the panel certificates modulo 79. -/
noncomputable def e79x3950 : Entry := ⟨((-522,1029,-270),(-1050,-450,315),(171,378,1110)),0,1,49⟩
/-- Rotation entry 3951 in the panel certificates modulo 79. -/
noncomputable def e79x3951 : Entry := ⟨((1170,-165,90),(27,-414,-1110),(186,1098,-405)),0,1,58⟩
/-- Rotation entry 3952 in the panel certificates modulo 79. -/
noncomputable def e79x3952 : Entry := ⟨((78,1179,-90),(-171,-78,-1170),(-1170,90,165)),0,1,59⟩
/-- Rotation entry 3953 in the panel certificates modulo 79. -/
noncomputable def e79x3953 : Entry := ⟨((-774,693,570),(-882,-726,-315),(165,-630,990)),0,1,63⟩
/-- Rotation entry 3954 in the panel certificates modulo 79. -/
noncomputable def e79x3954 : Entry := ⟨((630,165,990),(-693,-774,570),(-726,882,315)),0,1,65⟩
/-- Rotation entry 3955 in the panel certificates modulo 79. -/
noncomputable def e79x3955 : Entry := ⟨((693,-630,726),(-774,165,882),(570,990,315)),0,3,19⟩
/-- Rotation entry 3956 in the panel certificates modulo 79. -/
noncomputable def e79x3956 : Entry := ⟨((-246,990,603),(-522,-645,846),(-1035,90,-570)),0,3,20⟩
/-- Rotation entry 3957 in the panel certificates modulo 79. -/
noncomputable def e79x3957 : Entry := ⟨((1110,315,270),(171,-1050,522),(-378,450,1029)),0,3,40⟩
/-- Rotation entry 3958 in the panel certificates modulo 79. -/
noncomputable def e79x3958 : Entry := ⟨((315,1110,-270),(-1134,270,-213),(138,-315,-1134)),0,3,47⟩
/-- Rotation entry 3959 in the panel certificates modulo 79. -/
noncomputable def e79x3959 : Entry := ⟨((-1029,270,522),(450,-315,1050),(378,1110,171)),0,3,49⟩
/-- Rotation entry 3960 in the panel certificates modulo 79. -/
noncomputable def e79x3960 : Entry := ⟨((171,1170,-78),(-1170,165,-90),(78,-90,-1179)),0,3,58⟩
/-- Rotation entry 3961 in the panel certificates modulo 79. -/
noncomputable def e79x3961 : Entry := ⟨((165,990,630),(-882,-315,726),(774,-570,693)),0,3,59⟩
/-- Rotation entry 3962 in the panel certificates modulo 79. -/
noncomputable def e79x3962 : Entry := ⟨((-90,990,645),(-834,405,-738),(837,510,-666)),0,3,63⟩
/-- Rotation entry 3963 in the panel certificates modulo 79. -/
noncomputable def e79x3963 : Entry := ⟨((837,834,90),(510,-405,-990),(-666,738,-645)),0,4,20⟩
/-- Rotation entry 3964 in the panel certificates modulo 79. -/
noncomputable def e79x3964 : Entry := ⟨((-342,1131,90),(-570,-90,-1035),(-981,-342,570)),0,4,47⟩
/-- Rotation entry 3965 in the panel certificates modulo 79. -/
noncomputable def e79x3965 : Entry := ⟨((834,738,405),(837,-666,-510),(90,-645,990)),0,4,59⟩
/-- Rotation entry 3966 in the panel certificates modulo 79. -/
noncomputable def e79x3966 : Entry := ⟨((27,414,1110),(-1170,-165,90),(186,-1098,405)),0,4,63⟩
/-- Rotation entry 3967 in the panel certificates modulo 79. -/
noncomputable def e79x3967 : Entry := ⟨((990,594,267),(405,-942,594),(510,-405,-990)),0,5,20⟩
/-- Rotation entry 3968 in the panel certificates modulo 79. -/
noncomputable def e79x3968 : Entry := ⟨((1110,315,270),(315,-138,-1134),(-270,1134,-213)),0,5,40⟩
/-- Rotation entry 3969 in the panel certificates modulo 79. -/
noncomputable def e79x3969 : Entry := ⟨((1110,171,378),(315,-1050,-450),(270,522,-1029)),0,5,49⟩
/-- Rotation entry 3970 in the panel certificates modulo 79. -/
noncomputable def e79x3970 : Entry := ⟨((-90,645,-990),(570,-846,-603),(1035,522,246)),0,5,59⟩
/-- Rotation entry 3971 in the panel certificates modulo 79. -/
noncomputable def e79x3971 : Entry := ⟨((1035,-246,522),(570,603,-846),(-90,990,645)),0,5,63⟩
/-- Rotation entry 3972 in the panel certificates modulo 79. -/
noncomputable def e79x3972 : Entry := ⟨((-209,388,1100),(580,-935,440),(1012,616,-25)),2,1,40⟩
/-- Rotation entry 3973 in the panel certificates modulo 79. -/
noncomputable def e79x3973 : Entry := ⟨((-4,1172,175),(-505,-160,1060),(-1072,71,-500)),2,4,49⟩
/-- Rotation entry 3974 in the panel certificates modulo 79. -/
noncomputable def e79x3974 : Entry := ⟨((505,508,944),(640,-980,185),(-860,-431,692)),2,5,47⟩
/-- Rotation entry 3975 in the panel certificates modulo 79. -/
noncomputable def e79x3975 : Entry := ⟨((-315,270,-1110),(-990,510,405),(570,1035,90)),0,0,5⟩
/-- Rotation entry 3976 in the panel certificates modulo 79. -/
noncomputable def e79x3976 : Entry := ⟨((510,1035,270),(-990,570,-315),(-405,-90,1110)),0,0,13⟩
/-- Rotation entry 3977 in the panel certificates modulo 79. -/
noncomputable def e79x3977 : Entry := ⟨((165,1170,90),(-990,90,645),(630,-165,990)),0,0,57⟩
/-- Rotation entry 3978 in the panel certificates modulo 79. -/
noncomputable def e79x3978 : Entry := ⟨((455,1040,340),(-940,560,-455),(-560,-95,1040)),2,0,12⟩
/-- Rotation entry 3979 in the panel certificates modulo 79. -/
noncomputable def e79x3979 : Entry := ⟨((-500,1060,-175),(-700,-175,940),(815,500,700)),2,0,15⟩
/-- Rotation entry 3980 in the panel certificates modulo 79. -/
noncomputable def e79x3980 : Entry := ⟨((1120,40,-385),(-185,-980,-640),(-340,665,-920)),2,0,20⟩
/-- Rotation entry 3981 in the panel certificates modulo 79. -/
noncomputable def e79x3981 : Entry := ⟨((-160,1145,-260),(545,-160,-1040),(-1040,-260,-505)),2,0,33⟩
/-- Rotation entry 3982 in the panel certificates modulo 79. -/
noncomputable def e79x3982 : Entry := ⟨((760,295,860),(-160,-1060,505),(-895,440,640)),2,0,52⟩
/-- Rotation entry 3983 in the panel certificates modulo 79. -/
noncomputable def e79x3983 : Entry := ⟨((860,815,-20),(-220,260,1135),(785,-820,340)),2,0,59⟩
/-- Rotation entry 3984 in the panel certificates modulo 79. -/
noncomputable def e79x3984 : Entry := ⟨((-700,560,775),(-200,-1025,560),(935,200,700)),2,0,69⟩
/-- Rotation entry 3985 in the panel certificates modulo 79. -/
noncomputable def e79x3985 : Entry := ⟨((-774,882,-165),(-693,-726,-630),(-570,-315,990)),0,4,18⟩
/-- Rotation entry 3986 in the panel certificates modulo 79. -/
noncomputable def e79x3986 : Entry := ⟨((-549,882,-570),(-18,-651,-990),(-1050,-450,315)),0,4,49⟩
/-- Rotation entry 3987 in the panel certificates modulo 79. -/
noncomputable def e79x3987 : Entry := ⟨((1170,-27,-186),(165,-414,1098),(90,1110,405)),0,5,18⟩
/-- Rotation entry 3988 in the panel certificates modulo 79. -/
noncomputable def e79x3988 : Entry := ⟨((510,666,-837),(-405,-738,-834),(990,-645,90)),0,5,60⟩
/-- Rotation entry 3989 in the panel certificates modulo 79. -/
noncomputable def e79x3989 : Entry := ⟨((665,980,40),(940,-623,-364),(-280,236,-1127)),2,5,63⟩
/-- Rotation entry 3990 in the panel certificates modulo 79. -/
noncomputable def e79x3990 : Entry := ⟨((-1040,340,455),(-95,-1040,560),(560,455,940)),2,0,18⟩
/-- Rotation entry 3991 in the panel certificates modulo 79. -/
noncomputable def e79x3991 : Entry := ⟨((-860,760,-295),(-640,-895,-440),(505,160,-1060)),2,0,49⟩
/-- Rotation entry 3992 in the panel certificates modulo 79. -/
noncomputable def e79x3992 : Entry := ⟨((-895,440,640),(-160,-1060,505),(760,295,860)),2,0,52⟩
/-- Rotation entry 3993 in the panel certificates modulo 79. -/
noncomputable def e79x3993 : Entry := ⟨((895,640,440),(-160,-505,1060),(-760,860,295)),2,0,56⟩
/-- Rotation entry 3994 in the panel certificates modulo 79. -/
noncomputable def e79x3994 : Entry := ⟨((-340,185,1120),(-665,-980,-40),(-920,640,-385)),2,0,63⟩
/-- Rotation entry 3995 in the panel certificates modulo 79. -/
noncomputable def e79x3995 : Entry := ⟨((165,774,882),(990,-570,315),(630,693,-726)),0,5,13⟩
/-- Rotation entry 3996 in the panel certificates modulo 79. -/
noncomputable def e79x3996 : Entry := ⟨((-440,400,1025),(-640,-991,112),(-895,512,-584)),2,5,19⟩
/-- Rotation entry 3997 in the panel certificates modulo 79. -/
noncomputable def e79x3997 : Entry := ⟨((-440,400,1025),(-1100,-185,-400),(25,-1100,440)),2,0,19⟩
/-- Rotation entry 3998 in the panel certificates modulo 79. -/
noncomputable def e79x3998 : Entry := ⟨((640,385,920),(-980,40,665),(185,-1120,340)),2,0,60⟩
/-- Rotation entry 3999 in the panel certificates modulo 79. -/
noncomputable def e79x3999 : Entry := ⟨((603,-570,846),(990,90,-645),(246,1035,522)),0,3,65⟩
/-- Rotation entry 4000 in the panel certificates modulo 79. -/
noncomputable def e79x4000 : Entry := ⟨((395,-790,790),(790,-395,-790),(790,790,395)),2,0,0⟩
/-- Rotation entry 4001 in the panel certificates modulo 79. -/
noncomputable def e79x4001 : Entry := ⟨((-315,990,-570),(-270,510,1035),(1110,405,90)),0,0,7⟩
/-- Rotation entry 4002 in the panel certificates modulo 79. -/
noncomputable def e79x4002 : Entry := ⟨((785,860,220),(-820,815,-260),(340,-20,-1135)),2,0,32⟩
/-- Rotation entry 4003 in the panel certificates modulo 79. -/
noncomputable def e79x4003 : Entry := ⟨((246,-522,1035),(-990,-645,-90),(-603,846,570)),0,1,67⟩
/-- Rotation entry 4004 in the panel certificates modulo 79. -/
noncomputable def e79x4004 : Entry := ⟨((942,594,-405),(594,-267,990),(-405,990,510)),0,4,40⟩
/-- Rotation entry 4005 in the panel certificates modulo 79. -/
noncomputable def e79x4005 : Entry := ⟨((-630,990,-165),(-462,-459,-990),(-891,-462,630)),0,4,67⟩
/-- Rotation entry 4006 in the panel certificates modulo 79. -/
noncomputable def e79x4006 : Entry := ⟨((-570,846,603),(-90,645,-990),(-1035,-522,-246)),0,5,59⟩
/-- Rotation entry 4007 in the panel certificates modulo 79. -/
noncomputable def e79x4007 : Entry := ⟨((869,158,790),(158,1106,-395),(-790,395,790)),2,4,0⟩
/-- Rotation entry 4008 in the panel certificates modulo 79. -/
noncomputable def e79x4008 : Entry := ⟨((-1025,400,440),(-400,185,-1100),(440,1100,25)),2,0,7⟩
/-- Rotation entry 4009 in the panel certificates modulo 79. -/
noncomputable def e79x4009 : Entry := ⟨((570,315,990),(-882,-450,651),(-549,1050,-18)),0,3,32⟩
/-- Rotation entry 4010 in the panel certificates modulo 79. -/
noncomputable def e79x4010 : Entry := ⟨((693,726,-630),(-774,882,165),(570,315,990)),0,4,32⟩
/-- Rotation entry 4011 in the panel certificates modulo 79. -/
noncomputable def e79x4011 : Entry := ⟨((-165,1170,-90),(1170,171,78),(90,-78,-1179)),0,5,65⟩
/-- Rotation entry 4012 in the panel certificates modulo 79. -/
noncomputable def e79x4012 : Entry := ⟨((-395,-158,1106),(-790,-790,-395),(790,-869,158)),2,5,0⟩
/-- Rotation entry 4013 in the panel certificates modulo 79. -/
noncomputable def e79x4013 : Entry := ⟨((165,990,-630),(-1170,90,-165),(-90,645,990)),0,0,78⟩
/-- Rotation entry 4014 in the panel certificates modulo 79. -/
noncomputable def e79x4014 : Entry := ⟨((-1105,260,340),(-260,340,-1105),(340,1105,260)),2,0,55⟩
/-- Rotation entry 4015 in the panel certificates modulo 79. -/
noncomputable def e79x4015 : Entry := ⟨((522,1050,-171),(270,-315,-1110),(1029,-450,378)),0,3,24⟩
/-- Rotation entry 4016 in the panel certificates modulo 79. -/
noncomputable def e79x4016 : Entry := ⟨((-165,90,1170),(1098,-405,186),(414,1110,-27)),0,3,67⟩
/-- Rotation entry 4017 in the panel certificates modulo 79. -/
noncomputable def e79x4017 : Entry := ⟨((158,395,1106),(-790,-790,395),(869,-790,158)),1,3,0⟩
/-- Rotation entry 4018 in the panel certificates modulo 79. -/
noncomputable def e79x4018 : Entry := ⟨((-790,395,-790),(-158,-1106,-395),(-869,-158,790)),1,4,0⟩
/-- Rotation entry 4019 in the panel certificates modulo 79. -/
noncomputable def e79x4019 : Entry := ⟨((1040,455,-340),(-95,-560,-1040),(-560,940,-455)),1,0,19⟩
/-- Rotation entry 4020 in the panel certificates modulo 79. -/
noncomputable def e79x4020 : Entry := ⟨((-340,665,920),(-1120,-40,-385),(-185,-980,640)),1,0,30⟩
/-- Rotation entry 4021 in the panel certificates modulo 79. -/
noncomputable def e79x4021 : Entry := ⟨((-640,920,-385),(185,-340,-1120),(980,665,-40)),1,0,57⟩
/-- Rotation entry 4022 in the panel certificates modulo 79. -/
noncomputable def e79x4022 : Entry := ⟨((-560,700,775),(-1025,-200,-560),(-200,-935,700)),1,0,60⟩
/-- Rotation entry 4023 in the panel certificates modulo 79. -/
noncomputable def e79x4023 : Entry := ⟨((-785,340,820),(-220,-1135,260),(-860,-20,-815)),1,0,63⟩
/-- Rotation entry 4024 in the panel certificates modulo 79. -/
noncomputable def e79x4024 : Entry := ⟨((-1135,-220,260),(-20,-860,-815),(-340,785,-820)),1,0,68⟩
/-- Rotation entry 4025 in the panel certificates modulo 79. -/
noncomputable def e79x4025 : Entry := ⟨((-385,920,-640),(40,-665,-980),(-1120,-340,185)),1,0,75⟩
/-- Rotation entry 4026 in the panel certificates modulo 79. -/
noncomputable def e79x4026 : Entry := ⟨((-549,510,-918),(-510,-1035,-270),(-918,270,699)),0,3,13⟩
/-- Rotation entry 4027 in the panel certificates modulo 79. -/
noncomputable def e79x4027 : Entry := ⟨((-342,570,981),(1131,90,342),(-90,-1035,570)),0,3,14⟩
/-- Rotation entry 4028 in the panel certificates modulo 79. -/
noncomputable def e79x4028 : Entry := ⟨((-263,400,1084),(1120,-185,340),(-284,-1100,337)),1,3,69⟩
/-- Rotation entry 4029 in the panel certificates modulo 79. -/
noncomputable def e79x4029 : Entry := ⟨((-603,990,-246),(846,645,522),(570,90,-1035)),0,3,1⟩
/-- Rotation entry 4030 in the panel certificates modulo 79. -/
noncomputable def e79x4030 : Entry := ⟨((-1131,-90,-342),(-342,570,981),(90,1035,-570)),0,3,14⟩
/-- Rotation entry 4031 in the panel certificates modulo 79. -/
noncomputable def e79x4031 : Entry := ⟨((-570,315,-990),(549,1050,18),(-882,450,651)),0,3,23⟩
/-- Rotation entry 4032 in the panel certificates modulo 79. -/
noncomputable def e79x4032 : Entry := ⟨((700,940,175),(-815,700,-500),(-500,175,1060)),1,0,14⟩
/-- Rotation entry 4033 in the panel certificates modulo 79. -/
noncomputable def e79x4033 : Entry := ⟨((440,1025,-400),(-1100,400,-185),(-25,440,1100)),1,0,23⟩
/-- Rotation entry 4034 in the panel certificates modulo 79. -/
noncomputable def e79x4034 : Entry := ⟨((-1135,260,-220),(-20,-815,-860),(-340,-820,785)),1,0,61⟩
/-- Rotation entry 4035 in the panel certificates modulo 79. -/
noncomputable def e79x4035 : Entry := ⟨((260,1040,-505),(-1145,160,-260),(-160,545,1040)),1,0,8⟩
/-- Rotation entry 4036 in the panel certificates modulo 79. -/
noncomputable def e79x4036 : Entry := ⟨((414,1035,-402),(270,-510,-1035),(-1077,270,-414)),0,3,7⟩
/-- Rotation entry 4037 in the panel certificates modulo 79. -/
noncomputable def e79x4037 : Entry := ⟨((522,1050,-171),(1029,-450,378),(270,-315,-1110)),0,3,24⟩
/-- Rotation entry 4038 in the panel certificates modulo 79. -/
noncomputable def e79x4038 : Entry := ⟨((260,1040,-505),(-160,545,1040),(-1145,160,-260)),1,0,8⟩
/-- Rotation entry 4039 in the panel certificates modulo 79. -/
noncomputable def e79x4039 : Entry := ⟨((158,790,-869),(-395,-790,-790),(-1106,395,158)),4,3,0⟩
/-- Rotation entry 4040 in the panel certificates modulo 79. -/
noncomputable def e79x4040 : Entry := ⟨((395,790,790),(158,-869,790),(1106,-158,-395)),4,4,0⟩
/-- Rotation entry 4041 in the panel certificates modulo 79. -/
noncomputable def e79x4041 : Entry := ⟨((-860,295,760),(-505,-1060,-160),(640,-440,895)),1,0,51⟩
/-- Rotation entry 4042 in the panel certificates modulo 79. -/
noncomputable def e79x4042 : Entry := ⟨((-918,270,699),(549,-510,918),(-510,-1035,-270)),0,3,13⟩
/-- Rotation entry 4043 in the panel certificates modulo 79. -/
noncomputable def e79x4043 : Entry := ⟨((-270,510,1035),(699,918,-270),(918,-549,510)),0,4,7⟩
/-- Rotation entry 4044 in the panel certificates modulo 79. -/
noncomputable def e79x4044 : Entry := ⟨((-18,549,1050),(-651,-882,450),(990,-570,315)),0,4,13⟩
/-- Rotation entry 4045 in the panel certificates modulo 79. -/
noncomputable def e79x4045 : Entry := ⟨((570,990,315),(-882,651,-450),(-549,-18,1050)),0,4,19⟩
/-- Rotation entry 4046 in the panel certificates modulo 79. -/
noncomputable def e79x4046 : Entry := ⟨((-462,891,630),(459,-462,990),(-990,-630,165)),0,4,69⟩
/-- Rotation entry 4047 in the panel certificates modulo 79. -/
noncomputable def e79x4047 : Entry := ⟨((-815,-260,820),(532,-1040,199),(676,505,832)),1,3,7⟩
/-- Rotation entry 4048 in the panel certificates modulo 79. -/
noncomputable def e79x4048 : Entry := ⟨((736,895,-248),(-545,160,-1040),(-752,760,511)),1,3,15⟩
/-- Rotation entry 4049 in the panel certificates modulo 79. -/
noncomputable def e79x4049 : Entry := ⟨((-383,-56,1120),(1120,40,385),(-56,1183,40)),1,4,30⟩
/-- Rotation entry 4050 in the panel certificates modulo 79. -/
noncomputable def e79x4050 : Entry := ⟨((-570,990,315),(-1035,-510,-270),(-90,-405,1110)),0,0,22⟩
/-- Rotation entry 4051 in the panel certificates modulo 79. -/
noncomputable def e79x4051 : Entry := ⟨((-315,-450,1050),(-1050,-315,-450),(450,-1050,-315)),0,0,51⟩
/-- Rotation entry 4052 in the panel certificates modulo 79. -/
noncomputable def e79x4052 : Entry := ⟨((990,165,630),(-90,1170,-165),(-645,90,990)),0,0,73⟩
/-- Rotation entry 4053 in the panel certificates modulo 79. -/
noncomputable def e79x4053 : Entry := ⟨((785,220,860),(-820,-260,815),(340,-1135,-20)),3,0,19⟩
/-- Rotation entry 4054 in the panel certificates modulo 79. -/
noncomputable def e79x4054 : Entry := ⟨((-440,680,865),(-580,-935,440),(935,-260,680)),3,0,33⟩
/-- Rotation entry 4055 in the panel certificates modulo 79. -/
noncomputable def e79x4055 : Entry := ⟨((-200,935,700),(-1025,200,-560),(-560,-700,775)),3,0,67⟩
/-- Rotation entry 4056 in the panel certificates modulo 79. -/
noncomputable def e79x4056 : Entry := ⟨((-522,-270,1029),(-1050,315,-450),(171,1110,378)),0,2,56⟩
/-- Rotation entry 4057 in the panel certificates modulo 79. -/
noncomputable def e79x4057 : Entry := ⟨((246,1035,-522),(-990,-90,-645),(-603,570,846)),0,2,64⟩
/-- Rotation entry 4058 in the panel certificates modulo 79. -/
noncomputable def e79x4058 : Entry := ⟨((1170,90,-165),(27,-1110,-414),(186,-405,1098)),0,2,79⟩
/-- Rotation entry 4059 in the panel certificates modulo 79. -/
noncomputable def e79x4059 : Entry := ⟨((942,-405,594),(594,990,-267),(-405,510,990)),0,3,11⟩
/-- Rotation entry 4060 in the panel certificates modulo 79. -/
noncomputable def e79x4060 : Entry := ⟨((834,405,738),(837,-510,-666),(90,990,-645)),0,3,77⟩
/-- Rotation entry 4061 in the panel certificates modulo 79. -/
noncomputable def e79x4061 : Entry := ⟨((-270,-213,1134),(-1110,-270,-315),(315,-1134,-138)),0,6,11⟩
/-- Rotation entry 4062 in the panel certificates modulo 79. -/
noncomputable def e79x4062 : Entry := ⟨((90,-78,1179),(1170,171,-78),(165,-1170,-90)),0,6,64⟩
/-- Rotation entry 4063 in the panel certificates modulo 79. -/
noncomputable def e79x4063 : Entry := ⟨((-570,603,846),(-90,-990,645),(-1035,-246,-522)),0,6,77⟩
/-- Rotation entry 4064 in the panel certificates modulo 79. -/
noncomputable def e79x4064 : Entry := ⟨((-4,175,1172),(-505,1060,-160),(-1072,-500,71)),3,3,56⟩
/-- Rotation entry 4065 in the panel certificates modulo 79. -/
noncomputable def e79x4065 : Entry := ⟨((-1025,440,400),(-400,-1100,185),(440,25,1100)),3,0,45⟩
/-- Rotation entry 4066 in the panel certificates modulo 79. -/
noncomputable def e79x4066 : Entry := ⟨((-1105,340,260),(-260,-1105,340),(340,260,1105)),3,0,51⟩
/-- Rotation entry 4067 in the panel certificates modulo 79. -/
noncomputable def e79x4067 : Entry := ⟨((522,-171,1050),(270,-1110,-315),(1029,378,-450)),0,4,27⟩
/-- Rotation entry 4068 in the panel certificates modulo 79. -/
noncomputable def e79x4068 : Entry := ⟨((90,-645,990),(837,-666,-510),(834,738,405)),0,4,59⟩
/-- Rotation entry 4069 in the panel certificates modulo 79. -/
noncomputable def e79x4069 : Entry := ⟨((-882,726,-315),(-774,-693,570),(165,630,990)),0,4,77⟩
/-- Rotation entry 4070 in the panel certificates modulo 79. -/
noncomputable def e79x4070 : Entry := ⟨((990,90,645),(-165,1170,90),(-630,-165,990)),0,0,64⟩
/-- Rotation entry 4071 in the panel certificates modulo 79. -/
noncomputable def e79x4071 : Entry := ⟨((-315,-570,990),(-1110,-90,-405),(270,-1035,-510)),0,0,45⟩
/-- Rotation entry 4072 in the panel certificates modulo 79. -/
noncomputable def e79x4072 : Entry := ⟨((1098,405,186),(-414,1110,27),(-165,-90,1170)),0,3,60⟩
/-- Rotation entry 4073 in the panel certificates modulo 79. -/
noncomputable def e79x4073 : Entry := ⟨((-165,-90,1170),(1170,78,171),(-90,1179,78)),0,6,60⟩
/-- Rotation entry 4074 in the panel certificates modulo 79. -/
noncomputable def e79x4074 : Entry := ⟨((1035,-522,246),(570,846,-603),(90,645,990)),0,6,79⟩
/-- Rotation entry 4075 in the panel certificates modulo 79. -/
noncomputable def e79x4075 : Entry := ⟨((1035,-510,270),(90,-405,-1110),(570,990,-315)),0,0,29⟩
/-- Rotation entry 4076 in the panel certificates modulo 79. -/
noncomputable def e79x4076 : Entry := ⟨((315,-450,1050),(-1050,315,450),(-450,-1050,-315)),0,0,50⟩
/-- Rotation entry 4077 in the panel certificates modulo 79. -/
noncomputable def e79x4077 : Entry := ⟨((785,220,860),(-340,1135,20),(820,260,-815)),3,0,19⟩
/-- Rotation entry 4078 in the panel certificates modulo 79. -/
noncomputable def e79x4078 : Entry := ⟨((594,405,942),(267,990,-594),(-990,510,405)),0,2,5⟩
/-- Rotation entry 4079 in the panel certificates modulo 79. -/
noncomputable def e79x4079 : Entry := ⟨((1077,90,486),(-90,-1110,405),(486,-405,-1002)),0,2,32⟩
/-- Rotation entry 4080 in the panel certificates modulo 79. -/
noncomputable def e79x4080 : Entry := ⟨((1050,-315,450),(-171,-1110,-378),(522,270,-1029)),0,2,56⟩
/-- Rotation entry 4081 in the panel certificates modulo 79. -/
noncomputable def e79x4081 : Entry := ⟨((630,990,165),(-693,570,-774),(-726,315,882)),0,2,60⟩
/-- Rotation entry 4082 in the panel certificates modulo 79. -/
noncomputable def e79x4082 : Entry := ⟨((315,-270,1110),(-1134,-213,270),(138,-1134,-315)),0,4,5⟩
/-- Rotation entry 4083 in the panel certificates modulo 79. -/
noncomputable def e79x4083 : Entry := ⟨((-246,603,990),(-522,846,-645),(-1035,-570,90)),0,4,26⟩
/-- Rotation entry 4084 in the panel certificates modulo 79. -/
noncomputable def e79x4084 : Entry := ⟨((-90,645,990),(-834,-738,405),(837,-666,510)),0,4,78⟩
/-- Rotation entry 4085 in the panel certificates modulo 79. -/
noncomputable def e79x4085 : Entry := ⟨((990,267,594),(405,594,-942),(510,-990,-405)),0,6,26⟩
/-- Rotation entry 4086 in the panel certificates modulo 79. -/
noncomputable def e79x4086 : Entry := ⟨((90,1110,-405),(-1170,27,-186),(-165,414,1098)),0,6,32⟩
/-- Rotation entry 4087 in the panel certificates modulo 79. -/
noncomputable def e79x4087 : Entry := ⟨((-90,-990,645),(570,-603,-846),(1035,246,522)),0,6,77⟩
/-- Rotation entry 4088 in the panel certificates modulo 79. -/
noncomputable def e79x4088 : Entry := ⟨((-209,1100,388),(580,440,-935),(1012,-25,616)),3,2,11⟩
/-- Rotation entry 4089 in the panel certificates modulo 79. -/
noncomputable def e79x4089 : Entry := ⟨((505,944,508),(640,185,-980),(-860,692,-431)),3,6,5⟩
/-- Rotation entry 4090 in the panel certificates modulo 79. -/
noncomputable def e79x4090 : Entry := ⟨((990,-405,510),(570,90,-1035),(315,1110,270)),0,0,1⟩
/-- Rotation entry 4091 in the panel certificates modulo 79. -/
noncomputable def e79x4091 : Entry := ⟨((90,-1035,570),(405,-510,-990),(1110,270,315)),0,0,11⟩
/-- Rotation entry 4092 in the panel certificates modulo 79. -/
noncomputable def e79x4092 : Entry := ⟨((90,-570,1035),(-1110,315,270),(-405,-990,-510)),0,0,33⟩
/-- Rotation entry 4093 in the panel certificates modulo 79. -/
noncomputable def e79x4093 : Entry := ⟨((990,-645,90),(165,90,-1170),(630,990,165)),0,0,60⟩
/-- Rotation entry 4094 in the panel certificates modulo 79. -/
noncomputable def e79x4094 : Entry := ⟨((260,-935,680),(680,-440,-865),(935,580,440)),3,0,8⟩
/-- Rotation entry 4095 in the panel certificates modulo 79. -/
noncomputable def e79x4095 : Entry := ⟨((185,400,1100),(-400,-1025,440),(-1100,440,25)),3,0,9⟩
/-- Rotation entry 4096 in the panel certificates modulo 79. -/
noncomputable def e79x4096 : Entry := ⟨((-160,-260,1145),(545,-1040,-160),(-1040,-505,-260)),3,0,14⟩
/-- Rotation entry 4097 in the panel certificates modulo 79. -/
noncomputable def e79x4097 : Entry := ⟨((1120,-385,40),(-185,-640,-980),(-340,-920,665)),3,0,26⟩
/-- Rotation entry 4098 in the panel certificates modulo 79. -/
noncomputable def e79x4098 : Entry := ⟨((455,340,1040),(-940,-455,560),(-560,1040,-95)),3,0,34⟩
/-- Rotation entry 4099 in the panel certificates modulo 79. -/
noncomputable def e79x4099 : Entry := ⟨((-500,-175,1060),(-700,940,-175),(815,700,500)),3,0,37⟩
/-- Rotation entry 4100 in the panel certificates modulo 79. -/
noncomputable def e79x4100 : Entry := ⟨((760,860,295),(-160,505,-1060),(-895,640,440)),3,0,53⟩
/-- Rotation entry 4101 in the panel certificates modulo 79. -/
noncomputable def e79x4101 : Entry := ⟨((-700,775,560),(-200,560,-1025),(935,700,200)),3,0,75⟩
/-- Rotation entry 4102 in the panel certificates modulo 79. -/
noncomputable def e79x4102 : Entry := ⟨((860,-20,815),(-220,1135,260),(785,340,-820)),3,0,77⟩
/-- Rotation entry 4103 in the panel certificates modulo 79. -/
noncomputable def e79x4103 : Entry := ⟨((-549,-570,882),(-18,-990,-651),(-1050,315,-450)),0,3,56⟩
/-- Rotation entry 4104 in the panel certificates modulo 79. -/
noncomputable def e79x4104 : Entry := ⟨((1170,-186,-27),(165,1098,-414),(90,405,1110)),0,6,28⟩
/-- Rotation entry 4105 in the panel certificates modulo 79. -/
noncomputable def e79x4105 : Entry := ⟨((510,-837,666),(-405,-834,-738),(990,90,-645)),0,6,65⟩
/-- Rotation entry 4106 in the panel certificates modulo 79. -/
noncomputable def e79x4106 : Entry := ⟨((665,40,980),(940,-364,-623),(-280,-1127,236)),3,6,78⟩
/-- Rotation entry 4107 in the panel certificates modulo 79. -/
noncomputable def e79x4107 : Entry := ⟨((-860,-295,760),(-640,-440,-895),(505,-1060,160)),3,0,56⟩
/-- Rotation entry 4108 in the panel certificates modulo 79. -/
noncomputable def e79x4108 : Entry := ⟨((640,920,385),(-980,665,40),(185,340,-1120)),3,0,65⟩
/-- Rotation entry 4109 in the panel certificates modulo 79. -/
noncomputable def e79x4109 : Entry := ⟨((-340,1120,185),(-665,-40,-980),(-920,-385,640)),3,0,78⟩
/-- Rotation entry 4110 in the panel certificates modulo 79. -/
noncomputable def e79x4110 : Entry := ⟨((-165,-90,1170),(1170,78,171),(90,-1179,-78)),0,6,60⟩
/-- Rotation entry 4111 in the panel certificates modulo 79. -/
noncomputable def e79x4111 : Entry := ⟨((651,-450,882),(990,315,-570),(-18,1050,549)),0,3,39⟩
/-- Rotation entry 4112 in the panel certificates modulo 79. -/
noncomputable def e79x4112 : Entry := ⟨((549,918,-510),(-918,699,270),(510,270,1035)),0,4,39⟩
/-- Rotation entry 4113 in the panel certificates modulo 79. -/
noncomputable def e79x4113 : Entry := ⟨((171,-78,1170),(78,-1179,-90),(-1170,-90,165)),0,4,79⟩
/-- Rotation entry 4114 in the panel certificates modulo 79. -/
noncomputable def e79x4114 : Entry := ⟨((165,882,774),(990,315,-570),(630,-726,693)),0,6,39⟩
/-- Rotation entry 4115 in the panel certificates modulo 79. -/
noncomputable def e79x4115 : Entry := ⟨((185,640,980),(1120,-385,40),(340,920,-665)),3,0,26⟩
/-- Rotation entry 4116 in the panel certificates modulo 79. -/
noncomputable def e79x4116 : Entry := ⟨((-1040,455,340),(-95,560,-1040),(560,940,455)),3,0,28⟩
/-- Rotation entry 4117 in the panel certificates modulo 79. -/
noncomputable def e79x4117 : Entry := ⟨((-895,640,440),(-160,505,-1060),(760,860,295)),3,0,53⟩
/-- Rotation entry 4118 in the panel certificates modulo 79. -/
noncomputable def e79x4118 : Entry := ⟨((-440,1025,400),(-640,112,-991),(-895,-584,512)),3,6,32⟩
/-- Rotation entry 4119 in the panel certificates modulo 79. -/
noncomputable def e79x4119 : Entry := ⟨((-790,-790,395),(-158,-395,-1106),(-869,790,-158)),1,3,0⟩
/-- Rotation entry 4120 in the panel certificates modulo 79. -/
noncomputable def e79x4120 : Entry := ⟨((-340,920,665),(-1120,-385,-40),(-185,640,-980)),1,0,17⟩
/-- Rotation entry 4121 in the panel certificates modulo 79. -/
noncomputable def e79x4121 : Entry := ⟨((440,-400,1025),(-1100,-185,400),(-25,1100,440)),1,0,29⟩
/-- Rotation entry 4122 in the panel certificates modulo 79. -/
noncomputable def e79x4122 : Entry := ⟨((-560,775,700),(-1025,-560,-200),(-200,700,-935)),1,0,65⟩
/-- Rotation entry 4123 in the panel certificates modulo 79. -/
noncomputable def e79x4123 : Entry := ⟨((-640,-385,920),(185,-1120,-340),(980,-40,665)),1,0,66⟩
/-- Rotation entry 4124 in the panel certificates modulo 79. -/
noncomputable def e79x4124 : Entry := ⟨((-785,820,340),(-220,260,-1135),(-860,-815,-20)),1,0,78⟩
/-- Rotation entry 4125 in the panel certificates modulo 79. -/
noncomputable def e79x4125 : Entry := ⟨((-549,-918,510),(-510,-270,-1035),(-918,699,270)),0,4,39⟩
/-- Rotation entry 4126 in the panel certificates modulo 79. -/
noncomputable def e79x4126 : Entry := ⟨((-603,-246,990),(846,522,645),(570,-1035,90)),0,4,46⟩
/-- Rotation entry 4127 in the panel certificates modulo 79. -/
noncomputable def e79x4127 : Entry := ⟨((1040,-340,455),(-95,-1040,-560),(-560,-455,940)),1,0,32⟩
/-- Rotation entry 4128 in the panel certificates modulo 79. -/
noncomputable def e79x4128 : Entry := ⟨((549,18,1050),(-570,-990,315),(882,-651,-450)),0,4,29⟩
/-- Rotation entry 4129 in the panel certificates modulo 79. -/
noncomputable def e79x4129 : Entry := ⟨((-342,981,570),(1131,342,90),(-90,570,-1035)),0,4,33⟩
/-- Rotation entry 4130 in the panel certificates modulo 79. -/
noncomputable def e79x4130 : Entry := ⟨((-263,1084,400),(1120,340,-185),(-284,337,-1100)),1,4,75⟩
/-- Rotation entry 4131 in the panel certificates modulo 79. -/
noncomputable def e79x4131 : Entry := ⟨((-882,651,450),(-549,-18,-1050),(570,990,-315)),0,4,29⟩
/-- Rotation entry 4132 in the panel certificates modulo 79. -/
noncomputable def e79x4132 : Entry := ⟨((-1131,-342,-90),(-342,981,570),(90,-570,1035)),0,4,33⟩
/-- Rotation entry 4133 in the panel certificates modulo 79. -/
noncomputable def e79x4133 : Entry := ⟨((-18,1050,549),(-651,450,-882),(990,315,-570)),0,3,39⟩
/-- Rotation entry 4134 in the panel certificates modulo 79. -/
noncomputable def e79x4134 : Entry := ⟨((-270,1035,510),(699,-270,918),(918,510,-549)),0,3,45⟩
/-- Rotation entry 4135 in the panel certificates modulo 79. -/
noncomputable def e79x4135 : Entry := ⟨((-462,630,891),(459,990,-462),(-990,165,-630)),0,3,75⟩
/-- Rotation entry 4136 in the panel certificates modulo 79. -/
noncomputable def e79x4136 : Entry := ⟨((-918,699,270),(549,918,-510),(-510,-270,-1035)),0,4,39⟩
/-- Rotation entry 4137 in the panel certificates modulo 79. -/
noncomputable def e79x4137 : Entry := ⟨((-383,1120,-56),(1120,385,40),(-56,40,1183)),1,3,17⟩
/-- Rotation entry 4138 in the panel certificates modulo 79. -/
noncomputable def e79x4138 : Entry := ⟨((736,-248,895),(-545,-1040,160),(-752,511,760)),1,4,37⟩
/-- Rotation entry 4139 in the panel certificates modulo 79. -/
noncomputable def e79x4139 : Entry := ⟨((-815,820,-260),(532,199,-1040),(676,832,505)),1,4,45⟩
/-- Rotation entry 4140 in the panel certificates modulo 79. -/
noncomputable def e79x4140 : Entry := ⟨((260,-505,1040),(-1145,-260,160),(-160,1040,545)),1,0,43⟩
/-- Rotation entry 4141 in the panel certificates modulo 79. -/
noncomputable def e79x4141 : Entry := ⟨((522,-171,1050),(1029,378,-450),(270,-1110,-315)),0,4,27⟩
/-- Rotation entry 4142 in the panel certificates modulo 79. -/
noncomputable def e79x4142 : Entry := ⟨((414,-402,1035),(270,-1035,-510),(-1077,-414,270)),0,4,45⟩
/-- Rotation entry 4143 in the panel certificates modulo 79. -/
noncomputable def e79x4143 : Entry := ⟨((260,-505,1040),(-160,1040,545),(-1145,-260,160)),1,0,43⟩
/-- Rotation entry 4144 in the panel certificates modulo 79. -/
noncomputable def e79x4144 : Entry := ⟨((395,790,790),(158,790,-869),(1106,-395,-158)),4,3,0⟩
/-- Rotation entry 4145 in the panel certificates modulo 79. -/
noncomputable def e79x4145 : Entry := ⟨((158,-869,790),(-395,-790,-790),(-1106,158,395)),4,4,0⟩
/-- Rotation entry 4146 in the panel certificates modulo 79. -/
noncomputable def e79x4146 : Entry := ⟨((1100,-25,440),(-185,-1100,400),(400,-440,-1025)),1,0,12⟩
/-- Rotation entry 4147 in the panel certificates modulo 79. -/
noncomputable def e79x4147 : Entry := ⟨((665,-760,620),(280,865,760),(940,280,-665)),1,0,22⟩
/-- Rotation entry 4148 in the panel certificates modulo 79. -/
noncomputable def e79x4148 : Entry := ⟨((665,620,-760),(280,760,865),(940,-665,280)),1,0,25⟩
/-- Rotation entry 4149 in the panel certificates modulo 79. -/
noncomputable def e79x4149 : Entry := ⟨((1100,440,-25),(-185,400,-1100),(400,-1025,-440)),1,0,34⟩
/-- Rotation entry 4150 in the panel certificates modulo 79. -/
noncomputable def e79x4150 : Entry := ⟨((1110,405,90),(-90,486,-1077),(405,-1002,-486)),0,5,7⟩
/-- Rotation entry 4151 in the panel certificates modulo 79. -/
noncomputable def e79x4151 : Entry := ⟨((450,-1029,378),(1050,522,171),(315,-270,-1110)),0,5,43⟩
/-- Rotation entry 4152 in the panel certificates modulo 79. -/
noncomputable def e79x4152 : Entry := ⟨((1170,171,78),(-165,1170,-90),(90,-78,-1179)),0,5,65⟩
/-- Rotation entry 4153 in the panel certificates modulo 79. -/
noncomputable def e79x4153 : Entry := ⟨((990,-459,-462),(-630,-462,-891),(165,990,-630)),0,5,78⟩
/-- Rotation entry 4154 in the panel certificates modulo 79. -/
noncomputable def e79x4154 : Entry := ⟨((1050,171,522),(450,378,-1029),(315,-1110,-270)),0,6,8⟩
/-- Rotation entry 4155 in the panel certificates modulo 79. -/
noncomputable def e79x4155 : Entry := ⟨((990,-462,-459),(-630,-891,-462),(165,-630,990)),0,6,63⟩
/-- Rotation entry 4156 in the panel certificates modulo 79. -/
noncomputable def e79x4156 : Entry := ⟨((948,0,-711),(0,1185,0),(711,0,948)),0,2,0⟩
/-- Rotation entry 4157 in the panel certificates modulo 79. -/
noncomputable def e79x4157 : Entry := ⟨((-405,-1110,90),(-990,315,-570),(510,-270,-1035)),0,0,34⟩
/-- Rotation entry 4158 in the panel certificates modulo 79. -/
noncomputable def e79x4158 : Entry := ⟨((-90,-990,-645),(-1170,165,-90),(165,630,-990)),0,0,58⟩
/-- Rotation entry 4159 in the panel certificates modulo 79. -/
noncomputable def e79x4159 : Entry := ⟨((990,-165,-630),(645,90,990),(-90,-1170,165)),0,0,72⟩
/-- Rotation entry 4160 in the panel certificates modulo 79. -/
noncomputable def e79x4160 : Entry := ⟨((440,-865,-680),(-935,-680,260),(-580,440,-935)),2,0,14⟩
/-- Rotation entry 4161 in the panel certificates modulo 79. -/
noncomputable def e79x4161 : Entry := ⟨((1100,-400,-185),(440,1025,400),(-25,440,-1100)),2,0,25⟩
/-- Rotation entry 4162 in the panel certificates modulo 79. -/
noncomputable def e79x4162 : Entry := ⟨((940,700,-175),(-175,500,1060),(700,-815,500)),2,0,27⟩
/-- Rotation entry 4163 in the panel certificates modulo 79. -/
noncomputable def e79x4163 : Entry := ⟨((545,-160,-1040),(-160,1145,-260),(1040,260,505)),2,0,33⟩
/-- Rotation entry 4164 in the panel certificates modulo 79. -/
noncomputable def e79x4164 : Entry := ⟨((980,185,640),(-40,-1120,385),(665,-340,-920)),2,0,37⟩
/-- Rotation entry 4165 in the panel certificates modulo 79. -/
noncomputable def e79x4165 : Entry := ⟨((455,-340,-1040),(-940,455,-560),(560,1040,-95)),2,0,39⟩
/-- Rotation entry 4166 in the panel certificates modulo 79. -/
noncomputable def e79x4166 : Entry := ⟨((680,-865,-440),(-935,-440,-580),(260,680,-935)),2,0,43⟩
/-- Rotation entry 4167 in the panel certificates modulo 79. -/
noncomputable def e79x4167 : Entry := ⟨((1040,95,-560),(-340,1040,-455),(455,560,940)),2,0,45⟩
/-- Rotation entry 4168 in the panel certificates modulo 79. -/
noncomputable def e79x4168 : Entry := ⟨((665,-280,940),(-760,-865,280),(620,-760,-665)),2,0,48⟩
/-- Rotation entry 4169 in the panel certificates modulo 79. -/
noncomputable def e79x4169 : Entry := ⟨((340,-260,-1105),(-260,1105,-340),(1105,340,260)),2,0,50⟩
/-- Rotation entry 4170 in the panel certificates modulo 79. -/
noncomputable def e79x4170 : Entry := ⟨((-295,-1060,-440),(-860,505,-640),(760,160,-895)),2,0,61⟩
/-- Rotation entry 4171 in the panel certificates modulo 79. -/
noncomputable def e79x4171 : Entry := ⟨((895,160,-760),(640,505,860),(-440,1060,-295)),2,0,62⟩
/-- Rotation entry 4172 in the panel certificates modulo 79. -/
noncomputable def e79x4172 : Entry := ⟨((920,-640,385),(-665,-980,-40),(340,-185,-1120)),2,0,63⟩
/-- Rotation entry 4173 in the panel certificates modulo 79. -/
noncomputable def e79x4173 : Entry := ⟨((1025,560,-200),(-200,700,935),(560,-775,700)),2,0,64⟩
/-- Rotation entry 4174 in the panel certificates modulo 79. -/
noncomputable def e79x4174 : Entry := ⟨((295,-440,-1060),(-860,640,-505),(760,895,-160)),2,0,65⟩
/-- Rotation entry 4175 in the panel certificates modulo 79. -/
noncomputable def e79x4175 : Entry := ⟨((935,-700,-200),(-700,-775,-560),(-200,-560,1025)),2,0,70⟩
/-- Rotation entry 4176 in the panel certificates modulo 79. -/
noncomputable def e79x4176 : Entry := ⟨((785,-340,820),(-220,-1135,-260),(860,20,-815)),2,0,80⟩
/-- Rotation entry 4177 in the panel certificates modulo 79. -/
noncomputable def e79x4177 : Entry := ⟨((455,-1040,-340),(560,-95,1040),(-940,-560,455)),3,0,13⟩
/-- Rotation entry 4178 in the panel certificates modulo 79. -/
noncomputable def e79x4178 : Entry := ⟨((545,-1040,-160),(-1040,-505,-260),(160,260,-1145)),3,0,14⟩
/-- Rotation entry 4179 in the panel certificates modulo 79. -/
noncomputable def e79x4179 : Entry := ⟨((1100,-185,-400),(440,400,1025),(-25,-1100,440)),3,0,22⟩
/-- Rotation entry 4180 in the panel certificates modulo 79. -/
noncomputable def e79x4180 : Entry := ⟨((940,-175,700),(-175,1060,500),(700,500,-815)),3,0,24⟩
/-- Rotation entry 4181 in the panel certificates modulo 79. -/
noncomputable def e79x4181 : Entry := ⟨((440,-680,-865),(-935,260,-680),(-580,-935,440)),3,0,33⟩
/-- Rotation entry 4182 in the panel certificates modulo 79. -/
noncomputable def e79x4182 : Entry := ⟨((295,-1060,-440),(-860,-505,640),(760,-160,895)),3,0,60⟩
/-- Rotation entry 4183 in the panel certificates modulo 79. -/
noncomputable def e79x4183 : Entry := ⟨((785,820,-340),(-220,-260,-1135),(860,-815,20)),3,0,62⟩
/-- Rotation entry 4184 in the panel certificates modulo 79. -/
noncomputable def e79x4184 : Entry := ⟨((1025,-200,560),(-200,935,700),(560,700,-775)),3,0,67⟩
/-- Rotation entry 4185 in the panel certificates modulo 79. -/
noncomputable def e79x4185 : Entry := ⟨((935,-200,-700),(-700,-560,-775),(-200,1025,-560)),3,0,76⟩
/-- Rotation entry 4186 in the panel certificates modulo 79. -/
noncomputable def e79x4186 : Entry := ⟨((920,385,-640),(-665,-40,-980),(340,-1120,-185)),3,0,78⟩
/-- Rotation entry 4187 in the panel certificates modulo 79. -/
noncomputable def e79x4187 : Entry := ⟨((895,-760,160),(640,860,505),(-440,-295,1060)),3,0,80⟩
/-- Rotation entry 4188 in the panel certificates modulo 79. -/
noncomputable def e79x4188 : Entry := ⟨((90,-834,-837),(-645,-738,666),(-990,405,-510)),0,5,1⟩
/-- Rotation entry 4189 in the panel certificates modulo 79. -/
noncomputable def e79x4189 : Entry := ⟨((-645,-666,-738),(-90,-837,834),(990,-510,-405)),0,5,5⟩
/-- Rotation entry 4190 in the panel certificates modulo 79. -/
noncomputable def e79x4190 : Entry := ⟨((-90,-834,-837),(-990,-405,510),(-645,738,-666)),0,5,8⟩
/-- Rotation entry 4191 in the panel certificates modulo 79. -/
noncomputable def e79x4191 : Entry := ⟨((90,-570,-1035),(-645,846,-522),(990,603,-246)),0,5,15⟩
/-- Rotation entry 4192 in the panel certificates modulo 79. -/
noncomputable def e79x4192 : Entry := ⟨((1170,186,-27),(90,-405,1110),(165,-1098,-414)),0,5,19⟩
/-- Rotation entry 4193 in the panel certificates modulo 79. -/
noncomputable def e79x4193 : Entry := ⟨((-270,-918,-699),(-1035,510,-270),(-510,-549,918)),0,5,29⟩
/-- Rotation entry 4194 in the panel certificates modulo 79. -/
noncomputable def e79x4194 : Entry := ⟨((1110,270,-315),(-315,1134,-138),(-270,-213,-1134)),0,5,37⟩
/-- Rotation entry 4195 in the panel certificates modulo 79. -/
noncomputable def e79x4195 : Entry := ⟨((450,-378,-1029),(-1050,171,-522),(-315,-1110,270)),0,5,47⟩
/-- Rotation entry 4196 in the panel certificates modulo 79. -/
noncomputable def e79x4196 : Entry := ⟨((1110,378,-171),(-270,1029,522),(315,-450,1050)),0,5,50⟩
/-- Rotation entry 4197 in the panel certificates modulo 79. -/
noncomputable def e79x4197 : Entry := ⟨((405,-738,-834),(-990,-645,90),(510,-666,837)),0,5,61⟩
/-- Rotation entry 4198 in the panel certificates modulo 79. -/
noncomputable def e79x4198 : Entry := ⟨((570,603,-846),(1035,-246,522),(90,-990,-645)),0,5,63⟩
/-- Rotation entry 4199 in the panel certificates modulo 79. -/
noncomputable def e79x4199 : Entry := ⟨((1170,-78,171),(90,1179,-78),(-165,90,1170)),0,5,67⟩
/-- Rotation entry 4200 in the panel certificates modulo 79. -/
noncomputable def e79x4200 : Entry := ⟨((990,165,-630),(315,882,726),(570,-774,693)),0,5,70⟩
/-- Rotation entry 4201 in the panel certificates modulo 79. -/
noncomputable def e79x4201 : Entry := ⟨((405,-1098,186),(-1110,-414,-27),(-90,165,1170)),0,5,76⟩
/-- Rotation entry 4202 in the panel certificates modulo 79. -/
noncomputable def e79x4202 : Entry := ⟨((-630,-462,-891),(-165,-990,630),(990,-459,-462)),0,5,78⟩
/-- Rotation entry 4203 in the panel certificates modulo 79. -/
noncomputable def e79x4203 : Entry := ⟨((1170,-27,186),(90,1110,-405),(165,-414,-1098)),0,6,32⟩
/-- Rotation entry 4204 in the panel certificates modulo 79. -/
noncomputable def e79x4204 : Entry := ⟨((90,-837,-834),(-645,666,-738),(-990,-510,405)),0,6,46⟩
/-- Rotation entry 4205 in the panel certificates modulo 79. -/
noncomputable def e79x4205 : Entry := ⟨((1110,-171,378),(-270,522,1029),(315,1050,-450)),0,6,54⟩
/-- Rotation entry 4206 in the panel certificates modulo 79. -/
noncomputable def e79x4206 : Entry := ⟨((405,-834,-738),(-990,90,-645),(510,837,-666)),0,6,68⟩
/-- Rotation entry 4207 in the panel certificates modulo 79. -/
noncomputable def e79x4207 : Entry := ⟨((815,-820,-260),(700,424,857),(500,743,-776)),2,5,3⟩
/-- Rotation entry 4208 in the panel certificates modulo 79. -/
noncomputable def e79x4208 : Entry := ⟨((-260,-1145,-160),(-1135,284,-188),(220,112,-1159)),2,5,24⟩
/-- Rotation entry 4209 in the panel certificates modulo 79. -/
noncomputable def e79x4209 : Entry := ⟨((-260,-160,-1145),(-1135,-188,284),(220,-1159,112)),3,6,27⟩
/-- Rotation entry 4210 in the panel certificates modulo 79. -/
noncomputable def e79x4210 : Entry := ⟨((815,-260,-820),(700,857,424),(500,-776,743)),3,6,48⟩
/-- Rotation entry 4211 in the panel certificates modulo 79. -/
noncomputable def e79x4211 : Entry := ⟨((-560,1025,200),(-700,-200,-935),(-775,-560,700)),4,0,80⟩
/-- Rotation entry 4212 in the panel certificates modulo 79. -/
noncomputable def e79x4212 : Entry := ⟨((-882,165,774),(726,630,693),(315,-990,570)),0,2,7⟩
/-- Rotation entry 4213 in the panel certificates modulo 79. -/
noncomputable def e79x4213 : Entry := ⟨((-882,774,165),(726,693,630),(315,570,-990)),0,1,45⟩
/-- Rotation entry 4214 in the panel certificates modulo 79. -/
noncomputable def e79x4214 : Entry := ⟨((-790,-158,869),(790,395,790),(-395,1106,-158)),3,6,0⟩
/-- Rotation entry 4215 in the panel certificates modulo 79. -/
noncomputable def e79x4215 : Entry := ⟨((-1135,-20,340),(220,860,785),(-260,815,-820)),4,0,9⟩
/-- Rotation entry 4216 in the panel certificates modulo 79. -/
noncomputable def e79x4216 : Entry := ⟨((-505,-260,-1040),(260,-1145,160),(-1040,-160,545)),4,0,31⟩
/-- Rotation entry 4217 in the panel certificates modulo 79. -/
noncomputable def e79x4217 : Entry := ⟨((-603,-246,-990),(570,-1035,-90),(-846,-522,645)),0,4,4⟩
/-- Rotation entry 4218 in the panel certificates modulo 79. -/
noncomputable def e79x4218 : Entry := ⟨((-726,693,-630),(315,-570,-990),(-882,-774,165)),0,4,6⟩
/-- Rotation entry 4219 in the panel certificates modulo 79. -/
noncomputable def e79x4219 : Entry := ⟨((90,405,-1110),(486,1002,405),(-1077,486,90)),0,4,22⟩
/-- Rotation entry 4220 in the panel certificates modulo 79. -/
noncomputable def e79x4220 : Entry := ⟨((-1050,-18,549),(315,-990,570),(-450,-651,-882)),0,6,7⟩
/-- Rotation entry 4221 in the panel certificates modulo 79. -/
noncomputable def e79x4221 : Entry := ⟨((-1035,402,414),(-510,-1035,-270),(-270,414,-1077)),0,6,13⟩
/-- Rotation entry 4222 in the panel certificates modulo 79. -/
noncomputable def e79x4222 : Entry := ⟨((213,1134,-270),(270,-315,-1110),(-1134,138,-315)),0,1,24⟩
/-- Rotation entry 4223 in the panel certificates modulo 79. -/
noncomputable def e79x4223 : Entry := ⟨((-594,-405,-942),(990,-510,-405),(267,990,-594)),0,2,5⟩
/-- Rotation entry 4224 in the panel certificates modulo 79. -/
noncomputable def e79x4224 : Entry := ⟨((-790,869,-158),(790,790,395),(-395,-158,1106)),2,5,0⟩
/-- Rotation entry 4225 in the panel certificates modulo 79. -/
noncomputable def e79x4225 : Entry := ⟨((-505,-1040,-260),(260,160,-1145),(-1040,545,-160)),4,0,21⟩
/-- Rotation entry 4226 in the panel certificates modulo 79. -/
noncomputable def e79x4226 : Entry := ⟨((90,-1110,405),(486,405,1002),(-1077,90,486)),0,3,25⟩
/-- Rotation entry 4227 in the panel certificates modulo 79. -/
noncomputable def e79x4227 : Entry := ⟨((-726,-630,693),(315,-990,-570),(-882,165,-774)),0,3,41⟩
/-- Rotation entry 4228 in the panel certificates modulo 79. -/
noncomputable def e79x4228 : Entry := ⟨((-603,-990,-246),(570,-90,-1035),(-846,645,-522)),0,3,42⟩
/-- Rotation entry 4229 in the panel certificates modulo 79. -/
noncomputable def e79x4229 : Entry := ⟨((-1035,414,402),(-510,-270,-1035),(-270,-1077,414)),0,5,39⟩
/-- Rotation entry 4230 in the panel certificates modulo 79. -/
noncomputable def e79x4230 : Entry := ⟨((-1050,549,-18),(315,570,-990),(-450,-882,-651)),0,5,45⟩
/-- Rotation entry 4231 in the panel certificates modulo 79. -/
noncomputable def e79x4231 : Entry := ⟨((-1110,-27,414),(-405,-186,-1098),(-90,1170,-165)),0,5,73⟩
/-- Rotation entry 4232 in the panel certificates modulo 79. -/
noncomputable def e79x4232 : Entry := ⟨((-594,-942,-405),(990,-405,-510),(267,-594,990)),0,1,47⟩
/-- Rotation entry 4233 in the panel certificates modulo 79. -/
noncomputable def e79x4233 : Entry := ⟨((440,935,580),(865,-680,440),(680,260,-935)),2,0,26⟩
/-- Rotation entry 4234 in the panel certificates modulo 79. -/
noncomputable def e79x4234 : Entry := ⟨((-295,860,760),(-440,640,-895),(1060,505,-160)),2,0,54⟩
/-- Rotation entry 4235 in the panel certificates modulo 79. -/
noncomputable def e79x4235 : Entry := ⟨((-665,760,620),(940,280,665),(280,865,-760)),2,0,28⟩
/-- Rotation entry 4236 in the panel certificates modulo 79. -/
noncomputable def e79x4236 : Entry := ⟨((-505,1040,-260),(260,-160,-1145),(1040,545,160)),2,0,30⟩
/-- Rotation entry 4237 in the panel certificates modulo 79. -/
noncomputable def e79x4237 : Entry := ⟨((-665,940,-280),(-760,-280,865),(620,665,760)),2,0,6⟩
/-- Rotation entry 4238 in the panel certificates modulo 79. -/
noncomputable def e79x4238 : Entry := ⟨((665,920,340),(980,-640,-185),(-40,-385,1120)),2,0,10⟩
/-- Rotation entry 4239 in the panel certificates modulo 79. -/
noncomputable def e79x4239 : Entry := ⟨((700,940,-175),(-500,175,-1060),(815,-700,-500)),2,0,36⟩
/-- Rotation entry 4240 in the panel certificates modulo 79. -/
noncomputable def e79x4240 : Entry := ⟨((981,342,570),(-570,-90,1035),(-342,1131,-90)),0,4,1⟩
/-- Rotation entry 4241 in the panel certificates modulo 79. -/
noncomputable def e79x4241 : Entry := ⟨((-165,774,882),(-990,-570,315),(630,-693,726)),0,5,12⟩
/-- Rotation entry 4242 in the panel certificates modulo 79. -/
noncomputable def e79x4242 : Entry := ⟨((-328,704,895),(-671,-872,440),(920,-385,640)),2,4,79⟩
/-- Rotation entry 4243 in the panel certificates modulo 79. -/
noncomputable def e79x4243 : Entry := ⟨((665,920,340),(40,385,-1120),(-980,640,185)),2,0,10⟩
/-- Rotation entry 4244 in the panel certificates modulo 79. -/
noncomputable def e79x4244 : Entry := ⟨((200,1025,-560),(935,200,700),(-700,560,775)),2,0,69⟩
/-- Rotation entry 4245 in the panel certificates modulo 79. -/
noncomputable def e79x4245 : Entry := ⟨((-891,462,630),(-630,-990,-165),(-462,459,-990)),0,1,60⟩
/-- Rotation entry 4246 in the panel certificates modulo 79. -/
noncomputable def e79x4246 : Entry := ⟨((90,645,990),(834,-738,405),(837,666,-510)),0,1,79⟩
/-- Rotation entry 4247 in the panel certificates modulo 79. -/
noncomputable def e79x4247 : Entry := ⟨((-846,570,603),(-522,-1035,246),(-645,90,-990)),0,3,70⟩
/-- Rotation entry 4248 in the panel certificates modulo 79. -/
noncomputable def e79x4248 : Entry := ⟨((-165,990,-630),(882,-315,-726),(774,570,693)),0,3,79⟩
/-- Rotation entry 4249 in the panel certificates modulo 79. -/
noncomputable def e79x4249 : Entry := ⟨((-630,462,891),(165,-990,630),(-990,-459,-462)),0,5,79⟩
/-- Rotation entry 4250 in the panel certificates modulo 79. -/
noncomputable def e79x4250 : Entry := ⟨((832,676,-505),(820,-815,260),(199,532,1040)),2,1,32⟩
/-- Rotation entry 4251 in the panel certificates modulo 79. -/
noncomputable def e79x4251 : Entry := ⟨((1100,284,337),(-400,263,1084),(-185,1120,-340)),2,5,60⟩
/-- Rotation entry 4252 in the panel certificates modulo 79. -/
noncomputable def e79x4252 : Entry := ⟨((-790,395,790),(790,-158,869),(395,1106,-158)),2,6,0⟩
/-- Rotation entry 4253 in the panel certificates modulo 79. -/
noncomputable def e79x4253 : Entry := ⟨((640,505,860),(895,160,-760),(440,-1060,295)),2,0,62⟩
/-- Rotation entry 4254 in the panel certificates modulo 79. -/
noncomputable def e79x4254 : Entry := ⟨((186,1098,405),(1170,-165,-90),(-27,414,-1110)),0,1,77⟩
/-- Rotation entry 4255 in the panel certificates modulo 79. -/
noncomputable def e79x4255 : Entry := ⟨((1159,160,188),(220,-260,-1135),(-112,1145,-284)),2,3,59⟩
/-- Rotation entry 4256 in the panel certificates modulo 79. -/
noncomputable def e79x4256 : Entry := ⟨((1120,199,332),(340,-20,-1135),(-185,1168,-76)),2,5,32⟩
/-- Rotation entry 4257 in the panel certificates modulo 79. -/
noncomputable def e79x4257 : Entry := ⟨((20,860,815),(-1135,-220,260),(340,-785,820)),1,0,68⟩
/-- Rotation entry 4258 in the panel certificates modulo 79. -/
noncomputable def e79x4258 : Entry := ⟨((815,860,20),(-260,220,1135),(-820,785,-340)),1,0,70⟩
/-- Rotation entry 4259 in the panel certificates modulo 79. -/
noncomputable def e79x4259 : Entry := ⟨((-570,1035,-90),(981,570,342),(342,90,-1131)),0,3,46⟩
/-- Rotation entry 4260 in the panel certificates modulo 79. -/
noncomputable def e79x4260 : Entry := ⟨((-665,760,-620),(-940,-280,665),(280,865,760)),1,0,22⟩
/-- Rotation entry 4261 in the panel certificates modulo 79. -/
noncomputable def e79x4261 : Entry := ⟨((-455,940,-560),(1040,560,95),(-340,455,1040)),1,0,48⟩
/-- Rotation entry 4262 in the panel certificates modulo 79. -/
noncomputable def e79x4262 : Entry := ⟨((-570,1035,-90),(981,570,342),(-342,-90,1131)),0,3,46⟩
/-- Rotation entry 4263 in the panel certificates modulo 79. -/
noncomputable def e79x4263 : Entry := ⟨((-570,-90,1035),(981,342,570),(-342,1131,-90)),0,4,1⟩
/-- Rotation entry 4264 in the panel certificates modulo 79. -/
noncomputable def e79x4264 : Entry := ⟨((790,-790,395),(-869,-790,158),(158,-395,-1106)),4,2,0⟩
/-- Rotation entry 4265 in the panel certificates modulo 79. -/
noncomputable def e79x4265 : Entry := ⟨((-395,-790,-790),(158,790,-869),(1106,-395,-158)),4,3,0⟩
/-- Rotation entry 4266 in the panel certificates modulo 79. -/
noncomputable def e79x4266 : Entry := ⟨((570,90,-1035),(990,-405,510),(-315,-1110,-270)),0,0,1⟩
/-- Rotation entry 4267 in the panel certificates modulo 79. -/
noncomputable def e79x4267 : Entry := ⟨((1035,-90,-570),(510,-405,990),(-270,-1110,-315)),0,0,30⟩
/-- Rotation entry 4268 in the panel certificates modulo 79. -/
noncomputable def e79x4268 : Entry := ⟨((-270,-1035,-510),(-1110,90,405),(-315,570,-990)),0,0,44⟩
/-- Rotation entry 4269 in the panel certificates modulo 79. -/
noncomputable def e79x4269 : Entry := ⟨((-450,-1050,315),(-1050,315,-450),(315,-450,-1050)),0,0,56⟩
/-- Rotation entry 4270 in the panel certificates modulo 79. -/
noncomputable def e79x4270 : Entry := ⟨((-165,-990,-630),(-1170,90,165),(-90,645,-990)),0,0,59⟩
/-- Rotation entry 4271 in the panel certificates modulo 79. -/
noncomputable def e79x4271 : Entry := ⟨((630,-165,-990),(990,-90,645),(-165,-1170,90)),0,0,68⟩
/-- Rotation entry 4272 in the panel certificates modulo 79. -/
noncomputable def e79x4272 : Entry := ⟨((1040,-95,-560),(455,-560,940),(-340,-1040,-455)),4,0,6⟩
/-- Rotation entry 4273 in the panel certificates modulo 79. -/
noncomputable def e79x4273 : Entry := ⟨((-665,-280,-940),(-760,865,280),(-620,-760,665)),4,0,7⟩
/-- Rotation entry 4274 in the panel certificates modulo 79. -/
noncomputable def e79x4274 : Entry := ⟨((920,-665,340),(-385,40,1120),(-640,-980,-185)),4,0,8⟩
/-- Rotation entry 4275 in the panel certificates modulo 79. -/
noncomputable def e79x4275 : Entry := ⟨((935,-260,-680),(440,-680,865),(-580,-935,-440)),4,0,15⟩
/-- Rotation entry 4276 in the panel certificates modulo 79. -/
noncomputable def e79x4276 : Entry := ⟨((280,-865,-760),(665,760,-620),(940,-280,665)),4,0,19⟩
/-- Rotation entry 4277 in the panel certificates modulo 79. -/
noncomputable def e79x4277 : Entry := ⟨((785,-860,220),(-340,-20,1135),(-820,-815,-260)),4,0,23⟩
/-- Rotation entry 4278 in the panel certificates modulo 79. -/
noncomputable def e79x4278 : Entry := ⟨((-700,-500,-815),(-940,175,700),(-175,1060,-500)),4,0,26⟩
/-- Rotation entry 4279 in the panel certificates modulo 79. -/
noncomputable def e79x4279 : Entry := ⟨((1040,-560,-95),(455,940,-560),(-340,-455,-1040)),4,0,41⟩
/-- Rotation entry 4280 in the panel certificates modulo 79. -/
noncomputable def e79x4280 : Entry := ⟨((-665,-940,-280),(-760,280,865),(-620,665,-760)),4,0,45⟩
/-- Rotation entry 4281 in the panel certificates modulo 79. -/
noncomputable def e79x4281 : Entry := ⟨((-400,-185,-1100),(-440,1100,-25),(1025,400,-440)),4,0,48⟩
/-- Rotation entry 4282 in the panel certificates modulo 79. -/
noncomputable def e79x4282 : Entry := ⟨((340,-1105,260),(260,340,1105),(1105,260,-340)),4,0,52⟩
/-- Rotation entry 4283 in the panel certificates modulo 79. -/
noncomputable def e79x4283 : Entry := ⟨((-700,-935,-200),(-560,200,1025),(775,-700,560)),4,0,62⟩
/-- Rotation entry 4284 in the panel certificates modulo 79. -/
noncomputable def e79x4284 : Entry := ⟨((-40,-980,-665),(-1120,-185,340),(-385,640,-920)),4,0,76⟩
/-- Rotation entry 4285 in the panel certificates modulo 79. -/
noncomputable def e79x4285 : Entry := ⟨((860,-815,-20),(785,820,340),(220,260,-1135)),4,0,79⟩
/-- Rotation entry 4286 in the panel certificates modulo 79. -/
noncomputable def e79x4286 : Entry := ⟨((-700,-200,-935),(-560,1025,200),(775,560,-700)),4,0,80⟩
/-- Rotation entry 4287 in the panel certificates modulo 79. -/
noncomputable def e79x4287 : Entry := ⟨((-405,-510,-990),(-738,-666,645),(834,-837,90)),0,4,14⟩
/-- Rotation entry 4288 in the panel certificates modulo 79. -/
noncomputable def e79x4288 : Entry := ⟨((-693,-726,-630),(-570,-315,990),(774,-882,165)),0,4,18⟩
/-- Rotation entry 4289 in the panel certificates modulo 79. -/
noncomputable def e79x4289 : Entry := ⟨((270,-1110,-315),(522,-171,1050),(-1029,-378,450)),0,4,27⟩
/-- Rotation entry 4290 in the panel certificates modulo 79. -/
noncomputable def e79x4290 : Entry := ⟨((-510,-270,-1035),(-549,-918,510),(918,-699,-270)),0,4,39⟩
/-- Rotation entry 4291 in the panel certificates modulo 79. -/
noncomputable def e79x4291 : Entry := ⟨((-450,-1050,-315),(-378,-171,1110),(1029,-522,270)),0,4,50⟩
/-- Rotation entry 4292 in the panel certificates modulo 79. -/
noncomputable def e79x4292 : Entry := ⟨((165,-1170,-90),(414,-27,1110),(-1098,-186,405)),0,4,64⟩
/-- Rotation entry 4293 in the panel certificates modulo 79. -/
noncomputable def e79x4293 : Entry := ⟨((165,-1170,90),(-1098,-186,-405),(414,-27,-1110)),0,4,65⟩
/-- Rotation entry 4294 in the panel certificates modulo 79. -/
noncomputable def e79x4294 : Entry := ⟨((-462,-459,-990),(-630,990,-165),(891,462,-630)),0,4,67⟩
/-- Rotation entry 4295 in the panel certificates modulo 79. -/
noncomputable def e79x4295 : Entry := ⟨((-165,-414,-1098),(-90,1110,-405),(-1170,-27,186)),0,6,25⟩
/-- Rotation entry 4296 in the panel certificates modulo 79. -/
noncomputable def e79x4296 : Entry := ⟨((570,-693,774),(990,630,-165),(315,-726,-882)),0,6,69⟩
/-- Rotation entry 4297 in the panel certificates modulo 79. -/
noncomputable def e79x4297 : Entry := ⟨((788,-209,-860),(-665,620,-760),(-584,-988,-295)),4,4,32⟩
/-- Rotation entry 4298 in the panel certificates modulo 79. -/
noncomputable def e79x4298 : Entry := ⟨((440,580,935),(865,440,-680),(680,-935,260)),3,0,20⟩
/-- Rotation entry 4299 in the panel certificates modulo 79. -/
noncomputable def e79x4299 : Entry := ⟨((665,340,920),(980,-185,-640),(-40,1120,-385)),3,0,36⟩
/-- Rotation entry 4300 in the panel certificates modulo 79. -/
noncomputable def e79x4300 : Entry := ⟨((-440,-640,895),(1060,-505,160),(295,860,760)),3,0,55⟩
/-- Rotation entry 4301 in the panel certificates modulo 79. -/
noncomputable def e79x4301 : Entry := ⟨((640,860,505),(895,-760,160),(440,295,-1060)),3,0,80⟩
/-- Rotation entry 4302 in the panel certificates modulo 79. -/
noncomputable def e79x4302 : Entry := ⟨((213,-270,1134),(270,-1110,-315),(-1134,-315,138)),0,2,27⟩
/-- Rotation entry 4303 in the panel certificates modulo 79. -/
noncomputable def e79x4303 : Entry := ⟨((832,-505,676),(820,260,-815),(199,1040,532)),3,2,19⟩
/-- Rotation entry 4304 in the panel certificates modulo 79. -/
noncomputable def e79x4304 : Entry := ⟨((1159,188,160),(220,-1135,-260),(-112,-284,1145)),3,4,77⟩
/-- Rotation entry 4305 in the panel certificates modulo 79. -/
noncomputable def e79x4305 : Entry := ⟨((1120,332,199),(340,-1135,-20),(-185,-76,1168)),3,6,19⟩
/-- Rotation entry 4306 in the panel certificates modulo 79. -/
noncomputable def e79x4306 : Entry := ⟨((-295,760,860),(-440,-895,640),(1060,-160,505)),3,0,50⟩
/-- Rotation entry 4307 in the panel certificates modulo 79. -/
noncomputable def e79x4307 : Entry := ⟨((-505,-260,1040),(260,-1145,-160),(1040,160,545)),3,0,17⟩
/-- Rotation entry 4308 in the panel certificates modulo 79. -/
noncomputable def e79x4308 : Entry := ⟨((-665,620,760),(940,665,280),(280,-760,865)),3,0,18⟩
/-- Rotation entry 4309 in the panel certificates modulo 79. -/
noncomputable def e79x4309 : Entry := ⟨((-834,-405,738),(837,-510,666),(90,990,645)),0,2,58⟩
/-- Rotation entry 4310 in the panel certificates modulo 79. -/
noncomputable def e79x4310 : Entry := ⟨((-891,630,462),(-630,-165,-990),(-462,-990,459)),0,2,65⟩
/-- Rotation entry 4311 in the panel certificates modulo 79. -/
noncomputable def e79x4311 : Entry := ⟨((738,-405,834),(-645,-990,90),(-666,510,837)),0,2,76⟩
/-- Rotation entry 4312 in the panel certificates modulo 79. -/
noncomputable def e79x4312 : Entry := ⟨((-165,-630,990),(-774,-693,-570),(-882,726,315)),0,4,58⟩
/-- Rotation entry 4313 in the panel certificates modulo 79. -/
noncomputable def e79x4313 : Entry := ⟨((-846,603,570),(-522,246,-1035),(-645,-990,90)),0,4,76⟩
/-- Rotation entry 4314 in the panel certificates modulo 79. -/
noncomputable def e79x4314 : Entry := ⟨((-630,891,462),(165,630,-990),(-990,-462,-459)),0,6,58⟩
/-- Rotation entry 4315 in the panel certificates modulo 79. -/
noncomputable def e79x4315 : Entry := ⟨((-570,-693,774),(990,-630,165),(315,726,882)),0,6,76⟩
/-- Rotation entry 4316 in the panel certificates modulo 79. -/
noncomputable def e79x4316 : Entry := ⟨((1100,337,284),(-400,1084,263),(-185,-340,1120)),3,6,65⟩
/-- Rotation entry 4317 in the panel certificates modulo 79. -/
noncomputable def e79x4317 : Entry := ⟨((185,400,1100),(-1100,440,25),(-400,-1025,440)),3,0,9⟩
/-- Rotation entry 4318 in the panel certificates modulo 79. -/
noncomputable def e79x4318 : Entry := ⟨((700,-175,940),(-500,-1060,175),(815,-500,-700)),3,0,10⟩
/-- Rotation entry 4319 in the panel certificates modulo 79. -/
noncomputable def e79x4319 : Entry := ⟨((-665,-280,940),(-760,865,-280),(620,760,665)),3,0,41⟩
/-- Rotation entry 4320 in the panel certificates modulo 79. -/
noncomputable def e79x4320 : Entry := ⟨((981,570,342),(-570,1035,-90),(-342,-90,1131)),0,3,46⟩
/-- Rotation entry 4321 in the panel certificates modulo 79. -/
noncomputable def e79x4321 : Entry := ⟨((-328,895,704),(-671,440,-872),(920,640,-385)),3,3,58⟩
/-- Rotation entry 4322 in the panel certificates modulo 79. -/
noncomputable def e79x4322 : Entry := ⟨((20,815,860),(-1135,260,-220),(340,820,-785)),1,0,61⟩
/-- Rotation entry 4323 in the panel certificates modulo 79. -/
noncomputable def e79x4323 : Entry := ⟨((815,20,860),(-260,1135,220),(-820,-340,785)),1,0,76⟩
/-- Rotation entry 4324 in the panel certificates modulo 79. -/
noncomputable def e79x4324 : Entry := ⟨((846,645,522),(-603,990,-246),(-570,-90,1035)),0,3,1⟩
/-- Rotation entry 4325 in the panel certificates modulo 79. -/
noncomputable def e79x4325 : Entry := ⟨((-455,-560,940),(1040,95,560),(-340,1040,455)),1,0,3⟩
/-- Rotation entry 4326 in the panel certificates modulo 79. -/
noncomputable def e79x4326 : Entry := ⟨((-665,-620,760),(-940,665,-280),(280,760,865)),1,0,25⟩
/-- Rotation entry 4327 in the panel certificates modulo 79. -/
noncomputable def e79x4327 : Entry := ⟨((-738,645,-666),(-405,-990,-510),(-834,-90,837)),0,3,33⟩
/-- Rotation entry 4328 in the panel certificates modulo 79. -/
noncomputable def e79x4328 : Entry := ⟨((680,935,260),(871,-728,340),(-428,4,1105)),1,4,27⟩
/-- Rotation entry 4329 in the panel certificates modulo 79. -/
noncomputable def e79x4329 : Entry := ⟨((-340,-665,-920),(185,-980,640),(-1120,40,385)),4,0,27⟩
/-- Rotation entry 4330 in the panel certificates modulo 79. -/
noncomputable def e79x4330 : Entry := ⟨((280,-760,-865),(665,-620,760),(940,665,-280)),4,0,32⟩
/-- Rotation entry 4331 in the panel certificates modulo 79. -/
noncomputable def e79x4331 : Entry := ⟨((185,400,-1100),(1100,-440,25),(-400,-1025,-440)),4,0,39⟩
/-- Rotation entry 4332 in the panel certificates modulo 79. -/
noncomputable def e79x4332 : Entry := ⟨((920,340,-665),(-385,1120,40),(-640,-185,-980)),4,0,43⟩
/-- Rotation entry 4333 in the panel certificates modulo 79. -/
noncomputable def e79x4333 : Entry := ⟨((340,260,-1105),(260,1105,340),(1105,-340,260)),4,0,53⟩
/-- Rotation entry 4334 in the panel certificates modulo 79. -/
noncomputable def e79x4334 : Entry := ⟨((860,-20,-815),(785,340,820),(220,-1135,260)),4,0,58⟩
/-- Rotation entry 4335 in the panel certificates modulo 79. -/
noncomputable def e79x4335 : Entry := ⟨((-510,-1035,-270),(-549,510,-918),(918,-270,-699)),0,3,13⟩
/-- Rotation entry 4336 in the panel certificates modulo 79. -/
noncomputable def e79x4336 : Entry := ⟨((270,-315,-1110),(522,1050,-171),(-1029,450,-378)),0,3,24⟩
/-- Rotation entry 4337 in the panel certificates modulo 79. -/
noncomputable def e79x4337 : Entry := ⟨((-693,-630,-726),(-774,-165,882),(570,-990,315)),0,3,28⟩
/-- Rotation entry 4338 in the panel certificates modulo 79. -/
noncomputable def e79x4338 : Entry := ⟨((-405,-990,-510),(-738,645,-666),(834,90,-837)),0,3,33⟩
/-- Rotation entry 4339 in the panel certificates modulo 79. -/
noncomputable def e79x4339 : Entry := ⟨((-450,-315,-1050),(-378,1110,-171),(1029,270,-522)),0,3,54⟩
/-- Rotation entry 4340 in the panel certificates modulo 79. -/
noncomputable def e79x4340 : Entry := ⟨((165,90,-1170),(-1098,-405,-186),(414,-1110,-27)),0,3,60⟩
/-- Rotation entry 4341 in the panel certificates modulo 79. -/
noncomputable def e79x4341 : Entry := ⟨((-462,-990,-459),(-630,-165,990),(891,-630,462)),0,3,64⟩
/-- Rotation entry 4342 in the panel certificates modulo 79. -/
noncomputable def e79x4342 : Entry := ⟨((165,-90,-1170),(414,1110,-27),(-1098,405,-186)),0,3,67⟩
/-- Rotation entry 4343 in the panel certificates modulo 79. -/
noncomputable def e79x4343 : Entry := ⟨((-165,-1098,-414),(-90,-405,1110),(-1170,186,-27)),0,5,22⟩
/-- Rotation entry 4344 in the panel certificates modulo 79. -/
noncomputable def e79x4344 : Entry := ⟨((570,774,-693),(990,-165,630),(315,-882,-726)),0,5,75⟩
/-- Rotation entry 4345 in the panel certificates modulo 79. -/
noncomputable def e79x4345 : Entry := ⟨((788,-860,-209),(-665,-760,620),(-584,-295,-988)),4,3,19⟩
/-- Rotation entry 4346 in the panel certificates modulo 79. -/
noncomputable def e79x4346 : Entry := ⟨((1185,0,0),(0,0,1185),(0,1185,0)),0,0,0⟩
/-- Rotation entry 4347 in the panel certificates modulo 79. -/
noncomputable def e79x4347 : Entry := ⟨((711,948,0),(-948,711,0),(0,0,-1185)),0,1,0⟩
/-- Rotation entry 4348 in the panel certificates modulo 79. -/
noncomputable def e79x4348 : Entry := ⟨((948,711,0),(0,0,-1185),(711,-948,0)),0,4,0⟩
/-- Rotation entry 4349 in the panel certificates modulo 79. -/
noncomputable def e79x4349 : Entry := ⟨((0,-711,948),(-1185,0,0),(0,948,711)),0,6,0⟩
/-- Rotation entry 4350 in the panel certificates modulo 79. -/
noncomputable def e79x4350 : Entry := ⟨((-158,395,1106),(-790,790,-395),(869,790,-158)),4,2,0⟩
/-- Rotation entry 4351 in the panel certificates modulo 79. -/
noncomputable def e79x4351 : Entry := ⟨((570,1035,90),(-315,270,-1110),(990,-510,-405)),0,0,5⟩
/-- Rotation entry 4352 in the panel certificates modulo 79. -/
noncomputable def e79x4352 : Entry := ⟨((510,-1035,-270),(-990,-570,315),(405,-90,1110)),0,0,12⟩
/-- Rotation entry 4353 in the panel certificates modulo 79. -/
noncomputable def e79x4353 : Entry := ⟨((-405,-90,1110),(-990,570,-315),(510,1035,270)),0,0,13⟩
/-- Rotation entry 4354 in the panel certificates modulo 79. -/
noncomputable def e79x4354 : Entry := ⟨((405,510,990),(-90,-1035,570),(-1110,270,315)),0,0,14⟩
/-- Rotation entry 4355 in the panel certificates modulo 79. -/
noncomputable def e79x4355 : Entry := ⟨((-90,570,1035),(-1110,315,-270),(405,990,-510)),0,0,15⟩
/-- Rotation entry 4356 in the panel certificates modulo 79. -/
noncomputable def e79x4356 : Entry := ⟨((1035,-570,-90),(-270,-315,-1110),(-510,-990,405)),0,0,17⟩
/-- Rotation entry 4357 in the panel certificates modulo 79. -/
noncomputable def e79x4357 : Entry := ⟨((1035,-510,-270),(-90,405,-1110),(-570,-990,-315)),0,0,19⟩
/-- Rotation entry 4358 in the panel certificates modulo 79. -/
noncomputable def e79x4358 : Entry := ⟨((1035,90,-570),(270,-1110,315),(510,405,990)),0,0,21⟩
/-- Rotation entry 4359 in the panel certificates modulo 79. -/
noncomputable def e79x4359 : Entry := ⟨((1035,510,270),(-570,990,315),(90,405,-1110)),0,0,22⟩
/-- Rotation entry 4360 in the panel certificates modulo 79. -/
noncomputable def e79x4360 : Entry := ⟨((570,-315,990),(-90,1110,405),(1035,270,-510)),0,0,23⟩
/-- Rotation entry 4361 in the panel certificates modulo 79. -/
noncomputable def e79x4361 : Entry := ⟨((1035,270,510),(-90,1110,-405),(570,-315,-990)),0,0,25⟩
/-- Rotation entry 4362 in the panel certificates modulo 79. -/
noncomputable def e79x4362 : Entry := ⟨((-270,1110,315),(510,405,-990),(1035,90,570)),0,0,27⟩
/-- Rotation entry 4363 in the panel certificates modulo 79. -/
noncomputable def e79x4363 : Entry := ⟨((570,990,-315),(90,-405,-1110),(1035,-510,270)),0,0,29⟩
/-- Rotation entry 4364 in the panel certificates modulo 79. -/
noncomputable def e79x4364 : Entry := ⟨((1110,270,-315),(-405,510,-990),(90,-1035,-570)),0,0,37⟩
/-- Rotation entry 4365 in the panel certificates modulo 79. -/
noncomputable def e79x4365 : Entry := ⟨((510,270,1035),(405,-1110,90),(-990,-315,570)),0,0,39⟩
/-- Rotation entry 4366 in the panel certificates modulo 79. -/
noncomputable def e79x4366 : Entry := ⟨((-90,-570,1035),(-405,990,510),(1110,315,270)),0,0,40⟩
/-- Rotation entry 4367 in the panel certificates modulo 79. -/
noncomputable def e79x4367 : Entry := ⟨((-270,1035,510),(315,570,-990),(1110,90,405)),0,0,45⟩
/-- Rotation entry 4368 in the panel certificates modulo 79. -/
noncomputable def e79x4368 : Entry := ⟨((1050,450,-315),(-450,315,-1050),(315,-1050,-450)),0,0,49⟩
/-- Rotation entry 4369 in the panel certificates modulo 79. -/
noncomputable def e79x4369 : Entry := ⟨((450,1050,315),(-315,450,-1050),(1050,-315,-450)),0,0,50⟩
/-- Rotation entry 4370 in the panel certificates modulo 79. -/
noncomputable def e79x4370 : Entry := ⟨((1050,315,-450),(-315,-450,-1050),(450,-1050,315)),0,0,53⟩
/-- Rotation entry 4371 in the panel certificates modulo 79. -/
noncomputable def e79x4371 : Entry := ⟨((450,1050,-315),(315,-450,-1050),(1050,-315,450)),0,0,56⟩
/-- Rotation entry 4372 in the panel certificates modulo 79. -/
noncomputable def e79x4372 : Entry := ⟨((630,-990,-165),(-990,-645,90),(165,-90,1170)),0,0,61⟩
/-- Rotation entry 4373 in the panel certificates modulo 79. -/
noncomputable def e79x4373 : Entry := ⟨((-165,990,630),(90,645,-990),(1170,90,165)),0,0,62⟩
/-- Rotation entry 4374 in the panel certificates modulo 79. -/
noncomputable def e79x4374 : Entry := ⟨((165,-630,990),(-90,990,645),(1170,165,-90)),0,0,63⟩
/-- Rotation entry 4375 in the panel certificates modulo 79. -/
noncomputable def e79x4375 : Entry := ⟨((-165,1170,90),(630,165,-990),(990,90,645)),0,0,64⟩
/-- Rotation entry 4376 in the panel certificates modulo 79. -/
noncomputable def e79x4376 : Entry := ⟨((990,-645,-90),(-165,-90,-1170),(-630,-990,165)),0,0,66⟩
/-- Rotation entry 4377 in the panel certificates modulo 79. -/
noncomputable def e79x4377 : Entry := ⟨((990,165,630),(90,-1170,165),(-645,90,990)),0,0,73⟩
/-- Rotation entry 4378 in the panel certificates modulo 79. -/
noncomputable def e79x4378 : Entry := ⟨((990,-630,-165),(-90,165,-1170),(-645,-990,-90)),0,0,74⟩
/-- Rotation entry 4379 in the panel certificates modulo 79. -/
noncomputable def e79x4379 : Entry := ⟨((645,90,-990),(-90,-1170,-165),(990,-165,630)),0,0,75⟩
/-- Rotation entry 4380 in the panel certificates modulo 79. -/
noncomputable def e79x4380 : Entry := ⟨((645,990,-90),(-990,630,-165),(90,-165,-1170)),0,0,76⟩
/-- Rotation entry 4381 in the panel certificates modulo 79. -/
noncomputable def e79x4381 : Entry := ⟨((-90,645,990),(-1170,90,-165),(165,990,-630)),0,0,78⟩
/-- Rotation entry 4382 in the panel certificates modulo 79. -/
noncomputable def e79x4382 : Entry := ⟨((165,-990,630),(90,645,990),(1170,90,-165)),0,0,79⟩
/-- Rotation entry 4383 in the panel certificates modulo 79. -/
noncomputable def e79x4383 : Entry := ⟨((175,940,700),(1060,175,-500),(500,-700,815)),1,0,4⟩
/-- Rotation entry 4384 in the panel certificates modulo 79. -/
noncomputable def e79x4384 : Entry := ⟨((560,1040,95),(-940,455,560),(455,-340,1040)),1,0,9⟩
/-- Rotation entry 4385 in the panel certificates modulo 79. -/
noncomputable def e79x4385 : Entry := ⟨((820,-815,-260),(785,860,-220),(340,-20,1135)),1,0,18⟩
/-- Rotation entry 4386 in the panel certificates modulo 79. -/
noncomputable def e79x4386 : Entry := ⟨((785,-220,860),(-340,-1135,20),(-820,260,815)),1,0,28⟩
/-- Rotation entry 4387 in the panel certificates modulo 79. -/
noncomputable def e79x4387 : Entry := ⟨((185,-400,1100),(-400,1025,440),(1100,440,-25)),1,0,34⟩
/-- Rotation entry 4388 in the panel certificates modulo 79. -/
noncomputable def e79x4388 : Entry := ⟨((1025,-400,440),(-400,185,1100),(-440,-1100,25)),1,0,41⟩
/-- Rotation entry 4389 in the panel certificates modulo 79. -/
noncomputable def e79x4389 : Entry := ⟨((1060,-500,175),(-500,-815,700),(175,700,940)),1,0,42⟩
/-- Rotation entry 4390 in the panel certificates modulo 79. -/
noncomputable def e79x4390 : Entry := ⟨((920,-340,665),(-385,-1120,-40),(-640,185,980)),1,0,46⟩
/-- Rotation entry 4391 in the panel certificates modulo 79. -/
noncomputable def e79x4391 : Entry := ⟨((895,-440,640),(760,295,-860),(-160,-1060,-505)),1,0,54⟩
/-- Rotation entry 4392 in the panel certificates modulo 79. -/
noncomputable def e79x4392 : Entry := ⟨((760,160,895),(-860,505,640),(295,1060,-440)),1,0,67⟩
/-- Rotation entry 4393 in the panel certificates modulo 79. -/
noncomputable def e79x4393 : Entry := ⟨((665,980,-40),(920,-640,-385),(340,-185,1120)),1,0,80⟩
/-- Rotation entry 4394 in the panel certificates modulo 79. -/
noncomputable def e79x4394 : Entry := ⟨((1131,-90,-342),(-342,-570,-981),(90,-1035,570)),0,2,11⟩
/-- Rotation entry 4395 in the panel certificates modulo 79. -/
noncomputable def e79x4395 : Entry := ⟨((1035,-90,-570),(-522,-645,-846),(-246,990,-603)),0,2,30⟩
/-- Rotation entry 4396 in the panel certificates modulo 79. -/
noncomputable def e79x4396 : Entry := ⟨((1077,90,486),(486,-405,-1002),(90,1110,-405)),0,2,32⟩
/-- Rotation entry 4397 in the panel certificates modulo 79. -/
noncomputable def e79x4397 : Entry := ⟨((90,165,1170),(-1179,90,78),(78,1170,-171)),0,2,69⟩
/-- Rotation entry 4398 in the panel certificates modulo 79. -/
noncomputable def e79x4398 : Entry := ⟨((1025,440,-400),(-584,895,-512),(112,640,991)),1,2,6⟩
/-- Rotation entry 4399 in the panel certificates modulo 79. -/
noncomputable def e79x4399 : Entry := ⟨((940,-560,-455),(-721,-700,-628),(-28,-775,896)),1,2,38⟩
/-- Rotation entry 4400 in the panel certificates modulo 79. -/
noncomputable def e79x4400 : Entry := ⟨((711,0,-948),(0,-1185,0),(948,0,711)),0,3,0⟩
/-- Rotation entry 4401 in the panel certificates modulo 79. -/
noncomputable def e79x4401 : Entry := ⟨((395,-790,-790),(158,-790,869),(1106,395,158)),1,2,0⟩
/-- Rotation entry 4402 in the panel certificates modulo 79. -/
noncomputable def e79x4402 : Entry := ⟨((-790,-395,790),(158,-1106,-395),(869,-158,790)),4,1,0⟩
/-- Rotation entry 4403 in the panel certificates modulo 79. -/
noncomputable def e79x4403 : Entry := ⟨((-315,-990,570),(-1110,405,90),(270,510,1035)),0,0,2⟩
/-- Rotation entry 4404 in the panel certificates modulo 79. -/
noncomputable def e79x4404 : Entry := ⟨((315,-1110,-270),(-990,-405,510),(570,-90,1035)),0,0,8⟩
/-- Rotation entry 4405 in the panel certificates modulo 79. -/
noncomputable def e79x4405 : Entry := ⟨((90,-1035,570),(-1110,-270,-315),(-405,510,990)),0,0,11⟩
/-- Rotation entry 4406 in the panel certificates modulo 79. -/
noncomputable def e79x4406 : Entry := ⟨((-90,-1035,570),(405,510,990),(1110,-270,-315)),0,0,14⟩
/-- Rotation entry 4407 in the panel certificates modulo 79. -/
noncomputable def e79x4407 : Entry := ⟨((990,-510,405),(570,1035,-90),(315,-270,-1110)),0,0,43⟩
/-- Rotation entry 4408 in the panel certificates modulo 79. -/
noncomputable def e79x4408 : Entry := ⟨((-315,-1050,450),(-1050,450,315),(450,315,1050)),0,0,54⟩
/-- Rotation entry 4409 in the panel certificates modulo 79. -/
noncomputable def e79x4409 : Entry := ⟨((315,-1050,450),(-1050,-450,-315),(-450,315,1050)),0,0,55⟩
/-- Rotation entry 4410 in the panel certificates modulo 79. -/
noncomputable def e79x4410 : Entry := ⟨((990,-645,90),(630,990,165),(165,90,-1170)),0,0,60⟩
/-- Rotation entry 4411 in the panel certificates modulo 79. -/
noncomputable def e79x4411 : Entry := ⟨((990,-90,645),(165,1170,-90),(630,-165,-990)),0,0,68⟩
/-- Rotation entry 4412 in the panel certificates modulo 79. -/
noncomputable def e79x4412 : Entry := ⟨((90,-1170,-165),(-990,-165,630),(645,-90,990)),0,0,70⟩
/-- Rotation entry 4413 in the panel certificates modulo 79. -/
noncomputable def e79x4413 : Entry := ⟨((90,-1170,165),(645,-90,-990),(990,165,630)),0,0,73⟩
/-- Rotation entry 4414 in the panel certificates modulo 79. -/
noncomputable def e79x4414 : Entry := ⟨((-280,-940,665),(-865,-280,-760),(760,-665,-620)),1,0,13⟩
/-- Rotation entry 4415 in the panel certificates modulo 79. -/
noncomputable def e79x4415 : Entry := ⟨((1040,260,-505),(-160,1145,260),(545,-160,1040)),1,0,15⟩
/-- Rotation entry 4416 in the panel certificates modulo 79. -/
noncomputable def e79x4416 : Entry := ⟨((680,935,260),(-865,440,680),(440,-580,935)),1,0,27⟩
/-- Rotation entry 4417 in the panel certificates modulo 79. -/
noncomputable def e79x4417 : Entry := ⟨((-185,-980,640),(-1120,-40,-385),(340,-665,-920)),1,0,30⟩
/-- Rotation entry 4418 in the panel certificates modulo 79. -/
noncomputable def e79x4418 : Entry := ⟨((1040,-340,455),(95,1040,560),(560,455,-940)),1,0,32⟩
/-- Rotation entry 4419 in the panel certificates modulo 79. -/
noncomputable def e79x4419 : Entry := ⟨((665,-40,980),(-340,-1120,185),(-920,385,640)),1,0,62⟩
/-- Rotation entry 4420 in the panel certificates modulo 79. -/
noncomputable def e79x4420 : Entry := ⟨((560,-775,-700),(200,-700,935),(1025,560,200)),1,0,65⟩
/-- Rotation entry 4421 in the panel certificates modulo 79. -/
noncomputable def e79x4421 : Entry := ⟨((260,-1135,-220),(-820,-340,785),(815,20,860)),1,0,76⟩
/-- Rotation entry 4422 in the panel certificates modulo 79. -/
noncomputable def e79x4422 : Entry := ⟨((680,865,-440),(260,-680,-935),(935,-440,580)),4,0,4⟩
/-- Rotation entry 4423 in the panel certificates modulo 79. -/
noncomputable def e79x4423 : Entry := ⟨((1100,25,-440),(400,440,1025),(185,-1100,400)),4,0,13⟩
/-- Rotation entry 4424 in the panel certificates modulo 79. -/
noncomputable def e79x4424 : Entry := ⟨((935,-260,-680),(-580,-935,-440),(440,-680,865)),4,0,15⟩
/-- Rotation entry 4425 in the panel certificates modulo 79. -/
noncomputable def e79x4425 : Entry := ⟨((185,-980,640),(-340,-665,-920),(-1120,40,385)),4,0,27⟩
/-- Rotation entry 4426 in the panel certificates modulo 79. -/
noncomputable def e79x4426 : Entry := ⟨((865,440,680),(-440,-580,935),(-680,935,260)),4,0,30⟩
/-- Rotation entry 4427 in the panel certificates modulo 79. -/
noncomputable def e79x4427 : Entry := ⟨((665,-620,760),(-280,760,865),(-940,-665,280)),4,0,32⟩
/-- Rotation entry 4428 in the panel certificates modulo 79. -/
noncomputable def e79x4428 : Entry := ⟨((865,-760,-280),(280,665,-940),(760,620,665)),4,0,34⟩
/-- Rotation entry 4429 in the panel certificates modulo 79. -/
noncomputable def e79x4429 : Entry := ⟨((700,935,200),(-775,700,-560),(560,-200,-1025)),4,0,62⟩
/-- Rotation entry 4430 in the panel certificates modulo 79. -/
noncomputable def e79x4430 : Entry := ⟨((1135,-220,260),(340,785,-820),(-20,860,815)),4,0,65⟩
/-- Rotation entry 4431 in the panel certificates modulo 79. -/
noncomputable def e79x4431 : Entry := ⟨((640,-385,920),(-980,-40,665),(-185,-1120,-340)),4,0,67⟩
/-- Rotation entry 4432 in the panel certificates modulo 79. -/
noncomputable def e79x4432 : Entry := ⟨((1120,185,-340),(40,980,665),(385,-640,920)),4,0,76⟩
/-- Rotation entry 4433 in the panel certificates modulo 79. -/
noncomputable def e79x4433 : Entry := ⟨((665,-980,40),(-920,-640,-385),(-340,-185,1120)),4,0,77⟩
/-- Rotation entry 4434 in the panel certificates modulo 79. -/
noncomputable def e79x4434 : Entry := ⟨((651,-882,-450),(18,549,-1050),(-990,-570,-315)),0,1,38⟩
/-- Rotation entry 4435 in the panel certificates modulo 79. -/
noncomputable def e79x4435 : Entry := ⟨((645,-990,90),(522,246,-1035),(846,603,570)),0,1,69⟩
/-- Rotation entry 4436 in the panel certificates modulo 79. -/
noncomputable def e79x4436 : Entry := ⟨((1035,402,-414),(270,414,1077),(510,-1035,270)),0,5,38⟩
/-- Rotation entry 4437 in the panel certificates modulo 79. -/
noncomputable def e79x4437 : Entry := ⟨((315,270,1110),(-1050,522,171),(-450,-1029,378)),0,5,46⟩
/-- Rotation entry 4438 in the panel certificates modulo 79. -/
noncomputable def e79x4438 : Entry := ⟨((90,165,1170),(-1110,414,27),(-405,-1098,186)),0,5,69⟩
/-- Rotation entry 4439 in the panel certificates modulo 79. -/
noncomputable def e79x4439 : Entry := ⟨((-395,790,790),(158,869,-790),(1106,158,395)),1,1,0⟩
/-- Rotation entry 4440 in the panel certificates modulo 79. -/
noncomputable def e79x4440 : Entry := ⟨((158,-1106,-395),(-790,-395,790),(869,-158,790)),4,1,0⟩
/-- Rotation entry 4441 in the panel certificates modulo 79. -/
noncomputable def e79x4441 : Entry := ⟨((270,-510,1035),(315,-990,-570),(-1110,-405,90)),0,0,41⟩
/-- Rotation entry 4442 in the panel certificates modulo 79. -/
noncomputable def e79x4442 : Entry := ⟨((400,-1100,-185),(-440,25,-1100),(1025,440,-400)),1,0,6⟩
/-- Rotation entry 4443 in the panel certificates modulo 79. -/
noncomputable def e79x4443 : Entry := ⟨((815,-700,500),(-500,175,1060),(700,940,175)),1,0,14⟩
/-- Rotation entry 4444 in the panel certificates modulo 79. -/
noncomputable def e79x4444 : Entry := ⟨((280,-665,940),(-865,-760,-280),(760,-620,-665)),1,0,39⟩
/-- Rotation entry 4445 in the panel certificates modulo 79. -/
noncomputable def e79x4445 : Entry := ⟨((785,-820,-340),(860,815,20),(220,-260,1135)),1,0,78⟩
/-- Rotation entry 4446 in the panel certificates modulo 79. -/
noncomputable def e79x4446 : Entry := ⟨((1135,20,-340),(220,860,785),(260,-815,820)),4,0,9⟩
/-- Rotation entry 4447 in the panel certificates modulo 79. -/
noncomputable def e79x4447 : Entry := ⟨((1100,25,-440),(-400,-440,-1025),(185,-1100,400)),4,0,13⟩
/-- Rotation entry 4448 in the panel certificates modulo 79. -/
noncomputable def e79x4448 : Entry := ⟨((980,-185,640),(-665,-340,920),(-40,1120,385)),4,0,14⟩
/-- Rotation entry 4449 in the panel certificates modulo 79. -/
noncomputable def e79x4449 : Entry := ⟨((1135,-340,20),(-260,-820,815),(-220,-785,-860)),4,0,38⟩
/-- Rotation entry 4450 in the panel certificates modulo 79. -/
noncomputable def e79x4450 : Entry := ⟨((-185,-400,1100),(-400,-1025,-440),(1100,-440,25)),4,0,39⟩
/-- Rotation entry 4451 in the panel certificates modulo 79. -/
noncomputable def e79x4451 : Entry := ⟨((895,-160,-760),(-440,-1060,-295),(640,-505,860)),4,0,78⟩
/-- Rotation entry 4452 in the panel certificates modulo 79. -/
noncomputable def e79x4452 : Entry := ⟨((560,-1025,-200),(-700,-200,-935),(775,560,-700)),4,0,80⟩
/-- Rotation entry 4453 in the panel certificates modulo 79. -/
noncomputable def e79x4453 : Entry := ⟨((186,-1170,-27),(405,90,-1110),(1098,165,414)),0,2,13⟩
/-- Rotation entry 4454 in the panel certificates modulo 79. -/
noncomputable def e79x4454 : Entry := ⟨((981,-570,-342),(-570,-1035,90),(342,-90,1131)),0,2,43⟩
/-- Rotation entry 4455 in the panel certificates modulo 79. -/
noncomputable def e79x4455 : Entry := ⟨((1110,-90,405),(405,486,-1002),(90,-1077,-486)),0,5,6⟩
/-- Rotation entry 4456 in the panel certificates modulo 79. -/
noncomputable def e79x4456 : Entry := ⟨((165,774,882),(630,693,-726),(990,-570,315)),0,5,13⟩
/-- Rotation entry 4457 in the panel certificates modulo 79. -/
noncomputable def e79x4457 : Entry := ⟨((1035,-270,-510),(510,918,549),(270,-699,918)),0,5,32⟩
/-- Rotation entry 4458 in the panel certificates modulo 79. -/
noncomputable def e79x4458 : Entry := ⟨((510,-1035,270),(-1035,-402,414),(270,414,1077)),0,5,38⟩
/-- Rotation entry 4459 in the panel certificates modulo 79. -/
noncomputable def e79x4459 : Entry := ⟨((-315,270,1110),(-1050,-522,-171),(450,-1029,378)),0,5,43⟩
/-- Rotation entry 4460 in the panel certificates modulo 79. -/
noncomputable def e79x4460 : Entry := ⟨((990,-18,651),(570,-549,-882),(315,1050,-450)),0,5,54⟩
/-- Rotation entry 4461 in the panel certificates modulo 79. -/
noncomputable def e79x4461 : Entry := ⟨((785,-556,692),(-340,665,920),(-820,-808,281)),1,5,30⟩
/-- Rotation entry 4462 in the panel certificates modulo 79. -/
noncomputable def e79x4462 : Entry := ⟨((1035,-270,510),(90,1110,405),(570,315,-990)),0,0,18⟩
/-- Rotation entry 4463 in the panel certificates modulo 79. -/
noncomputable def e79x4463 : Entry := ⟨((315,-990,-570),(270,-510,1035),(1110,405,-90)),0,0,41⟩
/-- Rotation entry 4464 in the panel certificates modulo 79. -/
noncomputable def e79x4464 : Entry := ⟨((1060,175,-500),(175,940,700),(-500,700,-815)),1,0,4⟩
/-- Rotation entry 4465 in the panel certificates modulo 79. -/
noncomputable def e79x4465 : Entry := ⟨((815,260,-820),(20,-1135,-340),(860,-220,785)),1,0,7⟩
/-- Rotation entry 4466 in the panel certificates modulo 79. -/
noncomputable def e79x4466 : Entry := ⟨((160,-1040,-545),(-1145,-260,160),(260,-505,1040)),1,0,43⟩
/-- Rotation entry 4467 in the panel certificates modulo 79. -/
noncomputable def e79x4467 : Entry := ⟨((760,295,-860),(-895,440,-640),(160,1060,505)),1,0,54⟩
/-- Rotation entry 4468 in the panel certificates modulo 79. -/
noncomputable def e79x4468 : Entry := ⟨((700,-935,-200),(-560,-200,-1025),(775,700,-560)),1,0,59⟩
/-- Rotation entry 4469 in the panel certificates modulo 79. -/
noncomputable def e79x4469 : Entry := ⟨((640,185,980),(385,-1120,-40),(920,340,-665)),4,0,43⟩
/-- Rotation entry 4470 in the panel certificates modulo 79. -/
noncomputable def e79x4470 : Entry := ⟨((440,-1100,25),(-400,-185,-1100),(1025,400,-440)),4,0,48⟩
/-- Rotation entry 4471 in the panel certificates modulo 79. -/
noncomputable def e79x4471 : Entry := ⟨((726,630,693),(-315,990,-570),(-882,165,774)),0,2,7⟩
/-- Rotation entry 4472 in the panel certificates modulo 79. -/
noncomputable def e79x4472 : Entry := ⟨((1035,510,-270),(402,-1035,-414),(414,-270,1077)),0,2,28⟩
/-- Rotation entry 4473 in the panel certificates modulo 79. -/
noncomputable def e79x4473 : Entry := ⟨((990,510,-405),(267,-990,-594),(594,-405,942)),0,2,46⟩
/-- Rotation entry 4474 in the panel certificates modulo 79. -/
noncomputable def e79x4474 : Entry := ⟨((1110,405,90),(-405,1002,486),(-90,486,-1077)),0,5,7⟩
/-- Rotation entry 4475 in the panel certificates modulo 79. -/
noncomputable def e79x4475 : Entry := ⟨((1050,-18,-549),(-450,651,-882),(-315,-990,-570)),0,5,48⟩
/-- Rotation entry 4476 in the panel certificates modulo 79. -/
noncomputable def e79x4476 : Entry := ⟨((640,185,980),(920,340,-665),(385,-1120,-40)),4,0,43⟩
/-- Rotation entry 4477 in the panel certificates modulo 79. -/
noncomputable def e79x4477 : Entry := ⟨((865,-680,-440),(440,935,-580),(680,260,935)),1,0,24⟩
/-- Rotation entry 4478 in the panel certificates modulo 79. -/
noncomputable def e79x4478 : Entry := ⟨((1120,-385,-40),(185,640,-980),(340,920,665)),4,0,24⟩
/-- Rotation entry 4479 in the panel certificates modulo 79. -/
noncomputable def e79x4479 : Entry := ⟨((1134,-213,270),(-138,-1134,-315),(315,270,-1110)),0,1,4⟩
/-- Rotation entry 4480 in the panel certificates modulo 79. -/
noncomputable def e79x4480 : Entry := ⟨((1029,-378,450),(522,171,-1050),(-270,-1110,-315)),0,1,30⟩
/-- Rotation entry 4481 in the panel certificates modulo 79. -/
noncomputable def e79x4481 : Entry := ⟨((699,-918,-270),(270,510,-1035),(-918,-549,-510)),0,1,48⟩
/-- Rotation entry 4482 in the panel certificates modulo 79. -/
noncomputable def e79x4482 : Entry := ⟨((891,-462,-630),(-462,459,-990),(630,990,165)),0,1,60⟩
/-- Rotation entry 4483 in the panel certificates modulo 79. -/
noncomputable def e79x4483 : Entry := ⟨((27,-414,1110),(-1170,165,90),(-186,-1098,-405)),0,1,77⟩
/-- Rotation entry 4484 in the panel certificates modulo 79. -/
noncomputable def e79x4484 : Entry := ⟨((405,-90,-1110),(-186,-1170,27),(1098,-165,414)),0,2,38⟩
/-- Rotation entry 4485 in the panel certificates modulo 79. -/
noncomputable def e79x4485 : Entry := ⟨((651,-990,18),(-450,-315,-1050),(-882,-570,549)),0,2,54⟩
/-- Rotation entry 4486 in the panel certificates modulo 79. -/
noncomputable def e79x4486 : Entry := ⟨((990,510,405),(-90,837,-834),(-645,666,738)),0,5,4⟩
/-- Rotation entry 4487 in the panel certificates modulo 79. -/
noncomputable def e79x4487 : Entry := ⟨((560,-700,-775),(-940,-721,-28),(455,-628,896)),1,5,60⟩
/-- Rotation entry 4488 in the panel certificates modulo 79. -/
noncomputable def e79x4488 : Entry := ⟨((560,1025,200),(200,-328,1121),(1025,-496,-328)),1,5,77⟩
/-- Rotation entry 4489 in the panel certificates modulo 79. -/
noncomputable def e79x4489 : Entry := ⟨((284,-1145,112),(188,160,1159),(1135,260,-220)),4,2,60⟩
/-- Rotation entry 4490 in the panel certificates modulo 79. -/
noncomputable def e79x4490 : Entry := ⟨((1135,260,-220),(220,-1144,-217),(260,-167,1144)),4,5,60⟩
/-- Rotation entry 4491 in the panel certificates modulo 79. -/
noncomputable def e79x4491 : Entry := ⟨((0,0,1185),(1185,0,0),(0,-1185,0)),0,0,0⟩
/-- Rotation entry 4492 in the panel certificates modulo 79. -/
noncomputable def e79x4492 : Entry := ⟨((-790,395,-790),(-790,-790,395),(395,-790,-790)),1,0,0⟩
/-- Rotation entry 4493 in the panel certificates modulo 79. -/
noncomputable def e79x4493 : Entry := ⟨((-790,-395,-790),(395,790,-790),(-790,790,395)),3,0,0⟩
/-- Rotation entry 4494 in the panel certificates modulo 79. -/
noncomputable def e79x4494 : Entry := ⟨((0,0,-1185),(948,711,0),(-711,948,0)),0,4,0⟩
/-- Rotation entry 4495 in the panel certificates modulo 79. -/
noncomputable def e79x4495 : Entry := ⟨((-1185,0,0),(0,-711,948),(0,-948,-711)),0,6,0⟩
/-- Rotation entry 4496 in the panel certificates modulo 79. -/
noncomputable def e79x4496 : Entry := ⟨((-395,1106,158),(790,395,-790),(790,158,869)),4,5,0⟩
/-- Rotation entry 4497 in the panel certificates modulo 79. -/
noncomputable def e79x4497 : Entry := ⟨((-869,-158,790),(790,-395,790),(-158,-1106,-395)),1,4,0⟩
/-- Rotation entry 4498 in the panel certificates modulo 79. -/
noncomputable def e79x4498 : Entry := ⟨((395,1106,158),(-790,158,869),(-790,395,-790)),1,5,0⟩
/-- Rotation entry 4499 in the panel certificates modulo 79. -/
noncomputable def e79x4499 : Entry := ⟨((-158,869,-790),(1106,-158,-395),(395,790,790)),4,4,0⟩
/-- Rotation entry 4500 in the panel certificates modulo 79. -/
noncomputable def e79x4500 : Entry := ⟨((-948,711,0),(711,948,0),(0,0,1185)),0,1,0⟩
/-- Rotation entry 4501 in the panel certificates modulo 79. -/
noncomputable def e79x4501 : Entry := ⟨((-948,0,711),(0,1185,0),(711,0,948)),0,2,0⟩
/-- Rotation entry 4502 in the panel certificates modulo 79. -/
noncomputable def e79x4502 : Entry := ⟨((0,-948,711),(0,-711,-948),(-1185,0,0)),0,5,0⟩
/-- Rotation entry 4503 in the panel certificates modulo 79. -/
noncomputable def e79x4503 : Entry := ⟨((-1110,405,90),(-315,-990,570),(-270,-510,-1035)),0,0,2⟩
/-- Rotation entry 4504 in the panel certificates modulo 79. -/
noncomputable def e79x4504 : Entry := ⟨((-990,-510,-405),(-315,-270,1110),(570,-1035,-90)),0,0,4⟩
/-- Rotation entry 4505 in the panel certificates modulo 79. -/
noncomputable def e79x4505 : Entry := ⟨((-315,270,-1110),(570,1035,90),(-990,510,405)),0,0,5⟩
/-- Rotation entry 4506 in the panel certificates modulo 79. -/
noncomputable def e79x4506 : Entry := ⟨((-1110,90,-405),(270,1035,-510),(-315,570,990)),0,0,6⟩
/-- Rotation entry 4507 in the panel certificates modulo 79. -/
noncomputable def e79x4507 : Entry := ⟨((-1110,-315,270),(-405,990,-510),(90,570,1035)),0,0,10⟩
/-- Rotation entry 4508 in the panel certificates modulo 79. -/
noncomputable def e79x4508 : Entry := ⟨((-990,570,-315),(-405,-90,1110),(-510,-1035,-270)),0,0,13⟩
/-- Rotation entry 4509 in the panel certificates modulo 79. -/
noncomputable def e79x4509 : Entry := ⟨((-1110,315,-270),(-90,570,1035),(-405,-990,510)),0,0,15⟩
/-- Rotation entry 4510 in the panel certificates modulo 79. -/
noncomputable def e79x4510 : Entry := ⟨((-405,-1110,-90),(510,-270,1035),(990,-315,-570)),0,0,16⟩
/-- Rotation entry 4511 in the panel certificates modulo 79. -/
noncomputable def e79x4511 : Entry := ⟨((-1035,90,-570),(510,-405,-990),(270,1110,-315)),0,0,20⟩
/-- Rotation entry 4512 in the panel certificates modulo 79. -/
noncomputable def e79x4512 : Entry := ⟨((-90,-405,-1110),(-570,990,-315),(-1035,-510,270)),0,0,28⟩
/-- Rotation entry 4513 in the panel certificates modulo 79. -/
noncomputable def e79x4513 : Entry := ⟨((90,-405,-1110),(570,990,-315),(-1035,510,-270)),0,0,29⟩
/-- Rotation entry 4514 in the panel certificates modulo 79. -/
noncomputable def e79x4514 : Entry := ⟨((-405,990,510),(-90,-570,1035),(-1110,-315,-270)),0,0,40⟩
/-- Rotation entry 4515 in the panel certificates modulo 79. -/
noncomputable def e79x4515 : Entry := ⟨((-990,-405,-510),(-315,1110,-270),(-570,90,1035)),0,0,42⟩
/-- Rotation entry 4516 in the panel certificates modulo 79. -/
noncomputable def e79x4516 : Entry := ⟨((-270,-1035,-510),(-315,570,-990),(-1110,90,405)),0,0,44⟩
/-- Rotation entry 4517 in the panel certificates modulo 79. -/
noncomputable def e79x4517 : Entry := ⟨((315,570,-990),(-270,1035,510),(-1110,-90,-405)),0,0,45⟩
/-- Rotation entry 4518 in the panel certificates modulo 79. -/
noncomputable def e79x4518 : Entry := ⟨((-315,-270,-1110),(-570,1035,-90),(-990,-510,405)),0,0,46⟩
/-- Rotation entry 4519 in the panel certificates modulo 79. -/
noncomputable def e79x4519 : Entry := ⟨((-315,450,-1050),(450,1050,315),(-1050,315,450)),0,0,50⟩
/-- Rotation entry 4520 in the panel certificates modulo 79. -/
noncomputable def e79x4520 : Entry := ⟨((-1050,-315,-450),(-315,-450,1050),(450,-1050,-315)),0,0,51⟩
/-- Rotation entry 4521 in the panel certificates modulo 79. -/
noncomputable def e79x4521 : Entry := ⟨((-315,-450,-1050),(1050,315,-450),(-450,1050,-315)),0,0,53⟩
/-- Rotation entry 4522 in the panel certificates modulo 79. -/
noncomputable def e79x4522 : Entry := ⟨((-1050,-450,-315),(315,-1050,450),(450,-315,-1050)),0,0,55⟩
/-- Rotation entry 4523 in the panel certificates modulo 79. -/
noncomputable def e79x4523 : Entry := ⟨((315,-450,-1050),(450,1050,-315),(-1050,315,-450)),0,0,56⟩
/-- Rotation entry 4524 in the panel certificates modulo 79. -/
noncomputable def e79x4524 : Entry := ⟨((-1170,165,-90),(165,630,-990),(90,990,645)),0,0,58⟩
/-- Rotation entry 4525 in the panel certificates modulo 79. -/
noncomputable def e79x4525 : Entry := ⟨((-990,-645,90),(630,-990,-165),(-165,90,-1170)),0,0,61⟩
/-- Rotation entry 4526 in the panel certificates modulo 79. -/
noncomputable def e79x4526 : Entry := ⟨((90,645,-990),(-165,990,630),(-1170,-90,-165)),0,0,62⟩
/-- Rotation entry 4527 in the panel certificates modulo 79. -/
noncomputable def e79x4527 : Entry := ⟨((-165,-90,-1170),(990,-645,-90),(630,990,-165)),0,0,66⟩
/-- Rotation entry 4528 in the panel certificates modulo 79. -/
noncomputable def e79x4528 : Entry := ⟨((-990,-165,630),(90,-1170,-165),(-645,90,-990)),0,0,70⟩
/-- Rotation entry 4529 in the panel certificates modulo 79. -/
noncomputable def e79x4529 : Entry := ⟨((-90,165,-1170),(990,-630,-165),(645,990,90)),0,0,74⟩
/-- Rotation entry 4530 in the panel certificates modulo 79. -/
noncomputable def e79x4530 : Entry := ⟨((-90,-1170,-165),(645,90,-990),(-990,165,-630)),0,0,75⟩
/-- Rotation entry 4531 in the panel certificates modulo 79. -/
noncomputable def e79x4531 : Entry := ⟨((-990,630,-165),(645,990,-90),(-90,165,1170)),0,0,76⟩
/-- Rotation entry 4532 in the panel certificates modulo 79. -/
noncomputable def e79x4532 : Entry := ⟨((-1170,-165,-90),(-165,630,990),(90,-990,645)),0,0,80⟩
/-- Rotation entry 4533 in the panel certificates modulo 79. -/
noncomputable def e79x4533 : Entry := ⟨((-640,980,185),(385,40,1120),(-920,-665,340)),1,0,1⟩
/-- Rotation entry 4534 in the panel certificates modulo 79. -/
noncomputable def e79x4534 : Entry := ⟨((25,-440,-1100),(1100,-400,185),(-440,-1025,400)),1,0,23⟩
/-- Rotation entry 4535 in the panel certificates modulo 79. -/
noncomputable def e79x4535 : Entry := ⟨((-785,340,820),(860,20,815),(-220,-1135,260)),1,0,63⟩
/-- Rotation entry 4536 in the panel certificates modulo 79. -/
noncomputable def e79x4536 : Entry := ⟨((-295,440,-1060),(760,895,160),(-860,640,505)),1,0,64⟩
/-- Rotation entry 4537 in the panel certificates modulo 79. -/
noncomputable def e79x4537 : Entry := ⟨((-200,-1025,-560),(700,-560,775),(-935,-200,700)),1,0,71⟩
/-- Rotation entry 4538 in the panel certificates modulo 79. -/
noncomputable def e79x4538 : Entry := ⟨((-570,-315,990),(549,-1050,-18),(-882,-450,-651)),0,2,18⟩
/-- Rotation entry 4539 in the panel certificates modulo 79. -/
noncomputable def e79x4539 : Entry := ⟨((-666,-645,-738),(-510,990,-405),(837,90,-834)),0,2,24⟩
/-- Rotation entry 4540 in the panel certificates modulo 79. -/
noncomputable def e79x4540 : Entry := ⟨((-270,315,-1110),(1029,-450,-378),(-522,-1050,-171)),0,2,26⟩
/-- Rotation entry 4541 in the panel certificates modulo 79. -/
noncomputable def e79x4541 : Entry := ⟨((-90,-1035,-570),(342,-570,981),(-1131,-90,342)),0,2,36⟩
/-- Rotation entry 4542 in the panel certificates modulo 79. -/
noncomputable def e79x4542 : Entry := ⟨((-990,90,-645),(-246,1035,522),(-603,-570,846)),0,2,68⟩
/-- Rotation entry 4543 in the panel certificates modulo 79. -/
noncomputable def e79x4543 : Entry := ⟨((224,-775,-868),(-868,-700,401),(-775,560,-700)),1,2,77⟩
/-- Rotation entry 4544 in the panel certificates modulo 79. -/
noncomputable def e79x4544 : Entry := ⟨((-990,-405,510),(315,-1110,-270),(-570,90,-1035)),0,0,8⟩
/-- Rotation entry 4545 in the panel certificates modulo 79. -/
noncomputable def e79x4545 : Entry := ⟨((-990,-645,-90),(165,-90,-1170),(-630,990,-165)),0,0,67⟩
/-- Rotation entry 4546 in the panel certificates modulo 79. -/
noncomputable def e79x4546 : Entry := ⟨((-90,165,-1170),(-645,-990,-90),(-990,630,165)),0,0,74⟩
/-- Rotation entry 4547 in the panel certificates modulo 79. -/
noncomputable def e79x4547 : Entry := ⟨((-665,760,-620),(280,865,760),(940,280,-665)),1,0,22⟩
/-- Rotation entry 4548 in the panel certificates modulo 79. -/
noncomputable def e79x4548 : Entry := ⟨((-500,-815,700),(1060,-500,175),(-175,-700,-940)),1,0,42⟩
/-- Rotation entry 4549 in the panel certificates modulo 79. -/
noncomputable def e79x4549 : Entry := ⟨((-260,-935,-680),(935,-580,440),(-680,-440,865)),1,0,47⟩
/-- Rotation entry 4550 in the panel certificates modulo 79. -/
noncomputable def e79x4550 : Entry := ⟨((-775,560,-700),(-700,200,935),(560,1025,200)),1,0,77⟩
/-- Rotation entry 4551 in the panel certificates modulo 79. -/
noncomputable def e79x4551 : Entry := ⟨((-510,990,-405),(666,645,738),(-837,-90,834)),0,2,24⟩
/-- Rotation entry 4552 in the panel certificates modulo 79. -/
noncomputable def e79x4552 : Entry := ⟨((-630,-165,-990),(-462,-990,459),(891,-630,-462)),0,2,65⟩
/-- Rotation entry 4553 in the panel certificates modulo 79. -/
noncomputable def e79x4553 : Entry := ⟨((-990,-267,594),(405,594,942),(510,-990,405)),0,5,24⟩
/-- Rotation entry 4554 in the panel certificates modulo 79. -/
noncomputable def e79x4554 : Entry := ⟨((-1170,171,78),(-165,-1170,90),(90,78,1179)),0,5,68⟩
/-- Rotation entry 4555 in the panel certificates modulo 79. -/
noncomputable def e79x4555 : Entry := ⟨((-440,865,-680),(400,808,769),(-1025,-56,592)),1,5,36⟩
/-- Rotation entry 4556 in the panel certificates modulo 79. -/
noncomputable def e79x4556 : Entry := ⟨((-90,405,-1110),(1035,-510,-270),(570,990,315)),0,0,19⟩
/-- Rotation entry 4557 in the panel certificates modulo 79. -/
noncomputable def e79x4557 : Entry := ⟨((630,165,-990),(-165,1170,90),(-990,-90,-645)),0,0,64⟩
/-- Rotation entry 4558 in the panel certificates modulo 79. -/
noncomputable def e79x4558 : Entry := ⟨((-165,1170,-90),(-990,-90,645),(-630,-165,-990)),0,0,65⟩
/-- Rotation entry 4559 in the panel certificates modulo 79. -/
noncomputable def e79x4559 : Entry := ⟨((0,-711,-948),(0,-948,711),(1185,0,0)),0,5,0⟩
/-- Rotation entry 4560 in the panel certificates modulo 79. -/
noncomputable def e79x4560 : Entry := ⟨((405,-1110,-90),(990,315,570),(510,270,-1035)),0,0,9⟩
/-- Rotation entry 4561 in the panel certificates modulo 79. -/
noncomputable def e79x4561 : Entry := ⟨((510,-990,-405),(1035,570,-90),(-270,315,-1110)),0,0,26⟩
/-- Rotation entry 4562 in the panel certificates modulo 79. -/
noncomputable def e79x4562 : Entry := ⟨((-570,-315,-990),(-1035,270,510),(-90,-1110,405)),0,0,32⟩
/-- Rotation entry 4563 in the panel certificates modulo 79. -/
noncomputable def e79x4563 : Entry := ⟨((-90,-1170,165),(645,90,990),(990,-165,-630)),0,0,72⟩
/-- Rotation entry 4564 in the panel certificates modulo 79. -/
noncomputable def e79x4564 : Entry := ⟨((90,-1170,165),(990,165,630),(645,-90,-990)),0,0,73⟩
/-- Rotation entry 4565 in the panel certificates modulo 79. -/
noncomputable def e79x4565 : Entry := ⟨((-165,-630,-990),(-90,-990,645),(1170,-165,-90)),0,0,77⟩
/-- Rotation entry 4566 in the panel certificates modulo 79. -/
noncomputable def e79x4566 : Entry := ⟨((-385,-40,-1120),(-640,980,185),(920,665,-340)),1,0,1⟩
/-- Rotation entry 4567 in the panel certificates modulo 79. -/
noncomputable def e79x4567 : Entry := ⟨((-665,-620,760),(280,760,865),(-940,665,-280)),1,0,25⟩
/-- Rotation entry 4568 in the panel certificates modulo 79. -/
noncomputable def e79x4568 : Entry := ⟨((-40,-385,-1120),(980,-640,185),(665,920,-340)),1,0,40⟩
/-- Rotation entry 4569 in the panel certificates modulo 79. -/
noncomputable def e79x4569 : Entry := ⟨((185,-1120,-340),(640,385,-920),(-980,40,-665)),1,0,66⟩
/-- Rotation entry 4570 in the panel certificates modulo 79. -/
noncomputable def e79x4570 : Entry := ⟨((-760,-160,-895),(295,1060,-440),(860,-505,-640)),1,0,67⟩
/-- Rotation entry 4571 in the panel certificates modulo 79. -/
noncomputable def e79x4571 : Entry := ⟨((-1120,185,-340),(385,640,-920),(40,-980,-665)),1,0,69⟩
/-- Rotation entry 4572 in the panel certificates modulo 79. -/
noncomputable def e79x4572 : Entry := ⟨((-160,-760,-895),(1060,295,-440),(-505,860,-640)),1,0,74⟩
/-- Rotation entry 4573 in the panel certificates modulo 79. -/
noncomputable def e79x4573 : Entry := ⟨((-820,-340,785),(260,-1135,-220),(-815,-20,-860)),1,0,76⟩
/-- Rotation entry 4574 in the panel certificates modulo 79. -/
noncomputable def e79x4574 : Entry := ⟨((-645,-522,-846),(-90,1035,-570),(-990,246,603)),0,5,11⟩
/-- Rotation entry 4575 in the panel certificates modulo 79. -/
noncomputable def e79x4575 : Entry := ⟨((-1035,-90,-570),(-570,342,981),(-90,-1131,342)),0,5,27⟩
/-- Rotation entry 4576 in the panel certificates modulo 79. -/
noncomputable def e79x4576 : Entry := ⟨((-570,-342,-981),(-90,1131,-342),(1035,-90,-570)),0,5,30⟩
/-- Rotation entry 4577 in the panel certificates modulo 79. -/
noncomputable def e79x4577 : Entry := ⟨((-315,-1134,138),(1110,-270,315),(270,-213,-1134)),0,5,36⟩
/-- Rotation entry 4578 in the panel certificates modulo 79. -/
noncomputable def e79x4578 : Entry := ⟨((-315,-570,990),(-1050,549,-18),(-450,-882,-651)),0,5,45⟩
/-- Rotation entry 4579 in the panel certificates modulo 79. -/
noncomputable def e79x4579 : Entry := ⟨((-570,-549,-882),(-315,1050,-450),(990,18,-651)),0,5,55⟩
/-- Rotation entry 4580 in the panel certificates modulo 79. -/
noncomputable def e79x4580 : Entry := ⟨((90,-990,-645),(1035,-246,522),(-570,-603,846)),0,5,63⟩
/-- Rotation entry 4581 in the panel certificates modulo 79. -/
noncomputable def e79x4581 : Entry := ⟨((-165,-1170,90),(1170,-171,-78),(-90,-78,-1179)),0,5,68⟩
/-- Rotation entry 4582 in the panel certificates modulo 79. -/
noncomputable def e79x4582 : Entry := ⟨((-865,776,-232),(-280,32,1151),(-760,-895,-160)),1,5,64⟩
/-- Rotation entry 4583 in the panel certificates modulo 79. -/
noncomputable def e79x4583 : Entry := ⟨((-1106,395,-158),(158,790,869),(-395,-790,790)),3,2,0⟩
/-- Rotation entry 4584 in the panel certificates modulo 79. -/
noncomputable def e79x4584 : Entry := ⟨((-790,-869,158),(790,-790,-395),(-395,158,-1106)),3,5,0⟩
/-- Rotation entry 4585 in the panel certificates modulo 79. -/
noncomputable def e79x4585 : Entry := ⟨((-1110,-270,-315),(90,-1035,570),(405,-510,-990)),0,0,11⟩
/-- Rotation entry 4586 in the panel certificates modulo 79. -/
noncomputable def e79x4586 : Entry := ⟨((510,405,-990),(-270,1110,315),(-1035,-90,-570)),0,0,27⟩
/-- Rotation entry 4587 in the panel certificates modulo 79. -/
noncomputable def e79x4587 : Entry := ⟨((-340,-1135,-20),(785,-220,-860),(-820,260,-815)),2,0,22⟩
/-- Rotation entry 4588 in the panel certificates modulo 79. -/
noncomputable def e79x4588 : Entry := ⟨((-665,-620,-760),(940,-665,-280),(280,760,-865)),2,0,23⟩
/-- Rotation entry 4589 in the panel certificates modulo 79. -/
noncomputable def e79x4589 : Entry := ⟨((-940,455,-560),(455,-340,-1040),(560,1040,-95)),2,0,39⟩
/-- Rotation entry 4590 in the panel certificates modulo 79. -/
noncomputable def e79x4590 : Entry := ⟨((-1060,-175,-500),(175,940,-700),(-500,700,815)),2,0,46⟩
/-- Rotation entry 4591 in the panel certificates modulo 79. -/
noncomputable def e79x4591 : Entry := ⟨((-860,640,-505),(-295,440,1060),(-760,-895,160)),2,0,65⟩
/-- Rotation entry 4592 in the panel certificates modulo 79. -/
noncomputable def e79x4592 : Entry := ⟨((-40,665,-980),(-385,920,640),(-1120,-340,-185)),2,0,72⟩
/-- Rotation entry 4593 in the panel certificates modulo 79. -/
noncomputable def e79x4593 : Entry := ⟨((-895,-760,160),(640,-860,-505),(-440,295,-1060)),2,0,77⟩
/-- Rotation entry 4594 in the panel certificates modulo 79. -/
noncomputable def e79x4594 : Entry := ⟨((-315,-1110,-270),(138,-315,1134),(1134,-270,-213)),0,2,1⟩
/-- Rotation entry 4595 in the panel certificates modulo 79. -/
noncomputable def e79x4595 : Entry := ⟨((-549,-1050,18),(882,-450,651),(-570,315,990)),0,2,25⟩
/-- Rotation entry 4596 in the panel certificates modulo 79. -/
noncomputable def e79x4596 : Entry := ⟨((-1134,-270,213),(315,-1110,270),(138,315,1134)),0,2,42⟩
/-- Rotation entry 4597 in the panel certificates modulo 79. -/
noncomputable def e79x4597 : Entry := ⟨((-837,510,-666),(90,990,645),(834,405,-738)),0,2,58⟩
/-- Rotation entry 4598 in the panel certificates modulo 79. -/
noncomputable def e79x4598 : Entry := ⟨((-391,260,-1088),(1040,-340,-455),(-412,-1105,-116)),2,2,18⟩
/-- Rotation entry 4599 in the panel certificates modulo 79. -/
noncomputable def e79x4599 : Entry := ⟨((-580,935,-440),(913,700,284),(484,-200,-1063)),2,2,40⟩
/-- Rotation entry 4600 in the panel certificates modulo 79. -/
noncomputable def e79x4600 : Entry := ⟨((-284,-1100,-337),(1120,-185,-340),(-263,400,-1084)),2,2,71⟩
/-- Rotation entry 4601 in the panel certificates modulo 79. -/
noncomputable def e79x4601 : Entry := ⟨((-270,-1110,-315),(-510,405,-990),(-1035,90,570)),0,0,30⟩
/-- Rotation entry 4602 in the panel certificates modulo 79. -/
noncomputable def e79x4602 : Entry := ⟨((-990,315,-570),(510,-270,-1035),(405,1110,-90)),0,0,34⟩
/-- Rotation entry 4603 in the panel certificates modulo 79. -/
noncomputable def e79x4603 : Entry := ⟨((-990,-90,645),(-165,1170,-90),(630,165,990)),0,0,65⟩
/-- Rotation entry 4604 in the panel certificates modulo 79. -/
noncomputable def e79x4604 : Entry := ⟨((-90,-990,645),(-165,-630,-990),(-1170,165,90)),0,0,77⟩
/-- Rotation entry 4605 in the panel certificates modulo 79. -/
noncomputable def e79x4605 : Entry := ⟨((-1170,90,-165),(-90,645,990),(-165,-990,630)),0,0,78⟩
/-- Rotation entry 4606 in the panel certificates modulo 79. -/
noncomputable def e79x4606 : Entry := ⟨((-935,580,440),(680,440,865),(-260,-935,680)),2,0,1⟩
/-- Rotation entry 4607 in the panel certificates modulo 79. -/
noncomputable def e79x4607 : Entry := ⟨((-865,-760,280),(280,-665,-940),(760,-620,665)),2,0,9⟩
/-- Rotation entry 4608 in the panel certificates modulo 79. -/
noncomputable def e79x4608 : Entry := ⟨((-935,-260,680),(440,680,865),(580,-935,440)),2,0,40⟩
/-- Rotation entry 4609 in the panel certificates modulo 79. -/
noncomputable def e79x4609 : Entry := ⟨((-455,-560,-940),(340,-1040,455),(1040,95,-560)),2,0,45⟩
/-- Rotation entry 4610 in the panel certificates modulo 79. -/
noncomputable def e79x4610 : Entry := ⟨((-260,340,-1105),(340,1105,260),(-1105,260,340)),2,0,55⟩
/-- Rotation entry 4611 in the panel certificates modulo 79. -/
noncomputable def e79x4611 : Entry := ⟨((340,-185,-1120),(-920,640,-385),(-665,-980,-40)),2,0,63⟩
/-- Rotation entry 4612 in the panel certificates modulo 79. -/
noncomputable def e79x4612 : Entry := ⟨((270,-315,-1110),(213,1134,-270),(-1134,138,-315)),0,1,24⟩
/-- Rotation entry 4613 in the panel certificates modulo 79. -/
noncomputable def e79x4613 : Entry := ⟨((-1035,-570,-90),(522,-846,-645),(246,-603,990)),0,4,24⟩
/-- Rotation entry 4614 in the panel certificates modulo 79. -/
noncomputable def e79x4614 : Entry := ⟨((-1029,-378,450),(522,-171,1050),(-270,1110,315)),0,4,27⟩
/-- Rotation entry 4615 in the panel certificates modulo 79. -/
noncomputable def e79x4615 : Entry := ⟨((-1029,522,-270),(-378,-171,1110),(-450,-1050,-315)),0,4,50⟩
/-- Rotation entry 4616 in the panel certificates modulo 79. -/
noncomputable def e79x4616 : Entry := ⟨((459,-462,-990),(-462,891,-630),(-990,-630,-165)),0,4,71⟩
/-- Rotation entry 4617 in the panel certificates modulo 79. -/
noncomputable def e79x4617 : Entry := ⟨((-95,-1040,560),(-176,568,1025),(1168,1,200)),2,4,18⟩
/-- Rotation entry 4618 in the panel certificates modulo 79. -/
noncomputable def e79x4618 : Entry := ⟨((-510,-990,-405),(270,315,-1110),(-1035,570,-90)),0,0,31⟩
/-- Rotation entry 4619 in the panel certificates modulo 79. -/
noncomputable def e79x4619 : Entry := ⟨((-990,-570,-315),(-510,1035,-270),(-405,90,1110)),0,0,38⟩
/-- Rotation entry 4620 in the panel certificates modulo 79. -/
noncomputable def e79x4620 : Entry := ⟨((-260,-935,680),(680,440,865),(-935,580,440)),2,0,1⟩
/-- Rotation entry 4621 in the panel certificates modulo 79. -/
noncomputable def e79x4621 : Entry := ⟨((-760,620,-665),(-280,665,940),(-865,-760,280)),2,0,9⟩
/-- Rotation entry 4622 in the panel certificates modulo 79. -/
noncomputable def e79x4622 : Entry := ⟨((-1040,-545,-160),(260,-160,-1145),(-505,1040,-260)),2,0,30⟩
/-- Rotation entry 4623 in the panel certificates modulo 79. -/
noncomputable def e79x4623 : Entry := ⟨((-260,-815,-820),(-220,860,-785),(-1135,20,340)),2,0,34⟩
/-- Rotation entry 4624 in the panel certificates modulo 79. -/
noncomputable def e79x4624 : Entry := ⟨((-860,505,-640),(295,1060,440),(-760,-160,895)),2,0,61⟩
/-- Rotation entry 4625 in the panel certificates modulo 79. -/
noncomputable def e79x4625 : Entry := ⟨((-200,-935,-700),(1025,200,-560),(-560,700,-775)),2,0,66⟩
/-- Rotation entry 4626 in the panel certificates modulo 79. -/
noncomputable def e79x4626 : Entry := ⟨((505,-860,-640),(1060,295,440),(-160,-760,895)),2,0,76⟩
/-- Rotation entry 4627 in the panel certificates modulo 79. -/
noncomputable def e79x4627 : Entry := ⟨((-462,459,-990),(891,-462,-630),(-630,-990,-165)),0,1,60⟩
/-- Rotation entry 4628 in the panel certificates modulo 79. -/
noncomputable def e79x4628 : Entry := ⟨((726,-882,315),(-630,-165,990),(-693,-774,-570)),0,1,64⟩
/-- Rotation entry 4629 in the panel certificates modulo 79. -/
noncomputable def e79x4629 : Entry := ⟨((522,-846,-645),(-246,603,-990),(-1035,-570,-90)),0,4,24⟩
/-- Rotation entry 4630 in the panel certificates modulo 79. -/
noncomputable def e79x4630 : Entry := ⟨((834,-837,-90),(405,510,-990),(-738,-666,-645)),0,4,36⟩
/-- Rotation entry 4631 in the panel certificates modulo 79. -/
noncomputable def e79x4631 : Entry := ⟨((-603,-846,570),(246,522,1035),(-990,645,-90)),0,4,60⟩
/-- Rotation entry 4632 in the panel certificates modulo 79. -/
noncomputable def e79x4632 : Entry := ⟨((-1098,-186,405),(-414,27,-1110),(165,-1170,-90)),0,4,64⟩
/-- Rotation entry 4633 in the panel certificates modulo 79. -/
noncomputable def e79x4633 : Entry := ⟨((-395,790,-790),(158,869,790),(-1106,-158,395)),2,1,0⟩
/-- Rotation entry 4634 in the panel certificates modulo 79. -/
noncomputable def e79x4634 : Entry := ⟨((-500,175,-1060),(-71,-1172,-160),(-1072,-4,505)),2,4,36⟩
/-- Rotation entry 4635 in the panel certificates modulo 79. -/
noncomputable def e79x4635 : Entry := ⟨((-560,-455,-940),(-1040,340,455),(-95,-1040,560)),2,0,18⟩
/-- Rotation entry 4636 in the panel certificates modulo 79. -/
noncomputable def e79x4636 : Entry := ⟨((-1050,450,-315),(-450,-315,1050),(-315,-1050,-450)),0,0,52⟩
/-- Rotation entry 4637 in the panel certificates modulo 79. -/
noncomputable def e79x4637 : Entry := ⟨((-505,-160,1060),(860,-760,295),(-640,-895,-440)),2,0,49⟩
/-- Rotation entry 4638 in the panel certificates modulo 79. -/
noncomputable def e79x4638 : Entry := ⟨((-640,-385,-920),(185,-1120,340),(-980,40,665)),2,0,60⟩
/-- Rotation entry 4639 in the panel certificates modulo 79. -/
noncomputable def e79x4639 : Entry := ⟨((-378,-1029,450),(-171,522,1050),(1110,-270,315)),0,1,36⟩
/-- Rotation entry 4640 in the panel certificates modulo 79. -/
noncomputable def e79x4640 : Entry := ⟨((0,1185,0),(-948,0,711),(-711,0,-948)),0,2,0⟩
/-- Rotation entry 4641 in the panel certificates modulo 79. -/
noncomputable def e79x4641 : Entry := ⟨((315,1110,270),(-570,-90,1035),(-990,405,-510)),0,0,1⟩
/-- Rotation entry 4642 in the panel certificates modulo 79. -/
noncomputable def e79x4642 : Entry := ⟨((-270,-315,-1110),(1035,-570,-90),(510,990,-405)),0,0,17⟩
/-- Rotation entry 4643 in the panel certificates modulo 79. -/
noncomputable def e79x4643 : Entry := ⟨((-570,990,315),(1035,510,270),(-90,-405,1110)),0,0,22⟩
/-- Rotation entry 4644 in the panel certificates modulo 79. -/
noncomputable def e79x4644 : Entry := ⟨((-90,1110,405),(570,-315,990),(-1035,-270,510)),0,0,23⟩
/-- Rotation entry 4645 in the panel certificates modulo 79. -/
noncomputable def e79x4645 : Entry := ⟨((-1110,270,-315),(-90,-1035,-570),(405,510,-990)),0,0,36⟩
/-- Rotation entry 4646 in the panel certificates modulo 79. -/
noncomputable def e79x4646 : Entry := ⟨((-315,570,-990),(-270,-1035,-510),(1110,-90,-405)),0,0,44⟩
/-- Rotation entry 4647 in the panel certificates modulo 79. -/
noncomputable def e79x4647 : Entry := ⟨((165,1170,90),(630,-165,990),(-990,90,645)),0,0,57⟩
/-- Rotation entry 4648 in the panel certificates modulo 79. -/
noncomputable def e79x4648 : Entry := ⟨((-90,990,645),(165,-630,990),(-1170,-165,90)),0,0,63⟩
/-- Rotation entry 4649 in the panel certificates modulo 79. -/
noncomputable def e79x4649 : Entry := ⟨((165,1170,-90),(990,-90,645),(-630,165,990)),0,0,68⟩
/-- Rotation entry 4650 in the panel certificates modulo 79. -/
noncomputable def e79x4650 : Entry := ⟨((-990,-630,165),(-90,-165,-1170),(-645,990,-90)),0,0,69⟩
/-- Rotation entry 4651 in the panel certificates modulo 79. -/
noncomputable def e79x4651 : Entry := ⟨((-1100,-400,185),(25,440,1100),(-440,1025,-400)),4,0,18⟩
/-- Rotation entry 4652 in the panel certificates modulo 79. -/
noncomputable def e79x4652 : Entry := ⟨((185,640,-980),(1120,-385,-40),(-340,-920,-665)),4,0,24⟩
/-- Rotation entry 4653 in the panel certificates modulo 79. -/
noncomputable def e79x4653 : Entry := ⟨((-665,920,-340),(40,-385,-1120),(980,640,-185)),4,0,33⟩
/-- Rotation entry 4654 in the panel certificates modulo 79. -/
noncomputable def e79x4654 : Entry := ⟨((-400,-1025,-440),(-185,-400,1100),(-1100,440,-25)),4,0,39⟩
/-- Rotation entry 4655 in the panel certificates modulo 79. -/
noncomputable def e79x4655 : Entry := ⟨((-1025,-400,440),(-400,-185,-1100),(-440,1100,-25)),4,0,48⟩
/-- Rotation entry 4656 in the panel certificates modulo 79. -/
noncomputable def e79x4656 : Entry := ⟨((-505,640,-860),(-160,895,760),(-1060,-440,295)),4,0,73⟩
/-- Rotation entry 4657 in the panel certificates modulo 79. -/
noncomputable def e79x4657 : Entry := ⟨((270,1035,-510),(918,-510,-549),(-699,-270,-918)),0,3,6⟩
/-- Rotation entry 4658 in the panel certificates modulo 79. -/
noncomputable def e79x4658 : Entry := ⟨((-834,90,837),(405,-990,510),(-738,-645,-666)),0,3,10⟩
/-- Rotation entry 4659 in the panel certificates modulo 79. -/
noncomputable def e79x4659 : Entry := ⟨((-1131,-90,-342),(-90,-1035,570),(-342,570,981)),0,3,14⟩
/-- Rotation entry 4660 in the panel certificates modulo 79. -/
noncomputable def e79x4660 : Entry := ⟨((-651,-450,-882),(990,-315,-570),(-18,-1050,549)),0,3,16⟩
/-- Rotation entry 4661 in the panel certificates modulo 79. -/
noncomputable def e79x4661 : Entry := ⟨((-1134,270,-213),(138,-315,-1134),(-315,-1110,270)),0,3,47⟩
/-- Rotation entry 4662 in the panel certificates modulo 79. -/
noncomputable def e79x4662 : Entry := ⟨((462,990,459),(-630,-165,990),(-891,630,-462)),0,3,64⟩
/-- Rotation entry 4663 in the panel certificates modulo 79. -/
noncomputable def e79x4663 : Entry := ⟨((395,790,790),(158,790,-869),(-1106,395,158)),4,3,0⟩
/-- Rotation entry 4664 in the panel certificates modulo 79. -/
noncomputable def e79x4664 : Entry := ⟨((-395,-790,-790),(1106,-395,-158),(158,790,-869)),4,3,0⟩
/-- Rotation entry 4665 in the panel certificates modulo 79. -/
noncomputable def e79x4665 : Entry := ⟨((-510,405,-990),(-270,-1110,-315),(1035,-90,-570)),0,0,30⟩
/-- Rotation entry 4666 in the panel certificates modulo 79. -/
noncomputable def e79x4666 : Entry := ⟨((-405,-90,-1110),(-510,-1035,270),(990,-570,-315)),0,0,35⟩
/-- Rotation entry 4667 in the panel certificates modulo 79. -/
noncomputable def e79x4667 : Entry := ⟨((-1050,450,315),(-315,-1050,450),(-450,-315,-1050)),0,0,54⟩
/-- Rotation entry 4668 in the panel certificates modulo 79. -/
noncomputable def e79x4668 : Entry := ⟨((340,20,-1135),(785,-860,220),(-820,-815,-260)),4,0,23⟩
/-- Rotation entry 4669 in the panel certificates modulo 79. -/
noncomputable def e79x4669 : Entry := ⟨((40,-385,-1120),(665,-920,340),(-980,-640,185)),4,0,33⟩
/-- Rotation entry 4670 in the panel certificates modulo 79. -/
noncomputable def e79x4670 : Entry := ⟨((-860,-640,-505),(760,-895,-160),(295,440,-1060)),4,0,57⟩
/-- Rotation entry 4671 in the panel certificates modulo 79. -/
noncomputable def e79x4671 : Entry := ⟨((-440,-295,-1060),(895,-760,-160),(640,860,-505)),4,0,63⟩
/-- Rotation entry 4672 in the panel certificates modulo 79. -/
noncomputable def e79x4672 : Entry := ⟨((-260,-220,-1135),(815,-860,-20),(820,785,-340)),4,0,75⟩
/-- Rotation entry 4673 in the panel certificates modulo 79. -/
noncomputable def e79x4673 : Entry := ⟨((-510,-918,-549),(1035,-270,-510),(-270,699,-918)),0,5,32⟩
/-- Rotation entry 4674 in the panel certificates modulo 79. -/
noncomputable def e79x4674 : Entry := ⟨((790,395,-790),(-395,1106,158),(-790,-158,-869)),4,5,0⟩
/-- Rotation entry 4675 in the panel certificates modulo 79. -/
noncomputable def e79x4675 : Entry := ⟨((-405,-1110,-90),(510,-270,1035),(-990,315,570)),0,0,16⟩
/-- Rotation entry 4676 in the panel certificates modulo 79. -/
noncomputable def e79x4676 : Entry := ⟨((-160,-545,-1040),(260,-1040,505),(1145,160,-260)),4,0,1⟩
/-- Rotation entry 4677 in the panel certificates modulo 79. -/
noncomputable def e79x4677 : Entry := ⟨((175,-700,-940),(500,-815,700),(-1060,-500,175)),4,0,47⟩
/-- Rotation entry 4678 in the panel certificates modulo 79. -/
noncomputable def e79x4678 : Entry := ⟨((90,405,-1110),(-165,-1098,-414),(-1170,186,-27)),0,5,22⟩
/-- Rotation entry 4679 in the panel certificates modulo 79. -/
noncomputable def e79x4679 : Entry := ⟨((-570,990,-315),(-90,-405,-1110),(1035,510,-270)),0,0,28⟩
/-- Rotation entry 4680 in the panel certificates modulo 79. -/
noncomputable def e79x4680 : Entry := ⟨((-1110,405,-90),(-315,-990,-570),(270,510,-1035)),0,0,48⟩
/-- Rotation entry 4681 in the panel certificates modulo 79. -/
noncomputable def e79x4681 : Entry := ⟨((-440,25,-1100),(-400,1100,185),(-1025,-440,400)),1,0,6⟩
/-- Rotation entry 4682 in the panel certificates modulo 79. -/
noncomputable def e79x4682 : Entry := ⟨((-865,-280,-760),(-280,-940,665),(-760,665,620)),1,0,13⟩
/-- Rotation entry 4683 in the panel certificates modulo 79. -/
noncomputable def e79x4683 : Entry := ⟨((-500,175,1060),(815,-700,500),(-700,-940,-175)),1,0,14⟩
/-- Rotation entry 4684 in the panel certificates modulo 79. -/
noncomputable def e79x4684 : Entry := ⟨((-95,-560,-1040),(1040,455,-340),(-560,940,-455)),1,0,19⟩
/-- Rotation entry 4685 in the panel certificates modulo 79. -/
noncomputable def e79x4685 : Entry := ⟨((-815,-500,700),(-500,1060,175),(-700,-175,-940)),1,0,33⟩
/-- Rotation entry 4686 in the panel certificates modulo 79. -/
noncomputable def e79x4686 : Entry := ⟨((-440,295,1060),(640,-860,505),(-895,-760,-160)),1,0,58⟩
/-- Rotation entry 4687 in the panel certificates modulo 79. -/
noncomputable def e79x4687 : Entry := ⟨((-935,700,-200),(-200,-560,-1025),(700,775,-560)),1,0,73⟩
/-- Rotation entry 4688 in the panel certificates modulo 79. -/
noncomputable def e79x4688 : Entry := ⟨((-1120,-340,185),(-40,665,980),(385,-920,640)),1,0,75⟩
/-- Rotation entry 4689 in the panel certificates modulo 79. -/
noncomputable def e79x4689 : Entry := ⟨((-400,-440,-1025),(1100,25,-440),(-185,1100,-400)),4,0,13⟩
/-- Rotation entry 4690 in the panel certificates modulo 79. -/
noncomputable def e79x4690 : Entry := ⟨((-980,185,-640),(-40,1120,385),(665,340,-920)),4,0,14⟩
/-- Rotation entry 4691 in the panel certificates modulo 79. -/
noncomputable def e79x4691 : Entry := ⟨((-280,865,760),(665,760,-620),(-940,280,-665)),4,0,19⟩
/-- Rotation entry 4692 in the panel certificates modulo 79. -/
noncomputable def e79x4692 : Entry := ⟨((-785,-340,-820),(-220,1135,-260),(-860,20,815)),4,0,58⟩
/-- Rotation entry 4693 in the panel certificates modulo 79. -/
noncomputable def e79x4693 : Entry := ⟨((-918,510,549),(699,270,918),(-270,-1035,510)),0,3,6⟩
/-- Rotation entry 4694 in the panel certificates modulo 79. -/
noncomputable def e79x4694 : Entry := ⟨((-486,405,-1002),(1077,90,-486),(90,1110,405)),0,3,18⟩
/-- Rotation entry 4695 in the panel certificates modulo 79. -/
noncomputable def e79x4695 : Entry := ⟨((-270,315,1110),(-522,-1050,171),(-1029,450,-378)),0,3,24⟩
/-- Rotation entry 4696 in the panel certificates modulo 79. -/
noncomputable def e79x4696 : Entry := ⟨((-1110,90,405),(27,1170,-186),(414,165,1098)),0,3,44⟩
/-- Rotation entry 4697 in the panel certificates modulo 79. -/
noncomputable def e79x4697 : Entry := ⟨((-138,315,1134),(-315,-1110,270),(-1134,270,-213)),0,3,47⟩
/-- Rotation entry 4698 in the panel certificates modulo 79. -/
noncomputable def e79x4698 : Entry := ⟨((-990,165,-630),(459,990,-462),(-462,630,891)),0,3,75⟩
/-- Rotation entry 4699 in the panel certificates modulo 79. -/
noncomputable def e79x4699 : Entry := ⟨((-315,570,-990),(450,-882,-651),(-1050,-549,18)),0,5,44⟩
/-- Rotation entry 4700 in the panel certificates modulo 79. -/
noncomputable def e79x4700 : Entry := ⟨((-165,-630,-990),(-990,-462,459),(-630,891,-462)),0,5,77⟩
/-- Rotation entry 4701 in the panel certificates modulo 79. -/
noncomputable def e79x4701 : Entry := ⟨((90,645,990),(165,-990,630),(-1170,-90,165)),0,0,79⟩
/-- Rotation entry 4702 in the panel certificates modulo 79. -/
noncomputable def e79x4702 : Entry := ⟨((-1040,260,-505),(160,1145,260),(545,160,-1040)),4,0,10⟩
/-- Rotation entry 4703 in the panel certificates modulo 79. -/
noncomputable def e79x4703 : Entry := ⟨((-680,260,935),(865,680,440),(-440,935,-580)),4,0,17⟩
/-- Rotation entry 4704 in the panel certificates modulo 79. -/
noncomputable def e79x4704 : Entry := ⟨((-1120,385,40),(-340,-920,-665),(185,640,-980)),4,0,24⟩
/-- Rotation entry 4705 in the panel certificates modulo 79. -/
noncomputable def e79x4705 : Entry := ⟨((-640,920,-385),(980,665,-40),(185,-340,-1120)),1,0,57⟩
/-- Rotation entry 4706 in the panel certificates modulo 79. -/
noncomputable def e79x4706 : Entry := ⟨((-185,-340,-1120),(980,-665,40),(-640,-920,385)),4,0,64⟩
/-- Rotation entry 4707 in the panel certificates modulo 79. -/
noncomputable def e79x4707 : Entry := ⟨((-891,-630,-462),(462,-990,459),(-630,165,990)),0,3,68⟩
/-- Rotation entry 4708 in the panel certificates modulo 79. -/
noncomputable def e79x4708 : Entry := ⟨((-158,-395,-1106),(869,-790,158),(790,790,-395)),1,3,0⟩
/-- Rotation entry 4709 in the panel certificates modulo 79. -/
noncomputable def e79x4709 : Entry := ⟨((165,414,-1098),(1170,27,186),(-90,1110,405)),0,5,23⟩
/-- Rotation entry 4710 in the panel certificates modulo 79. -/
noncomputable def e79x4710 : Entry := ⟨((-1100,400,-185),(25,-440,-1100),(440,1025,-400)),1,0,23⟩
/-- Rotation entry 4711 in the panel certificates modulo 79. -/
noncomputable def e79x4711 : Entry := ⟨((-785,-340,-820),(-860,20,815),(-220,1135,-260)),4,0,58⟩
/-- Rotation entry 4712 in the panel certificates modulo 79. -/
noncomputable def e79x4712 : Entry := ⟨((-700,-940,-175),(815,-700,500),(-500,175,1060)),1,0,14⟩
/-- Rotation entry 4713 in the panel certificates modulo 79. -/
noncomputable def e79x4713 : Entry := ⟨((-1135,20,-340),(260,815,-820),(220,-860,-785)),1,0,16⟩
/-- Rotation entry 4714 in the panel certificates modulo 79. -/
noncomputable def e79x4714 : Entry := ⟨((-790,790,-395),(-158,395,1106),(-869,-790,158)),4,2,0⟩
/-- Rotation entry 4715 in the panel certificates modulo 79. -/
noncomputable def e79x4715 : Entry := ⟨((-340,260,-1105),(1105,340,-260),(260,-1105,-340)),1,0,56⟩
/-- Rotation entry 4716 in the panel certificates modulo 79. -/
noncomputable def e79x4716 : Entry := ⟨((-510,990,-405),(-666,-645,-738),(-837,-90,834)),0,2,24⟩
/-- Rotation entry 4717 in the panel certificates modulo 79. -/
noncomputable def e79x4717 : Entry := ⟨((-603,990,246),(570,90,1035),(-846,-645,522)),0,2,47⟩
/-- Rotation entry 4718 in the panel certificates modulo 79. -/
noncomputable def e79x4718 : Entry := ⟨((790,790,395),(395,-790,790),(-790,395,790)),2,0,0⟩
/-- Rotation entry 4719 in the panel certificates modulo 79. -/
noncomputable def e79x4719 : Entry := ⟨((395,790,790),(790,-790,395),(-790,-395,790)),4,0,0⟩
/-- Rotation entry 4720 in the panel certificates modulo 79. -/
noncomputable def e79x4720 : Entry := ⟨((-315,-270,1110),(-990,-510,-405),(-570,1035,90)),0,0,4⟩
/-- Rotation entry 4721 in the panel certificates modulo 79. -/
noncomputable def e79x4721 : Entry := ⟨((-270,510,1035),(-1110,-405,-90),(-315,990,-570)),0,0,7⟩
/-- Rotation entry 4722 in the panel certificates modulo 79. -/
noncomputable def e79x4722 : Entry := ⟨((990,315,570),(405,-1110,-90),(-510,-270,1035)),0,0,9⟩
/-- Rotation entry 4723 in the panel certificates modulo 79. -/
noncomputable def e79x4723 : Entry := ⟨((510,-270,1035),(-405,-1110,-90),(-990,315,570)),0,0,16⟩
/-- Rotation entry 4724 in the panel certificates modulo 79. -/
noncomputable def e79x4724 : Entry := ⟨((-90,1110,-405),(1035,270,510),(-570,315,990)),0,0,25⟩
/-- Rotation entry 4725 in the panel certificates modulo 79. -/
noncomputable def e79x4725 : Entry := ⟨((1035,570,-90),(510,-990,-405),(270,-315,1110)),0,0,26⟩
/-- Rotation entry 4726 in the panel certificates modulo 79. -/
noncomputable def e79x4726 : Entry := ⟨((-1035,270,510),(-570,-315,-990),(90,1110,-405)),0,0,32⟩
/-- Rotation entry 4727 in the panel certificates modulo 79. -/
noncomputable def e79x4727 : Entry := ⟨((-405,510,-990),(1110,270,-315),(-90,1035,570)),0,0,37⟩
/-- Rotation entry 4728 in the panel certificates modulo 79. -/
noncomputable def e79x4728 : Entry := ⟨((-315,1110,-270),(-990,-405,-510),(570,-90,-1035)),0,0,42⟩
/-- Rotation entry 4729 in the panel certificates modulo 79. -/
noncomputable def e79x4729 : Entry := ⟨((570,1035,-90),(990,-510,405),(-315,270,1110)),0,0,43⟩
/-- Rotation entry 4730 in the panel certificates modulo 79. -/
noncomputable def e79x4730 : Entry := ⟨((-990,405,510),(-570,-90,-1035),(315,1110,-270)),0,0,47⟩
/-- Rotation entry 4731 in the panel certificates modulo 79. -/
noncomputable def e79x4731 : Entry := ⟨((-315,-450,1050),(-1050,-315,-450),(-450,1050,315)),0,0,51⟩
/-- Rotation entry 4732 in the panel certificates modulo 79. -/
noncomputable def e79x4732 : Entry := ⟨((-450,-315,1050),(-1050,450,-315),(315,1050,450)),0,0,52⟩
/-- Rotation entry 4733 in the panel certificates modulo 79. -/
noncomputable def e79x4733 : Entry := ⟨((630,990,165),(990,-645,90),(-165,-90,1170)),0,0,60⟩
/-- Rotation entry 4734 in the panel certificates modulo 79. -/
noncomputable def e79x4734 : Entry := ⟨((990,630,165),(645,-990,-90),(-90,-165,1170)),0,0,71⟩
/-- Rotation entry 4735 in the panel certificates modulo 79. -/
noncomputable def e79x4735 : Entry := ⟨((645,90,990),(-90,-1170,165),(-990,165,630)),0,0,72⟩
/-- Rotation entry 4736 in the panel certificates modulo 79. -/
noncomputable def e79x4736 : Entry := ⟨((-165,630,990),(-1170,-165,-90),(-90,990,-645)),0,0,80⟩
/-- Rotation entry 4737 in the panel certificates modulo 79. -/
noncomputable def e79x4737 : Entry := ⟨((-580,935,440),(-935,-260,-680),(440,680,-865)),1,0,10⟩
/-- Rotation entry 4738 in the panel certificates modulo 79. -/
noncomputable def e79x4738 : Entry := ⟨((-340,920,665),(185,-640,980),(-1120,-385,-40)),1,0,17⟩
/-- Rotation entry 4739 in the panel certificates modulo 79. -/
noncomputable def e79x4739 : Entry := ⟨((940,175,700),(175,1060,-500),(-700,500,815)),1,0,31⟩
/-- Rotation entry 4740 in the panel certificates modulo 79. -/
noncomputable def e79x4740 : Entry := ⟨((-400,1025,440),(185,-400,1100),(-1100,-440,25)),1,0,34⟩
/-- Rotation entry 4741 in the panel certificates modulo 79. -/
noncomputable def e79x4741 : Entry := ⟨((-815,820,-260),(860,785,-220),(-20,340,1135)),1,0,45⟩
/-- Rotation entry 4742 in the panel certificates modulo 79. -/
noncomputable def e79x4742 : Entry := ⟨((1040,560,95),(455,-940,560),(-340,455,1040)),1,0,48⟩
/-- Rotation entry 4743 in the panel certificates modulo 79. -/
noncomputable def e79x4743 : Entry := ⟨((90,1077,486),(-405,486,-1002),(1110,90,-405)),0,5,3⟩
/-- Rotation entry 4744 in the panel certificates modulo 79. -/
noncomputable def e79x4744 : Entry := ⟨((-90,1035,-570),(-645,-522,-846),(990,-246,-603)),0,5,11⟩
/-- Rotation entry 4745 in the panel certificates modulo 79. -/
noncomputable def e79x4745 : Entry := ⟨((-90,1131,-342),(-570,-342,-981),(-1035,90,570)),0,5,30⟩
/-- Rotation entry 4746 in the panel certificates modulo 79. -/
noncomputable def e79x4746 : Entry := ⟨((-560,940,-455),(-700,-721,-628),(-775,-28,896)),1,5,19⟩
/-- Rotation entry 4747 in the panel certificates modulo 79. -/
noncomputable def e79x4747 : Entry := ⟨((440,1025,-400),(895,-584,-512),(640,112,991)),1,5,23⟩
/-- Rotation entry 4748 in the panel certificates modulo 79. -/
noncomputable def e79x4748 : Entry := ⟨((90,1110,405),(1035,-270,510),(-570,-315,990)),0,0,18⟩
/-- Rotation entry 4749 in the panel certificates modulo 79. -/
noncomputable def e79x4749 : Entry := ⟨((405,990,510),(90,-570,1035),(-1110,315,270)),0,0,33⟩
/-- Rotation entry 4750 in the panel certificates modulo 79. -/
noncomputable def e79x4750 : Entry := ⟨((-1170,90,165),(-90,645,-990),(165,990,630)),0,0,59⟩
/-- Rotation entry 4751 in the panel certificates modulo 79. -/
noncomputable def e79x4751 : Entry := ⟨((-665,280,940),(-760,-865,-280),(-620,760,-665)),1,0,2⟩
/-- Rotation entry 4752 in the panel certificates modulo 79. -/
noncomputable def e79x4752 : Entry := ⟨((260,1040,-505),(1145,-160,260),(-160,545,1040)),1,0,8⟩
/-- Rotation entry 4753 in the panel certificates modulo 79. -/
noncomputable def e79x4753 : Entry := ⟨((-700,815,500),(175,-500,1060),(940,700,175)),1,0,21⟩
/-- Rotation entry 4754 in the panel certificates modulo 79. -/
noncomputable def e79x4754 : Entry := ⟨((935,680,260),(440,-865,680),(-580,440,935)),1,0,36⟩
/-- Rotation entry 4755 in the panel certificates modulo 79. -/
noncomputable def e79x4755 : Entry := ⟨((-1135,260,-220),(-340,-820,785),(20,815,860)),1,0,61⟩
/-- Rotation entry 4756 in the panel certificates modulo 79. -/
noncomputable def e79x4756 : Entry := ⟨((815,860,20),(-820,785,-340),(-260,220,1135)),1,0,70⟩
/-- Rotation entry 4757 in the panel certificates modulo 79. -/
noncomputable def e79x4757 : Entry := ⟨((-400,-185,1100),(-1025,-400,-440),(-440,1100,25)),3,0,2⟩
/-- Rotation entry 4758 in the panel certificates modulo 79. -/
noncomputable def e79x4758 : Entry := ⟨((-620,665,760),(760,-280,865),(-665,-940,280)),3,0,3⟩
/-- Rotation entry 4759 in the panel certificates modulo 79. -/
noncomputable def e79x4759 : Entry := ⟨((-260,935,-680),(-935,-580,-440),(-680,440,865)),3,0,8⟩
/-- Rotation entry 4760 in the panel certificates modulo 79. -/
noncomputable def e79x4760 : Entry := ⟨((-815,500,700),(-700,175,-940),(500,1060,-175)),3,0,10⟩
/-- Rotation entry 4761 in the panel certificates modulo 79. -/
noncomputable def e79x4761 : Entry := ⟨((440,865,680),(-580,-440,935),(935,-680,260)),3,0,11⟩
/-- Rotation entry 4762 in the panel certificates modulo 79. -/
noncomputable def e79x4762 : Entry := ⟨((-340,1135,20),(-820,-260,815),(-785,-220,-860)),3,0,19⟩
/-- Rotation entry 4763 in the panel certificates modulo 79. -/
noncomputable def e79x4763 : Entry := ⟨((-760,865,-280),(665,280,-940),(620,760,665)),3,0,41⟩
/-- Rotation entry 4764 in the panel certificates modulo 79. -/
noncomputable def e79x4764 : Entry := ⟨((20,1135,-340),(860,220,785),(-815,260,820)),3,0,48⟩
/-- Rotation entry 4765 in the panel certificates modulo 79. -/
noncomputable def e79x4765 : Entry := ⟨((-1025,560,-200),(-200,-700,-935),(560,775,-700)),3,0,57⟩
/-- Rotation entry 4766 in the panel certificates modulo 79. -/
noncomputable def e79x4766 : Entry := ⟨((185,1120,-340),(980,40,665),(-640,385,920)),3,0,61⟩
/-- Rotation entry 4767 in the panel certificates modulo 79. -/
noncomputable def e79x4767 : Entry := ⟨((-340,820,785),(20,-815,860),(-1135,-260,-220)),3,0,66⟩
/-- Rotation entry 4768 in the panel certificates modulo 79. -/
noncomputable def e79x4768 : Entry := ⟨((-385,640,920),(-40,-980,665),(-1120,-185,-340)),3,0,74⟩
/-- Rotation entry 4769 in the panel certificates modulo 79. -/
noncomputable def e79x4769 : Entry := ⟨((-220,1135,260),(785,340,-820),(860,-20,815)),3,0,77⟩
/-- Rotation entry 4770 in the panel certificates modulo 79. -/
noncomputable def e79x4770 : Entry := ⟨((-270,1035,-510),(918,510,549),(-699,270,918)),0,2,3⟩
/-- Rotation entry 4771 in the panel certificates modulo 79. -/
noncomputable def e79x4771 : Entry := ⟨((270,315,1110),(522,-1050,171),(-1029,-450,378)),0,2,17⟩
/-- Rotation entry 4772 in the panel certificates modulo 79. -/
noncomputable def e79x4772 : Entry := ⟨((270,-315,1110),(-522,-1050,-171),(-1029,450,378)),0,2,26⟩
/-- Rotation entry 4773 in the panel certificates modulo 79. -/
noncomputable def e79x4773 : Entry := ⟨((-18,990,651),(-549,570,-882),(1050,315,-450)),0,2,53⟩
/-- Rotation entry 4774 in the panel certificates modulo 79. -/
noncomputable def e79x4774 : Entry := ⟨((165,90,1170),(414,-1110,27),(-1098,-405,186)),0,2,66⟩
/-- Rotation entry 4775 in the panel certificates modulo 79. -/
noncomputable def e79x4775 : Entry := ⟨((-1170,186,-27),(90,405,-1110),(165,1098,414)),0,5,22⟩
/-- Rotation entry 4776 in the panel certificates modulo 79. -/
noncomputable def e79x4776 : Entry := ⟨((-556,785,692),(665,-340,920),(-808,-820,281)),1,2,11⟩
/-- Rotation entry 4777 in the panel certificates modulo 79. -/
noncomputable def e79x4777 : Entry := ⟨((-395,-790,790),(-1106,158,-395),(-158,869,790)),3,4,0⟩
/-- Rotation entry 4778 in the panel certificates modulo 79. -/
noncomputable def e79x4778 : Entry := ⟨((-450,315,-1050),(1050,450,-315),(-315,1050,450)),0,0,49⟩
/-- Rotation entry 4779 in the panel certificates modulo 79. -/
noncomputable def e79x4779 : Entry := ⟨((-340,1040,455),(1040,95,560),(455,560,-940)),1,0,3⟩
/-- Rotation entry 4780 in the panel certificates modulo 79. -/
noncomputable def e79x4780 : Entry := ⟨((-980,-185,640),(-40,-1120,-385),(-665,340,-920)),1,0,11⟩
/-- Rotation entry 4781 in the panel certificates modulo 79. -/
noncomputable def e79x4781 : Entry := ⟨((-940,-280,665),(-280,-865,-760),(-665,760,-620)),1,0,22⟩
/-- Rotation entry 4782 in the panel certificates modulo 79. -/
noncomputable def e79x4782 : Entry := ⟨((-40,665,980),(-1120,-340,185),(385,-920,640)),1,0,75⟩
/-- Rotation entry 4783 in the panel certificates modulo 79. -/
noncomputable def e79x4783 : Entry := ⟨((25,1100,-440),(440,400,1025),(-1100,185,400)),3,0,22⟩
/-- Rotation entry 4784 in the panel certificates modulo 79. -/
noncomputable def e79x4784 : Entry := ⟨((-882,651,-450),(549,18,-1050),(-570,-990,-315)),0,4,19⟩
/-- Rotation entry 4785 in the panel certificates modulo 79. -/
noncomputable def e79x4785 : Entry := ⟨((-414,27,1110),(165,-1170,90),(-1098,-186,-405)),0,4,65⟩
/-- Rotation entry 4786 in the panel certificates modulo 79. -/
noncomputable def e79x4786 : Entry := ⟨((-405,990,-510),(-1110,-315,270),(-90,-570,-1035)),0,0,10⟩
/-- Rotation entry 4787 in the panel certificates modulo 79. -/
noncomputable def e79x4787 : Entry := ⟨((-1040,160,-545),(-260,-1145,160),(-505,260,1040)),1,0,26⟩
/-- Rotation entry 4788 in the panel certificates modulo 79. -/
noncomputable def e79x4788 : Entry := ⟨((295,760,-860),(440,-895,-640),(1060,160,505)),1,0,53⟩
/-- Rotation entry 4789 in the panel certificates modulo 79. -/
noncomputable def e79x4789 : Entry := ⟨((-1100,440,25),(-185,-400,-1100),(400,1025,-440)),3,0,9⟩
/-- Rotation entry 4790 in the panel certificates modulo 79. -/
noncomputable def e79x4790 : Entry := ⟨((185,640,980),(-1120,385,-40),(340,920,-665)),3,0,26⟩
/-- Rotation entry 4791 in the panel certificates modulo 79. -/
noncomputable def e79x4791 : Entry := ⟨((-160,505,-1060),(895,-640,-440),(760,860,295)),3,0,53⟩
/-- Rotation entry 4792 in the panel certificates modulo 79. -/
noncomputable def e79x4792 : Entry := ⟨((522,1035,246),(645,-90,-990),(846,-570,603)),0,2,73⟩
/-- Rotation entry 4793 in the panel certificates modulo 79. -/
noncomputable def e79x4793 : Entry := ⟨((630,726,693),(990,-315,-570),(165,-882,774)),0,5,16⟩
/-- Rotation entry 4794 in the panel certificates modulo 79. -/
noncomputable def e79x4794 : Entry := ⟨((510,990,-405),(-990,267,-594),(-405,594,942)),0,5,17⟩
/-- Rotation entry 4795 in the panel certificates modulo 79. -/
noncomputable def e79x4795 : Entry := ⟨((-680,865,-440),(935,440,-580),(260,680,935)),1,0,5⟩
/-- Rotation entry 4796 in the panel certificates modulo 79. -/
noncomputable def e79x4796 : Entry := ⟨((-820,785,-340),(815,860,20),(-260,220,1135)),1,0,70⟩
/-- Rotation entry 4797 in the panel certificates modulo 79. -/
noncomputable def e79x4797 : Entry := ⟨((-385,1120,-40),(640,185,-980),(920,340,665)),3,0,5⟩
/-- Rotation entry 4798 in the panel certificates modulo 79. -/
noncomputable def e79x4798 : Entry := ⟨((510,990,405),(837,-90,-834),(666,-645,738)),0,2,31⟩
/-- Rotation entry 4799 in the panel certificates modulo 79. -/
noncomputable def e79x4799 : Entry := ⟨((-918,699,-270),(510,270,-1035),(-549,-918,-510)),0,4,9⟩
/-- Rotation entry 4800 in the panel certificates modulo 79. -/
noncomputable def e79x4800 : Entry := ⟨((-378,1029,450),(171,522,-1050),(-1110,-270,-315)),0,4,11⟩
/-- Rotation entry 4801 in the panel certificates modulo 79. -/
noncomputable def e79x4801 : Entry := ⟨((-213,1134,270),(-1134,-138,-315),(270,315,-1110)),0,4,31⟩
/-- Rotation entry 4802 in the panel certificates modulo 79. -/
noncomputable def e79x4802 : Entry := ⟨((-990,645,90),(246,522,-1035),(603,846,570)),0,4,66⟩
/-- Rotation entry 4803 in the panel certificates modulo 79. -/
noncomputable def e79x4803 : Entry := ⟨((-462,891,-630),(459,-462,-990),(990,630,165)),0,4,71⟩
/-- Rotation entry 4804 in the panel certificates modulo 79. -/
noncomputable def e79x4804 : Entry := ⟨((-990,651,18),(-315,-450,-1050),(-570,-882,549)),0,5,53⟩
/-- Rotation entry 4805 in the panel certificates modulo 79. -/
noncomputable def e79x4805 : Entry := ⟨((1025,560,200),(-328,200,1121),(-496,1025,-328)),1,2,65⟩
/-- Rotation entry 4806 in the panel certificates modulo 79. -/
noncomputable def e79x4806 : Entry := ⟨((-700,560,-775),(-721,-940,-28),(-628,455,896)),1,2,71⟩
/-- Rotation entry 4807 in the panel certificates modulo 79. -/
noncomputable def e79x4807 : Entry := ⟨((-808,865,56),(-400,-440,1025),(-769,-680,-592)),3,2,35⟩
/-- Rotation entry 4808 in the panel certificates modulo 79. -/
noncomputable def e79x4808 : Entry := ⟨((260,1135,-220),(-1144,220,-217),(-167,260,1144)),3,2,71⟩
/-- Rotation entry 4809 in the panel certificates modulo 79. -/
noncomputable def e79x4809 : Entry := ⟨((-1145,284,112),(160,188,1159),(260,1135,-220)),3,5,71⟩
/-- Rotation entry 4810 in the panel certificates modulo 79. -/
noncomputable def e79x4810 : Entry := ⟨((395,-790,790),(790,790,395),(790,-395,-790)),2,0,0⟩
/-- Rotation entry 4811 in the panel certificates modulo 79. -/
noncomputable def e79x4811 : Entry := ⟨((1106,395,158),(158,-790,869),(395,-790,-790)),1,2,0⟩
/-- Rotation entry 4812 in the panel certificates modulo 79. -/
noncomputable def e79x4812 : Entry := ⟨((1110,90,-405),(-315,-570,-990),(270,-1035,510)),0,0,3⟩
/-- Rotation entry 4813 in the panel certificates modulo 79. -/
noncomputable def e79x4813 : Entry := ⟨((510,-405,-990),(-1035,90,-570),(-270,-1110,315)),0,0,20⟩
/-- Rotation entry 4814 in the panel certificates modulo 79. -/
noncomputable def e79x4814 : Entry := ⟨((90,-570,1035),(405,990,510),(1110,-315,-270)),0,0,33⟩
/-- Rotation entry 4815 in the panel certificates modulo 79. -/
noncomputable def e79x4815 : Entry := ⟨((510,-270,-1035),(-990,315,-570),(-405,-1110,90)),0,0,34⟩
/-- Rotation entry 4816 in the panel certificates modulo 79. -/
noncomputable def e79x4816 : Entry := ⟨((-90,-1035,-570),(-1110,270,-315),(-405,-510,990)),0,0,36⟩
/-- Rotation entry 4817 in the panel certificates modulo 79. -/
noncomputable def e79x4817 : Entry := ⟨((-315,-990,-570),(-1110,405,-90),(-270,-510,1035)),0,0,48⟩
/-- Rotation entry 4818 in the panel certificates modulo 79. -/
noncomputable def e79x4818 : Entry := ⟨((165,-90,-1170),(-990,-645,-90),(630,-990,165)),0,0,67⟩
/-- Rotation entry 4819 in the panel certificates modulo 79. -/
noncomputable def e79x4819 : Entry := ⟨((645,-990,-90),(990,630,165),(90,165,-1170)),0,0,71⟩
/-- Rotation entry 4820 in the panel certificates modulo 79. -/
noncomputable def e79x4820 : Entry := ⟨((-1025,-400,-440),(-400,-185,1100),(440,-1100,-25)),3,0,2⟩
/-- Rotation entry 4821 in the panel certificates modulo 79. -/
noncomputable def e79x4821 : Entry := ⟨((-185,-400,-1100),(-1100,440,25),(-400,-1025,440)),3,0,9⟩
/-- Rotation entry 4822 in the panel certificates modulo 79. -/
noncomputable def e79x4822 : Entry := ⟨((440,-935,-580),(-680,260,-935),(-865,-680,440)),3,0,31⟩
/-- Rotation entry 4823 in the panel certificates modulo 79. -/
noncomputable def e79x4823 : Entry := ⟨((920,-665,-340),(-385,40,-1120),(640,980,-185)),3,0,42⟩
/-- Rotation entry 4824 in the panel certificates modulo 79. -/
noncomputable def e79x4824 : Entry := ⟨((-400,-1100,185),(440,25,1100),(1025,-440,-400)),3,0,45⟩
/-- Rotation entry 4825 in the panel certificates modulo 79. -/
noncomputable def e79x4825 : Entry := ⟨((980,-665,-40),(185,340,-1120),(-640,-920,-385)),3,0,65⟩
/-- Rotation entry 4826 in the panel certificates modulo 79. -/
noncomputable def e79x4826 : Entry := ⟨((315,-990,570),(-450,-651,-882),(1050,18,-549)),0,6,7⟩
/-- Rotation entry 4827 in the panel certificates modulo 79. -/
noncomputable def e79x4827 : Entry := ⟨((270,-1134,-213),(-315,138,-1134),(-1110,-315,270)),0,6,10⟩
/-- Rotation entry 4828 in the panel certificates modulo 79. -/
noncomputable def e79x4828 : Entry := ⟨((1035,90,-570),(570,-342,981),(-90,-1131,-342)),0,6,21⟩
/-- Rotation entry 4829 in the panel certificates modulo 79. -/
noncomputable def e79x4829 : Entry := ⟨((1035,270,-510),(-510,918,-549),(-270,-699,-918)),0,6,23⟩
/-- Rotation entry 4830 in the panel certificates modulo 79. -/
noncomputable def e79x4830 : Entry := ⟨((165,-990,-630),(-630,462,-891),(-990,-459,462)),0,6,62⟩
/-- Rotation entry 4831 in the panel certificates modulo 79. -/
noncomputable def e79x4831 : Entry := ⟨((790,395,790),(790,158,-869),(395,-1106,158)),3,6,0⟩
/-- Rotation entry 4832 in the panel certificates modulo 79. -/
noncomputable def e79x4832 : Entry := ⟨((270,-1110,315),(1035,90,-570),(-510,-405,-990)),0,0,21⟩
/-- Rotation entry 4833 in the panel certificates modulo 79. -/
noncomputable def e79x4833 : Entry := ⟨((-570,-90,-1035),(-990,405,510),(-315,-1110,270)),0,0,47⟩
/-- Rotation entry 4834 in the panel certificates modulo 79. -/
noncomputable def e79x4834 : Entry := ⟨((165,630,-990),(-1170,165,-90),(-90,-990,-645)),0,0,58⟩
/-- Rotation entry 4835 in the panel certificates modulo 79. -/
noncomputable def e79x4835 : Entry := ⟨((640,185,-980),(-385,1120,-40),(-920,-340,-665)),3,0,5⟩
/-- Rotation entry 4836 in the panel certificates modulo 79. -/
noncomputable def e79x4836 : Entry := ⟨((20,340,-1135),(-860,785,220),(-815,-820,-260)),3,0,6⟩
/-- Rotation entry 4837 in the panel certificates modulo 79. -/
noncomputable def e79x4837 : Entry := ⟨((-505,-1040,260),(260,160,1145),(1040,-545,-160)),3,0,27⟩
/-- Rotation entry 4838 in the panel certificates modulo 79. -/
noncomputable def e79x4838 : Entry := ⟨((-385,40,-1120),(-920,665,340),(-640,-980,185)),3,0,42⟩
/-- Rotation entry 4839 in the panel certificates modulo 79. -/
noncomputable def e79x4839 : Entry := ⟨((-220,-260,-1135),(-860,815,-20),(785,820,-340)),3,0,62⟩
/-- Rotation entry 4840 in the panel certificates modulo 79. -/
noncomputable def e79x4840 : Entry := ⟨((-918,-510,-549),(-270,1035,-510),(699,-270,-918)),0,2,3⟩
/-- Rotation entry 4841 in the panel certificates modulo 79. -/
noncomputable def e79x4841 : Entry := ⟨((315,-990,570),(726,630,693),(882,-165,-774)),0,2,7⟩
/-- Rotation entry 4842 in the panel certificates modulo 79. -/
noncomputable def e79x4842 : Entry := ⟨((1110,315,-270),(-378,450,-1029),(171,-1050,-522)),0,2,10⟩
/-- Rotation entry 4843 in the panel certificates modulo 79. -/
noncomputable def e79x4843 : Entry := ⟨((522,-1050,171),(270,315,1110),(1029,450,-378)),0,2,17⟩
/-- Rotation entry 4844 in the panel certificates modulo 79. -/
noncomputable def e79x4844 : Entry := ⟨((171,-1170,78),(-1170,-165,90),(78,90,1179)),0,2,63⟩
/-- Rotation entry 4845 in the panel certificates modulo 79. -/
noncomputable def e79x4845 : Entry := ⟨((790,-790,395),(395,790,790),(790,395,-790)),4,0,0⟩
/-- Rotation entry 4846 in the panel certificates modulo 79. -/
noncomputable def e79x4846 : Entry := ⟨((-315,-570,-990),(1110,90,-405),(-270,1035,-510)),0,0,3⟩
/-- Rotation entry 4847 in the panel certificates modulo 79. -/
noncomputable def e79x4847 : Entry := ⟨((-1110,-405,-90),(-270,510,1035),(315,-990,570)),0,0,7⟩
/-- Rotation entry 4848 in the panel certificates modulo 79. -/
noncomputable def e79x4848 : Entry := ⟨((-90,645,-990),(-1170,90,165),(-165,-990,-630)),0,0,59⟩
/-- Rotation entry 4849 in the panel certificates modulo 79. -/
noncomputable def e79x4849 : Entry := ⟨((-700,175,-940),(-815,500,700),(-500,-1060,175)),3,0,10⟩
/-- Rotation entry 4850 in the panel certificates modulo 79. -/
noncomputable def e79x4850 : Entry := ⟨((-545,-160,-1040),(-1040,260,505),(160,1145,-260)),3,0,40⟩
/-- Rotation entry 4851 in the panel certificates modulo 79. -/
noncomputable def e79x4851 : Entry := ⟨((405,90,-1110),(-1098,-165,-414),(186,-1170,-27)),0,2,13⟩
/-- Rotation entry 4852 in the panel certificates modulo 79. -/
noncomputable def e79x4852 : Entry := ⟨((-90,-165,-1170),(-990,-630,165),(645,-990,90)),0,0,69⟩
/-- Rotation entry 4853 in the panel certificates modulo 79. -/
noncomputable def e79x4853 : Entry := ⟨((260,-680,935),(680,865,440),(935,-440,-580)),3,0,46⟩
/-- Rotation entry 4854 in the panel certificates modulo 79. -/
noncomputable def e79x4854 : Entry := ⟨((260,-1040,-505),(1145,160,260),(160,545,-1040)),3,0,47⟩
/-- Rotation entry 4855 in the panel certificates modulo 79. -/
noncomputable def e79x4855 : Entry := ⟨((895,-160,760),(640,-505,-860),(-440,-1060,295)),3,0,59⟩
/-- Rotation entry 4856 in the panel certificates modulo 79. -/
noncomputable def e79x4856 : Entry := ⟨((-340,-785,-820),(1135,-220,-260),(20,-860,815)),3,0,64⟩
/-- Rotation entry 4857 in the panel certificates modulo 79. -/
noncomputable def e79x4857 : Entry := ⟨((-450,-651,-882),(-315,990,-570),(-1050,-18,549)),0,6,7⟩
/-- Rotation entry 4858 in the panel certificates modulo 79. -/
noncomputable def e79x4858 : Entry := ⟨((165,-990,-630),(990,459,-462),(630,-462,891)),0,6,62⟩
/-- Rotation entry 4859 in the panel certificates modulo 79. -/
noncomputable def e79x4859 : Entry := ⟨((175,-500,1060),(-700,815,500),(-940,-700,-175)),1,0,21⟩
/-- Rotation entry 4860 in the panel certificates modulo 79. -/
noncomputable def e79x4860 : Entry := ⟨((-280,-865,-760),(-940,-280,665),(665,-760,620)),1,0,22⟩
/-- Rotation entry 4861 in the panel certificates modulo 79. -/
noncomputable def e79x4861 : Entry := ⟨((-560,-95,-1040),(455,1040,-340),(940,-560,-455)),1,0,38⟩
/-- Rotation entry 4862 in the panel certificates modulo 79. -/
noncomputable def e79x4862 : Entry := ⟨((-175,-700,-940),(-1060,500,-175),(500,815,-700)),1,0,42⟩
/-- Rotation entry 4863 in the panel certificates modulo 79. -/
noncomputable def e79x4863 : Entry := ⟨((440,-295,-1060),(895,760,160),(640,-860,505)),1,0,58⟩
/-- Rotation entry 4864 in the panel certificates modulo 79. -/
noncomputable def e79x4864 : Entry := ⟨((295,-440,1060),(-860,640,505),(-760,-895,-160)),1,0,64⟩
/-- Rotation entry 4865 in the panel certificates modulo 79. -/
noncomputable def e79x4865 : Entry := ⟨((185,-980,-640),(1120,-40,385),(340,665,-920)),3,0,21⟩
/-- Rotation entry 4866 in the panel certificates modulo 79. -/
noncomputable def e79x4866 : Entry := ⟨((-440,-400,-1025),(25,1100,-440),(1100,-185,-400)),3,0,22⟩
/-- Rotation entry 4867 in the panel certificates modulo 79. -/
noncomputable def e79x4867 : Entry := ⟨((865,-280,760),(760,665,-620),(280,-940,-665)),3,0,38⟩
/-- Rotation entry 4868 in the panel certificates modulo 79. -/
noncomputable def e79x4868 : Entry := ⟨((-267,-990,594),(594,405,942),(-990,510,405)),0,2,5⟩
/-- Rotation entry 4869 in the panel certificates modulo 79. -/
noncomputable def e79x4869 : Entry := ⟨((570,-315,-990),(-882,450,-651),(-549,-1050,18)),0,2,25⟩
/-- Rotation entry 4870 in the panel certificates modulo 79. -/
noncomputable def e79x4870 : Entry := ⟨((315,-270,1110),(-1050,-522,171),(450,-1029,-378)),0,6,5⟩
/-- Rotation entry 4871 in the panel certificates modulo 79. -/
noncomputable def e79x4871 : Entry := ⟨((510,-918,549),(270,699,918),(-1035,-270,510)),0,6,23⟩
/-- Rotation entry 4872 in the panel certificates modulo 79. -/
noncomputable def e79x4872 : Entry := ⟨((405,-486,-1002),(90,1077,-486),(1110,90,405)),0,6,45⟩
/-- Rotation entry 4873 in the panel certificates modulo 79. -/
noncomputable def e79x4873 : Entry := ⟨((-340,-785,-820),(20,-860,815),(1135,-220,-260)),3,0,64⟩
/-- Rotation entry 4874 in the panel certificates modulo 79. -/
noncomputable def e79x4874 : Entry := ⟨((-340,-185,-1120),(-665,980,40),(-920,-640,385)),3,0,58⟩
/-- Rotation entry 4875 in the panel certificates modulo 79. -/
noncomputable def e79x4875 : Entry := ⟨((815,260,-820),(860,-220,785),(20,-1135,-340)),1,0,7⟩
/-- Rotation entry 4876 in the panel certificates modulo 79. -/
noncomputable def e79x4876 : Entry := ⟨((-940,-700,-175),(-700,815,500),(175,-500,1060)),1,0,21⟩
/-- Rotation entry 4877 in the panel certificates modulo 79. -/
noncomputable def e79x4877 : Entry := ⟨((90,-1110,405),(1170,27,-186),(-165,-414,-1098)),0,6,25⟩
/-- Rotation entry 4878 in the panel certificates modulo 79. -/
noncomputable def e79x4878 : Entry := ⟨((-560,-200,-1025),(-700,935,200),(-775,-700,560)),1,0,59⟩
/-- Rotation entry 4879 in the panel certificates modulo 79. -/
noncomputable def e79x4879 : Entry := ⟨((920,-640,-385),(665,980,-40),(-340,185,-1120)),1,0,80⟩
/-- Rotation entry 4880 in the panel certificates modulo 79. -/
noncomputable def e79x4880 : Entry := ⟨((-1110,-90,-405),(-414,165,1098),(27,-1170,186)),0,2,45⟩
/-- Rotation entry 4881 in the panel certificates modulo 79. -/
noncomputable def e79x4881 : Entry := ⟨((165,-630,990),(-990,462,459),(-630,-891,-462)),0,6,63⟩
/-- Rotation entry 4882 in the panel certificates modulo 79. -/
noncomputable def e79x4882 : Entry := ⟨((-395,-158,-1106),(-790,869,158),(790,790,-395)),1,6,0⟩
/-- Rotation entry 4883 in the panel certificates modulo 79. -/
noncomputable def e79x4883 : Entry := ⟨((-935,-260,-680),(-580,935,440),(-440,-680,865)),1,0,10⟩
/-- Rotation entry 4884 in the panel certificates modulo 79. -/
noncomputable def e79x4884 : Entry := ⟨((340,-785,820),(20,860,815),(-1135,-220,260)),1,0,68⟩
/-- Rotation entry 4885 in the panel certificates modulo 79. -/
noncomputable def e79x4885 : Entry := ⟨((414,165,-1098),(27,1170,186),(1110,-90,405)),0,2,6⟩
/-- Rotation entry 4886 in the panel certificates modulo 79. -/
noncomputable def e79x4886 : Entry := ⟨((980,-640,185),(40,385,1120),(-665,-920,340)),1,0,40⟩
/-- Rotation entry 4887 in the panel certificates modulo 79. -/
noncomputable def e79x4887 : Entry := ⟨((990,-510,-405),(645,666,738),(-90,-837,834)),0,5,5⟩
/-- Rotation entry 4888 in the panel certificates modulo 79. -/
noncomputable def e79x4888 : Entry := ⟨((-270,-1134,213),(-1110,315,270),(315,138,1134)),0,5,33⟩
/-- Rotation entry 4889 in the panel certificates modulo 79. -/
noncomputable def e79x4889 : Entry := ⟨((-510,-1035,270),(-405,-90,-1110),(-990,570,315)),0,0,35⟩
/-- Rotation entry 4890 in the panel certificates modulo 79. -/
noncomputable def e79x4890 : Entry := ⟨((405,-1110,90),(510,270,1035),(990,315,-570)),0,0,39⟩
/-- Rotation entry 4891 in the panel certificates modulo 79. -/
noncomputable def e79x4891 : Entry := ⟨((260,-340,-1105),(340,1105,-260),(-1105,260,-340)),1,0,49⟩
/-- Rotation entry 4892 in the panel certificates modulo 79. -/
noncomputable def e79x4892 : Entry := ⟨((990,-510,-405),(-645,-666,-738),(-90,-837,834)),0,5,5⟩
/-- Rotation entry 4893 in the panel certificates modulo 79. -/
noncomputable def e79x4893 : Entry := ⟨((990,-603,246),(90,570,1035),(-645,-846,522)),0,5,10⟩
/-- Rotation entry 4894 in the panel certificates modulo 79. -/
noncomputable def e79x4894 : Entry := ⟨((-790,-790,395),(-790,395,-790),(-395,790,790)),1,0,0⟩
/-- Rotation entry 4895 in the panel certificates modulo 79. -/
noncomputable def e79x4895 : Entry := ⟨((760,-665,-620),(865,280,760),(280,940,-665)),1,0,13⟩
/-- Rotation entry 4896 in the panel certificates modulo 79. -/
noncomputable def e79x4896 : Entry := ⟨((-1110,-90,-405),(-27,1170,-186),(414,-165,-1098)),0,2,45⟩
/-- Rotation entry 4897 in the panel certificates modulo 79. -/
noncomputable def e79x4897 : Entry := ⟨((1035,-246,522),(570,603,-846),(90,-990,-645)),0,5,63⟩
/-- Rotation entry 4898 in the panel certificates modulo 79. -/
noncomputable def e79x4898 : Entry := ⟨((865,-440,-680),(808,400,769),(-56,-1025,592)),1,2,27⟩
/-- Rotation entry 4899 in the panel certificates modulo 79. -/
noncomputable def e79x4899 : Entry := ⟨((315,-270,-1110),(-450,1029,-378),(-1050,-522,-171)),0,5,43⟩
/-- Rotation entry 4900 in the panel certificates modulo 79. -/
noncomputable def e79x4900 : Entry := ⟨((440,-865,680),(935,680,260),(580,-440,-935)),1,0,36⟩
/-- Rotation entry 4901 in the panel certificates modulo 79. -/
noncomputable def e79x4901 : Entry := ⟨((-1025,-200,-560),(-560,700,775),(-200,-935,700)),1,0,60⟩
/-- Rotation entry 4902 in the panel certificates modulo 79. -/
noncomputable def e79x4902 : Entry := ⟨((-645,-666,-738),(990,-510,-405),(90,837,-834)),0,5,5⟩
/-- Rotation entry 4903 in the panel certificates modulo 79. -/
noncomputable def e79x4903 : Entry := ⟨((-775,224,-868),(-700,-868,401),(560,-775,-700)),1,5,65⟩
/-- Rotation entry 4904 in the panel certificates modulo 79. -/
noncomputable def e79x4904 : Entry := ⟨((869,-790,-158),(158,395,-1106),(-790,-790,-395)),2,2,0⟩
/-- Rotation entry 4905 in the panel certificates modulo 79. -/
noncomputable def e79x4905 : Entry := ⟨((-869,-790,158),(-790,790,-395),(158,-395,-1106)),4,2,0⟩
/-- Rotation entry 4906 in the panel certificates modulo 79. -/
noncomputable def e79x4906 : Entry := ⟨((395,-1106,-158),(790,158,869),(-790,-395,790)),4,5,0⟩
/-- Rotation entry 4907 in the panel certificates modulo 79. -/
noncomputable def e79x4907 : Entry := ⟨((-1145,-260,-160),(160,-1040,545),(260,-505,-1040)),2,0,5⟩
/-- Rotation entry 4908 in the panel certificates modulo 79. -/
noncomputable def e79x4908 : Entry := ⟨((-620,-665,-760),(-665,940,-280),(760,280,-865)),2,0,6⟩
/-- Rotation entry 4909 in the panel certificates modulo 79. -/
noncomputable def e79x4909 : Entry := ⟨((-440,-1025,-400),(-1100,400,185),(25,-440,1100)),2,0,25⟩
/-- Rotation entry 4910 in the panel certificates modulo 79. -/
noncomputable def e79x4910 : Entry := ⟨((665,-340,-920),(40,1120,-385),(-980,-185,-640)),2,0,37⟩
/-- Rotation entry 4911 in the panel certificates modulo 79. -/
noncomputable def e79x4911 : Entry := ⟨((-935,-440,-580),(-680,865,440),(-260,-680,935)),2,0,43⟩
/-- Rotation entry 4912 in the panel certificates modulo 79. -/
noncomputable def e79x4912 : Entry := ⟨((-1050,-549,18),(-450,882,651),(315,-570,990)),0,5,44⟩
/-- Rotation entry 4913 in the panel certificates modulo 79. -/
noncomputable def e79x4913 : Entry := ⟨((-405,-834,738),(-990,-90,-645),(510,-837,-666)),0,5,64⟩
/-- Rotation entry 4914 in the panel certificates modulo 79. -/
noncomputable def e79x4914 : Entry := ⟨((165,-630,-990),(990,-462,459),(-630,-891,462)),0,5,80⟩
/-- Rotation entry 4915 in the panel certificates modulo 79. -/
noncomputable def e79x4915 : Entry := ⟨((935,-580,-440),(700,913,284),(-200,484,-1063)),2,5,1⟩
/-- Rotation entry 4916 in the panel certificates modulo 79. -/
noncomputable def e79x4916 : Entry := ⟨((-1105,-412,-116),(-260,391,1088),(-340,1040,-455)),2,5,45⟩
/-- Rotation entry 4917 in the panel certificates modulo 79. -/
noncomputable def e79x4917 : Entry := ⟨((-1100,-284,-337),(-185,1120,-340),(400,-263,-1084)),2,5,60⟩
/-- Rotation entry 4918 in the panel certificates modulo 79. -/
noncomputable def e79x4918 : Entry := ⟨((-620,-665,760),(760,280,865),(665,-940,-280)),1,0,44⟩
/-- Rotation entry 4919 in the panel certificates modulo 79. -/
noncomputable def e79x4919 : Entry := ⟨((-340,-820,785),(-1135,260,-220),(-20,-815,-860)),1,0,61⟩
/-- Rotation entry 4920 in the panel certificates modulo 79. -/
noncomputable def e79x4920 : Entry := ⟨((-342,-570,-981),(1131,-90,-342),(-90,1035,-570)),0,2,11⟩
/-- Rotation entry 4921 in the panel certificates modulo 79. -/
noncomputable def e79x4921 : Entry := ⟨((-1134,-315,138),(-270,1110,315),(-213,270,-1134)),0,2,27⟩
/-- Rotation entry 4922 in the panel certificates modulo 79. -/
noncomputable def e79x4922 : Entry := ⟨((-522,-645,-846),(1035,-90,-570),(246,-990,603)),0,2,30⟩
/-- Rotation entry 4923 in the panel certificates modulo 79. -/
noncomputable def e79x4923 : Entry := ⟨((-549,-570,-882),(1050,-315,-450),(18,990,-651)),0,2,50⟩
/-- Rotation entry 4924 in the panel certificates modulo 79. -/
noncomputable def e79x4924 : Entry := ⟨((776,-865,-232),(32,-280,1151),(-895,-760,-160)),1,2,58⟩
/-- Rotation entry 4925 in the panel certificates modulo 79. -/
noncomputable def e79x4925 : Entry := ⟨((-560,-455,-940),(-1040,340,455),(95,1040,-560)),2,0,18⟩
/-- Rotation entry 4926 in the panel certificates modulo 79. -/
noncomputable def e79x4926 : Entry := ⟨((-760,-865,280),(-665,280,-940),(-620,760,665)),2,0,48⟩
/-- Rotation entry 4927 in the panel certificates modulo 79. -/
noncomputable def e79x4927 : Entry := ⟨((340,-260,-1105),(1105,340,260),(260,-1105,340)),2,0,50⟩
/-- Rotation entry 4928 in the panel certificates modulo 79. -/
noncomputable def e79x4928 : Entry := ⟨((-570,-1035,-90),(-846,522,-645),(-603,246,990)),0,1,5⟩
/-- Rotation entry 4929 in the panel certificates modulo 79. -/
noncomputable def e79x4929 : Entry := ⟨((-315,270,-1110),(1134,213,-270),(138,-1134,-315)),0,4,5⟩
/-- Rotation entry 4930 in the panel certificates modulo 79. -/
noncomputable def e79x4930 : Entry := ⟨((-18,-651,990),(1050,450,315),(549,-882,-570)),0,4,55⟩
/-- Rotation entry 4931 in the panel certificates modulo 79. -/
noncomputable def e79x4931 : Entry := ⟨((175,-500,-1060),(-1172,-71,-160),(-4,-1072,505)),2,1,27⟩
/-- Rotation entry 4932 in the panel certificates modulo 79. -/
noncomputable def e79x4932 : Entry := ⟨((-1040,-95,560),(568,-176,1025),(1,1168,200)),2,1,45⟩
/-- Rotation entry 4933 in the panel certificates modulo 79. -/
noncomputable def e79x4933 : Entry := ⟨((620,-760,-665),(665,-280,940),(-760,-865,280)),2,0,48⟩
/-- Rotation entry 4934 in the panel certificates modulo 79. -/
noncomputable def e79x4934 : Entry := ⟨((-846,522,-645),(603,-246,-990),(-570,-1035,-90)),0,1,5⟩
/-- Rotation entry 4935 in the panel certificates modulo 79. -/
noncomputable def e79x4935 : Entry := ⟨((-186,-1098,405),(27,-414,-1110),(-1170,165,-90)),0,1,58⟩
/-- Rotation entry 4936 in the panel certificates modulo 79. -/
noncomputable def e79x4936 : Entry := ⟨((-882,726,315),(-165,-630,990),(-774,-693,-570)),0,4,58⟩
/-- Rotation entry 4937 in the panel certificates modulo 79. -/
noncomputable def e79x4937 : Entry := ⟨((510,-990,405),(1035,570,90),(270,-315,-1110)),0,0,24⟩
/-- Rotation entry 4938 in the panel certificates modulo 79. -/
noncomputable def e79x4938 : Entry := ⟨((-185,-980,-640),(-340,665,-920),(-1120,-40,385)),2,0,20⟩
/-- Rotation entry 4939 in the panel certificates modulo 79. -/
noncomputable def e79x4939 : Entry := ⟨((-385,-640,-920),(-1120,185,340),(40,-980,665)),2,0,71⟩
/-- Rotation entry 4940 in the panel certificates modulo 79. -/
noncomputable def e79x4940 : Entry := ⟨((138,-1134,-315),(1134,213,-270),(-315,270,-1110)),0,4,5⟩
/-- Rotation entry 4941 in the panel certificates modulo 79. -/
noncomputable def e79x4941 : Entry := ⟨((-1029,-378,450),(-522,171,-1050),(-270,1110,315)),0,4,27⟩
/-- Rotation entry 4942 in the panel certificates modulo 79. -/
noncomputable def e79x4942 : Entry := ⟨((395,790,-790),(-790,-395,-790),(790,-790,-395)),3,0,0⟩
/-- Rotation entry 4943 in the panel certificates modulo 79. -/
noncomputable def e79x4943 : Entry := ⟨((270,1035,-510),(-1110,90,-405),(315,-570,-990)),0,0,6⟩
/-- Rotation entry 4944 in the panel certificates modulo 79. -/
noncomputable def e79x4944 : Entry := ⟨((1040,560,-95),(-340,455,-1040),(455,-940,-560)),2,0,2⟩
/-- Rotation entry 4945 in the panel certificates modulo 79. -/
noncomputable def e79x4945 : Entry := ⟨((1025,-400,-440),(440,1100,25),(-400,185,-1100)),2,0,7⟩
/-- Rotation entry 4946 in the panel certificates modulo 79. -/
noncomputable def e79x4946 : Entry := ⟨((-580,440,-935),(-440,865,680),(935,680,-260)),2,0,14⟩
/-- Rotation entry 4947 in the panel certificates modulo 79. -/
noncomputable def e79x4947 : Entry := ⟨((-815,-500,-700),(-700,-175,940),(-500,1060,-175)),2,0,15⟩
/-- Rotation entry 4948 in the panel certificates modulo 79. -/
noncomputable def e79x4948 : Entry := ⟨((-160,545,-1040),(-1145,160,260),(-260,-1040,-505)),2,0,42⟩
/-- Rotation entry 4949 in the panel certificates modulo 79. -/
noncomputable def e79x4949 : Entry := ⟨((640,-920,-385),(-980,-665,-40),(185,-340,1120)),2,0,68⟩
/-- Rotation entry 4950 in the panel certificates modulo 79. -/
noncomputable def e79x4950 : Entry := ⟨((1050,-171,-522),(315,1110,270),(450,-378,1029)),0,6,1⟩
/-- Rotation entry 4951 in the panel certificates modulo 79. -/
noncomputable def e79x4951 : Entry := ⟨((-270,414,-1077),(510,1035,270),(-1035,402,414)),0,6,13⟩
/-- Rotation entry 4952 in the panel certificates modulo 79. -/
noncomputable def e79x4952 : Entry := ⟨((-570,-981,-342),(-90,-342,1131),(-1035,570,90)),0,6,17⟩
/-- Rotation entry 4953 in the panel certificates modulo 79. -/
noncomputable def e79x4953 : Entry := ⟨((990,-603,-246),(-645,-846,-522),(90,570,-1035)),0,6,40⟩
/-- Rotation entry 4954 in the panel certificates modulo 79. -/
noncomputable def e79x4954 : Entry := ⟨((440,-580,-935),(865,-440,680),(680,935,-260)),2,0,21⟩
/-- Rotation entry 4955 in the panel certificates modulo 79. -/
noncomputable def e79x4955 : Entry := ⟨((-1135,-220,-260),(20,860,-815),(340,-785,-820)),2,0,57⟩
/-- Rotation entry 4956 in the panel certificates modulo 79. -/
noncomputable def e79x4956 : Entry := ⟨((860,220,-785),(815,-260,820),(20,1135,340)),4,0,2⟩
/-- Rotation entry 4957 in the panel certificates modulo 79. -/
noncomputable def e79x4957 : Entry := ⟨((-580,-935,-440),(-935,260,680),(-440,680,-865)),4,0,15⟩
/-- Rotation entry 4958 in the panel certificates modulo 79. -/
noncomputable def e79x4958 : Entry := ⟨((1040,340,-455),(-95,1040,560),(-560,455,-940)),4,0,25⟩
/-- Rotation entry 4959 in the panel certificates modulo 79. -/
noncomputable def e79x4959 : Entry := ⟨((280,665,-940),(865,-760,-280),(-760,-620,-665)),4,0,34⟩
/-- Rotation entry 4960 in the panel certificates modulo 79. -/
noncomputable def e79x4960 : Entry := ⟨((760,-895,-160),(-295,-440,1060),(-860,-640,-505)),4,0,57⟩
/-- Rotation entry 4961 in the panel certificates modulo 79. -/
noncomputable def e79x4961 : Entry := ⟨((-560,-700,-775),(200,-935,700),(1025,-200,-560)),4,0,61⟩
/-- Rotation entry 4962 in the panel certificates modulo 79. -/
noncomputable def e79x4962 : Entry := ⟨((-560,-775,-700),(-1025,560,200),(-200,-700,935)),4,0,68⟩
/-- Rotation entry 4963 in the panel certificates modulo 79. -/
noncomputable def e79x4963 : Entry := ⟨((-440,-1060,-295),(-895,160,760),(-640,505,-860)),4,0,78⟩
/-- Rotation entry 4964 in the panel certificates modulo 79. -/
noncomputable def e79x4964 : Entry := ⟨((220,260,-1135),(-860,815,20),(-785,-820,-340)),4,0,79⟩
/-- Rotation entry 4965 in the panel certificates modulo 79. -/
noncomputable def e79x4965 : Entry := ⟨((315,990,-570),(-1050,18,-549),(450,-651,-882)),0,6,2⟩
/-- Rotation entry 4966 in the panel certificates modulo 79. -/
noncomputable def e79x4966 : Entry := ⟨((-990,-405,-510),(-645,738,666),(90,834,-837)),0,6,42⟩
/-- Rotation entry 4967 in the panel certificates modulo 79. -/
noncomputable def e79x4967 : Entry := ⟨((-630,-891,-462),(-990,462,459),(165,-630,990)),0,6,63⟩
/-- Rotation entry 4968 in the panel certificates modulo 79. -/
noncomputable def e79x4968 : Entry := ⟨((405,-1098,-186),(90,-165,1170),(1110,414,-27)),0,6,74⟩
/-- Rotation entry 4969 in the panel certificates modulo 79. -/
noncomputable def e79x4969 : Entry := ⟨((1110,-270,-315),(315,1134,138),(-270,213,-1134)),0,6,14⟩
/-- Rotation entry 4970 in the panel certificates modulo 79. -/
noncomputable def e79x4970 : Entry := ⟨((90,570,-1035),(-990,603,246),(-645,-846,-522)),0,6,40⟩
/-- Rotation entry 4971 in the panel certificates modulo 79. -/
noncomputable def e79x4971 : Entry := ⟨((-570,-603,-846),(-90,990,-645),(-1035,246,522)),0,6,80⟩
/-- Rotation entry 4972 in the panel certificates modulo 79. -/
noncomputable def e79x4972 : Entry := ⟨((-790,-869,-158),(-395,158,1106),(790,-790,395)),4,6,0⟩
/-- Rotation entry 4973 in the panel certificates modulo 79. -/
noncomputable def e79x4973 : Entry := ⟨((-395,-1106,158),(-790,395,790),(790,-158,869)),2,6,0⟩
/-- Rotation entry 4974 in the panel certificates modulo 79. -/
noncomputable def e79x4974 : Entry := ⟨((270,315,-1110),(-510,-990,-405),(1035,-570,90)),0,0,31⟩
/-- Rotation entry 4975 in the panel certificates modulo 79. -/
noncomputable def e79x4975 : Entry := ⟨((-510,1035,-270),(-990,-570,-315),(405,-90,-1110)),0,0,38⟩
/-- Rotation entry 4976 in the panel certificates modulo 79. -/
noncomputable def e79x4976 : Entry := ⟨((-500,-815,-700),(-175,-700,940),(1060,-500,-175)),2,0,8⟩
/-- Rotation entry 4977 in the panel certificates modulo 79. -/
noncomputable def e79x4977 : Entry := ⟨((-700,-775,-560),(-200,-560,1025),(935,-700,-200)),2,0,70⟩
/-- Rotation entry 4978 in the panel certificates modulo 79. -/
noncomputable def e79x4978 : Entry := ⟨((-603,990,-246),(-846,-645,-522),(570,90,-1035)),0,3,1⟩
/-- Rotation entry 4979 in the panel certificates modulo 79. -/
noncomputable def e79x4979 : Entry := ⟨((414,-270,-1077),(1035,510,270),(402,-1035,414)),0,3,22⟩
/-- Rotation entry 4980 in the panel certificates modulo 79. -/
noncomputable def e79x4980 : Entry := ⟨((-171,1050,-522),(1110,315,270),(-378,450,1029)),0,3,40⟩
/-- Rotation entry 4981 in the panel certificates modulo 79. -/
noncomputable def e79x4981 : Entry := ⟨((-981,-570,-342),(-342,-90,1131),(570,-1035,90)),0,3,46⟩
/-- Rotation entry 4982 in the panel certificates modulo 79. -/
noncomputable def e79x4982 : Entry := ⟨((-20,1135,-340),(-860,220,785),(-815,-260,-820)),2,0,41⟩
/-- Rotation entry 4983 in the panel certificates modulo 79. -/
noncomputable def e79x4983 : Entry := ⟨((-980,-665,-40),(640,-920,-385),(-185,340,-1120)),2,0,68⟩
/-- Rotation entry 4984 in the panel certificates modulo 79. -/
noncomputable def e79x4984 : Entry := ⟨((160,760,-895),(-505,860,640),(-1060,-295,-440)),2,0,76⟩
/-- Rotation entry 4985 in the panel certificates modulo 79. -/
noncomputable def e79x4985 : Entry := ⟨((-220,-1135,-260),(860,20,-815),(-785,340,-820)),2,0,80⟩
/-- Rotation entry 4986 in the panel certificates modulo 79. -/
noncomputable def e79x4986 : Entry := ⟨((-935,-580,-440),(260,-935,680),(680,-440,-865)),3,0,8⟩
/-- Rotation entry 4987 in the panel certificates modulo 79. -/
noncomputable def e79x4987 : Entry := ⟨((220,860,-785),(-260,815,820),(1135,20,340)),3,0,39⟩
/-- Rotation entry 4988 in the panel certificates modulo 79. -/
noncomputable def e79x4988 : Entry := ⟨((665,280,-940),(-760,865,-280),(-620,-760,-665)),3,0,41⟩
/-- Rotation entry 4989 in the panel certificates modulo 79. -/
noncomputable def e79x4989 : Entry := ⟨((340,1040,-455),(1040,-95,560),(455,-560,-940)),3,0,44⟩
/-- Rotation entry 4990 in the panel certificates modulo 79. -/
noncomputable def e79x4990 : Entry := ⟨((-1060,-440,-295),(160,-895,760),(505,-640,-860)),3,0,70⟩
/-- Rotation entry 4991 in the panel certificates modulo 79. -/
noncomputable def e79x4991 : Entry := ⟨((260,220,-1135),(815,-860,20),(-820,-785,-340)),3,0,72⟩
/-- Rotation entry 4992 in the panel certificates modulo 79. -/
noncomputable def e79x4992 : Entry := ⟨((-895,760,-160),(-440,-295,1060),(-640,-860,-505)),3,0,80⟩
/-- Rotation entry 4993 in the panel certificates modulo 79. -/
noncomputable def e79x4993 : Entry := ⟨((-405,-990,-510),(738,-645,666),(834,90,-837)),0,3,33⟩
/-- Rotation entry 4994 in the panel certificates modulo 79. -/
noncomputable def e79x4994 : Entry := ⟨((990,315,-570),(18,-1050,-549),(-651,450,-882)),0,3,39⟩
/-- Rotation entry 4995 in the panel certificates modulo 79. -/
noncomputable def e79x4995 : Entry := ⟨((90,-990,-645),(834,-405,738),(837,510,-666)),0,3,63⟩
/-- Rotation entry 4996 in the panel certificates modulo 79. -/
noncomputable def e79x4996 : Entry := ⟨((-1098,405,-186),(-165,90,1170),(414,1110,-27)),0,3,67⟩
/-- Rotation entry 4997 in the panel certificates modulo 79. -/
noncomputable def e79x4997 : Entry := ⟨((-270,1110,-315),(1134,315,138),(213,-270,-1134)),0,3,21⟩
/-- Rotation entry 4998 in the panel certificates modulo 79. -/
noncomputable def e79x4998 : Entry := ⟨((-455,-1040,-340),(-560,-95,1040),(-940,560,-455)),2,0,12⟩
/-- Rotation entry 4999 in the panel certificates modulo 79. -/
noncomputable def e79x4999 : Entry := ⟨((-1040,-455,-340),(-95,-560,1040),(560,-940,-455)),2,0,29⟩
/-- Rotation entry 5000 in the panel certificates modulo 79. -/
noncomputable def e79x5000 : Entry := ⟨((-440,640,-895),(1060,505,-160),(-295,860,760)),2,0,54⟩
/-- Rotation entry 5001 in the panel certificates modulo 79. -/
noncomputable def e79x5001 : Entry := ⟨((-260,-820,-815),(-220,-785,860),(1135,-340,-20)),3,0,12⟩
/-- Rotation entry 5002 in the panel certificates modulo 79. -/
noncomputable def e79x5002 : Entry := ⟨((160,260,-1145),(-545,1040,160),(-1040,-505,-260)),3,0,14⟩
/-- Rotation entry 5003 in the panel certificates modulo 79. -/
noncomputable def e79x5003 : Entry := ⟨((665,-920,-340),(980,640,185),(-40,385,-1120)),3,0,15⟩
/-- Rotation entry 5004 in the panel certificates modulo 79. -/
noncomputable def e79x5004 : Entry := ⟨((-820,-815,260),(785,-860,-220),(-340,-20,-1135)),3,0,25⟩
/-- Rotation entry 5005 in the panel certificates modulo 79. -/
noncomputable def e79x5005 : Entry := ⟨((-665,-760,-620),(-940,280,665),(-280,865,-760)),3,0,29⟩
/-- Rotation entry 5006 in the panel certificates modulo 79. -/
noncomputable def e79x5006 : Entry := ⟨((-1105,-260,-340),(-260,-340,1105),(340,-1105,-260)),3,0,54⟩
/-- Rotation entry 5007 in the panel certificates modulo 79. -/
noncomputable def e79x5007 : Entry := ⟨((-200,-700,-935),(-1025,560,-200),(-560,-775,700)),3,0,57⟩
/-- Rotation entry 5008 in the panel certificates modulo 79. -/
noncomputable def e79x5008 : Entry := ⟨((-920,665,-340),(640,980,185),(385,-40,-1120)),4,0,8⟩
/-- Rotation entry 5009 in the panel certificates modulo 79. -/
noncomputable def e79x5009 : Entry := ⟨((-760,-665,-620),(280,-940,665),(865,-280,-760)),4,0,12⟩
/-- Rotation entry 5010 in the panel certificates modulo 79. -/
noncomputable def e79x5010 : Entry := ⟨((260,160,-1145),(1040,-545,160),(-505,-1040,-260)),4,0,21⟩
/-- Rotation entry 5011 in the panel certificates modulo 79. -/
noncomputable def e79x5011 : Entry := ⟨((-820,-260,-815),(-785,-220,860),(-340,1135,-20)),4,0,29⟩
/-- Rotation entry 5012 in the panel certificates modulo 79. -/
noncomputable def e79x5012 : Entry := ⟨((-815,-820,260),(-860,785,-220),(-20,-340,-1135)),4,0,44⟩
/-- Rotation entry 5013 in the panel certificates modulo 79. -/
noncomputable def e79x5013 : Entry := ⟨((-1105,340,-260),(-340,-260,1105),(-260,-1105,-340)),4,0,53⟩
/-- Rotation entry 5014 in the panel certificates modulo 79. -/
noncomputable def e79x5014 : Entry := ⟨((-440,-1060,-295),(895,-160,-760),(-640,505,-860)),4,0,78⟩
/-- Rotation entry 5015 in the panel certificates modulo 79. -/
noncomputable def e79x5015 : Entry := ⟨((-700,-200,-935),(560,-1025,-200),(-775,-560,700)),4,0,80⟩
/-- Rotation entry 5016 in the panel certificates modulo 79. -/
noncomputable def e79x5016 : Entry := ⟨((-651,-450,-882),(-990,315,570),(-18,-1050,549)),0,3,16⟩
/-- Rotation entry 5017 in the panel certificates modulo 79. -/
noncomputable def e79x5017 : Entry := ⟨((27,1170,-186),(-1110,90,405),(-414,-165,-1098)),0,3,44⟩
/-- Rotation entry 5018 in the panel certificates modulo 79. -/
noncomputable def e79x5018 : Entry := ⟨((1050,315,-450),(171,-1110,-378),(-522,270,-1029)),0,3,53⟩
/-- Rotation entry 5019 in the panel certificates modulo 79. -/
noncomputable def e79x5019 : Entry := ⟨((-774,-570,-693),(165,-990,630),(-882,315,726)),0,3,79⟩
/-- Rotation entry 5020 in the panel certificates modulo 79. -/
noncomputable def e79x5020 : Entry := ⟨((1170,27,-186),(90,-1110,405),(-165,-414,-1098)),0,6,25⟩
/-- Rotation entry 5021 in the panel certificates modulo 79. -/
noncomputable def e79x5021 : Entry := ⟨((315,1050,-450),(-1110,171,-378),(270,-522,-1029)),0,6,54⟩
/-- Rotation entry 5022 in the panel certificates modulo 79. -/
noncomputable def e79x5022 : Entry := ⟨((-570,-774,-693),(315,-882,726),(-990,165,630)),0,6,72⟩
/-- Rotation entry 5023 in the panel certificates modulo 79. -/
noncomputable def e79x5023 : Entry := ⟨((935,260,-680),(4,1105,428),(-728,340,-871)),2,3,40⟩
/-- Rotation entry 5024 in the panel certificates modulo 79. -/
noncomputable def e79x5024 : Entry := ⟨((260,935,-680),(1105,4,428),(340,-728,-871)),2,6,1⟩
/-- Rotation entry 5025 in the panel certificates modulo 79. -/
noncomputable def e79x5025 : Entry := ⟨((-352,700,-889),(455,940,560),(-1036,175,548)),3,3,7⟩
/-- Rotation entry 5026 in the panel certificates modulo 79. -/
noncomputable def e79x5026 : Entry := ⟨((700,-352,-889),(940,455,560),(175,-1036,548)),4,6,16⟩
/-- Rotation entry 5027 in the panel certificates modulo 79. -/
noncomputable def e79x5027 : Entry := ⟨((790,790,-395),(-395,-158,-1106),(790,-869,-158)),1,6,0⟩
/-- Rotation entry 5028 in the panel certificates modulo 79. -/
noncomputable def e79x5028 : Entry := ⟨((1040,455,-340),(-95,-560,-1040),(560,-940,455)),1,0,19⟩
/-- Rotation entry 5029 in the panel certificates modulo 79. -/
noncomputable def e79x5029 : Entry := ⟨((760,280,865),(-620,-665,760),(-665,940,280)),1,0,44⟩
/-- Rotation entry 5030 in the panel certificates modulo 79. -/
noncomputable def e79x5030 : Entry := ⟨((640,385,-920),(185,-1120,-340),(980,-40,665)),1,0,66⟩
/-- Rotation entry 5031 in the panel certificates modulo 79. -/
noncomputable def e79x5031 : Entry := ⟨((1060,295,-440),(-160,-760,-895),(505,-860,640)),1,0,74⟩
/-- Rotation entry 5032 in the panel certificates modulo 79. -/
noncomputable def e79x5032 : Entry := ⟨((1035,-90,-570),(246,-990,603),(522,645,846)),0,2,30⟩
/-- Rotation entry 5033 in the panel certificates modulo 79. -/
noncomputable def e79x5033 : Entry := ⟨((165,-90,1170),(-1098,405,186),(414,1110,27)),0,2,61⟩
/-- Rotation entry 5034 in the panel certificates modulo 79. -/
noncomputable def e79x5034 : Entry := ⟨((171,1170,78),(78,-90,1179),(1170,-165,-90)),0,2,77⟩
/-- Rotation entry 5035 in the panel certificates modulo 79. -/
noncomputable def e79x5035 : Entry := ⟨((455,-340,1040),(940,-455,-560),(-560,-1040,-95)),1,0,9⟩
/-- Rotation entry 5036 in the panel certificates modulo 79. -/
noncomputable def e79x5036 : Entry := ⟨((1025,-496,-328),(200,-328,1121),(560,1025,200)),1,5,77⟩
/-- Rotation entry 5037 in the panel certificates modulo 79. -/
noncomputable def e79x5037 : Entry := ⟨((-440,-580,935),(-865,-440,-680),(680,-935,-260)),4,0,30⟩
/-- Rotation entry 5038 in the panel certificates modulo 79. -/
noncomputable def e79x5038 : Entry := ⟨((570,-1035,-90),(981,570,-342),(342,90,1131)),0,2,4⟩
/-- Rotation entry 5039 in the panel certificates modulo 79. -/
noncomputable def e79x5039 : Entry := ⟨((869,-790,158),(-158,-395,-1106),(-790,-790,395)),1,3,0⟩
/-- Rotation entry 5040 in the panel certificates modulo 79. -/
noncomputable def e79x5040 : Entry := ⟨((-175,-940,-700),(-500,700,-815),(1060,175,-500)),1,0,4⟩
/-- Rotation entry 5041 in the panel certificates modulo 79. -/
noncomputable def e79x5041 : Entry := ⟨((-340,-1135,20),(-785,220,-860),(820,-260,-815)),1,0,28⟩
/-- Rotation entry 5042 in the panel certificates modulo 79. -/
noncomputable def e79x5042 : Entry := ⟨((920,-340,665),(-640,185,980),(-385,-1120,-40)),1,0,46⟩
/-- Rotation entry 5043 in the panel certificates modulo 79. -/
noncomputable def e79x5043 : Entry := ⟨((935,-580,440),(260,935,680),(680,440,-865)),1,0,47⟩
/-- Rotation entry 5044 in the panel certificates modulo 79. -/
noncomputable def e79x5044 : Entry := ⟨((895,640,-440),(160,505,1060),(760,-860,295)),1,0,50⟩
/-- Rotation entry 5045 in the panel certificates modulo 79. -/
noncomputable def e79x5045 : Entry := ⟨((1025,560,200),(200,-700,935),(560,-775,-700)),1,0,65⟩
/-- Rotation entry 5046 in the panel certificates modulo 79. -/
noncomputable def e79x5046 : Entry := ⟨((40,-980,-665),(-1120,185,-340),(-385,-640,920)),1,0,69⟩
/-- Rotation entry 5047 in the panel certificates modulo 79. -/
noncomputable def e79x5047 : Entry := ⟨((-186,-1170,27),(-1098,165,-414),(405,-90,-1110)),0,2,38⟩
/-- Rotation entry 5048 in the panel certificates modulo 79. -/
noncomputable def e79x5048 : Entry := ⟨((630,-165,990),(165,1170,90),(990,-90,-645)),0,0,57⟩
/-- Rotation entry 5049 in the panel certificates modulo 79. -/
noncomputable def e79x5049 : Entry := ⟨((860,-220,785),(815,260,-820),(-20,1135,340)),1,0,7⟩
/-- Rotation entry 5050 in the panel certificates modulo 79. -/
noncomputable def e79x5050 : Entry := ⟨((640,-440,895),(-505,-1060,-160),(860,-295,-760)),1,0,51⟩
/-- Rotation entry 5051 in the panel certificates modulo 79. -/
noncomputable def e79x5051 : Entry := ⟨((295,-860,760),(-1060,-505,-160),(440,-640,-895)),1,0,52⟩
/-- Rotation entry 5052 in the panel certificates modulo 79. -/
noncomputable def e79x5052 : Entry := ⟨((665,980,-40),(340,-185,1120),(920,-640,-385)),1,0,80⟩
/-- Rotation entry 5053 in the panel certificates modulo 79. -/
noncomputable def e79x5053 : Entry := ⟨((500,175,1060),(815,700,-500),(700,-940,-175)),4,0,11⟩
/-- Rotation entry 5054 in the panel certificates modulo 79. -/
noncomputable def e79x5054 : Entry := ⟨((1105,260,-340),(-260,-340,-1105),(340,-1105,260)),4,0,52⟩
/-- Rotation entry 5055 in the panel certificates modulo 79. -/
noncomputable def e79x5055 : Entry := ⟨((315,990,570),(-726,630,-693),(882,165,-774)),0,2,48⟩
/-- Rotation entry 5056 in the panel certificates modulo 79. -/
noncomputable def e79x5056 : Entry := ⟨((882,315,726),(-165,-990,630),(-774,570,693)),0,2,78⟩
/-- Rotation entry 5057 in the panel certificates modulo 79. -/
noncomputable def e79x5057 : Entry := ⟨((570,-342,-981),(90,1131,-342),(1035,90,570)),0,5,27⟩
/-- Rotation entry 5058 in the panel certificates modulo 79. -/
noncomputable def e79x5058 : Entry := ⟨((990,-594,267),(-510,-405,990),(-405,-942,-594)),0,6,27⟩
/-- Rotation entry 5059 in the panel certificates modulo 79. -/
noncomputable def e79x5059 : Entry := ⟨((90,405,1110),(165,1098,-414),(1170,-186,-27)),0,6,28⟩
/-- Rotation entry 5060 in the panel certificates modulo 79. -/
noncomputable def e79x5060 : Entry := ⟨((90,837,834),(-645,-666,738),(990,-510,405)),0,6,43⟩
/-- Rotation entry 5061 in the panel certificates modulo 79. -/
noncomputable def e79x5061 : Entry := ⟨((1060,-175,500),(175,-940,-700),(500,700,-815)),4,0,5⟩
/-- Rotation entry 5062 in the panel certificates modulo 79. -/
noncomputable def e79x5062 : Entry := ⟨((775,-700,560),(700,935,200),(-560,200,1025)),4,0,62⟩
/-- Rotation entry 5063 in the panel certificates modulo 79. -/
noncomputable def e79x5063 : Entry := ⟨((1050,-315,-450),(-549,-570,-882),(18,990,-651)),0,2,50⟩
/-- Rotation entry 5064 in the panel certificates modulo 79. -/
noncomputable def e79x5064 : Entry := ⟨((-27,-1110,414),(-186,-405,-1098),(-1170,90,165)),0,2,59⟩
/-- Rotation entry 5065 in the panel certificates modulo 79. -/
noncomputable def e79x5065 : Entry := ⟨((-990,-570,315),(510,-1035,-270),(-405,90,-1110)),0,0,12⟩
/-- Rotation entry 5066 in the panel certificates modulo 79. -/
noncomputable def e79x5066 : Entry := ⟨((-580,935,440),(935,260,680),(440,680,-865)),1,0,10⟩
/-- Rotation entry 5067 in the panel certificates modulo 79. -/
noncomputable def e79x5067 : Entry := ⟨((260,935,680),(935,-580,440),(-680,-440,865)),1,0,47⟩
/-- Rotation entry 5068 in the panel certificates modulo 79. -/
noncomputable def e79x5068 : Entry := ⟨((-860,295,760),(-505,-1060,-160),(-640,440,-895)),1,0,51⟩
/-- Rotation entry 5069 in the panel certificates modulo 79. -/
noncomputable def e79x5069 : Entry := ⟨((-700,935,200),(-560,-200,-1025),(775,700,-560)),1,0,59⟩
/-- Rotation entry 5070 in the panel certificates modulo 79. -/
noncomputable def e79x5070 : Entry := ⟨((-40,665,980),(-1120,-340,185),(-385,920,-640)),1,0,75⟩
/-- Rotation entry 5071 in the panel certificates modulo 79. -/
noncomputable def e79x5071 : Entry := ⟨((-496,1025,-328),(-328,200,1121),(1025,560,200)),1,2,65⟩
/-- Rotation entry 5072 in the panel certificates modulo 79. -/
noncomputable def e79x5072 : Entry := ⟨((-200,-560,-1025),(-935,700,-200),(-700,-775,560)),1,0,73⟩
/-- Rotation entry 5073 in the panel certificates modulo 79. -/
noncomputable def e79x5073 : Entry := ⟨((-630,891,-462),(-990,-462,459),(-165,-630,-990)),0,5,77⟩
/-- Rotation entry 5074 in the panel certificates modulo 79. -/
noncomputable def e79x5074 : Entry := ⟨((-260,160,-1145),(1040,545,-160),(505,-1040,-260)),1,0,20⟩
/-- Rotation entry 5075 in the panel certificates modulo 79. -/
noncomputable def e79x5075 : Entry := ⟨((-385,-1120,-40),(920,-340,665),(640,-185,-980)),1,0,46⟩
/-- Rotation entry 5076 in the panel certificates modulo 79. -/
noncomputable def e79x5076 : Entry := ⟨((-1134,-270,213),(315,-1110,270),(-138,-315,-1134)),0,2,42⟩
/-- Rotation entry 5077 in the panel certificates modulo 79. -/
noncomputable def e79x5077 : Entry := ⟨((-1179,90,78),(90,165,1170),(-78,-1170,171)),0,2,69⟩
/-- Rotation entry 5078 in the panel certificates modulo 79. -/
noncomputable def e79x5078 : Entry := ⟨((-1110,27,-414),(-405,186,1098),(-90,-1170,165)),0,5,72⟩
/-- Rotation entry 5079 in the panel certificates modulo 79. -/
noncomputable def e79x5079 : Entry := ⟨((-920,-665,340),(743,-760,524),(76,-620,-1007)),1,2,1⟩
/-- Rotation entry 5080 in the panel certificates modulo 79. -/
noncomputable def e79x5080 : Entry := ⟨((-865,680,440),(280,-353,1096),(-760,-904,-97)),1,5,24⟩
/-- Rotation entry 5081 in the panel certificates modulo 79. -/
noncomputable def e79x5081 : Entry := ⟨((-127,-736,-920),(736,673,-640),(920,-640,385)),2,1,63⟩
/-- Rotation entry 5082 in the panel certificates modulo 79. -/
noncomputable def e79x5082 : Entry := ⟨((-990,-645,-90),(603,-846,-570),(246,-522,1035)),0,1,67⟩
/-- Rotation entry 5083 in the panel certificates modulo 79. -/
noncomputable def e79x5083 : Entry := ⟨((-510,-270,-1035),(918,-699,-270),(549,918,-510)),0,4,39⟩
/-- Rotation entry 5084 in the panel certificates modulo 79. -/
noncomputable def e79x5084 : Entry := ⟨((-940,455,560),(560,1040,95),(-455,340,-1040)),1,0,9⟩
/-- Rotation entry 5085 in the panel certificates modulo 79. -/
noncomputable def e79x5085 : Entry := ⟨((-440,25,-1100),(400,-1100,-185),(-1025,-440,400)),1,0,6⟩
/-- Rotation entry 5086 in the panel certificates modulo 79. -/
noncomputable def e79x5086 : Entry := ⟨((260,815,-820),(-220,860,785),(-1135,20,-340)),1,0,16⟩
/-- Rotation entry 5087 in the panel certificates modulo 79. -/
noncomputable def e79x5087 : Entry := ⟨((-700,-175,-940),(500,-1060,-175),(815,500,-700)),1,0,33⟩
/-- Rotation entry 5088 in the panel certificates modulo 79. -/
noncomputable def e79x5088 : Entry := ⟨((-1120,-340,185),(-40,665,980),(-385,920,-640)),1,0,75⟩
/-- Rotation entry 5089 in the panel certificates modulo 79. -/
noncomputable def e79x5089 : Entry := ⟨((-342,570,-981),(1131,90,-342),(90,1035,570)),0,2,36⟩
/-- Rotation entry 5090 in the panel certificates modulo 79. -/
noncomputable def e79x5090 : Entry := ⟨((-1170,-165,90),(171,-1170,78),(-78,-90,-1179)),0,2,63⟩
/-- Rotation entry 5091 in the panel certificates modulo 79. -/
noncomputable def e79x5091 : Entry := ⟨((-246,1035,522),(603,570,-846),(-990,90,-645)),0,2,68⟩
/-- Rotation entry 5092 in the panel certificates modulo 79. -/
noncomputable def e79x5092 : Entry := ⟨((-1135,-260,220),(20,-815,-860),(-340,820,-785)),4,0,60⟩
/-- Rotation entry 5093 in the panel certificates modulo 79. -/
noncomputable def e79x5093 : Entry := ⟨((-920,-640,-385),(665,-980,40),(340,185,-1120)),4,0,77⟩
/-- Rotation entry 5094 in the panel certificates modulo 79. -/
noncomputable def e79x5094 : Entry := ⟨((-560,1025,200),(-775,-560,700),(-700,-200,-935)),4,0,80⟩
/-- Rotation entry 5095 in the panel certificates modulo 79. -/
noncomputable def e79x5095 : Entry := ⟨((-882,450,651),(-549,-1050,-18),(-570,315,-990)),0,3,23⟩
/-- Rotation entry 5096 in the panel certificates modulo 79. -/
noncomputable def e79x5096 : Entry := ⟨((-549,1050,-18),(570,315,990),(882,450,-651)),0,3,32⟩
/-- Rotation entry 5097 in the panel certificates modulo 79. -/
noncomputable def e79x5097 : Entry := ⟨((-990,510,-405),(267,990,594),(-594,-405,942)),0,3,43⟩
/-- Rotation entry 5098 in the panel certificates modulo 79. -/
noncomputable def e79x5098 : Entry := ⟨((-990,-165,-630),(459,-990,-462),(462,630,-891)),0,3,73⟩
/-- Rotation entry 5099 in the panel certificates modulo 79. -/
noncomputable def e79x5099 : Entry := ⟨((645,846,-522),(90,570,1035),(-990,603,-246)),0,5,10⟩
/-- Rotation entry 5100 in the panel certificates modulo 79. -/
noncomputable def e79x5100 : Entry := ⟨((-1110,315,270),(-270,-1134,213),(315,138,1134)),0,5,33⟩
/-- Rotation entry 5101 in the panel certificates modulo 79. -/
noncomputable def e79x5101 : Entry := ⟨((-1135,340,-20),(-76,-185,1168),(332,1120,199)),4,3,38⟩
/-- Rotation entry 5102 in the panel certificates modulo 79. -/
noncomputable def e79x5102 : Entry := ⟨((185,400,-1100),(1120,263,284),(-340,1084,337)),4,5,39⟩
/-- Rotation entry 5103 in the panel certificates modulo 79. -/
noncomputable def e79x5103 : Entry := ⟨((-699,-270,918),(918,-510,549),(270,1035,510)),0,2,44⟩
/-- Rotation entry 5104 in the panel certificates modulo 79. -/
noncomputable def e79x5104 : Entry := ⟨((90,990,-645),(837,-510,-666),(-834,-405,-738)),0,3,77⟩
/-- Rotation entry 5105 in the panel certificates modulo 79. -/
noncomputable def e79x5105 : Entry := ⟨((-1120,-40,-385),(-185,-980,640),(-340,665,920)),1,0,30⟩
/-- Rotation entry 5106 in the panel certificates modulo 79. -/
noncomputable def e79x5106 : Entry := ⟨((-1040,340,-455),(560,455,-940),(-95,-1040,-560)),1,0,32⟩
/-- Rotation entry 5107 in the panel certificates modulo 79. -/
noncomputable def e79x5107 : Entry := ⟨((-414,270,-1077),(1035,510,-270),(402,-1035,-414)),0,2,28⟩
/-- Rotation entry 5108 in the panel certificates modulo 79. -/
noncomputable def e79x5108 : Entry := ⟨((-693,-630,-726),(570,-990,315),(774,165,-882)),0,3,28⟩
/-- Rotation entry 5109 in the panel certificates modulo 79. -/
noncomputable def e79x5109 : Entry := ⟨((-594,990,267),(-405,-510,990),(-942,-405,-594)),0,3,36⟩
/-- Rotation entry 5110 in the panel certificates modulo 79. -/
noncomputable def e79x5110 : Entry := ⟨((-603,-990,-246),(846,-645,522),(-570,90,1035)),0,3,42⟩
/-- Rotation entry 5111 in the panel certificates modulo 79. -/
noncomputable def e79x5111 : Entry := ⟨((-1110,90,405),(27,1170,-186),(-414,-165,-1098)),0,3,44⟩
/-- Rotation entry 5112 in the panel certificates modulo 79. -/
noncomputable def e79x5112 : Entry := ⟨((-603,570,-846),(990,90,-645),(-246,-1035,-522)),0,3,65⟩
/-- Rotation entry 5113 in the panel certificates modulo 79. -/
noncomputable def e79x5113 : Entry := ⟨((450,-378,-1029),(315,1110,-270),(-1050,171,-522)),0,5,47⟩
/-- Rotation entry 5114 in the panel certificates modulo 79. -/
noncomputable def e79x5114 : Entry := ⟨((-785,220,-860),(-340,-1135,20),(-820,260,815)),1,0,28⟩
/-- Rotation entry 5115 in the panel certificates modulo 79. -/
noncomputable def e79x5115 : Entry := ⟨((0,-1185,0),(711,0,-948),(-948,0,-711)),0,3,0⟩
/-- Rotation entry 5116 in the panel certificates modulo 79. -/
noncomputable def e79x5116 : Entry := ⟨((790,790,-395),(-158,-395,-1106),(-869,790,-158)),1,3,0⟩
/-- Rotation entry 5117 in the panel certificates modulo 79. -/
noncomputable def e79x5117 : Entry := ⟨((-400,1100,185),(-440,25,-1100),(1025,440,-400)),1,0,6⟩
/-- Rotation entry 5118 in the panel certificates modulo 79. -/
noncomputable def e79x5118 : Entry := ⟨((280,760,865),(-665,-620,760),(940,-665,280)),1,0,25⟩
/-- Rotation entry 5119 in the panel certificates modulo 79. -/
noncomputable def e79x5119 : Entry := ⟨((545,1040,-160),(160,-260,-1145),(1040,-505,260)),1,0,37⟩
/-- Rotation entry 5120 in the panel certificates modulo 79. -/
noncomputable def e79x5120 : Entry := ⟨((1025,-400,440),(-440,-1100,25),(-400,185,1100)),1,0,41⟩
/-- Rotation entry 5121 in the panel certificates modulo 79. -/
noncomputable def e79x5121 : Entry := ⟨((385,640,-920),(-1120,185,-340),(-40,980,665)),1,0,69⟩
/-- Rotation entry 5122 in the panel certificates modulo 79. -/
noncomputable def e79x5122 : Entry := ⟨((-270,1035,-510),(-918,-510,-549),(-699,270,918)),0,2,3⟩
/-- Rotation entry 5123 in the panel certificates modulo 79. -/
noncomputable def e79x5123 : Entry := ⟨((1077,-90,486),(90,-1110,-405),(-486,-405,1002)),0,2,23⟩
/-- Rotation entry 5124 in the panel certificates modulo 79. -/
noncomputable def e79x5124 : Entry := ⟨((738,-405,834),(-666,510,837),(645,990,-90)),0,2,76⟩
/-- Rotation entry 5125 in the panel certificates modulo 79. -/
noncomputable def e79x5125 : Entry := ⟨((1170,171,78),(-90,78,1179),(-165,1170,-90)),0,5,65⟩
/-- Rotation entry 5126 in the panel certificates modulo 79. -/
noncomputable def e79x5126 : Entry := ⟨((-340,455,1040),(-455,940,-560),(-1040,-560,-95)),1,0,48⟩
/-- Rotation entry 5127 in the panel certificates modulo 79. -/
noncomputable def e79x5127 : Entry := ⟨((-580,-440,935),(-440,-865,-680),(-935,680,-260)),3,0,11⟩
/-- Rotation entry 5128 in the panel certificates modulo 79. -/
noncomputable def e79x5128 : Entry := ⟨((-645,-90,990),(846,570,603),(-522,1035,-246)),0,2,75⟩
/-- Rotation entry 5129 in the panel certificates modulo 79. -/
noncomputable def e79x5129 : Entry := ⟨((-440,640,895),(-1060,-505,-160),(-295,860,-760)),1,0,52⟩
/-- Rotation entry 5130 in the panel certificates modulo 79. -/
noncomputable def e79x5130 : Entry := ⟨((980,665,-40),(-185,340,1120),(-640,920,-385)),1,0,57⟩
/-- Rotation entry 5131 in the panel certificates modulo 79. -/
noncomputable def e79x5131 : Entry := ⟨((440,25,1100),(-400,-1100,185),(-1025,440,400)),3,0,45⟩
/-- Rotation entry 5132 in the panel certificates modulo 79. -/
noncomputable def e79x5132 : Entry := ⟨((-1105,340,260),(-260,-1105,340),(-340,-260,-1105)),3,0,51⟩
/-- Rotation entry 5133 in the panel certificates modulo 79. -/
noncomputable def e79x5133 : Entry := ⟨((-640,895,440),(-860,-760,295),(-505,160,-1060)),3,0,52⟩
/-- Rotation entry 5134 in the panel certificates modulo 79. -/
noncomputable def e79x5134 : Entry := ⟨((-990,315,570),(-651,-450,-882),(18,1050,-549)),0,3,16⟩
/-- Rotation entry 5135 in the panel certificates modulo 79. -/
noncomputable def e79x5135 : Entry := ⟨((510,990,-405),(837,-90,834),(-666,645,738)),0,3,17⟩
/-- Rotation entry 5136 in the panel certificates modulo 79. -/
noncomputable def e79x5136 : Entry := ⟨((837,90,834),(-666,-645,738),(-510,990,405)),0,3,26⟩
/-- Rotation entry 5137 in the panel certificates modulo 79. -/
noncomputable def e79x5137 : Entry := ⟨((405,90,1110),(1098,165,-414),(-186,1170,-27)),0,3,35⟩
/-- Rotation entry 5138 in the panel certificates modulo 79. -/
noncomputable def e79x5138 : Entry := ⟨((-1050,-315,450),(-522,270,-1029),(-171,1110,378)),0,3,53⟩
/-- Rotation entry 5139 in the panel certificates modulo 79. -/
noncomputable def e79x5139 : Entry := ⟨((-940,-175,-700),(700,-500,-815),(175,1060,-500)),1,0,31⟩
/-- Rotation entry 5140 in the panel certificates modulo 79. -/
noncomputable def e79x5140 : Entry := ⟨((-1135,-340,20),(220,-785,-860),(-260,820,-815)),1,0,35⟩
/-- Rotation entry 5141 in the panel certificates modulo 79. -/
noncomputable def e79x5141 : Entry := ⟨((640,895,-440),(505,160,1060),(-860,760,295)),1,0,55⟩
/-- Rotation entry 5142 in the panel certificates modulo 79. -/
noncomputable def e79x5142 : Entry := ⟨((-980,40,-665),(185,-1120,-340),(-640,-385,920)),1,0,66⟩
/-- Rotation entry 5143 in the panel certificates modulo 79. -/
noncomputable def e79x5143 : Entry := ⟨((560,1025,200),(-700,200,935),(-775,560,-700)),1,0,77⟩
/-- Rotation entry 5144 in the panel certificates modulo 79. -/
noncomputable def e79x5144 : Entry := ⟨((-220,860,785),(260,815,-820),(1135,-20,340)),1,0,16⟩
/-- Rotation entry 5145 in the panel certificates modulo 79. -/
noncomputable def e79x5145 : Entry := ⟨((-175,1060,500),(-940,175,-700),(700,500,-815)),3,0,24⟩
/-- Rotation entry 5146 in the panel certificates modulo 79. -/
noncomputable def e79x5146 : Entry := ⟨((-700,775,560),(935,700,200),(200,-560,1025)),3,0,75⟩
/-- Rotation entry 5147 in the panel certificates modulo 79. -/
noncomputable def e79x5147 : Entry := ⟨((378,1110,-171),(-1029,270,-522),(-450,315,1050)),0,2,55⟩
/-- Rotation entry 5148 in the panel certificates modulo 79. -/
noncomputable def e79x5148 : Entry := ⟨((20,-1135,-340),(815,260,-820),(-860,220,-785)),1,0,7⟩
/-- Rotation entry 5149 in the panel certificates modulo 79. -/
noncomputable def e79x5149 : Entry := ⟨((935,260,680),(-580,935,440),(-440,-680,865)),1,0,10⟩
/-- Rotation entry 5150 in the panel certificates modulo 79. -/
noncomputable def e79x5150 : Entry := ⟨((1100,-25,440),(185,1100,-400),(400,-440,-1025)),1,0,12⟩
/-- Rotation entry 5151 in the panel certificates modulo 79. -/
noncomputable def e79x5151 : Entry := ⟨((935,-700,200),(-200,-560,-1025),(700,775,-560)),1,0,73⟩
/-- Rotation entry 5152 in the panel certificates modulo 79. -/
noncomputable def e79x5152 : Entry := ⟨((-186,-1170,27),(405,-90,-1110),(-1098,165,-414)),0,2,38⟩
/-- Rotation entry 5153 in the panel certificates modulo 79. -/
noncomputable def e79x5153 : Entry := ⟨((560,-775,-700),(-700,-868,401),(-775,224,-868)),1,5,65⟩
/-- Rotation entry 5154 in the panel certificates modulo 79. -/
noncomputable def e79x5154 : Entry := ⟨((-640,-920,-385),(-980,665,40),(185,340,-1120)),3,0,65⟩
/-- Rotation entry 5155 in the panel certificates modulo 79. -/
noncomputable def e79x5155 : Entry := ⟨((-260,-1135,220),(-815,20,-860),(820,-340,-785)),3,0,71⟩
/-- Rotation entry 5156 in the panel certificates modulo 79. -/
noncomputable def e79x5156 : Entry := ⟨((-246,-990,-603),(-522,645,-846),(-1035,-90,570)),0,2,21⟩
/-- Rotation entry 5157 in the panel certificates modulo 79. -/
noncomputable def e79x5157 : Entry := ⟨((1110,-315,-270),(171,1050,-522),(-378,-450,-1029)),0,2,33⟩
/-- Rotation entry 5158 in the panel certificates modulo 79. -/
noncomputable def e79x5158 : Entry := ⟨((315,-1110,270),(-1134,-270,213),(138,315,1134)),0,2,42⟩
/-- Rotation entry 5159 in the panel certificates modulo 79. -/
noncomputable def e79x5159 : Entry := ⟨((846,645,-522),(570,90,1035),(603,-990,-246)),0,2,47⟩
/-- Rotation entry 5160 in the panel certificates modulo 79. -/
noncomputable def e79x5160 : Entry := ⟨((-186,-405,-1098),(-27,-1110,414),(1170,-90,-165)),0,2,59⟩
/-- Rotation entry 5161 in the panel certificates modulo 79. -/
noncomputable def e79x5161 : Entry := ⟨((1050,-549,-18),(315,570,990),(450,882,-651)),0,6,3⟩
/-- Rotation entry 5162 in the panel certificates modulo 79. -/
noncomputable def e79x5162 : Entry := ⟨((400,185,-1100),(263,1120,284),(1084,-340,337)),3,2,2⟩
/-- Rotation entry 5163 in the panel certificates modulo 79. -/
noncomputable def e79x5163 : Entry := ⟨((-199,-1040,-532),(-832,505,-676),(-820,-260,815)),3,2,19⟩
/-- Rotation entry 5164 in the panel certificates modulo 79. -/
noncomputable def e79x5164 : Entry := ⟨((-760,-865,-280),(-665,280,940),(620,-760,665)),1,0,2⟩
/-- Rotation entry 5165 in the panel certificates modulo 79. -/
noncomputable def e79x5165 : Entry := ⟨((25,-440,-1100),(-1100,400,-185),(-440,-1025,400)),1,0,23⟩
/-- Rotation entry 5166 in the panel certificates modulo 79. -/
noncomputable def e79x5166 : Entry := ⟨((-340,-1120,185),(665,-40,980),(920,-385,-640)),1,0,62⟩
/-- Rotation entry 5167 in the panel certificates modulo 79. -/
noncomputable def e79x5167 : Entry := ⟨((414,-1110,27),(165,90,1170),(1098,405,-186)),0,2,66⟩
/-- Rotation entry 5168 in the panel certificates modulo 79. -/
noncomputable def e79x5168 : Entry := ⟨((27,-1110,-414),(186,-405,1098),(-1170,-90,165)),0,2,79⟩
/-- Rotation entry 5169 in the panel certificates modulo 79. -/
noncomputable def e79x5169 : Entry := ⟨((-165,-1170,90),(-1170,171,78),(-90,-78,-1179)),0,5,68⟩
/-- Rotation entry 5170 in the panel certificates modulo 79. -/
noncomputable def e79x5170 : Entry := ⟨((-270,-699,918),(-510,918,549),(1035,270,510)),0,5,25⟩
/-- Rotation entry 5171 in the panel certificates modulo 79. -/
noncomputable def e79x5171 : Entry := ⟨((340,-1040,-455),(455,560,-940),(-1040,-95,-560)),1,0,3⟩
/-- Rotation entry 5172 in the panel certificates modulo 79. -/
noncomputable def e79x5172 : Entry := ⟨((220,-785,-860),(-1135,-340,20),(260,-820,815)),1,0,35⟩
/-- Rotation entry 5173 in the panel certificates modulo 79. -/
noncomputable def e79x5173 : Entry := ⟨((185,-1100,-400),(-1100,-25,-440),(-400,-440,1025)),3,0,35⟩
/-- Rotation entry 5174 in the panel certificates modulo 79. -/
noncomputable def e79x5174 : Entry := ⟨((-90,-990,-645),(-834,-405,738),(837,-510,666)),0,2,58⟩
/-- Rotation entry 5175 in the panel certificates modulo 79. -/
noncomputable def e79x5175 : Entry := ⟨((-40,-1120,-385),(-665,340,-920),(980,185,-640)),1,0,11⟩
/-- Rotation entry 5176 in the panel certificates modulo 79. -/
noncomputable def e79x5176 : Entry := ⟨((-378,450,-1029),(1110,315,-270),(171,-1050,-522)),0,2,10⟩
/-- Rotation entry 5177 in the panel certificates modulo 79. -/
noncomputable def e79x5177 : Entry := ⟨((270,-414,-1077),(510,1035,-270),(-1035,402,-414)),0,5,35⟩
/-- Rotation entry 5178 in the panel certificates modulo 79. -/
noncomputable def e79x5178 : Entry := ⟨((450,-882,651),(-1050,-549,-18),(315,-570,-990)),0,6,6⟩
/-- Rotation entry 5179 in the panel certificates modulo 79. -/
noncomputable def e79x5179 : Entry := ⟨((-630,-693,-726),(-990,570,315),(165,774,-882)),0,6,35⟩
/-- Rotation entry 5180 in the panel certificates modulo 79. -/
noncomputable def e79x5180 : Entry := ⟨((570,-603,-846),(90,990,-645),(-1035,-246,-522)),0,6,77⟩
/-- Rotation entry 5181 in the panel certificates modulo 79. -/
noncomputable def e79x5181 : Entry := ⟨((665,-280,-940),(620,-760,665),(-760,-865,-280)),1,0,2⟩
/-- Rotation entry 5182 in the panel certificates modulo 79. -/
noncomputable def e79x5182 : Entry := ⟨((-342,90,-1131),(981,-570,-342),(-570,-1035,90)),0,2,43⟩
/-- Rotation entry 5183 in the panel certificates modulo 79. -/
noncomputable def e79x5183 : Entry := ⟨((-560,-200,-1025),(700,-935,-200),(-775,-700,560)),1,0,59⟩
/-- Rotation entry 5184 in the panel certificates modulo 79. -/
noncomputable def e79x5184 : Entry := ⟨((-570,-1035,90),(981,-570,-342),(-342,90,-1131)),0,2,43⟩
/-- Rotation entry 5185 in the panel certificates modulo 79. -/
noncomputable def e79x5185 : Entry := ⟨((-1120,-385,-40),(-340,920,665),(-185,640,-980)),1,0,17⟩
/-- Rotation entry 5186 in the panel certificates modulo 79. -/
noncomputable def e79x5186 : Entry := ⟨((160,-260,-1145),(545,1040,-160),(-1040,505,-260)),1,0,37⟩
/-- Rotation entry 5187 in the panel certificates modulo 79. -/
noncomputable def e79x5187 : Entry := ⟨((-990,-90,-645),(-603,570,846),(-246,-1035,522)),0,2,64⟩
/-- Rotation entry 5188 in the panel certificates modulo 79. -/
noncomputable def e79x5188 : Entry := ⟨((680,-865,440),(-353,280,1096),(-904,-760,-97)),1,2,5⟩
/-- Rotation entry 5189 in the panel certificates modulo 79. -/
noncomputable def e79x5189 : Entry := ⟨((56,-1120,383),(-1183,-40,56),(-40,-385,-1120)),1,2,40⟩
/-- Rotation entry 5190 in the panel certificates modulo 79. -/
noncomputable def e79x5190 : Entry := ⟨((17,-1156,-260),(-700,200,-935),(956,167,-680)),2,4,58⟩
/-- Rotation entry 5191 in the panel certificates modulo 79. -/
noncomputable def e79x5191 : Entry := ⟨((455,-940,560),(1040,560,95),(340,-455,-1040)),1,0,48⟩
/-- Rotation entry 5192 in the panel certificates modulo 79. -/
noncomputable def e79x5192 : Entry := ⟨((-270,-510,-1035),(-699,918,-270),(918,549,-510)),0,1,2⟩
/-- Rotation entry 5193 in the panel certificates modulo 79. -/
noncomputable def e79x5193 : Entry := ⟨((-559,-1012,-260),(988,-416,-505),(-340,455,-1040)),2,1,2⟩
/-- Rotation entry 5194 in the panel certificates modulo 79. -/
noncomputable def e79x5194 : Entry := ⟨((185,-640,980),(-340,920,665),(1120,385,40)),1,0,17⟩
/-- Rotation entry 5195 in the panel certificates modulo 79. -/
noncomputable def e79x5195 : Entry := ⟨((-640,185,980),(920,-340,665),(385,1120,40)),1,0,46⟩
/-- Rotation entry 5196 in the panel certificates modulo 79. -/
noncomputable def e79x5196 : Entry := ⟨((665,-940,280),(-760,-280,865),(620,665,760)),2,0,6⟩
/-- Rotation entry 5197 in the panel certificates modulo 79. -/
noncomputable def e79x5197 : Entry := ⟨((545,1040,160),(-160,260,-1145),(1040,-505,-260)),2,0,11⟩
/-- Rotation entry 5198 in the panel certificates modulo 79. -/
noncomputable def e79x5198 : Entry := ⟨((-440,400,1025),(25,-1100,440),(-1100,-185,-400)),2,0,19⟩
/-- Rotation entry 5199 in the panel certificates modulo 79. -/
noncomputable def e79x5199 : Entry := ⟨((1120,40,-385),(-340,665,-920),(185,980,640)),2,0,20⟩
/-- Rotation entry 5200 in the panel certificates modulo 79. -/
noncomputable def e79x5200 : Entry := ⟨((280,940,665),(865,280,-760),(760,-665,620)),2,0,35⟩
/-- Rotation entry 5201 in the panel certificates modulo 79. -/
noncomputable def e79x5201 : Entry := ⟨((40,1120,-385),(665,-340,-920),(980,185,640)),2,0,37⟩
/-- Rotation entry 5202 in the panel certificates modulo 79. -/
noncomputable def e79x5202 : Entry := ⟨((400,-440,1025),(-1100,25,440),(-185,-1100,-400)),2,0,38⟩
/-- Rotation entry 5203 in the panel certificates modulo 79. -/
noncomputable def e79x5203 : Entry := ⟨((-295,860,760),(440,-640,895),(1060,505,-160)),2,0,54⟩
/-- Rotation entry 5204 in the panel certificates modulo 79. -/
noncomputable def e79x5204 : Entry := ⟨((-295,440,1060),(-860,640,-505),(760,895,-160)),2,0,65⟩
/-- Rotation entry 5205 in the panel certificates modulo 79. -/
noncomputable def e79x5205 : Entry := ⟨((-815,-20,860),(-260,1135,-220),(820,340,785)),2,0,74⟩
/-- Rotation entry 5206 in the panel certificates modulo 79. -/
noncomputable def e79x5206 : Entry := ⟨((440,-295,1060),(640,-860,-505),(895,760,-160)),2,0,77⟩
/-- Rotation entry 5207 in the panel certificates modulo 79. -/
noncomputable def e79x5207 : Entry := ⟨((918,510,549),(-270,1035,-510),(699,-270,-918)),0,2,3⟩
/-- Rotation entry 5208 in the panel certificates modulo 79. -/
noncomputable def e79x5208 : Entry := ⟨((90,-1035,570),(1131,-90,-342),(342,570,981)),0,2,11⟩
/-- Rotation entry 5209 in the panel certificates modulo 79. -/
noncomputable def e79x5209 : Entry := ⟨((1029,450,-378),(-522,1050,-171),(270,315,1110)),0,2,17⟩
/-- Rotation entry 5210 in the panel certificates modulo 79. -/
noncomputable def e79x5210 : Entry := ⟨((171,1050,-522),(1110,-315,-270),(378,450,1029)),0,2,33⟩
/-- Rotation entry 5211 in the panel certificates modulo 79. -/
noncomputable def e79x5211 : Entry := ⟨((-651,990,-18),(-882,-570,549),(450,315,1050)),0,2,54⟩
/-- Rotation entry 5212 in the panel certificates modulo 79. -/
noncomputable def e79x5212 : Entry := ⟨((-246,1035,522),(-990,90,-645),(603,570,-846)),0,2,68⟩
/-- Rotation entry 5213 in the panel certificates modulo 79. -/
noncomputable def e79x5213 : Entry := ⟨((1050,171,-522),(-315,1110,-270),(450,378,1029)),0,5,42⟩
/-- Rotation entry 5214 in the panel certificates modulo 79. -/
noncomputable def e79x5214 : Entry := ⟨((-570,-90,1035),(315,1110,270),(990,-405,510)),0,0,1⟩
/-- Rotation entry 5215 in the panel certificates modulo 79. -/
noncomputable def e79x5215 : Entry := ⟨((760,280,865),(620,665,-760),(-665,940,280)),1,0,44⟩
/-- Rotation entry 5216 in the panel certificates modulo 79. -/
noncomputable def e79x5216 : Entry := ⟨((280,760,865),(665,620,-760),(940,-665,280)),1,0,25⟩
/-- Rotation entry 5217 in the panel certificates modulo 79. -/
noncomputable def e79x5217 : Entry := ⟨((158,869,790),(-395,790,-790),(1106,158,-395)),2,1,0⟩
/-- Rotation entry 5218 in the panel certificates modulo 79. -/
noncomputable def e79x5218 : Entry := ⟨((78,90,-1179),(-171,1170,78),(1170,165,90)),0,3,80⟩
end Sun273568.Panels
