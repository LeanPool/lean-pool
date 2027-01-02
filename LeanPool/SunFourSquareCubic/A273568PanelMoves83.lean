/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Panels

/-! # Panel Moves83 -/

@[expose] public section

namespace Sun273568.Panels


/-- The ds83 data for the panel moves83 construction. -/
def ds83 : List Vec :=
  [(1, 37, 37), (1, 37, 46), (1, 46, 37), (1, 46, 46), (1, 60, 36), (1, 60, 47), (1, 36, 60), (1,
    36, 23), (1, 47, 60), (1, 47, 23), (1, 23, 36), (1, 23, 47), (1, 18, 67), (1, 18, 16), (1,
    67, 18), (1, 67, 65), (1, 16, 18), (1, 16, 65), (1, 65, 67), (1, 65, 16), (1, 30, 57), (1,
    30, 26), (1, 57, 30), (1, 57, 53), (1, 26, 30), (1, 26, 53), (1, 53, 57), (1, 53, 26), (1, 9,
    1), (1, 9, 82), (1, 1, 9), (1, 1, 74), (1, 82, 9), (1, 82, 74), (1, 74, 1), (1, 74, 82), (1,
    40, 68), (1, 68, 43), (1, 15, 40), (1, 43, 15), (1, 11, 25), (1, 27, 73), (1, 10, 27), (1,
    25, 72), (1, 58, 11), (1, 73, 56), (1, 56, 10), (1, 72, 58), (1, 56, 73), (1, 72, 25), (1,
    58, 72), (1, 73, 27), (1, 10, 56), (1, 25, 11), (1, 11, 58), (1, 27, 10), (1, 15, 43), (1,
    43, 68), (1, 40, 15), (1, 68, 40), (1, 45, 76), (1, 59, 81), (1, 2, 59), (1, 76, 38), (1, 7,
    45), (1, 81, 24), (1, 24, 2), (1, 38, 7), (1, 38, 76), (1, 76, 45), (1, 7, 38), (1, 45, 7),
    (1, 71, 41), (1, 42, 12), (1, 71, 42), (1, 41, 12), (1, 42, 71), (1, 12, 41), (1, 41, 71),
    (1, 12, 42), (1, 59, 2), (1, 2, 24), (1, 81, 59), (1, 24, 81)]
/-- Rotation entry 0 in the panel certificates modulo 83. -/
noncomputable def e83x0 : Entry := ⟨((1245,0,0),(0,0,-1245),(0,1245,0)),0,0,0⟩
/-- Rotation entry 1 in the panel certificates modulo 83. -/
noncomputable def e83x1 : Entry := ⟨((0,0,-1245),(-1245,0,0),(0,-1245,0)),0,0,0⟩
/-- Rotation entry 2 in the panel certificates modulo 83. -/
noncomputable def e83x2 : Entry := ⟨((830,-415,830),(-415,830,830),(830,830,-415)),1,0,0⟩
/-- Rotation entry 3 in the panel certificates modulo 83. -/
noncomputable def e83x3 : Entry := ⟨((830,-830,-415),(415,830,-830),(830,415,830)),3,0,0⟩
/-- Rotation entry 4 in the panel certificates modulo 83. -/
noncomputable def e83x4 : Entry := ⟨((415,830,830),(-830,-415,830),(830,-830,415)),4,0,0⟩
/-- Rotation entry 5 in the panel certificates modulo 83. -/
noncomputable def e83x5 : Entry := ⟨((747,996,0),(-996,747,0),(0,0,1245)),0,1,0⟩
/-- Rotation entry 6 in the panel certificates modulo 83. -/
noncomputable def e83x6 : Entry := ⟨((747,0,996),(0,-1245,0),(996,0,-747)),0,2,0⟩
/-- Rotation entry 7 in the panel certificates modulo 83. -/
noncomputable def e83x7 : Entry := ⟨((996,747,0),(-747,996,0),(0,0,-1245)),0,4,0⟩
/-- Rotation entry 8 in the panel certificates modulo 83. -/
noncomputable def e83x8 : Entry := ⟨((1245,0,0),(0,-747,-996),(0,-996,747)),0,5,0⟩
/-- Rotation entry 9 in the panel certificates modulo 83. -/
noncomputable def e83x9 : Entry := ⟨((415,-830,830),(166,-830,-913),(1162,415,-166)),2,3,0⟩
/-- Rotation entry 10 in the panel certificates modulo 83. -/
noncomputable def e83x10 : Entry := ⟨((415,1162,-166),(-830,415,830),(-830,166,-913)),2,6,0⟩
/-- Rotation entry 11 in the panel certificates modulo 83. -/
noncomputable def e83x11 : Entry := ⟨((830,-830,-415),(830,415,830),(415,830,-830)),3,0,0⟩
/-- Rotation entry 12 in the panel certificates modulo 83. -/
noncomputable def e83x12 : Entry := ⟨((0,-996,-747),(0,-747,996),(1245,0,0)),0,6,0⟩
/-- Rotation entry 13 in the panel certificates modulo 83. -/
noncomputable def e83x13 : Entry := ⟨((166,830,-913),(-1162,415,166),(415,830,830)),4,3,0⟩
/-- Rotation entry 14 in the panel certificates modulo 83. -/
noncomputable def e83x14 : Entry := ⟨((-415,830,-830),(-830,-830,-415),(830,-415,-830)),2,0,0⟩
/-- Rotation entry 15 in the panel certificates modulo 83. -/
noncomputable def e83x15 : Entry := ⟨((830,-830,415),(-830,-913,-166),(415,-166,-1162)),4,6,0⟩
/-- Rotation entry 16 in the panel certificates modulo 83. -/
noncomputable def e83x16 : Entry := ⟨((-1245,0,0),(0,0,-1245),(0,1245,0)),0,0,0⟩
/-- Rotation entry 17 in the panel certificates modulo 83. -/
noncomputable def e83x17 : Entry := ⟨((0,0,-1245),(1245,0,0),(0,-1245,0)),0,0,0⟩
/-- Rotation entry 18 in the panel certificates modulo 83. -/
noncomputable def e83x18 : Entry := ⟨((-415,830,830),(830,-415,830),(-830,-830,415)),1,0,0⟩
/-- Rotation entry 19 in the panel certificates modulo 83. -/
noncomputable def e83x19 : Entry := ⟨((-830,-830,-415),(-415,830,-830),(-830,415,830)),2,0,0⟩
/-- Rotation entry 20 in the panel certificates modulo 83. -/
noncomputable def e83x20 : Entry := ⟨((-830,-415,830),(415,830,830),(-830,830,-415)),4,0,0⟩
/-- Rotation entry 21 in the panel certificates modulo 83. -/
noncomputable def e83x21 : Entry := ⟨((-996,747,0),(747,996,0),(0,0,-1245)),0,1,0⟩
/-- Rotation entry 22 in the panel certificates modulo 83. -/
noncomputable def e83x22 : Entry := ⟨((-747,0,996),(0,-1245,0),(-996,0,-747)),0,3,0⟩
/-- Rotation entry 23 in the panel certificates modulo 83. -/
noncomputable def e83x23 : Entry := ⟨((-747,996,0),(996,747,0),(0,0,1245)),0,4,0⟩
/-- Rotation entry 24 in the panel certificates modulo 83. -/
noncomputable def e83x24 : Entry := ⟨((-1245,0,0),(0,-747,-996),(0,-996,747)),0,5,0⟩
/-- Rotation entry 25 in the panel certificates modulo 83. -/
noncomputable def e83x25 : Entry := ⟨((-415,-830,830),(-166,-830,-913),(-1162,415,-166)),3,2,0⟩
/-- Rotation entry 26 in the panel certificates modulo 83. -/
noncomputable def e83x26 : Entry := ⟨((-415,1162,-166),(830,415,830),(830,166,-913)),3,6,0⟩
/-- Rotation entry 27 in the panel certificates modulo 83. -/
noncomputable def e83x27 : Entry := ⟨((-830,-830,-415),(-830,415,830),(-415,830,-830)),2,0,0⟩
/-- Rotation entry 28 in the panel certificates modulo 83. -/
noncomputable def e83x28 : Entry := ⟨((0,-996,-747),(0,-747,996),(-1245,0,0)),0,6,0⟩
/-- Rotation entry 29 in the panel certificates modulo 83. -/
noncomputable def e83x29 : Entry := ⟨((-166,830,-913),(1162,415,166),(-415,830,830)),1,2,0⟩
/-- Rotation entry 30 in the panel certificates modulo 83. -/
noncomputable def e83x30 : Entry := ⟨((415,830,-830),(830,-830,-415),(-830,-415,-830)),3,0,0⟩
/-- Rotation entry 31 in the panel certificates modulo 83. -/
noncomputable def e83x31 : Entry := ⟨((-830,-830,415),(830,-913,-166),(-415,-166,-1162)),1,6,0⟩
/-- Rotation entry 32 in the panel certificates modulo 83. -/
noncomputable def e83x32 : Entry := ⟨((830,830,-415),(415,-830,-830),(-830,415,-830)),1,0,0⟩
/-- Rotation entry 33 in the panel certificates modulo 83. -/
noncomputable def e83x33 : Entry := ⟨((-830,830,-415),(-415,-830,-830),(830,415,-830)),4,0,0⟩
/-- Rotation entry 34 in the panel certificates modulo 83. -/
noncomputable def e83x34 : Entry := ⟨((415,-830,-830),(830,830,-415),(830,-415,830)),1,0,0⟩
/-- Rotation entry 35 in the panel certificates modulo 83. -/
noncomputable def e83x35 : Entry := ⟨((-415,-830,-830),(-830,830,-415),(-830,-415,830)),4,0,0⟩
/-- Rotation entry 36 in the panel certificates modulo 83. -/
noncomputable def e83x36 : Entry := ⟨((996,0,-747),(0,1245,0),(-747,0,-996)),0,2,0⟩
/-- Rotation entry 37 in the panel certificates modulo 83. -/
noncomputable def e83x37 : Entry := ⟨((0,-1245,0),(-747,0,996),(996,0,747)),0,3,0⟩
/-- Rotation entry 38 in the panel certificates modulo 83. -/
noncomputable def e83x38 : Entry := ⟨((996,747,0),(0,0,1245),(747,-996,0)),0,4,0⟩
/-- Rotation entry 39 in the panel certificates modulo 83. -/
noncomputable def e83x39 : Entry := ⟨((0,-747,996),(0,-996,-747),(1245,0,0)),0,6,0⟩
/-- Rotation entry 40 in the panel certificates modulo 83. -/
noncomputable def e83x40 : Entry := ⟨((1185,270,270),(-270,1215,-30),(-270,-30,1215)),0,0,1⟩
/-- Rotation entry 41 in the panel certificates modulo 83. -/
noncomputable def e83x41 : Entry := ⟨((270,-1215,-30),(-1185,-270,270),(270,30,1215)),0,0,2⟩
/-- Rotation entry 42 in the panel certificates modulo 83. -/
noncomputable def e83x42 : Entry := ⟨((-270,-1215,-30),(-270,30,1215),(1185,-270,270)),0,0,3⟩
/-- Rotation entry 43 in the panel certificates modulo 83. -/
noncomputable def e83x43 : Entry := ⟨((1185,-270,-270),(270,-30,1215),(-270,-1215,30)),0,0,4⟩
/-- Rotation entry 44 in the panel certificates modulo 83. -/
noncomputable def e83x44 : Entry := ⟨((1050,-495,-450),(-630,-450,-975),(-225,-1050,630)),0,0,6⟩
/-- Rotation entry 45 in the panel certificates modulo 83. -/
noncomputable def e83x45 : Entry := ⟨((-225,-630,-1050),(-1050,-450,495),(630,-975,450)),0,0,7⟩
/-- Rotation entry 46 in the panel certificates modulo 83. -/
noncomputable def e83x46 : Entry := ⟨((-225,-630,1050),(-630,975,450),(1050,450,495)),0,0,8⟩
/-- Rotation entry 47 in the panel certificates modulo 83. -/
noncomputable def e83x47 : Entry := ⟨((225,-630,1050),(630,975,450),(-1050,450,495)),0,0,9⟩
/-- Rotation entry 48 in the panel certificates modulo 83. -/
noncomputable def e83x48 : Entry := ⟨((225,-630,-1050),(-630,-975,450),(1050,-450,495)),0,0,10⟩
/-- Rotation entry 49 in the panel certificates modulo 83. -/
noncomputable def e83x49 : Entry := ⟨((225,-1050,-630),(-1050,-495,450),(630,-450,975)),0,0,12⟩
/-- Rotation entry 50 in the panel certificates modulo 83. -/
noncomputable def e83x50 : Entry := ⟨((495,-1050,-450),(-450,-630,975),(-1050,-225,-630)),0,0,13⟩
/-- Rotation entry 51 in the panel certificates modulo 83. -/
noncomputable def e83x51 : Entry := ⟨((495,-1050,450),(450,630,975),(-1050,-225,630)),0,0,14⟩
/-- Rotation entry 52 in the panel certificates modulo 83. -/
noncomputable def e83x52 : Entry := ⟨((450,-975,630),(-495,450,1050),(1050,630,225)),0,0,15⟩
/-- Rotation entry 53 in the panel certificates modulo 83. -/
noncomputable def e83x53 : Entry := ⟨((450,-975,-630),(1050,630,-225),(-495,450,-1050)),0,0,16⟩
/-- Rotation entry 54 in the panel certificates modulo 83. -/
noncomputable def e83x54 : Entry := ⟨((-450,-975,-630),(-1050,630,-225),(495,450,-1050)),0,0,17⟩
/-- Rotation entry 55 in the panel certificates modulo 83. -/
noncomputable def e83x55 : Entry := ⟨((-495,-1050,450),(-450,630,975),(1050,-225,630)),0,0,19⟩
/-- Rotation entry 56 in the panel certificates modulo 83. -/
noncomputable def e83x56 : Entry := ⟨((-495,-1050,-450),(450,-630,975),(1050,-225,-630)),0,0,20⟩
/-- Rotation entry 57 in the panel certificates modulo 83. -/
noncomputable def e83x57 : Entry := ⟨((975,-630,-450),(450,1050,-495),(-630,-225,-1050)),0,0,21⟩
/-- Rotation entry 58 in the panel certificates modulo 83. -/
noncomputable def e83x58 : Entry := ⟨((975,-450,-630),(-630,-1050,-225),(450,-495,1050)),0,0,23⟩
/-- Rotation entry 59 in the panel certificates modulo 83. -/
noncomputable def e83x59 : Entry := ⟨((975,450,-630),(450,495,1050),(630,-1050,225)),0,0,25⟩
/-- Rotation entry 60 in the panel certificates modulo 83. -/
noncomputable def e83x60 : Entry := ⟨((630,-1050,-225),(-975,-450,-630),(450,495,-1050)),0,0,26⟩
/-- Rotation entry 61 in the panel certificates modulo 83. -/
noncomputable def e83x61 : Entry := ⟨((1215,-270,-30),(30,270,-1215),(270,1185,270)),0,0,29⟩
/-- Rotation entry 62 in the panel certificates modulo 83. -/
noncomputable def e83x62 : Entry := ⟨((-30,-270,-1215),(-1215,270,-30),(-270,-1185,270)),0,0,30⟩
/-- Rotation entry 63 in the panel certificates modulo 83. -/
noncomputable def e83x63 : Entry := ⟨((1215,-30,-270),(-30,1215,-270),(-270,-270,-1185)),0,0,31⟩
/-- Rotation entry 64 in the panel certificates modulo 83. -/
noncomputable def e83x64 : Entry := ⟨((1215,30,-270),(-270,270,-1185),(-30,-1215,-270)),0,0,33⟩
/-- Rotation entry 65 in the panel certificates modulo 83. -/
noncomputable def e83x65 : Entry := ⟨((-30,-1215,270),(270,-270,-1185),(-1215,-30,-270)),0,0,34⟩
/-- Rotation entry 66 in the panel certificates modulo 83. -/
noncomputable def e83x66 : Entry := ⟨((1215,270,-30),(-270,1185,-270),(30,-270,-1215)),0,0,35⟩
/-- Rotation entry 67 in the panel certificates modulo 83. -/
noncomputable def e83x67 : Entry := ⟨((270,-1185,-270),(30,-270,1215),(-1215,-270,-30)),0,0,36⟩
/-- Rotation entry 68 in the panel certificates modulo 83. -/
noncomputable def e83x68 : Entry := ⟨((810,30,-945),(705,810,630),(630,-945,510)),0,0,37⟩
/-- Rotation entry 69 in the panel certificates modulo 83. -/
noncomputable def e83x69 : Entry := ⟨((630,510,945),(705,630,-810),(810,-945,-30)),0,0,38⟩
/-- Rotation entry 70 in the panel certificates modulo 83. -/
noncomputable def e83x70 : Entry := ⟨((810,-30,945),(-705,810,630),(-630,-945,510)),0,0,40⟩
/-- Rotation entry 71 in the panel certificates modulo 83. -/
noncomputable def e83x71 : Entry := ⟨((-630,-705,-810),(-510,-630,945),(945,-810,-30)),0,0,41⟩
/-- Rotation entry 72 in the panel certificates modulo 83. -/
noncomputable def e83x72 : Entry := ⟨((30,-945,810),(-810,-630,-705),(-945,510,630)),0,0,43⟩
/-- Rotation entry 73 in the panel certificates modulo 83. -/
noncomputable def e83x73 : Entry := ⟨((-630,-810,705),(-945,30,-810),(510,-945,-630)),0,0,44⟩
/-- Rotation entry 74 in the panel certificates modulo 83. -/
noncomputable def e83x74 : Entry := ⟨((810,-630,-705),(30,945,-810),(-945,-510,-630)),0,0,46⟩
/-- Rotation entry 75 in the panel certificates modulo 83. -/
noncomputable def e83x75 : Entry := ⟨((510,-630,945),(-630,705,810),(945,810,30)),0,0,48⟩
/-- Rotation entry 76 in the panel certificates modulo 83. -/
noncomputable def e83x76 : Entry := ⟨((810,-705,-630),(945,630,510),(-30,810,-945)),0,0,49⟩
/-- Rotation entry 77 in the panel certificates modulo 83. -/
noncomputable def e83x77 : Entry := ⟨((510,-630,-945),(945,810,-30),(-630,705,-810)),0,0,50⟩
/-- Rotation entry 78 in the panel certificates modulo 83. -/
noncomputable def e83x78 : Entry := ⟨((630,-810,-705),(-945,-30,-810),(-510,-945,630)),0,0,51⟩
/-- Rotation entry 79 in the panel certificates modulo 83. -/
noncomputable def e83x79 : Entry := ⟨((810,-630,705),(-945,-510,630),(-30,-945,-810)),0,0,52⟩
/-- Rotation entry 80 in the panel certificates modulo 83. -/
noncomputable def e83x80 : Entry := ⟨((945,-510,630),(810,630,-705),(-30,945,810)),0,0,53⟩
/-- Rotation entry 81 in the panel certificates modulo 83. -/
noncomputable def e83x81 : Entry := ⟨((945,-30,-810),(-510,945,-630),(-630,-810,-705)),0,0,54⟩
/-- Rotation entry 82 in the panel certificates modulo 83. -/
noncomputable def e83x82 : Entry := ⟨((-30,-810,945),(-945,630,510),(810,705,630)),0,0,56⟩
/-- Rotation entry 83 in the panel certificates modulo 83. -/
noncomputable def e83x83 : Entry := ⟨((705,-630,-810),(-630,510,-945),(810,945,-30)),0,0,57⟩
/-- Rotation entry 84 in the panel certificates modulo 83. -/
noncomputable def e83x84 : Entry := ⟨((-630,-945,-510),(-810,30,945),(705,-810,630)),0,0,58⟩
/-- Rotation entry 85 in the panel certificates modulo 83. -/
noncomputable def e83x85 : Entry := ⟨((810,30,945),(-630,945,510),(705,810,-630)),0,0,59⟩
/-- Rotation entry 86 in the panel certificates modulo 83. -/
noncomputable def e83x86 : Entry := ⟨((810,-945,30),(705,630,810),(-630,-510,945)),0,0,60⟩
/-- Rotation entry 87 in the panel certificates modulo 83. -/
noncomputable def e83x87 : Entry := ⟨((-495,-1110,-270),(-570,495,-990),(-990,270,705)),0,0,61⟩
/-- Rotation entry 88 in the panel certificates modulo 83. -/
noncomputable def e83x88 : Entry := ⟨((-495,-570,990),(270,990,705),(1110,-495,270)),0,0,62⟩
/-- Rotation entry 89 in the panel certificates modulo 83. -/
noncomputable def e83x89 : Entry := ⟨((270,-705,990),(-495,-990,-570),(1110,-270,-495)),0,0,63⟩
/-- Rotation entry 90 in the panel certificates modulo 83. -/
noncomputable def e83x90 : Entry := ⟨((-570,-990,-495),(-990,705,-270),(-495,-270,1110)),0,0,64⟩
/-- Rotation entry 91 in the panel certificates modulo 83. -/
noncomputable def e83x91 : Entry := ⟨((570,-990,-495),(990,705,-270),(495,-270,1110)),0,0,65⟩
/-- Rotation entry 92 in the panel certificates modulo 83. -/
noncomputable def e83x92 : Entry := ⟨((1110,270,495),(-270,-705,990),(495,-990,-570)),0,0,66⟩
/-- Rotation entry 93 in the panel certificates modulo 83. -/
noncomputable def e83x93 : Entry := ⟨((495,-570,990),(-270,990,705),(-1110,-495,270)),0,0,67⟩
/-- Rotation entry 94 in the panel certificates modulo 83. -/
noncomputable def e83x94 : Entry := ⟨((495,-1110,-270),(570,495,-990),(990,270,705)),0,0,68⟩
/-- Rotation entry 95 in the panel certificates modulo 83. -/
noncomputable def e83x95 : Entry := ⟨((495,-1110,270),(-990,-270,705),(-570,-495,-990)),0,0,69⟩
/-- Rotation entry 96 in the panel certificates modulo 83. -/
noncomputable def e83x96 : Entry := ⟨((495,-270,-1110),(990,705,270),(570,-990,495)),0,0,71⟩
/-- Rotation entry 97 in the panel certificates modulo 83. -/
noncomputable def e83x97 : Entry := ⟨((-495,-1110,270),(990,-270,705),(570,-495,-990)),0,0,72⟩
/-- Rotation entry 98 in the panel certificates modulo 83. -/
noncomputable def e83x98 : Entry := ⟨((705,-990,270),(990,570,-495),(-270,-495,-1110)),0,0,73⟩
/-- Rotation entry 99 in the panel certificates modulo 83. -/
noncomputable def e83x99 : Entry := ⟨((705,270,990),(270,1110,-495),(990,-495,-570)),0,0,76⟩
/-- Rotation entry 100 in the panel certificates modulo 83. -/
noncomputable def e83x100 : Entry := ⟨((990,-570,-495),(-270,495,-1110),(705,990,270)),0,0,78⟩
/-- Rotation entry 101 in the panel certificates modulo 83. -/
noncomputable def e83x101 : Entry := ⟨((-705,-990,270),(-990,570,-495),(270,-495,-1110)),0,0,80⟩
/-- Rotation entry 102 in the panel certificates modulo 83. -/
noncomputable def e83x102 : Entry := ⟨((-270,-990,705),(-495,-570,-990),(1110,-495,-270)),0,0,81⟩
/-- Rotation entry 103 in the panel certificates modulo 83. -/
noncomputable def e83x103 : Entry := ⟨((270,-705,-990),(495,990,-570),(1110,-270,495)),0,0,82⟩
/-- Rotation entry 104 in the panel certificates modulo 83. -/
noncomputable def e83x104 : Entry := ⟨((-270,-705,-990),(1110,270,-495),(495,-990,570)),0,0,83⟩
/-- Rotation entry 105 in the panel certificates modulo 83. -/
noncomputable def e83x105 : Entry := ⟨((1110,495,270),(-495,570,990),(270,-990,705)),0,0,84⟩
/-- Rotation entry 106 in the panel certificates modulo 83. -/
noncomputable def e83x106 : Entry := ⟨((920,-835,-80),(-355,-280,-1160),(-760,-880,445)),2,0,11⟩
/-- Rotation entry 107 in the panel certificates modulo 83. -/
noncomputable def e83x107 : Entry := ⟨((565,-920,620),(-520,395,1060),(-980,-740,-205)),2,0,18⟩
/-- Rotation entry 108 in the panel certificates modulo 83. -/
noncomputable def e83x108 : Entry := ⟨((1160,-355,280),(80,920,835),(-445,-760,880)),2,0,28⟩
/-- Rotation entry 109 in the panel certificates modulo 83. -/
noncomputable def e83x109 : Entry := ⟨((245,-1000,700),(-700,-700,-755),(-1000,245,700)),2,0,32⟩
/-- Rotation entry 110 in the panel certificates modulo 83. -/
noncomputable def e83x110 : Entry := ⟨((-380,-875,800),(-1075,-100,-620),(500,-880,-725)),2,0,45⟩
/-- Rotation entry 111 in the panel certificates modulo 83. -/
noncomputable def e83x111 : Entry := ⟨((1180,115,380),(-395,220,1160),(40,-1220,245)),2,0,55⟩
/-- Rotation entry 112 in the panel certificates modulo 83. -/
noncomputable def e83x112 : Entry := ⟨((1180,40,395),(-380,-245,1160),(115,-1220,-220)),2,0,70⟩
/-- Rotation entry 113 in the panel certificates modulo 83. -/
noncomputable def e83x113 : Entry := ⟨((40,-395,-1180),(-245,-1160,380),(1220,-220,115)),2,0,74⟩
/-- Rotation entry 114 in the panel certificates modulo 83. -/
noncomputable def e83x114 : Entry := ⟨((320,-520,-1085),(-1040,445,-520),(-605,-1040,320)),2,0,75⟩
/-- Rotation entry 115 in the panel certificates modulo 83. -/
noncomputable def e83x115 : Entry := ⟨((1075,-500,380),(-620,-725,800),(100,880,875)),2,0,77⟩
/-- Rotation entry 116 in the panel certificates modulo 83. -/
noncomputable def e83x116 : Entry := ⟨((-980,-755,140),(280,-140,1205),(715,-980,-280)),2,0,79⟩
/-- Rotation entry 117 in the panel certificates modulo 83. -/
noncomputable def e83x117 : Entry := ⟨((126,-657,1050),(-1218,126,225),(225,1050,630)),0,1,5⟩
/-- Rotation entry 118 in the panel certificates modulo 83. -/
noncomputable def e83x118 : Entry := ⟨((-450,-1050,-495),(402,-639,990),(1089,-198,-570)),0,1,22⟩
/-- Rotation entry 119 in the panel certificates modulo 83. -/
noncomputable def e83x119 : Entry := ⟨((-81,-558,1110),(-450,1050,495),(1158,369,270)),0,1,27⟩
/-- Rotation entry 120 in the panel certificates modulo 83. -/
noncomputable def e83x120 : Entry := ⟨((630,-510,-945),(-1071,-378,-510),(78,-1071,630)),0,1,39⟩
/-- Rotation entry 121 in the panel certificates modulo 83. -/
noncomputable def e83x121 : Entry := ⟨((-810,-705,630),(-774,18,-975),(543,-1026,-450)),0,1,42⟩
/-- Rotation entry 122 in the panel certificates modulo 83. -/
noncomputable def e83x122 : Entry := ⟨((30,-810,-945),(-1242,-81,30),(81,-942,810)),0,1,47⟩
/-- Rotation entry 123 in the panel certificates modulo 83. -/
noncomputable def e83x123 : Entry := ⟨((-945,-630,510),(30,-810,-945),(810,-705,630)),0,0,47⟩
/-- Rotation entry 124 in the panel certificates modulo 83. -/
noncomputable def e83x124 : Entry := ⟨((-395,-920,740),(-1060,620,205),(520,565,980)),2,0,1⟩
/-- Rotation entry 125 in the panel certificates modulo 83. -/
noncomputable def e83x125 : Entry := ⟨((980,-205,-740),(-520,-1060,-395),(565,-620,920)),2,0,13⟩
/-- Rotation entry 126 in the panel certificates modulo 83. -/
noncomputable def e83x126 : Entry := ⟨((115,-380,-1180),(-1220,-245,-40),(220,-1160,395)),2,0,59⟩
/-- Rotation entry 127 in the panel certificates modulo 83. -/
noncomputable def e83x127 : Entry := ⟨((-245,-1160,380),(40,-395,-1180),(-1220,220,-115)),2,0,74⟩
/-- Rotation entry 128 in the panel certificates modulo 83. -/
noncomputable def e83x128 : Entry := ⟨((-126,-1218,225),(657,126,1050),(-1050,225,630)),0,1,20⟩
/-- Rotation entry 129 in the panel certificates modulo 83. -/
noncomputable def e83x129 : Entry := ⟨((-558,-1110,81),(-1050,495,-450),(369,-270,-1158)),0,2,5⟩
/-- Rotation entry 130 in the panel certificates modulo 83. -/
noncomputable def e83x130 : Entry := ⟨((234,-975,-738),(-450,630,-975),(-1137,-450,234)),0,2,20⟩
/-- Rotation entry 131 in the panel certificates modulo 83. -/
noncomputable def e83x131 : Entry := ⟨((81,-1110,558),(1158,270,369),(-450,495,1050)),0,2,24⟩
/-- Rotation entry 132 in the panel certificates modulo 83. -/
noncomputable def e83x132 : Entry := ⟨((-234,-450,-1137),(-975,-630,450),(738,-975,234)),0,2,27⟩
/-- Rotation entry 133 in the panel certificates modulo 83. -/
noncomputable def e83x133 : Entry := ⟨((-810,-945,-30),(81,-30,-1242),(942,-810,81)),0,2,39⟩
/-- Rotation entry 134 in the panel certificates modulo 83. -/
noncomputable def e83x134 : Entry := ⟨((945,-630,510),(666,1050,63),(-462,225,1134)),0,2,42⟩
/-- Rotation entry 135 in the panel certificates modulo 83. -/
noncomputable def e83x135 : Entry := ⟨((630,225,-1050),(-1050,-126,-657),(225,-1218,-126)),0,6,22⟩
/-- Rotation entry 136 in the panel certificates modulo 83. -/
noncomputable def e83x136 : Entry := ⟨((-630,-1050,225),(-945,666,462),(-510,63,-1134)),0,6,24⟩
/-- Rotation entry 137 in the panel certificates modulo 83. -/
noncomputable def e83x137 : Entry := ⟨((1050,-126,-657),(225,1218,126),(-630,225,-1050)),0,6,27⟩
/-- Rotation entry 138 in the panel certificates modulo 83. -/
noncomputable def e83x138 : Entry := ⟨((1050,63,666),(225,1134,-462),(-630,510,945)),0,6,39⟩
/-- Rotation entry 139 in the panel certificates modulo 83. -/
noncomputable def e83x139 : Entry := ⟨((270,-927,786),(30,810,945),(1215,186,-198)),0,6,42⟩
/-- Rotation entry 140 in the panel certificates modulo 83. -/
noncomputable def e83x140 : Entry := ⟨((-323,-1064,560),(-560,-380,-1045),(-1064,523,380)),2,1,24⟩
/-- Rotation entry 141 in the panel certificates modulo 83. -/
noncomputable def e83x141 : Entry := ⟨((1220,77,-236),(140,764,973),(-205,980,-740)),2,6,5⟩
/-- Rotation entry 142 in the panel certificates modulo 83. -/
noncomputable def e83x142 : Entry := ⟨((-630,-225,1050),(-450,-1050,-495),(975,-630,450)),0,0,22⟩
/-- Rotation entry 143 in the panel certificates modulo 83. -/
noncomputable def e83x143 : Entry := ⟨((30,-270,-1215),(1215,270,-30),(270,-1185,270)),0,0,35⟩
/-- Rotation entry 144 in the panel certificates modulo 83. -/
noncomputable def e83x144 : Entry := ⟨((1075,100,620),(500,-880,-725),(-380,-875,800)),2,0,45⟩
/-- Rotation entry 145 in the panel certificates modulo 83. -/
noncomputable def e83x145 : Entry := ⟨((1075,-620,-100),(-500,-725,-880),(380,800,-875)),2,0,50⟩
/-- Rotation entry 146 in the panel certificates modulo 83. -/
noncomputable def e83x146 : Entry := ⟨((954,-378,-705),(-753,-54,-990),(270,1185,-270)),0,1,30⟩
/-- Rotation entry 147 in the panel certificates modulo 83. -/
noncomputable def e83x147 : Entry := ⟨((1134,-513,-30),(495,1110,-270),(138,234,1215)),0,1,72⟩
/-- Rotation entry 148 in the panel certificates modulo 83. -/
noncomputable def e83x148 : Entry := ⟨((990,495,570),(207,726,-990),(726,-882,-495)),0,1,77⟩
/-- Rotation entry 149 in the panel certificates modulo 83. -/
noncomputable def e83x149 : Entry := ⟨((-30,-270,-1215),(1134,495,-138),(513,-1110,234)),0,2,30⟩
/-- Rotation entry 150 in the panel certificates modulo 83. -/
noncomputable def e83x150 : Entry := ⟨((-513,-1110,-234),(-30,270,-1215),(1134,-495,-138)),0,2,36⟩
/-- Rotation entry 151 in the panel certificates modulo 83. -/
noncomputable def e83x151 : Entry := ⟨((639,-1050,-198),(402,450,-1089),(-990,-495,-570)),0,2,77⟩
/-- Rotation entry 152 in the panel certificates modulo 83. -/
noncomputable def e83x152 : Entry := ⟨((30,270,1215),(-945,-786,198),(810,-927,186)),0,6,30⟩
/-- Rotation entry 153 in the panel certificates modulo 83. -/
noncomputable def e83x153 : Entry := ⟨((270,-1185,-270),(-705,-378,954),(990,54,753)),0,6,36⟩
/-- Rotation entry 154 in the panel certificates modulo 83. -/
noncomputable def e83x154 : Entry := ⟨((810,-591,738),(630,1062,159),(-705,270,990)),0,6,77⟩
/-- Rotation entry 155 in the panel certificates modulo 83. -/
noncomputable def e83x155 : Entry := ⟨((-140,-764,-973),(-205,980,-740),(1220,77,-236)),2,6,5⟩
/-- Rotation entry 156 in the panel certificates modulo 83. -/
noncomputable def e83x156 : Entry := ⟨((1205,56,-308),(-280,-355,-1160),(140,-1192,331)),2,6,20⟩
/-- Rotation entry 157 in the panel certificates modulo 83. -/
noncomputable def e83x157 : Entry := ⟨((-830,-415,830),(-166,1162,415),(913,-166,830)),4,1,0⟩
/-- Rotation entry 158 in the panel certificates modulo 83. -/
noncomputable def e83x158 : Entry := ⟨((-913,-830,166),(-166,415,1162),(830,-830,415)),4,2,0⟩
/-- Rotation entry 159 in the panel certificates modulo 83. -/
noncomputable def e83x159 : Entry := ⟨((630,-225,1050),(975,630,-450),(-450,1050,495)),0,0,27⟩
/-- Rotation entry 160 in the panel certificates modulo 83. -/
noncomputable def e83x160 : Entry := ⟨((-810,-30,945),(705,810,630),(630,-945,510)),0,0,37⟩
/-- Rotation entry 161 in the panel certificates modulo 83. -/
noncomputable def e83x161 : Entry := ⟨((-630,-810,-705),(945,-30,-810),(510,-945,630)),0,0,54⟩
/-- Rotation entry 162 in the panel certificates modulo 83. -/
noncomputable def e83x162 : Entry := ⟨((235,80,1220),(320,1195,-140),(1180,-340,-205)),4,0,13⟩
/-- Rotation entry 163 in the panel certificates modulo 83. -/
noncomputable def e83x163 : Entry := ⟨((880,-445,-760),(835,80,920),(-280,-1160,355)),4,0,17⟩
/-- Rotation entry 164 in the panel certificates modulo 83. -/
noncomputable def e83x164 : Entry := ⟨((220,-640,-1045),(1165,-220,380),(-380,-1045,560)),4,0,20⟩
/-- Rotation entry 165 in the panel certificates modulo 83. -/
noncomputable def e83x165 : Entry := ⟨((205,-1180,-340),(-1220,-235,80),(-140,320,-1195)),4,0,24⟩
/-- Rotation entry 166 in the panel certificates modulo 83. -/
noncomputable def e83x166 : Entry := ⟨((-565,-980,520),(620,205,1060),(920,-740,-395)),4,0,32⟩
/-- Rotation entry 167 in the panel certificates modulo 83. -/
noncomputable def e83x167 : Entry := ⟨((140,-1220,205),(-1195,-80,340),(320,235,1180)),4,0,39⟩
/-- Rotation entry 168 in the panel certificates modulo 83. -/
noncomputable def e83x168 : Entry := ⟨((80,-1160,445),(920,355,760),(-835,280,880)),4,0,42⟩
/-- Rotation entry 169 in the panel certificates modulo 83. -/
noncomputable def e83x169 : Entry := ⟨((-760,-920,355),(-880,835,280),(445,80,1160)),4,0,45⟩
/-- Rotation entry 170 in the panel certificates modulo 83. -/
noncomputable def e83x170 : Entry := ⟨((-80,-1195,-340),(-1220,140,-205),(235,320,-1180)),4,0,50⟩
/-- Rotation entry 171 in the panel certificates modulo 83. -/
noncomputable def e83x171 : Entry := ⟨((760,-355,920),(880,-280,-835),(445,1160,80)),4,0,55⟩
/-- Rotation entry 172 in the panel certificates modulo 83. -/
noncomputable def e83x172 : Entry := ⟨((715,-280,980),(-980,140,755),(280,1205,140)),4,0,75⟩
/-- Rotation entry 173 in the panel certificates modulo 83. -/
noncomputable def e83x173 : Entry := ⟨((1075,500,380),(-100,880,-875),(620,-725,-800)),4,0,79⟩
/-- Rotation entry 174 in the panel certificates modulo 83. -/
noncomputable def e83x174 : Entry := ⟨((1137,-234,-450),(450,975,630),(-234,738,-975)),0,1,17⟩
/-- Rotation entry 175 in the panel certificates modulo 83. -/
noncomputable def e83x175 : Entry := ⟨((-63,-510,-1134),(-666,-945,462),(1050,-630,225)),0,2,17⟩
/-- Rotation entry 176 in the panel certificates modulo 83. -/
noncomputable def e83x176 : Entry := ⟨((450,-495,-1050),(-1158,-270,-369),(81,-1110,558)),0,2,24⟩
/-- Rotation entry 177 in the panel certificates modulo 83. -/
noncomputable def e83x177 : Entry := ⟨((462,-666,945),(225,1050,630),(1134,63,-510)),0,4,5⟩
/-- Rotation entry 178 in the panel certificates modulo 83. -/
noncomputable def e83x178 : Entry := ⟨((225,-1050,630),(126,657,1050),(1218,126,-225)),0,4,11⟩
/-- Rotation entry 179 in the panel certificates modulo 83. -/
noncomputable def e83x179 : Entry := ⟨((543,-774,810),(-1026,18,705),(-450,-975,-630)),0,4,17⟩
/-- Rotation entry 180 in the panel certificates modulo 83. -/
noncomputable def e83x180 : Entry := ⟨((-450,-975,630),(-543,774,810),(1026,-18,705)),0,4,18⟩
/-- Rotation entry 181 in the panel certificates modulo 83. -/
noncomputable def e83x181 : Entry := ⟨((1050,-225,-630),(666,462,945),(63,-1134,510)),0,4,20⟩
/-- Rotation entry 182 in the panel certificates modulo 83. -/
noncomputable def e83x182 : Entry := ⟨((975,-450,630),(-774,-543,810),(-18,-1026,-705)),0,4,24⟩
/-- Rotation entry 183 in the panel certificates modulo 83. -/
noncomputable def e83x183 : Entry := ⟨((1089,198,-570),(-402,-639,-990),(450,-1050,495)),0,4,28⟩
/-- Rotation entry 184 in the panel certificates modulo 83. -/
noncomputable def e83x184 : Entry := ⟨((1215,-270,30),(-186,-927,-810),(-198,-786,945)),0,4,30⟩
/-- Rotation entry 185 in the panel certificates modulo 83. -/
noncomputable def e83x185 : Entry := ⟨((753,-54,990),(-270,1185,270),(-954,-378,705)),0,4,36⟩
/-- Rotation entry 186 in the panel certificates modulo 83. -/
noncomputable def e83x186 : Entry := ⟨((186,-198,1215),(-927,786,270),(810,945,30)),0,4,39⟩
/-- Rotation entry 187 in the panel certificates modulo 83. -/
noncomputable def e83x187 : Entry := ⟨((-81,-942,810),(-1242,81,-30),(30,810,945)),0,4,42⟩
/-- Rotation entry 188 in the panel certificates modulo 83. -/
noncomputable def e83x188 : Entry := ⟨((-570,-990,495),(-198,639,1050),(1089,-402,450)),0,4,70⟩
/-- Rotation entry 189 in the panel certificates modulo 83. -/
noncomputable def e83x189 : Entry := ⟨((159,-1062,-630),(738,591,-810),(-990,270,-705)),0,4,72⟩
/-- Rotation entry 190 in the panel certificates modulo 83. -/
noncomputable def e83x190 : Entry := ⟨((1158,81,450),(369,558,-1050),(-270,1110,495)),0,4,74⟩
/-- Rotation entry 191 in the panel certificates modulo 83. -/
noncomputable def e83x191 : Entry := ⟨((630,-450,-975),(-810,543,-774),(-705,-1026,18)),0,6,11⟩
/-- Rotation entry 192 in the panel certificates modulo 83. -/
noncomputable def e83x192 : Entry := ⟨((-495,-450,1050),(-570,1089,198),(990,402,639)),0,6,17⟩
/-- Rotation entry 193 in the panel certificates modulo 83. -/
noncomputable def e83x193 : Entry := ⟨((495,450,1050),(1110,81,-558),(270,-1158,369)),0,6,18⟩
/-- Rotation entry 194 in the panel certificates modulo 83. -/
noncomputable def e83x194 : Entry := ⟨((945,-462,666),(-630,225,1050),(510,1134,63)),0,6,28⟩
/-- Rotation entry 195 in the panel certificates modulo 83. -/
noncomputable def e83x195 : Entry := ⟨((495,-726,-882),(570,990,-495),(-990,207,-726)),0,6,70⟩
/-- Rotation entry 196 in the panel certificates modulo 83. -/
noncomputable def e83x196 : Entry := ⟨((990,726,207),(-570,495,990),(495,-882,726)),0,6,72⟩
/-- Rotation entry 197 in the panel certificates modulo 83. -/
noncomputable def e83x197 : Entry := ⟨((270,-1110,-495),(30,513,-1134),(1215,234,138)),0,6,74⟩
/-- Rotation entry 198 in the panel certificates modulo 83. -/
noncomputable def e83x198 : Entry := ⟨((880,-35,-880),(868,-176,875),(-149,-1232,-100)),2,1,36⟩
/-- Rotation entry 199 in the panel certificates modulo 83. -/
noncomputable def e83x199 : Entry := ⟨((830,415,830),(830,-830,-415),(-415,-830,830)),3,0,0⟩
/-- Rotation entry 200 in the panel certificates modulo 83. -/
noncomputable def e83x200 : Entry := ⟨((0,0,1245),(-996,747,0),(747,996,0)),0,1,0⟩
/-- Rotation entry 201 in the panel certificates modulo 83. -/
noncomputable def e83x201 : Entry := ⟨((-166,-1162,415),(830,-415,-830),(-913,-166,-830)),2,4,0⟩
/-- Rotation entry 202 in the panel certificates modulo 83. -/
noncomputable def e83x202 : Entry := ⟨((-1050,-495,-450),(630,-450,-975),(225,-1050,630)),0,0,11⟩
/-- Rotation entry 203 in the panel certificates modulo 83. -/
noncomputable def e83x203 : Entry := ⟨((-450,-975,630),(495,450,1050),(-1050,630,225)),0,0,18⟩
/-- Rotation entry 204 in the panel certificates modulo 83. -/
noncomputable def e83x204 : Entry := ⟨((30,-1215,270),(-270,-270,-1185),(1215,-30,-270)),0,0,31⟩
/-- Rotation entry 205 in the panel certificates modulo 83. -/
noncomputable def e83x205 : Entry := ⟨((945,-30,810),(510,-945,-630),(-630,-810,705)),0,0,44⟩
/-- Rotation entry 206 in the panel certificates modulo 83. -/
noncomputable def e83x206 : Entry := ⟨((-945,-30,810),(-510,-945,-630),(630,-810,705)),0,0,45⟩
/-- Rotation entry 207 in the panel certificates modulo 83. -/
noncomputable def e83x207 : Entry := ⟨((30,-810,945),(945,630,510),(-810,705,630)),0,0,49⟩
/-- Rotation entry 208 in the panel certificates modulo 83. -/
noncomputable def e83x208 : Entry := ⟨((630,-945,-510),(810,30,945),(-705,-810,630)),0,0,59⟩
/-- Rotation entry 209 in the panel certificates modulo 83. -/
noncomputable def e83x209 : Entry := ⟨((270,-705,990),(-1110,270,495),(495,990,570)),0,0,63⟩
/-- Rotation entry 210 in the panel certificates modulo 83. -/
noncomputable def e83x210 : Entry := ⟨((-740,-980,-205),(-920,565,620),(-395,520,-1060)),2,0,25⟩
/-- Rotation entry 211 in the panel certificates modulo 83. -/
noncomputable def e83x211 : Entry := ⟨((80,-1195,340),(-1220,-140,-205),(-235,320,1180)),2,0,41⟩
/-- Rotation entry 212 in the panel certificates modulo 83. -/
noncomputable def e83x212 : Entry := ⟨((1160,-220,-395),(-245,-1220,-40),(380,-115,1180)),2,0,42⟩
/-- Rotation entry 213 in the panel certificates modulo 83. -/
noncomputable def e83x213 : Entry := ⟨((205,-1220,140),(-340,80,1195),(-1180,-235,-320)),2,0,52⟩
/-- Rotation entry 214 in the panel certificates modulo 83. -/
noncomputable def e83x214 : Entry := ⟨((445,-880,-760),(-1160,-280,-355),(-80,-835,920)),4,0,25⟩
/-- Rotation entry 215 in the panel certificates modulo 83. -/
noncomputable def e83x215 : Entry := ⟨((500,-725,880),(-380,800,875),(-1075,-620,100)),4,0,41⟩
/-- Rotation entry 216 in the panel certificates modulo 83. -/
noncomputable def e83x216 : Entry := ⟨((80,-1160,445),(835,-280,-880),(-920,-355,-760)),4,0,42⟩
/-- Rotation entry 217 in the panel certificates modulo 83. -/
noncomputable def e83x217 : Entry := ⟨((-920,-760,-355),(-835,880,280),(-80,-445,1160)),4,0,52⟩
/-- Rotation entry 218 in the panel certificates modulo 83. -/
noncomputable def e83x218 : Entry := ⟨((320,-1085,520),(605,-320,-1040),(1040,520,445)),4,0,74⟩
/-- Rotation entry 219 in the panel certificates modulo 83. -/
noncomputable def e83x219 : Entry := ⟨((1050,-630,225),(-63,-510,-1134),(666,945,-462)),0,2,17⟩
/-- Rotation entry 220 in the panel certificates modulo 83. -/
noncomputable def e83x220 : Entry := ⟨((-1089,-450,-402),(570,-495,-990),(198,-1050,639)),0,2,72⟩
/-- Rotation entry 221 in the panel certificates modulo 83. -/
noncomputable def e83x221 : Entry := ⟨((-1158,-81,450),(369,558,1050),(270,-1110,495)),0,4,77⟩
/-- Rotation entry 222 in the panel certificates modulo 83. -/
noncomputable def e83x222 : Entry := ⟨((-570,-990,495),(495,-726,-882),(990,-207,726)),0,6,70⟩
/-- Rotation entry 223 in the panel certificates modulo 83. -/
noncomputable def e83x223 : Entry := ⟨((990,726,207),(570,-495,-990),(495,-882,726)),0,6,72⟩
/-- Rotation entry 224 in the panel certificates modulo 83. -/
noncomputable def e83x224 : Entry := ⟨((1215,-234,-138),(-30,513,-1134),(270,1110,495)),0,6,79⟩
/-- Rotation entry 225 in the panel certificates modulo 83. -/
noncomputable def e83x225 : Entry := ⟨((630,-810,705),(945,30,-810),(-510,-945,-630)),0,0,45⟩
/-- Rotation entry 226 in the panel certificates modulo 83. -/
noncomputable def e83x226 : Entry := ⟨((954,-378,-705),(270,1185,-270),(-753,-54,-990)),0,1,30⟩
/-- Rotation entry 227 in the panel certificates modulo 83. -/
noncomputable def e83x227 : Entry := ⟨((-207,-726,990),(990,495,570),(-726,882,495)),0,1,77⟩
/-- Rotation entry 228 in the panel certificates modulo 83. -/
noncomputable def e83x228 : Entry := ⟨((-872,-821,-340),(-835,920,-80),(-304,-172,1195)),2,1,20⟩
/-- Rotation entry 229 in the panel certificates modulo 83. -/
noncomputable def e83x229 : Entry := ⟨((-1185,-270,-270),(-270,-30,1215),(270,-1215,30)),0,0,1⟩
/-- Rotation entry 230 in the panel certificates modulo 83. -/
noncomputable def e83x230 : Entry := ⟨((-270,-705,990),(1110,270,495),(-495,990,570)),0,0,66⟩
/-- Rotation entry 231 in the panel certificates modulo 83. -/
noncomputable def e83x231 : Entry := ⟨((-640,-880,-605),(-605,880,-640),(-880,35,880)),2,0,36⟩
/-- Rotation entry 232 in the panel certificates modulo 83. -/
noncomputable def e83x232 : Entry := ⟨((-810,-705,630),(-774,18,-975),(-543,1026,450)),0,1,42⟩
/-- Rotation entry 233 in the panel certificates modulo 83. -/
noncomputable def e83x233 : Entry := ⟨((1040,-676,-107),(-445,-520,-1040),(520,907,-676)),2,6,72⟩
/-- Rotation entry 234 in the panel certificates modulo 83. -/
noncomputable def e83x234 : Entry := ⟨((1050,-495,450),(-225,-1050,-630),(-630,-450,975)),0,0,5⟩
/-- Rotation entry 235 in the panel certificates modulo 83. -/
noncomputable def e83x235 : Entry := ⟨((-630,-975,450),(225,-630,-1050),(-1050,450,-495)),0,0,10⟩
/-- Rotation entry 236 in the panel certificates modulo 83. -/
noncomputable def e83x236 : Entry := ⟨((-510,-630,945),(-630,-705,-810),(-945,810,30)),0,0,41⟩
/-- Rotation entry 237 in the panel certificates modulo 83. -/
noncomputable def e83x237 : Entry := ⟨((945,-630,510),(-30,-810,-945),(-810,-705,630)),0,0,42⟩
/-- Rotation entry 238 in the panel certificates modulo 83. -/
noncomputable def e83x238 : Entry := ⟨((-810,-945,30),(-705,630,810),(630,-510,945)),0,0,57⟩
/-- Rotation entry 239 in the panel certificates modulo 83. -/
noncomputable def e83x239 : Entry := ⟨((280,355,1160),(-835,920,-80),(-880,-760,445)),2,0,20⟩
/-- Rotation entry 240 in the panel certificates modulo 83. -/
noncomputable def e83x240 : Entry := ⟨((115,-1220,-220),(1180,40,395),(380,245,-1160)),2,0,70⟩
/-- Rotation entry 241 in the panel certificates modulo 83. -/
noncomputable def e83x241 : Entry := ⟨((225,-630,-1050),(1050,-450,495),(-630,-975,450)),0,0,10⟩
/-- Rotation entry 242 in the panel certificates modulo 83. -/
noncomputable def e83x242 : Entry := ⟨((-945,-510,630),(-810,630,-705),(30,945,810)),0,0,52⟩
/-- Rotation entry 243 in the panel certificates modulo 83. -/
noncomputable def e83x243 : Entry := ⟨((-630,-450,975),(-975,-234,-738),(-450,1137,234)),0,6,5⟩
/-- Rotation entry 244 in the panel certificates modulo 83. -/
noncomputable def e83x244 : Entry := ⟨((-630,-225,1050),(-975,630,-450),(450,1050,495)),0,0,22⟩
/-- Rotation entry 245 in the panel certificates modulo 83. -/
noncomputable def e83x245 : Entry := ⟨((510,-630,945),(630,-705,-810),(945,810,30)),0,0,48⟩
/-- Rotation entry 246 in the panel certificates modulo 83. -/
noncomputable def e83x246 : Entry := ⟨((1075,-620,-100),(380,800,-875),(-500,-725,-880)),2,0,50⟩
/-- Rotation entry 247 in the panel certificates modulo 83. -/
noncomputable def e83x247 : Entry := ⟨((-705,270,990),(630,1062,159),(810,-591,738)),0,6,77⟩
/-- Rotation entry 248 in the panel certificates modulo 83. -/
noncomputable def e83x248 : Entry := ⟨((-270,-705,-990),(-495,990,-570),(-1110,-270,495)),0,0,83⟩
/-- Rotation entry 249 in the panel certificates modulo 83. -/
noncomputable def e83x249 : Entry := ⟨((510,-945,-630),(945,-30,810),(630,810,-705)),0,0,44⟩
/-- Rotation entry 250 in the panel certificates modulo 83. -/
noncomputable def e83x250 : Entry := ⟨((-620,-725,800),(1075,-500,380),(-100,-880,-875)),2,0,77⟩
/-- Rotation entry 251 in the panel certificates modulo 83. -/
noncomputable def e83x251 : Entry := ⟨((-975,-234,-738),(-630,-450,975),(450,-1137,-234)),0,6,5⟩
/-- Rotation entry 252 in the panel certificates modulo 83. -/
noncomputable def e83x252 : Entry := ⟨((-830,415,830),(-830,-830,-415),(415,-830,830)),2,0,0⟩
/-- Rotation entry 253 in the panel certificates modulo 83. -/
noncomputable def e83x253 : Entry := ⟨((0,0,1245),(996,747,0),(-747,996,0)),0,4,0⟩
/-- Rotation entry 254 in the panel certificates modulo 83. -/
noncomputable def e83x254 : Entry := ⟨((0,-747,996),(0,-996,-747),(-1245,0,0)),0,6,0⟩
/-- Rotation entry 255 in the panel certificates modulo 83. -/
noncomputable def e83x255 : Entry := ⟨((945,630,510),(810,-705,-630),(30,-810,945)),0,0,49⟩
/-- Rotation entry 256 in the panel certificates modulo 83. -/
noncomputable def e83x256 : Entry := ⟨((990,570,495),(-705,990,270),(-270,-495,1110)),0,0,75⟩
/-- Rotation entry 257 in the panel certificates modulo 83. -/
noncomputable def e83x257 : Entry := ⟨((640,-880,605),(-605,-880,-640),(880,35,-880)),4,0,30⟩
/-- Rotation entry 258 in the panel certificates modulo 83. -/
noncomputable def e83x258 : Entry := ⟨((-565,-980,520),(620,205,1060),(-920,740,395)),4,0,32⟩
/-- Rotation entry 259 in the panel certificates modulo 83. -/
noncomputable def e83x259 : Entry := ⟨((-620,-1060,-205),(-920,395,740),(-565,520,-980)),4,0,35⟩
/-- Rotation entry 260 in the panel certificates modulo 83. -/
noncomputable def e83x260 : Entry := ⟨((1050,225,630),(-495,1050,450),(450,630,-975)),0,0,13⟩
/-- Rotation entry 261 in the panel certificates modulo 83. -/
noncomputable def e83x261 : Entry := ⟨((-620,-1060,-205),(-920,395,740),(565,-520,980)),4,0,35⟩
/-- Rotation entry 262 in the panel certificates modulo 83. -/
noncomputable def e83x262 : Entry := ⟨((1040,-605,-320),(445,1040,-520),(520,320,1085)),4,0,71⟩
/-- Rotation entry 263 in the panel certificates modulo 83. -/
noncomputable def e83x263 : Entry := ⟨((378,-954,-705),(54,753,-990),(1185,270,270)),0,4,1⟩
/-- Rotation entry 264 in the panel certificates modulo 83. -/
noncomputable def e83x264 : Entry := ⟨((-270,-30,1215),(-1110,513,-234),(-495,-1134,-138)),0,6,1⟩
/-- Rotation entry 265 in the panel certificates modulo 83. -/
noncomputable def e83x265 : Entry := ⟨((990,54,753),(705,378,-954),(-270,1185,270)),0,6,36⟩
/-- Rotation entry 266 in the panel certificates modulo 83. -/
noncomputable def e83x266 : Entry := ⟨((-225,-1050,-630),(1050,-495,450),(-630,-450,975)),0,0,5⟩
/-- Rotation entry 267 in the panel certificates modulo 83. -/
noncomputable def e83x267 : Entry := ⟨((270,-705,-990),(-1110,270,-495),(-495,-990,570)),0,0,82⟩
/-- Rotation entry 268 in the panel certificates modulo 83. -/
noncomputable def e83x268 : Entry := ⟨((-835,-920,-80),(-280,355,-1160),(880,-760,-445)),4,0,14⟩
/-- Rotation entry 269 in the panel certificates modulo 83. -/
noncomputable def e83x269 : Entry := ⟨((-520,-395,1060),(-565,-920,-620),(980,-740,205)),4,0,16⟩
/-- Rotation entry 270 in the panel certificates modulo 83. -/
noncomputable def e83x270 : Entry := ⟨((-380,-1180,-115),(-245,-40,1220),(1160,-395,220)),4,0,46⟩
/-- Rotation entry 271 in the panel certificates modulo 83. -/
noncomputable def e83x271 : Entry := ⟨((-245,380,1160),(-1220,-115,-220),(40,-1180,395)),4,0,78⟩
/-- Rotation entry 272 in the panel certificates modulo 83. -/
noncomputable def e83x272 : Entry := ⟨((-570,-198,1089),(-990,639,-402),(495,1050,450)),0,6,20⟩
/-- Rotation entry 273 in the panel certificates modulo 83. -/
noncomputable def e83x273 : Entry := ⟨((-705,-954,-378),(990,-753,54),(-270,-270,1185)),0,6,32⟩
/-- Rotation entry 274 in the panel certificates modulo 83. -/
noncomputable def e83x274 : Entry := ⟨((630,-975,450),(-225,-630,-1050),(1050,450,-495)),0,0,7⟩
/-- Rotation entry 275 in the panel certificates modulo 83. -/
noncomputable def e83x275 : Entry := ⟨((270,-990,705),(495,-570,-990),(-1110,-495,-270)),0,0,84⟩
/-- Rotation entry 276 in the panel certificates modulo 83. -/
noncomputable def e83x276 : Entry := ⟨((-395,-1060,-520),(-740,-205,980),(920,-620,565)),4,0,21⟩
/-- Rotation entry 277 in the panel certificates modulo 83. -/
noncomputable def e83x277 : Entry := ⟨((740,-980,205),(-395,-520,-1060),(-920,-565,620)),4,0,23⟩
/-- Rotation entry 278 in the panel certificates modulo 83. -/
noncomputable def e83x278 : Entry := ⟨((-740,395,920),(-980,-520,-565),(205,-1060,620)),4,0,29⟩
/-- Rotation entry 279 in the panel certificates modulo 83. -/
noncomputable def e83x279 : Entry := ⟨((-640,-605,880),(-880,880,-35),(605,640,880)),4,0,33⟩
/-- Rotation entry 280 in the panel certificates modulo 83. -/
noncomputable def e83x280 : Entry := ⟨((-620,-1075,-100),(-725,500,-880),(-800,380,875)),4,0,38⟩
/-- Rotation entry 281 in the panel certificates modulo 83. -/
noncomputable def e83x281 : Entry := ⟨((-280,-1205,-140),(-715,280,-980),(980,-140,-755)),4,0,75⟩
/-- Rotation entry 282 in the panel certificates modulo 83. -/
noncomputable def e83x282 : Entry := ⟨((-378,705,954),(1185,270,270),(54,-990,753)),0,3,1⟩
/-- Rotation entry 283 in the panel certificates modulo 83. -/
noncomputable def e83x283 : Entry := ⟨((-378,-705,954),(54,990,753),(-1185,270,-270)),0,3,3⟩
/-- Rotation entry 284 in the panel certificates modulo 83. -/
noncomputable def e83x284 : Entry := ⟨((-975,-630,-450),(-738,975,234),(-234,-450,1137)),0,3,28⟩
/-- Rotation entry 285 in the panel certificates modulo 83. -/
noncomputable def e83x285 : Entry := ⟨((1215,-270,30),(234,1110,513),(-138,-495,1134)),0,3,30⟩
/-- Rotation entry 286 in the panel certificates modulo 83. -/
noncomputable def e83x286 : Entry := ⟨((753,-990,-54),(954,705,378),(270,270,-1185)),0,3,32⟩
/-- Rotation entry 287 in the panel certificates modulo 83. -/
noncomputable def e83x287 : Entry := ⟨((1215,270,30),(138,-495,-1134),(234,-1110,513)),0,3,36⟩
/-- Rotation entry 288 in the panel certificates modulo 83. -/
noncomputable def e83x288 : Entry := ⟨((705,-630,810),(1026,450,-543),(18,-975,-774)),0,3,39⟩
/-- Rotation entry 289 in the panel certificates modulo 83. -/
noncomputable def e83x289 : Entry := ⟨((543,-450,1026),(774,975,18),(810,-630,-705)),0,3,46⟩
/-- Rotation entry 290 in the panel certificates modulo 83. -/
noncomputable def e83x290 : Entry := ⟨((1089,-450,-402),(-570,-495,-990),(-198,-1050,639)),0,3,69⟩
/-- Rotation entry 291 in the panel certificates modulo 83. -/
noncomputable def e83x291 : Entry := ⟨((990,-705,-270),(-738,-810,-591),(-159,-630,1062)),0,3,70⟩
/-- Rotation entry 292 in the panel certificates modulo 83. -/
noncomputable def e83x292 : Entry := ⟨((-753,-270,954),(54,1185,378),(-990,270,-705)),0,3,72⟩
/-- Rotation entry 293 in the panel certificates modulo 83. -/
noncomputable def e83x293 : Entry := ⟨((-639,-1050,-198),(-402,450,-1089),(990,-495,-570)),0,3,76⟩
/-- Rotation entry 294 in the panel certificates modulo 83. -/
noncomputable def e83x294 : Entry := ⟨((-378,-1185,54),(705,-270,-990),(-954,270,-753)),0,3,77⟩
/-- Rotation entry 295 in the panel certificates modulo 83. -/
noncomputable def e83x295 : Entry := ⟨((378,-1185,-54),(954,270,753),(705,270,-990)),0,3,79⟩
/-- Rotation entry 296 in the panel certificates modulo 83. -/
noncomputable def e83x296 : Entry := ⟨((-270,-786,-927),(-1215,198,186),(-30,-945,810)),0,6,46⟩
/-- Rotation entry 297 in the panel certificates modulo 83. -/
noncomputable def e83x297 : Entry := ⟨((705,270,990),(-630,1062,159),(-810,-591,738)),0,6,76⟩
/-- Rotation entry 298 in the panel certificates modulo 83. -/
noncomputable def e83x298 : Entry := ⟨((-270,-1110,-495),(-30,513,-1134),(-1215,234,138)),0,6,79⟩
/-- Rotation entry 299 in the panel certificates modulo 83. -/
noncomputable def e83x299 : Entry := ⟨((1165,-220,380),(404,115,-1172),(-172,-1220,-179)),4,3,20⟩
/-- Rotation entry 300 in the panel certificates modulo 83. -/
noncomputable def e83x300 : Entry := ⟨((1160,157,424),(395,-920,-740),(-220,-824,907)),4,6,3⟩
/-- Rotation entry 301 in the panel certificates modulo 83. -/
noncomputable def e83x301 : Entry := ⟨((-1220,107,224),(-245,-700,-1000),(40,-1024,707)),4,6,36⟩
/-- Rotation entry 302 in the panel certificates modulo 83. -/
noncomputable def e83x302 : Entry := ⟨((340,-544,1067),(80,1117,544),(1195,80,-340)),4,6,39⟩
/-- Rotation entry 303 in the panel certificates modulo 83. -/
noncomputable def e83x303 : Entry := ⟨((-1180,-269,292),(-380,500,-1075),(115,-1108,-556)),4,6,69⟩
/-- Rotation entry 304 in the panel certificates modulo 83. -/
noncomputable def e83x304 : Entry := ⟨((-875,-448,764),(-800,-61,-952),(-380,1160,245)),4,6,72⟩
/-- Rotation entry 305 in the panel certificates modulo 83. -/
noncomputable def e83x305 : Entry := ⟨((-270,-30,1215),(-1185,-270,-270),(-270,1215,-30)),0,0,1⟩
/-- Rotation entry 306 in the panel certificates modulo 83. -/
noncomputable def e83x306 : Entry := ⟨((-270,-1215,-30),(1185,-270,270),(-270,30,1215)),0,0,3⟩
/-- Rotation entry 307 in the panel certificates modulo 83. -/
noncomputable def e83x307 : Entry := ⟨((270,-30,1215),(1185,-270,-270),(270,1215,-30)),0,0,4⟩
/-- Rotation entry 308 in the panel certificates modulo 83. -/
noncomputable def e83x308 : Entry := ⟨((-1220,-235,80),(-205,1180,340),(140,-320,1195)),4,0,24⟩
/-- Rotation entry 309 in the panel certificates modulo 83. -/
noncomputable def e83x309 : Entry := ⟨((-920,395,740),(-620,-1060,-205),(565,-520,980)),4,0,35⟩
/-- Rotation entry 310 in the panel certificates modulo 83. -/
noncomputable def e83x310 : Entry := ⟨((-380,-1180,-115),(1160,-395,220),(-245,-40,1220)),4,0,46⟩
/-- Rotation entry 311 in the panel certificates modulo 83. -/
noncomputable def e83x311 : Entry := ⟨((-715,-980,280),(980,-755,-140),(280,140,1205)),4,0,77⟩
/-- Rotation entry 312 in the panel certificates modulo 83. -/
noncomputable def e83x312 : Entry := ⟨((-140,-280,1205),(-755,980,140),(-980,-715,-280)),4,0,82⟩
/-- Rotation entry 313 in the panel certificates modulo 83. -/
noncomputable def e83x313 : Entry := ⟨((-500,-1075,380),(-725,620,800),(-880,100,-875)),4,0,83⟩
/-- Rotation entry 314 in the panel certificates modulo 83. -/
noncomputable def e83x314 : Entry := ⟨((1050,-630,225),(126,-225,-1218),(-657,-1050,126)),0,3,17⟩
/-- Rotation entry 315 in the panel certificates modulo 83. -/
noncomputable def e83x315 : Entry := ⟨((-666,-945,-462),(1050,-630,-225),(-63,-510,1134)),0,3,18⟩
/-- Rotation entry 316 in the panel certificates modulo 83. -/
noncomputable def e83x316 : Entry := ⟨((630,-1050,-225),(-225,126,-1218),(-1050,-657,126)),0,6,26⟩
/-- Rotation entry 317 in the panel certificates modulo 83. -/
noncomputable def e83x317 : Entry := ⟨((-630,225,1050),(945,-462,666),(-510,-1134,-63)),0,6,28⟩
/-- Rotation entry 318 in the panel certificates modulo 83. -/
noncomputable def e83x318 : Entry := ⟨((913,-830,166),(166,415,1162),(-830,-830,415)),1,3,0⟩
/-- Rotation entry 319 in the panel certificates modulo 83. -/
noncomputable def e83x319 : Entry := ⟨((-630,510,945),(-705,630,-810),(-810,-945,-30)),0,0,39⟩
/-- Rotation entry 320 in the panel certificates modulo 83. -/
noncomputable def e83x320 : Entry := ⟨((-30,-945,810),(810,-630,-705),(945,510,630)),0,0,46⟩
/-- Rotation entry 321 in the panel certificates modulo 83. -/
noncomputable def e83x321 : Entry := ⟨((-945,630,510),(-810,-705,-630),(-30,-810,945)),0,0,56⟩
/-- Rotation entry 322 in the panel certificates modulo 83. -/
noncomputable def e83x322 : Entry := ⟨((-705,270,990),(-270,1110,-495),(-990,-495,-570)),0,0,77⟩
/-- Rotation entry 323 in the panel certificates modulo 83. -/
noncomputable def e83x323 : Entry := ⟨((-1110,495,270),(495,570,990),(-270,-990,705)),0,0,81⟩
/-- Rotation entry 324 in the panel certificates modulo 83. -/
noncomputable def e83x324 : Entry := ⟨((520,-395,1060),(565,-920,-620),(-980,-740,205)),1,0,17⟩
/-- Rotation entry 325 in the panel certificates modulo 83. -/
noncomputable def e83x325 : Entry := ⟨((835,-920,-80),(280,355,-1160),(-880,-760,-445)),1,0,19⟩
/-- Rotation entry 326 in the panel certificates modulo 83. -/
noncomputable def e83x326 : Entry := ⟨((-235,80,1220),(-320,1195,-140),(-1180,-340,-205)),1,0,20⟩
/-- Rotation entry 327 in the panel certificates modulo 83. -/
noncomputable def e83x327 : Entry := ⟨((-445,-880,-760),(1160,-280,-355),(80,-835,920)),1,0,24⟩
/-- Rotation entry 328 in the panel certificates modulo 83. -/
noncomputable def e83x328 : Entry := ⟨((1220,-235,80),(205,1180,340),(-140,-320,1195)),1,0,25⟩
/-- Rotation entry 329 in the panel certificates modulo 83. -/
noncomputable def e83x329 : Entry := ⟨((-740,-980,205),(395,-520,-1060),(920,-565,620)),1,0,26⟩
/-- Rotation entry 330 in the panel certificates modulo 83. -/
noncomputable def e83x330 : Entry := ⟨((395,-1060,-520),(740,-205,980),(-920,-620,565)),1,0,28⟩
/-- Rotation entry 331 in the panel certificates modulo 83. -/
noncomputable def e83x331 : Entry := ⟨((920,395,740),(620,-1060,-205),(-565,-520,980)),1,0,30⟩
/-- Rotation entry 332 in the panel certificates modulo 83. -/
noncomputable def e83x332 : Entry := ⟨((640,-605,880),(880,880,-35),(-605,640,880)),1,0,32⟩
/-- Rotation entry 333 in the panel certificates modulo 83. -/
noncomputable def e83x333 : Entry := ⟨((-640,-880,605),(605,-880,-640),(-880,35,-880)),1,0,35⟩
/-- Rotation entry 334 in the panel certificates modulo 83. -/
noncomputable def e83x334 : Entry := ⟨((740,395,920),(980,-520,-565),(-205,-1060,620)),1,0,36⟩
/-- Rotation entry 335 in the panel certificates modulo 83. -/
noncomputable def e83x335 : Entry := ⟨((-140,-1220,205),(1195,-80,340),(-320,235,1180)),1,0,38⟩
/-- Rotation entry 336 in the panel certificates modulo 83. -/
noncomputable def e83x336 : Entry := ⟨((380,-1180,-115),(-1160,-395,220),(245,-40,1220)),1,0,43⟩
/-- Rotation entry 337 in the panel certificates modulo 83. -/
noncomputable def e83x337 : Entry := ⟨((-760,-355,920),(-880,-280,-835),(-445,1160,80)),1,0,50⟩
/-- Rotation entry 338 in the panel certificates modulo 83. -/
noncomputable def e83x338 : Entry := ⟨((80,-1195,-340),(1220,140,-205),(-235,320,-1180)),1,0,55⟩
/-- Rotation entry 339 in the panel certificates modulo 83. -/
noncomputable def e83x339 : Entry := ⟨((-1040,-605,-320),(-445,1040,-520),(-520,320,1085)),1,0,70⟩
/-- Rotation entry 340 in the panel certificates modulo 83. -/
noncomputable def e83x340 : Entry := ⟨((245,380,1160),(1220,-115,-220),(-40,-1180,395)),1,0,75⟩
/-- Rotation entry 341 in the panel certificates modulo 83. -/
noncomputable def e83x341 : Entry := ⟨((715,-980,280),(-980,-755,-140),(-280,140,1205)),1,0,76⟩
/-- Rotation entry 342 in the panel certificates modulo 83. -/
noncomputable def e83x342 : Entry := ⟨((-715,-280,980),(980,140,755),(-280,1205,140)),1,0,78⟩
/-- Rotation entry 343 in the panel certificates modulo 83. -/
noncomputable def e83x343 : Entry := ⟨((-320,-1085,520),(-605,-320,-1040),(-1040,520,445)),1,0,79⟩
/-- Rotation entry 344 in the panel certificates modulo 83. -/
noncomputable def e83x344 : Entry := ⟨((500,-1075,380),(725,620,800),(880,100,-875)),1,0,82⟩
/-- Rotation entry 345 in the panel certificates modulo 83. -/
noncomputable def e83x345 : Entry := ⟨((140,-280,1205),(755,980,140),(980,-715,-280)),1,0,83⟩
/-- Rotation entry 346 in the panel certificates modulo 83. -/
noncomputable def e83x346 : Entry := ⟨((666,-945,-462),(-1050,-630,-225),(63,-510,1134)),0,2,15⟩
/-- Rotation entry 347 in the panel certificates modulo 83. -/
noncomputable def e83x347 : Entry := ⟨((-1050,-630,225),(-126,-225,-1218),(657,-1050,126)),0,2,16⟩
/-- Rotation entry 348 in the panel certificates modulo 83. -/
noncomputable def e83x348 : Entry := ⟨((975,-630,-450),(738,975,234),(234,-450,1137)),0,2,21⟩
/-- Rotation entry 349 in the panel certificates modulo 83. -/
noncomputable def e83x349 : Entry := ⟨((-1215,270,30),(-138,-495,-1134),(-234,-1110,513)),0,2,29⟩
/-- Rotation entry 350 in the panel certificates modulo 83. -/
noncomputable def e83x350 : Entry := ⟨((-753,-990,-54),(-954,705,378),(-270,270,-1185)),0,2,33⟩
/-- Rotation entry 351 in the panel certificates modulo 83. -/
noncomputable def e83x351 : Entry := ⟨((753,-270,954),(-54,1185,378),(990,270,-705)),0,2,69⟩
/-- Rotation entry 352 in the panel certificates modulo 83. -/
noncomputable def e83x352 : Entry := ⟨((-990,-705,-270),(738,-810,-591),(159,-630,1062)),0,2,71⟩
/-- Rotation entry 353 in the panel certificates modulo 83. -/
noncomputable def e83x353 : Entry := ⟨((-378,-1185,-54),(-954,270,753),(-705,270,-990)),0,2,74⟩
/-- Rotation entry 354 in the panel certificates modulo 83. -/
noncomputable def e83x354 : Entry := ⟨((570,-198,1089),(990,639,-402),(-495,1050,450)),0,6,13⟩
/-- Rotation entry 355 in the panel certificates modulo 83. -/
noncomputable def e83x355 : Entry := ⟨((-495,450,1050),(-1110,81,-558),(-270,-1158,369)),0,6,15⟩
/-- Rotation entry 356 in the panel certificates modulo 83. -/
noncomputable def e83x356 : Entry := ⟨((495,-450,1050),(570,1089,198),(-990,402,639)),0,6,16⟩
/-- Rotation entry 357 in the panel certificates modulo 83. -/
noncomputable def e83x357 : Entry := ⟨((630,225,1050),(-945,-462,666),(510,-1134,-63)),0,6,21⟩
/-- Rotation entry 358 in the panel certificates modulo 83. -/
noncomputable def e83x358 : Entry := ⟨((-630,-1050,-225),(225,126,-1218),(1050,-657,126)),0,6,23⟩
/-- Rotation entry 359 in the panel certificates modulo 83. -/
noncomputable def e83x359 : Entry := ⟨((705,-954,-378),(-990,-753,54),(270,-270,1185)),0,6,33⟩
/-- Rotation entry 360 in the panel certificates modulo 83. -/
noncomputable def e83x360 : Entry := ⟨((570,-990,495),(-495,-726,-882),(-990,-207,726)),0,6,71⟩
/-- Rotation entry 361 in the panel certificates modulo 83. -/
noncomputable def e83x361 : Entry := ⟨((-1165,-220,380),(-404,115,-1172),(172,-1220,-179)),1,2,13⟩
/-- Rotation entry 362 in the panel certificates modulo 83. -/
noncomputable def e83x362 : Entry := ⟨((1220,107,224),(245,-700,-1000),(-40,-1024,707)),1,6,29⟩
/-- Rotation entry 363 in the panel certificates modulo 83. -/
noncomputable def e83x363 : Entry := ⟨((875,-448,764),(800,-61,-952),(380,1160,245)),1,6,69⟩
/-- Rotation entry 364 in the panel certificates modulo 83. -/
noncomputable def e83x364 : Entry := ⟨((-630,-1050,-225),(975,-450,-630),(-450,495,-1050)),0,0,23⟩
/-- Rotation entry 365 in the panel certificates modulo 83. -/
noncomputable def e83x365 : Entry := ⟨((-880,-445,-760),(-835,80,920),(280,-1160,355)),1,0,16⟩
/-- Rotation entry 366 in the panel certificates modulo 83. -/
noncomputable def e83x366 : Entry := ⟨((620,-1060,-205),(920,395,740),(-565,-520,980)),1,0,30⟩
/-- Rotation entry 367 in the panel certificates modulo 83. -/
noncomputable def e83x367 : Entry := ⟨((620,-1075,-100),(725,500,-880),(800,380,875)),1,0,39⟩
/-- Rotation entry 368 in the panel certificates modulo 83. -/
noncomputable def e83x368 : Entry := ⟨((280,-1205,-140),(715,280,-980),(-980,-140,-755)),1,0,78⟩
/-- Rotation entry 369 in the panel certificates modulo 83. -/
noncomputable def e83x369 : Entry := ⟨((378,-705,954),(-54,990,753),(1185,270,-270)),0,2,2⟩
/-- Rotation entry 370 in the panel certificates modulo 83. -/
noncomputable def e83x370 : Entry := ⟨((378,705,954),(-1185,270,270),(-54,-990,753)),0,2,4⟩
/-- Rotation entry 371 in the panel certificates modulo 83. -/
noncomputable def e83x371 : Entry := ⟨((-1215,-270,30),(-234,1110,513),(138,-495,1134)),0,2,35⟩
/-- Rotation entry 372 in the panel certificates modulo 83. -/
noncomputable def e83x372 : Entry := ⟨((-705,-630,810),(-1026,450,-543),(-18,-975,-774)),0,2,38⟩
/-- Rotation entry 373 in the panel certificates modulo 83. -/
noncomputable def e83x373 : Entry := ⟨((-543,-450,1026),(-774,975,18),(-810,-630,-705)),0,2,43⟩
/-- Rotation entry 374 in the panel certificates modulo 83. -/
noncomputable def e83x374 : Entry := ⟨((378,-1185,54),(-705,-270,-990),(954,270,-753)),0,2,76⟩
/-- Rotation entry 375 in the panel certificates modulo 83. -/
noncomputable def e83x375 : Entry := ⟨((270,-30,1215),(1110,513,-234),(495,-1134,-138)),0,6,4⟩
/-- Rotation entry 376 in the panel certificates modulo 83. -/
noncomputable def e83x376 : Entry := ⟨((630,-1050,225),(945,666,462),(510,63,-1134)),0,6,25⟩
/-- Rotation entry 377 in the panel certificates modulo 83. -/
noncomputable def e83x377 : Entry := ⟨((-30,270,1215),(945,-786,198),(-810,-927,186)),0,6,35⟩
/-- Rotation entry 378 in the panel certificates modulo 83. -/
noncomputable def e83x378 : Entry := ⟨((270,-786,-927),(1215,198,186),(30,-945,810)),0,6,43⟩
/-- Rotation entry 379 in the panel certificates modulo 83. -/
noncomputable def e83x379 : Entry := ⟨((-1160,157,424),(-395,-920,-740),(220,-824,907)),1,6,2⟩
/-- Rotation entry 380 in the panel certificates modulo 83. -/
noncomputable def e83x380 : Entry := ⟨((-340,-544,1067),(-80,1117,544),(-1195,80,-340)),1,6,38⟩
/-- Rotation entry 381 in the panel certificates modulo 83. -/
noncomputable def e83x381 : Entry := ⟨((1180,-269,292),(380,500,-1075),(-115,-1108,-556)),1,6,72⟩
/-- Rotation entry 382 in the panel certificates modulo 83. -/
noncomputable def e83x382 : Entry := ⟨((0,-1245,0),(747,0,996),(-996,0,747)),0,2,0⟩
/-- Rotation entry 383 in the panel certificates modulo 83. -/
noncomputable def e83x383 : Entry := ⟨((270,-1215,-30),(270,30,1215),(-1185,-270,270)),0,0,2⟩
/-- Rotation entry 384 in the panel certificates modulo 83. -/
noncomputable def e83x384 : Entry := ⟨((-1185,270,270),(270,1215,-30),(270,-30,1215)),0,0,4⟩
/-- Rotation entry 385 in the panel certificates modulo 83. -/
noncomputable def e83x385 : Entry := ⟨((-975,-450,-630),(630,-1050,-225),(-450,-495,1050)),0,0,26⟩
/-- Rotation entry 386 in the panel certificates modulo 83. -/
noncomputable def e83x386 : Entry := ⟨((-975,-630,-450),(-450,1050,-495),(630,-225,-1050)),0,0,28⟩
/-- Rotation entry 387 in the panel certificates modulo 83. -/
noncomputable def e83x387 : Entry := ⟨((-1215,30,-270),(270,270,-1185),(30,-1215,-270)),0,0,32⟩
/-- Rotation entry 388 in the panel certificates modulo 83. -/
noncomputable def e83x388 : Entry := ⟨((-1215,-270,-30),(-30,270,-1215),(-270,1185,270)),0,0,36⟩
/-- Rotation entry 389 in the panel certificates modulo 83. -/
noncomputable def e83x389 : Entry := ⟨((-990,570,495),(705,990,270),(270,-495,1110)),0,0,78⟩
/-- Rotation entry 390 in the panel certificates modulo 83. -/
noncomputable def e83x390 : Entry := ⟨((-205,-1180,-340),(1220,-235,80),(140,320,-1195)),1,0,25⟩
/-- Rotation entry 391 in the panel certificates modulo 83. -/
noncomputable def e83x391 : Entry := ⟨((380,-1180,-115),(245,-40,1220),(-1160,-395,220)),1,0,43⟩
/-- Rotation entry 392 in the panel certificates modulo 83. -/
noncomputable def e83x392 : Entry := ⟨((-945,-462,666),(630,225,1050),(-510,1134,63)),0,6,21⟩
/-- Rotation entry 393 in the panel certificates modulo 83. -/
noncomputable def e83x393 : Entry := ⟨((-990,54,753),(-705,378,-954),(270,1185,270)),0,6,29⟩
/-- Rotation entry 394 in the panel certificates modulo 83. -/
noncomputable def e83x394 : Entry := ⟨((-990,726,207),(570,495,990),(-495,-882,726)),0,6,69⟩
/-- Rotation entry 395 in the panel certificates modulo 83. -/
noncomputable def e83x395 : Entry := ⟨((-1050,-495,450),(225,-1050,-630),(630,-450,975)),0,0,12⟩
/-- Rotation entry 396 in the panel certificates modulo 83. -/
noncomputable def e83x396 : Entry := ⟨((-810,-630,-705),(-30,945,-810),(945,-510,-630)),0,0,43⟩
/-- Rotation entry 397 in the panel certificates modulo 83. -/
noncomputable def e83x397 : Entry := ⟨((-990,-570,-495),(270,495,-1110),(-705,990,270)),0,0,75⟩
/-- Rotation entry 398 in the panel certificates modulo 83. -/
noncomputable def e83x398 : Entry := ⟨((-220,-640,-1045),(-1165,-220,380),(380,-1045,560)),1,0,13⟩
/-- Rotation entry 399 in the panel certificates modulo 83. -/
noncomputable def e83x399 : Entry := ⟨((565,-980,520),(-620,205,1060),(920,740,395)),1,0,33⟩
/-- Rotation entry 400 in the panel certificates modulo 83. -/
noncomputable def e83x400 : Entry := ⟨((-378,-954,-705),(-54,753,-990),(-1185,270,270)),0,1,4⟩
/-- Rotation entry 401 in the panel certificates modulo 83. -/
noncomputable def e83x401 : Entry := ⟨((-1089,198,-570),(402,-639,-990),(-450,-1050,495)),0,1,21⟩
/-- Rotation entry 402 in the panel certificates modulo 83. -/
noncomputable def e83x402 : Entry := ⟨((-753,-54,990),(270,1185,270),(954,-378,705)),0,1,29⟩
/-- Rotation entry 403 in the panel certificates modulo 83. -/
noncomputable def e83x403 : Entry := ⟨((-159,-1062,-630),(-738,591,-810),(990,270,-705)),0,1,69⟩
/-- Rotation entry 404 in the panel certificates modulo 83. -/
noncomputable def e83x404 : Entry := ⟨((570,-990,495),(198,639,1050),(-1089,-402,450)),0,1,71⟩
/-- Rotation entry 405 in the panel certificates modulo 83. -/
noncomputable def e83x405 : Entry := ⟨((-990,-495,570),(207,726,990),(726,-882,495)),0,1,74⟩
/-- Rotation entry 406 in the panel certificates modulo 83. -/
noncomputable def e83x406 : Entry := ⟨((-990,726,207),(-570,-495,-990),(-495,-882,726)),0,6,69⟩
/-- Rotation entry 407 in the panel certificates modulo 83. -/
noncomputable def e83x407 : Entry := ⟨((-1050,225,630),(495,1050,450),(-450,630,-975)),0,0,20⟩
/-- Rotation entry 408 in the panel certificates modulo 83. -/
noncomputable def e83x408 : Entry := ⟨((-495,-270,-1110),(-990,705,270),(-570,-990,495)),0,0,70⟩
/-- Rotation entry 409 in the panel certificates modulo 83. -/
noncomputable def e83x409 : Entry := ⟨((565,-980,520),(-620,205,1060),(-920,-740,-395)),1,0,33⟩
/-- Rotation entry 410 in the panel certificates modulo 83. -/
noncomputable def e83x410 : Entry := ⟨((920,-760,-355),(835,880,280),(80,-445,1160)),1,0,53⟩
/-- Rotation entry 411 in the panel certificates modulo 83. -/
noncomputable def e83x411 : Entry := ⟨((-510,-630,945),(630,705,810),(-945,810,30)),0,0,41⟩
/-- Rotation entry 412 in the panel certificates modulo 83. -/
noncomputable def e83x412 : Entry := ⟨((-270,-1185,-270),(705,-378,954),(-990,54,753)),0,6,29⟩
/-- Rotation entry 413 in the panel certificates modulo 83. -/
noncomputable def e83x413 : Entry := ⟨((-1215,-234,-138),(30,513,-1134),(-270,1110,495)),0,6,74⟩
/-- Rotation entry 414 in the panel certificates modulo 83. -/
noncomputable def e83x414 : Entry := ⟨((-225,-630,-1050),(630,-975,450),(-1050,-450,495)),0,0,7⟩
/-- Rotation entry 415 in the panel certificates modulo 83. -/
noncomputable def e83x415 : Entry := ⟨((-975,450,-630),(-450,495,1050),(-630,-1050,225)),0,0,24⟩
/-- Rotation entry 416 in the panel certificates modulo 83. -/
noncomputable def e83x416 : Entry := ⟨((630,-225,1050),(450,-1050,-495),(-975,-630,450)),0,0,27⟩
/-- Rotation entry 417 in the panel certificates modulo 83. -/
noncomputable def e83x417 : Entry := ⟨((630,-705,-810),(510,-630,945),(-945,-810,-30)),0,0,48⟩
/-- Rotation entry 418 in the panel certificates modulo 83. -/
noncomputable def e83x418 : Entry := ⟨((-810,-630,705),(945,-510,630),(30,-945,-810)),0,0,53⟩
/-- Rotation entry 419 in the panel certificates modulo 83. -/
noncomputable def e83x419 : Entry := ⟨((-510,-630,-945),(-945,810,-30),(630,705,-810)),0,0,55⟩
/-- Rotation entry 420 in the panel certificates modulo 83. -/
noncomputable def e83x420 : Entry := ⟨((-810,-705,-630),(-945,630,510),(30,810,-945)),0,0,56⟩
/-- Rotation entry 421 in the panel certificates modulo 83. -/
noncomputable def e83x421 : Entry := ⟨((-705,-630,-810),(630,510,-945),(-810,945,-30)),0,0,60⟩
/-- Rotation entry 422 in the panel certificates modulo 83. -/
noncomputable def e83x422 : Entry := ⟨((-1110,270,495),(270,-705,990),(-495,-990,-570)),0,0,63⟩
/-- Rotation entry 423 in the panel certificates modulo 83. -/
noncomputable def e83x423 : Entry := ⟨((-980,-205,-740),(520,-1060,-395),(-565,-620,920)),3,0,20⟩
/-- Rotation entry 424 in the panel certificates modulo 83. -/
noncomputable def e83x424 : Entry := ⟨((-1160,-355,280),(-80,920,835),(445,-760,880)),3,0,21⟩
/-- Rotation entry 425 in the panel certificates modulo 83. -/
noncomputable def e83x425 : Entry := ⟨((640,-880,-605),(605,880,-640),(880,35,880)),3,0,29⟩
/-- Rotation entry 426 in the panel certificates modulo 83. -/
noncomputable def e83x426 : Entry := ⟨((-245,-1000,700),(700,-700,-755),(1000,245,700)),3,0,33⟩
/-- Rotation entry 427 in the panel certificates modulo 83. -/
noncomputable def e83x427 : Entry := ⟨((-1180,115,380),(395,220,1160),(-40,-1220,245)),3,0,50⟩
/-- Rotation entry 428 in the panel certificates modulo 83. -/
noncomputable def e83x428 : Entry := ⟨((-1180,40,395),(380,-245,1160),(-115,-1220,-220)),3,0,71⟩
/-- Rotation entry 429 in the panel certificates modulo 83. -/
noncomputable def e83x429 : Entry := ⟨((980,-755,140),(-280,-140,1205),(-715,-980,-280)),3,0,74⟩
/-- Rotation entry 430 in the panel certificates modulo 83. -/
noncomputable def e83x430 : Entry := ⟨((-320,-520,-1085),(1040,445,-520),(605,-1040,320)),3,0,78⟩
/-- Rotation entry 431 in the panel certificates modulo 83. -/
noncomputable def e83x431 : Entry := ⟨((245,-1160,380),(-40,-395,-1180),(1220,220,-115)),3,0,79⟩
/-- Rotation entry 432 in the panel certificates modulo 83. -/
noncomputable def e83x432 : Entry := ⟨((-462,-666,945),(-225,1050,630),(-1134,63,-510)),0,1,12⟩
/-- Rotation entry 433 in the panel certificates modulo 83. -/
noncomputable def e83x433 : Entry := ⟨((-1050,-225,-630),(-666,462,945),(-63,-1134,510)),0,1,13⟩
/-- Rotation entry 434 in the panel certificates modulo 83. -/
noncomputable def e83x434 : Entry := ⟨((-975,-450,630),(774,-543,810),(18,-1026,-705)),0,1,25⟩
/-- Rotation entry 435 in the panel certificates modulo 83. -/
noncomputable def e83x435 : Entry := ⟨((-186,-198,1215),(927,786,270),(-810,945,30)),0,1,38⟩
/-- Rotation entry 436 in the panel certificates modulo 83. -/
noncomputable def e83x436 : Entry := ⟨((81,-942,810),(1242,81,-30),(-30,810,945)),0,1,47⟩
/-- Rotation entry 437 in the panel certificates modulo 83. -/
noncomputable def e83x437 : Entry := ⟨((558,-1110,81),(1050,495,-450),(-369,-270,-1158)),0,3,12⟩
/-- Rotation entry 438 in the panel certificates modulo 83. -/
noncomputable def e83x438 : Entry := ⟨((-234,-975,-738),(450,630,-975),(1137,-450,234)),0,3,13⟩
/-- Rotation entry 439 in the panel certificates modulo 83. -/
noncomputable def e83x439 : Entry := ⟨((-81,-1110,558),(-1158,270,369),(450,495,1050)),0,3,25⟩
/-- Rotation entry 440 in the panel certificates modulo 83. -/
noncomputable def e83x440 : Entry := ⟨((810,-945,-30),(-81,-30,-1242),(-942,-810,81)),0,3,38⟩
/-- Rotation entry 441 in the panel certificates modulo 83. -/
noncomputable def e83x441 : Entry := ⟨((-945,-630,510),(-666,1050,63),(462,225,1134)),0,3,47⟩
/-- Rotation entry 442 in the panel certificates modulo 83. -/
noncomputable def e83x442 : Entry := ⟨((-126,-657,1050),(1218,126,225),(-225,1050,630)),0,4,12⟩
/-- Rotation entry 443 in the panel certificates modulo 83. -/
noncomputable def e83x443 : Entry := ⟨((126,-1218,225),(-657,126,1050),(1050,225,630)),0,4,13⟩
/-- Rotation entry 444 in the panel certificates modulo 83. -/
noncomputable def e83x444 : Entry := ⟨((-630,-510,-945),(1071,-378,-510),(-78,-1071,630)),0,4,38⟩
/-- Rotation entry 445 in the panel certificates modulo 83. -/
noncomputable def e83x445 : Entry := ⟨((810,-705,630),(774,18,-975),(-543,-1026,-450)),0,4,47⟩
/-- Rotation entry 446 in the panel certificates modulo 83. -/
noncomputable def e83x446 : Entry := ⟨((-1134,-513,-30),(-495,1110,-270),(-138,234,1215)),0,4,69⟩
/-- Rotation entry 447 in the panel certificates modulo 83. -/
noncomputable def e83x447 : Entry := ⟨((207,-726,990),(-990,495,570),(726,882,495)),0,4,76⟩
/-- Rotation entry 448 in the panel certificates modulo 83. -/
noncomputable def e83x448 : Entry := ⟨((-270,-927,786),(-30,810,945),(-1215,186,-198)),0,6,47⟩
/-- Rotation entry 449 in the panel certificates modulo 83. -/
noncomputable def e83x449 : Entry := ⟨((-810,-591,738),(-630,1062,159),(705,270,990)),0,6,76⟩
/-- Rotation entry 450 in the panel certificates modulo 83. -/
noncomputable def e83x450 : Entry := ⟨((140,-764,-973),(205,980,-740),(-1220,77,-236)),3,6,12⟩
/-- Rotation entry 451 in the panel certificates modulo 83. -/
noncomputable def e83x451 : Entry := ⟨((-1205,56,-308),(280,-355,-1160),(-140,-1192,331)),3,6,13⟩
/-- Rotation entry 452 in the panel certificates modulo 83. -/
noncomputable def e83x452 : Entry := ⟨((-1040,-676,-107),(445,-520,-1040),(-520,907,-676)),3,6,69⟩
/-- Rotation entry 453 in the panel certificates modulo 83. -/
noncomputable def e83x453 : Entry := ⟨((-1215,-30,-270),(30,1215,-270),(270,-270,-1185)),0,0,34⟩
/-- Rotation entry 454 in the panel certificates modulo 83. -/
noncomputable def e83x454 : Entry := ⟨((-1050,63,666),(-225,1134,-462),(630,510,945)),0,6,38⟩
/-- Rotation entry 455 in the panel certificates modulo 83. -/
noncomputable def e83x455 : Entry := ⟨((-945,-30,-810),(510,945,-630),(630,-810,-705)),0,0,51⟩
/-- Rotation entry 456 in the panel certificates modulo 83. -/
noncomputable def e83x456 : Entry := ⟨((620,-725,800),(-1075,-500,380),(100,-880,-875)),3,0,76⟩
/-- Rotation entry 457 in the panel certificates modulo 83. -/
noncomputable def e83x457 : Entry := ⟨((-996,747,0),(0,0,1245),(-747,-996,0)),0,1,0⟩
/-- Rotation entry 458 in the panel certificates modulo 83. -/
noncomputable def e83x458 : Entry := ⟨((-510,-945,-630),(-945,-30,810),(-630,810,-705)),0,0,45⟩
/-- Rotation entry 459 in the panel certificates modulo 83. -/
noncomputable def e83x459 : Entry := ⟨((-270,-705,990),(495,-990,-570),(-1110,-270,-495)),0,0,66⟩
/-- Rotation entry 460 in the panel certificates modulo 83. -/
noncomputable def e83x460 : Entry := ⟨((975,-234,-738),(630,-450,975),(-450,-1137,-234)),0,6,12⟩
/-- Rotation entry 461 in the panel certificates modulo 83. -/
noncomputable def e83x461 : Entry := ⟨((-1075,-500,380),(620,-725,800),(-100,880,875)),3,0,76⟩
/-- Rotation entry 462 in the panel certificates modulo 83. -/
noncomputable def e83x462 : Entry := ⟨((234,-450,-1137),(975,-630,450),(-738,-975,234)),0,3,22⟩
/-- Rotation entry 463 in the panel certificates modulo 83. -/
noncomputable def e83x463 : Entry := ⟨((81,-558,1110),(450,1050,495),(-1158,369,270)),0,4,22⟩
/-- Rotation entry 464 in the panel certificates modulo 83. -/
noncomputable def e83x464 : Entry := ⟨((-1050,-126,-657),(-225,1218,126),(630,225,-1050)),0,6,22⟩
/-- Rotation entry 465 in the panel certificates modulo 83. -/
noncomputable def e83x465 : Entry := ⟨((-810,30,-945),(-705,810,630),(-630,-945,510)),0,0,40⟩
/-- Rotation entry 466 in the panel certificates modulo 83. -/
noncomputable def e83x466 : Entry := ⟨((-810,30,945),(630,945,510),(-705,810,-630)),0,0,58⟩
/-- Rotation entry 467 in the panel certificates modulo 83. -/
noncomputable def e83x467 : Entry := ⟨((395,-920,740),(1060,620,205),(-520,565,980)),3,0,4⟩
/-- Rotation entry 468 in the panel certificates modulo 83. -/
noncomputable def e83x468 : Entry := ⟨((-990,495,570),(-207,726,-990),(-726,-882,-495)),0,4,76⟩
/-- Rotation entry 469 in the panel certificates modulo 83. -/
noncomputable def e83x469 : Entry := ⟨((166,-1162,415),(-830,-415,-830),(913,-166,-830)),3,1,0⟩
/-- Rotation entry 470 in the panel certificates modulo 83. -/
noncomputable def e83x470 : Entry := ⟨((-280,355,1160),(835,920,-80),(880,-760,445)),3,0,13⟩
/-- Rotation entry 471 in the panel certificates modulo 83. -/
noncomputable def e83x471 : Entry := ⟨((740,-980,-205),(920,565,620),(395,520,-1060)),3,0,24⟩
/-- Rotation entry 472 in the panel certificates modulo 83. -/
noncomputable def e83x472 : Entry := ⟨((-1075,-620,-100),(-380,800,-875),(500,-725,-880)),3,0,55⟩
/-- Rotation entry 473 in the panel certificates modulo 83. -/
noncomputable def e83x473 : Entry := ⟨((-115,-1220,-220),(-1180,40,395),(-380,245,-1160)),3,0,71⟩
/-- Rotation entry 474 in the panel certificates modulo 83. -/
noncomputable def e83x474 : Entry := ⟨((-1075,-620,-100),(500,-725,-880),(-380,800,-875)),3,0,55⟩
/-- Rotation entry 475 in the panel certificates modulo 83. -/
noncomputable def e83x475 : Entry := ⟨((630,-450,975),(975,-234,-738),(450,1137,234)),0,6,12⟩
/-- Rotation entry 476 in the panel certificates modulo 83. -/
noncomputable def e83x476 : Entry := ⟨((30,-270,-1215),(-1134,495,-138),(-513,-1110,234)),0,3,35⟩
/-- Rotation entry 477 in the panel certificates modulo 83. -/
noncomputable def e83x477 : Entry := ⟨((-205,-1220,140),(340,80,1195),(1180,-235,-320)),3,0,53⟩
/-- Rotation entry 478 in the panel certificates modulo 83. -/
noncomputable def e83x478 : Entry := ⟨((513,-1110,-234),(30,270,-1215),(-1134,-495,-138)),0,3,29⟩
/-- Rotation entry 479 in the panel certificates modulo 83. -/
noncomputable def e83x479 : Entry := ⟨((-1215,-270,30),(186,-927,-810),(198,-786,945)),0,1,35⟩
/-- Rotation entry 480 in the panel certificates modulo 83. -/
noncomputable def e83x480 : Entry := ⟨((872,-821,-340),(835,920,-80),(304,-172,1195)),3,4,13⟩
/-- Rotation entry 481 in the panel certificates modulo 83. -/
noncomputable def e83x481 : Entry := ⟨((323,-1064,560),(560,-380,-1045),(1064,523,380)),3,4,25⟩
/-- Rotation entry 482 in the panel certificates modulo 83. -/
noncomputable def e83x482 : Entry := ⟨((-954,-378,-705),(-270,1185,-270),(753,-54,-990)),0,4,35⟩
/-- Rotation entry 483 in the panel certificates modulo 83. -/
noncomputable def e83x483 : Entry := ⟨((-80,-1160,445),(-835,-280,-880),(920,-355,-760)),1,0,47⟩
/-- Rotation entry 484 in the panel certificates modulo 83. -/
noncomputable def e83x484 : Entry := ⟨((-500,-725,880),(380,800,875),(1075,-620,100)),1,0,48⟩
/-- Rotation entry 485 in the panel certificates modulo 83. -/
noncomputable def e83x485 : Entry := ⟨((-1160,-220,-395),(245,-1220,-40),(-380,-115,1180)),3,0,47⟩
/-- Rotation entry 486 in the panel certificates modulo 83. -/
noncomputable def e83x486 : Entry := ⟨((-80,-1195,340),(1220,-140,-205),(235,320,1180)),3,0,48⟩
/-- Rotation entry 487 in the panel certificates modulo 83. -/
noncomputable def e83x487 : Entry := ⟨((-1050,-630,225),(63,-510,-1134),(-666,945,-462)),0,3,16⟩
/-- Rotation entry 488 in the panel certificates modulo 83. -/
noncomputable def e83x488 : Entry := ⟨((-450,-495,-1050),(1158,-270,-369),(-81,-1110,558)),0,3,25⟩
/-- Rotation entry 489 in the panel certificates modulo 83. -/
noncomputable def e83x489 : Entry := ⟨((830,-415,830),(166,1162,415),(-913,-166,830)),1,4,0⟩
/-- Rotation entry 490 in the panel certificates modulo 83. -/
noncomputable def e83x490 : Entry := ⟨((760,-920,355),(880,835,280),(-445,80,1160)),1,0,44⟩
/-- Rotation entry 491 in the panel certificates modulo 83. -/
noncomputable def e83x491 : Entry := ⟨((-80,-1160,445),(-920,355,760),(835,280,880)),1,0,47⟩
/-- Rotation entry 492 in the panel certificates modulo 83. -/
noncomputable def e83x492 : Entry := ⟨((-1075,500,380),(100,880,-875),(-620,-725,-800)),1,0,74⟩
/-- Rotation entry 493 in the panel certificates modulo 83. -/
noncomputable def e83x493 : Entry := ⟨((-920,-835,-80),(355,-280,-1160),(760,-880,445)),3,0,6⟩
/-- Rotation entry 494 in the panel certificates modulo 83. -/
noncomputable def e83x494 : Entry := ⟨((-565,-920,620),(520,395,1060),(980,-740,-205)),3,0,15⟩
/-- Rotation entry 495 in the panel certificates modulo 83. -/
noncomputable def e83x495 : Entry := ⟨((-1075,100,620),(-500,-880,-725),(380,-875,800)),3,0,44⟩
/-- Rotation entry 496 in the panel certificates modulo 83. -/
noncomputable def e83x496 : Entry := ⟨((-225,-1050,630),(-126,657,1050),(-1218,126,-225)),0,1,6⟩
/-- Rotation entry 497 in the panel certificates modulo 83. -/
noncomputable def e83x497 : Entry := ⟨((450,-975,630),(543,774,810),(-1026,-18,705)),0,1,15⟩
/-- Rotation entry 498 in the panel certificates modulo 83. -/
noncomputable def e83x498 : Entry := ⟨((-543,-774,810),(1026,18,705),(450,-975,-630)),0,1,16⟩
/-- Rotation entry 499 in the panel certificates modulo 83. -/
noncomputable def e83x499 : Entry := ⟨((-270,-1110,495),(1158,-81,450),(369,-558,-1050)),0,1,76⟩
/-- Rotation entry 500 in the panel certificates modulo 83. -/
noncomputable def e83x500 : Entry := ⟨((63,-510,-1134),(666,-945,462),(-1050,-630,225)),0,3,16⟩
/-- Rotation entry 501 in the panel certificates modulo 83. -/
noncomputable def e83x501 : Entry := ⟨((-1137,-234,-450),(-450,975,630),(234,738,-975)),0,4,16⟩
/-- Rotation entry 502 in the panel certificates modulo 83. -/
noncomputable def e83x502 : Entry := ⟨((-954,-378,-705),(753,-54,-990),(-270,1185,-270)),0,4,35⟩
/-- Rotation entry 503 in the panel certificates modulo 83. -/
noncomputable def e83x503 : Entry := ⟨((-990,495,570),(207,-726,990),(-726,-882,-495)),0,4,76⟩
/-- Rotation entry 504 in the panel certificates modulo 83. -/
noncomputable def e83x504 : Entry := ⟨((-630,-450,-975),(810,543,-774),(705,-1026,18)),0,6,6⟩
/-- Rotation entry 505 in the panel certificates modulo 83. -/
noncomputable def e83x505 : Entry := ⟨((-495,-726,-882),(-570,990,-495),(990,207,-726)),0,6,71⟩
/-- Rotation entry 506 in the panel certificates modulo 83. -/
noncomputable def e83x506 : Entry := ⟨((-880,-35,-880),(-868,-176,875),(149,-1232,-100)),3,4,29⟩
/-- Rotation entry 507 in the panel certificates modulo 83. -/
noncomputable def e83x507 : Entry := ⟨((-270,-1185,-270),(-30,-270,1215),(1215,-270,-30)),0,0,29⟩
/-- Rotation entry 508 in the panel certificates modulo 83. -/
noncomputable def e83x508 : Entry := ⟨((-1215,270,-30),(270,1185,-270),(-30,-270,-1215)),0,0,30⟩
/-- Rotation entry 509 in the panel certificates modulo 83. -/
noncomputable def e83x509 : Entry := ⟨((380,-875,800),(1075,-100,-620),(-500,-880,-725)),3,0,44⟩
/-- Rotation entry 510 in the panel certificates modulo 83. -/
noncomputable def e83x510 : Entry := ⟨((-115,-380,-1180),(1220,-245,-40),(-220,-1160,395)),3,0,58⟩
/-- Rotation entry 511 in the panel certificates modulo 83. -/
noncomputable def e83x511 : Entry := ⟨((-630,225,-1050),(1050,-126,-657),(-225,-1218,-126)),0,6,27⟩
/-- Rotation entry 512 in the panel certificates modulo 83. -/
noncomputable def e83x512 : Entry := ⟨((-1220,77,-236),(-140,764,973),(205,980,-740)),3,6,12⟩
/-- Rotation entry 513 in the panel certificates modulo 83. -/
noncomputable def e83x513 : Entry := ⟨((-996,0,-747),(0,1245,0),(747,0,-996)),0,3,0⟩
/-- Rotation entry 514 in the panel certificates modulo 83. -/
noncomputable def e83x514 : Entry := ⟨((-40,-395,-1180),(245,-1160,380),(-1220,-220,115)),3,0,79⟩
/-- Rotation entry 515 in the panel certificates modulo 83. -/
noncomputable def e83x515 : Entry := ⟨((450,-1050,-495),(-402,-639,990),(-1089,-198,-570)),0,4,27⟩
/-- Rotation entry 516 in the panel certificates modulo 83. -/
noncomputable def e83x516 : Entry := ⟨((-30,-810,-945),(1242,-81,30),(-81,-942,810)),0,4,42⟩
/-- Rotation entry 517 in the panel certificates modulo 83. -/
noncomputable def e83x517 : Entry := ⟨((-830,166,913),(-830,415,-830),(415,1162,166)),1,5,0⟩
/-- Rotation entry 518 in the panel certificates modulo 83. -/
noncomputable def e83x518 : Entry := ⟨((830,166,913),(830,415,-830),(-415,1162,166)),4,5,0⟩
/-- Rotation entry 519 in the panel certificates modulo 83. -/
noncomputable def e83x519 : Entry := ⟨((270,30,1215),(270,-1215,-30),(1185,270,-270)),0,0,2⟩
/-- Rotation entry 520 in the panel certificates modulo 83. -/
noncomputable def e83x520 : Entry := ⟨((-270,30,1215),(-270,-1215,-30),(-1185,270,-270)),0,0,3⟩
/-- Rotation entry 521 in the panel certificates modulo 83. -/
noncomputable def e83x521 : Entry := ⟨((630,450,975),(225,1050,-630),(-1050,495,450)),0,0,6⟩
/-- Rotation entry 522 in the panel certificates modulo 83. -/
noncomputable def e83x522 : Entry := ⟨((-630,975,450),(-1050,-450,-495),(-225,-630,1050)),0,0,8⟩
/-- Rotation entry 523 in the panel certificates modulo 83. -/
noncomputable def e83x523 : Entry := ⟨((630,975,450),(1050,-450,-495),(225,-630,1050)),0,0,9⟩
/-- Rotation entry 524 in the panel certificates modulo 83. -/
noncomputable def e83x524 : Entry := ⟨((-630,450,975),(-225,1050,-630),(1050,495,450)),0,0,11⟩
/-- Rotation entry 525 in the panel certificates modulo 83. -/
noncomputable def e83x525 : Entry := ⟨((-450,-630,975),(495,-1050,-450),(1050,225,630)),0,0,13⟩
/-- Rotation entry 526 in the panel certificates modulo 83. -/
noncomputable def e83x526 : Entry := ⟨((450,630,975),(495,-1050,450),(1050,225,-630)),0,0,14⟩
/-- Rotation entry 527 in the panel certificates modulo 83. -/
noncomputable def e83x527 : Entry := ⟨((-495,450,1050),(450,-975,630),(-1050,-630,-225)),0,0,15⟩
/-- Rotation entry 528 in the panel certificates modulo 83. -/
noncomputable def e83x528 : Entry := ⟨((1050,630,-225),(-495,450,-1050),(-450,975,630)),0,0,16⟩
/-- Rotation entry 529 in the panel certificates modulo 83. -/
noncomputable def e83x529 : Entry := ⟨((-1050,630,-225),(495,450,-1050),(450,975,630)),0,0,17⟩
/-- Rotation entry 530 in the panel certificates modulo 83. -/
noncomputable def e83x530 : Entry := ⟨((495,450,1050),(-450,-975,630),(1050,-630,-225)),0,0,18⟩
/-- Rotation entry 531 in the panel certificates modulo 83. -/
noncomputable def e83x531 : Entry := ⟨((-450,630,975),(-495,-1050,450),(-1050,225,-630)),0,0,19⟩
/-- Rotation entry 532 in the panel certificates modulo 83. -/
noncomputable def e83x532 : Entry := ⟨((450,-630,975),(-495,-1050,-450),(-1050,225,630)),0,0,20⟩
/-- Rotation entry 533 in the panel certificates modulo 83. -/
noncomputable def e83x533 : Entry := ⟨((450,1050,-495),(975,-630,-450),(630,225,1050)),0,0,21⟩
/-- Rotation entry 534 in the panel certificates modulo 83. -/
noncomputable def e83x534 : Entry := ⟨((630,1050,225),(-450,495,-1050),(-975,450,630)),0,0,23⟩
/-- Rotation entry 535 in the panel certificates modulo 83. -/
noncomputable def e83x535 : Entry := ⟨((-450,495,1050),(-975,450,-630),(630,1050,-225)),0,0,24⟩
/-- Rotation entry 536 in the panel certificates modulo 83. -/
noncomputable def e83x536 : Entry := ⟨((450,495,1050),(975,450,-630),(-630,1050,-225)),0,0,25⟩
/-- Rotation entry 537 in the panel certificates modulo 83. -/
noncomputable def e83x537 : Entry := ⟨((-630,1050,225),(450,495,-1050),(975,450,630)),0,0,26⟩
/-- Rotation entry 538 in the panel certificates modulo 83. -/
noncomputable def e83x538 : Entry := ⟨((-450,1050,-495),(-975,-630,-450),(-630,225,1050)),0,0,28⟩
/-- Rotation entry 539 in the panel certificates modulo 83. -/
noncomputable def e83x539 : Entry := ⟨((-30,-270,1215),(-270,-1185,-270),(-1215,270,30)),0,0,29⟩
/-- Rotation entry 540 in the panel certificates modulo 83. -/
noncomputable def e83x540 : Entry := ⟨((270,1185,-270),(-1215,270,-30),(30,270,1215)),0,0,30⟩
/-- Rotation entry 541 in the panel certificates modulo 83. -/
noncomputable def e83x541 : Entry := ⟨((-30,1215,-270),(1215,-30,-270),(270,270,1185)),0,0,31⟩
/-- Rotation entry 542 in the panel certificates modulo 83. -/
noncomputable def e83x542 : Entry := ⟨((-30,1215,270),(270,270,-1185),(1215,-30,270)),0,0,32⟩
/-- Rotation entry 543 in the panel certificates modulo 83. -/
noncomputable def e83x543 : Entry := ⟨((30,1215,270),(-270,270,-1185),(-1215,-30,270)),0,0,33⟩
/-- Rotation entry 544 in the panel certificates modulo 83. -/
noncomputable def e83x544 : Entry := ⟨((30,1215,-270),(-1215,-30,-270),(-270,270,1185)),0,0,34⟩
/-- Rotation entry 545 in the panel certificates modulo 83. -/
noncomputable def e83x545 : Entry := ⟨((-270,1185,-270),(1215,270,-30),(-30,270,1215)),0,0,35⟩
/-- Rotation entry 546 in the panel certificates modulo 83. -/
noncomputable def e83x546 : Entry := ⟨((30,-270,1215),(270,-1185,-270),(1215,270,30)),0,0,36⟩
/-- Rotation entry 547 in the panel certificates modulo 83. -/
noncomputable def e83x547 : Entry := ⟨((705,810,630),(810,30,-945),(-630,945,-510)),0,0,37⟩
/-- Rotation entry 548 in the panel certificates modulo 83. -/
noncomputable def e83x548 : Entry := ⟨((810,945,30),(-705,630,-810),(630,-510,-945)),0,0,39⟩
/-- Rotation entry 549 in the panel certificates modulo 83. -/
noncomputable def e83x549 : Entry := ⟨((-705,810,630),(-810,30,-945),(630,945,-510)),0,0,40⟩
/-- Rotation entry 550 in the panel certificates modulo 83. -/
noncomputable def e83x550 : Entry := ⟨((630,705,810),(-510,-630,945),(945,-810,-30)),0,0,41⟩
/-- Rotation entry 551 in the panel certificates modulo 83. -/
noncomputable def e83x551 : Entry := ⟨((810,705,-630),(-945,630,-510),(30,810,945)),0,0,42⟩
/-- Rotation entry 552 in the panel certificates modulo 83. -/
noncomputable def e83x552 : Entry := ⟨((-810,705,-630),(945,630,-510),(-30,810,945)),0,0,47⟩
/-- Rotation entry 553 in the panel certificates modulo 83. -/
noncomputable def e83x553 : Entry := ⟨((-630,705,810),(510,-630,945),(-945,-810,-30)),0,0,48⟩
/-- Rotation entry 554 in the panel certificates modulo 83. -/
noncomputable def e83x554 : Entry := ⟨((945,810,-30),(510,-630,-945),(630,-705,810)),0,0,50⟩
/-- Rotation entry 555 in the panel certificates modulo 83. -/
noncomputable def e83x555 : Entry := ⟨((510,945,-630),(-945,-30,-810),(-630,810,705)),0,0,51⟩
/-- Rotation entry 556 in the panel certificates modulo 83. -/
noncomputable def e83x556 : Entry := ⟨((-510,945,-630),(945,-30,-810),(630,810,705)),0,0,54⟩
/-- Rotation entry 557 in the panel certificates modulo 83. -/
noncomputable def e83x557 : Entry := ⟨((-705,630,810),(-810,-945,30),(-630,510,-945)),0,0,57⟩
/-- Rotation entry 558 in the panel certificates modulo 83. -/
noncomputable def e83x558 : Entry := ⟨((-810,30,945),(-630,-945,-510),(-705,810,-630)),0,0,58⟩
/-- Rotation entry 559 in the panel certificates modulo 83. -/
noncomputable def e83x559 : Entry := ⟨((810,30,945),(630,-945,-510),(705,810,-630)),0,0,59⟩
/-- Rotation entry 560 in the panel certificates modulo 83. -/
noncomputable def e83x560 : Entry := ⟨((705,630,810),(810,-945,30),(630,510,-945)),0,0,60⟩
/-- Rotation entry 561 in the panel certificates modulo 83. -/
noncomputable def e83x561 : Entry := ⟨((1110,-495,270),(495,570,-990),(270,990,705)),0,0,62⟩
/-- Rotation entry 562 in the panel certificates modulo 83. -/
noncomputable def e83x562 : Entry := ⟨((570,990,495),(-990,705,-270),(-495,-270,1110)),0,0,64⟩
/-- Rotation entry 563 in the panel certificates modulo 83. -/
noncomputable def e83x563 : Entry := ⟨((-570,990,495),(990,705,-270),(495,-270,1110)),0,0,65⟩
/-- Rotation entry 564 in the panel certificates modulo 83. -/
noncomputable def e83x564 : Entry := ⟨((-990,-270,705),(495,-1110,270),(570,495,990)),0,0,69⟩
/-- Rotation entry 565 in the panel certificates modulo 83. -/
noncomputable def e83x565 : Entry := ⟨((-990,705,270),(-495,-270,-1110),(570,990,-495)),0,0,70⟩
/-- Rotation entry 566 in the panel certificates modulo 83. -/
noncomputable def e83x566 : Entry := ⟨((990,705,270),(495,-270,-1110),(-570,990,-495)),0,0,71⟩
/-- Rotation entry 567 in the panel certificates modulo 83. -/
noncomputable def e83x567 : Entry := ⟨((990,-270,705),(-495,-1110,270),(-570,495,990)),0,0,72⟩
/-- Rotation entry 568 in the panel certificates modulo 83. -/
noncomputable def e83x568 : Entry := ⟨((990,570,-495),(705,-990,270),(270,495,1110)),0,0,73⟩
/-- Rotation entry 569 in the panel certificates modulo 83. -/
noncomputable def e83x569 : Entry := ⟨((-270,1110,495),(-705,270,-990),(-990,-495,570)),0,0,74⟩
/-- Rotation entry 570 in the panel certificates modulo 83. -/
noncomputable def e83x570 : Entry := ⟨((270,1110,495),(705,270,-990),(990,-495,570)),0,0,79⟩
/-- Rotation entry 571 in the panel certificates modulo 83. -/
noncomputable def e83x571 : Entry := ⟨((640,1045,220),(1045,-560,-380),(220,-380,1165)),1,0,7⟩
/-- Rotation entry 572 in the panel certificates modulo 83. -/
noncomputable def e83x572 : Entry := ⟨((760,880,445),(355,280,-1160),(-920,835,-80)),1,0,12⟩
/-- Rotation entry 573 in the panel certificates modulo 83. -/
noncomputable def e83x573 : Entry := ⟨((245,-40,1220),(380,-1180,-115),(1160,395,-220)),1,0,43⟩
/-- Rotation entry 574 in the panel certificates modulo 83. -/
noncomputable def e83x574 : Entry := ⟨((-205,1220,140),(-340,80,-1195),(-1180,-235,320)),1,0,46⟩
/-- Rotation entry 575 in the panel certificates modulo 83. -/
noncomputable def e83x575 : Entry := ⟨((-445,-520,1040),(520,-1085,-320),(1040,320,605)),1,0,61⟩
/-- Rotation entry 576 in the panel certificates modulo 83. -/
noncomputable def e83x576 : Entry := ⟨((-280,980,-715),(1205,140,-280),(140,755,980)),1,0,68⟩
/-- Rotation entry 577 in the panel certificates modulo 83. -/
noncomputable def e83x577 : Entry := ⟨((245,1160,380),(-1220,220,115),(40,-395,1180)),1,0,77⟩
/-- Rotation entry 578 in the panel certificates modulo 83. -/
noncomputable def e83x578 : Entry := ⟨((-1075,380,500),(-100,875,-880),(620,800,725)),1,0,80⟩
/-- Rotation entry 579 in the panel certificates modulo 83. -/
noncomputable def e83x579 : Entry := ⟨((725,620,800),(500,-1075,380),(-880,-100,875)),1,0,82⟩
/-- Rotation entry 580 in the panel certificates modulo 83. -/
noncomputable def e83x580 : Entry := ⟨((920,835,-80),(-760,880,445),(355,-280,1160)),4,0,5⟩
/-- Rotation entry 581 in the panel certificates modulo 83. -/
noncomputable def e83x581 : Entry := ⟨((-640,1045,220),(-1045,-560,-380),(-220,-380,1165)),4,0,10⟩
/-- Rotation entry 582 in the panel certificates modulo 83. -/
noncomputable def e83x582 : Entry := ⟨((205,1220,140),(340,80,-1195),(1180,-235,320)),4,0,43⟩
/-- Rotation entry 583 in the panel certificates modulo 83. -/
noncomputable def e83x583 : Entry := ⟨((-245,-40,1220),(-380,-1180,-115),(-1160,395,-220)),4,0,46⟩
/-- Rotation entry 584 in the panel certificates modulo 83. -/
noncomputable def e83x584 : Entry := ⟨((280,980,-715),(-1205,140,-280),(-140,755,980)),4,0,61⟩
/-- Rotation entry 585 in the panel certificates modulo 83. -/
noncomputable def e83x585 : Entry := ⟨((980,280,715),(755,-140,-980),(140,-1205,280)),4,0,67⟩
/-- Rotation entry 586 in the panel certificates modulo 83. -/
noncomputable def e83x586 : Entry := ⟨((445,-520,1040),(-520,-1085,-320),(-1040,320,605)),4,0,68⟩
/-- Rotation entry 587 in the panel certificates modulo 83. -/
noncomputable def e83x587 : Entry := ⟨((-980,755,140),(-280,-140,-1205),(715,980,-280)),4,0,77⟩
/-- Rotation entry 588 in the panel certificates modulo 83. -/
noncomputable def e83x588 : Entry := ⟨((1040,445,520),(605,-1040,-320),(320,520,-1085)),4,0,80⟩
/-- Rotation entry 589 in the panel certificates modulo 83. -/
noncomputable def e83x589 : Entry := ⟨((-755,980,140),(-140,-280,1205),(980,715,280)),4,0,82⟩
/-- Rotation entry 590 in the panel certificates modulo 83. -/
noncomputable def e83x590 : Entry := ⟨((-725,620,800),(-500,-1075,380),(880,-100,875)),4,0,83⟩
/-- Rotation entry 591 in the panel certificates modulo 83. -/
noncomputable def e83x591 : Entry := ⟨((-630,975,-450),(705,-18,-1026),(810,774,543)),0,6,7⟩
/-- Rotation entry 592 in the panel certificates modulo 83. -/
noncomputable def e83x592 : Entry := ⟨((630,975,-450),(-705,-18,-1026),(-810,774,543)),0,6,10⟩
/-- Rotation entry 593 in the panel certificates modulo 83. -/
noncomputable def e83x593 : Entry := ⟨((810,942,-81),(-30,-81,-1242),(945,-810,30)),0,6,55⟩
/-- Rotation entry 594 in the panel certificates modulo 83. -/
noncomputable def e83x594 : Entry := ⟨((495,570,990),(450,-1089,402),(1050,198,-639)),0,6,81⟩
/-- Rotation entry 595 in the panel certificates modulo 83. -/
noncomputable def e83x595 : Entry := ⟨((-495,990,-570),(-1050,-639,-198),(-450,402,1089)),0,6,83⟩
/-- Rotation entry 596 in the panel certificates modulo 83. -/
noncomputable def e83x596 : Entry := ⟨((-495,570,990),(-450,-1089,402),(-1050,198,-639)),0,6,84⟩
/-- Rotation entry 597 in the panel certificates modulo 83. -/
noncomputable def e83x597 : Entry := ⟨((1050,-450,495),(225,-630,-1050),(630,975,-450)),0,0,10⟩
/-- Rotation entry 598 in the panel certificates modulo 83. -/
noncomputable def e83x598 : Entry := ⟨((1050,630,225),(-450,975,-630),(-495,450,1050)),0,0,15⟩
/-- Rotation entry 599 in the panel certificates modulo 83. -/
noncomputable def e83x599 : Entry := ⟨((1050,630,-225),(450,-975,-630),(495,-450,1050)),0,0,16⟩
/-- Rotation entry 600 in the panel certificates modulo 83. -/
noncomputable def e83x600 : Entry := ⟨((495,1050,450),(-1050,225,630),(450,-630,975)),0,0,20⟩
/-- Rotation entry 601 in the panel certificates modulo 83. -/
noncomputable def e83x601 : Entry := ⟨((975,630,450),(-450,1050,-495),(630,-225,-1050)),0,0,28⟩
/-- Rotation entry 602 in the panel certificates modulo 83. -/
noncomputable def e83x602 : Entry := ⟨((945,810,-30),(-510,630,945),(630,-705,810)),0,0,50⟩
/-- Rotation entry 603 in the panel certificates modulo 83. -/
noncomputable def e83x603 : Entry := ⟨((510,630,945),(-945,810,-30),(630,705,-810)),0,0,55⟩
/-- Rotation entry 604 in the panel certificates modulo 83. -/
noncomputable def e83x604 : Entry := ⟨((630,945,510),(-810,30,945),(705,-810,630)),0,0,58⟩
/-- Rotation entry 605 in the panel certificates modulo 83. -/
noncomputable def e83x605 : Entry := ⟨((570,-495,990),(-495,-1110,-270),(990,-270,-705)),0,0,61⟩
/-- Rotation entry 606 in the panel certificates modulo 83. -/
noncomputable def e83x606 : Entry := ⟨((-570,-495,990),(495,-1110,-270),(-990,-270,-705)),0,0,68⟩
/-- Rotation entry 607 in the panel certificates modulo 83. -/
noncomputable def e83x607 : Entry := ⟨((495,-1110,270),(-990,-270,705),(570,495,990)),0,0,69⟩
/-- Rotation entry 608 in the panel certificates modulo 83. -/
noncomputable def e83x608 : Entry := ⟨((990,-270,705),(-495,-1110,270),(570,-495,-990)),0,0,72⟩
/-- Rotation entry 609 in the panel certificates modulo 83. -/
noncomputable def e83x609 : Entry := ⟨((-270,1110,495),(990,495,-570),(705,-270,990)),0,0,74⟩
/-- Rotation entry 610 in the panel certificates modulo 83. -/
noncomputable def e83x610 : Entry := ⟨((990,-570,495),(270,-495,-1110),(-705,-990,270)),0,0,80⟩
/-- Rotation entry 611 in the panel certificates modulo 83. -/
noncomputable def e83x611 : Entry := ⟨((495,570,990),(-1110,495,270),(270,990,-705)),0,0,81⟩
/-- Rotation entry 612 in the panel certificates modulo 83. -/
noncomputable def e83x612 : Entry := ⟨((-320,-140,1195),(235,-1220,-80),(-1180,-205,-340)),1,0,18⟩
/-- Rotation entry 613 in the panel certificates modulo 83. -/
noncomputable def e83x613 : Entry := ⟨((1045,640,220),(380,-220,-1165),(560,-1045,380)),1,0,21⟩
/-- Rotation entry 614 in the panel certificates modulo 83. -/
noncomputable def e83x614 : Entry := ⟨((-700,-700,755),(245,-1000,-700),(-1000,245,-700)),1,0,31⟩
/-- Rotation entry 615 in the panel certificates modulo 83. -/
noncomputable def e83x615 : Entry := ⟨((-40,245,1220),(395,1160,-220),(-1180,380,-115)),1,0,54⟩
/-- Rotation entry 616 in the panel certificates modulo 83. -/
noncomputable def e83x616 : Entry := ⟨((-355,-760,920),(-1160,445,-80),(280,880,835)),1,0,57⟩
/-- Rotation entry 617 in the panel certificates modulo 83. -/
noncomputable def e83x617 : Entry := ⟨((-880,-100,875),(500,-1075,380),(725,620,800)),1,0,82⟩
/-- Rotation entry 618 in the panel certificates modulo 83. -/
noncomputable def e83x618 : Entry := ⟨((-543,-810,774),(-1026,705,18),(-450,-630,-975)),0,3,14⟩
/-- Rotation entry 619 in the panel certificates modulo 83. -/
noncomputable def e83x619 : Entry := ⟨((402,990,639),(1089,-570,198),(-450,-495,1050)),0,3,26⟩
/-- Rotation entry 620 in the panel certificates modulo 83. -/
noncomputable def e83x620 : Entry := ⟨((-270,270,1185),(-753,-990,54),(954,-705,378)),0,3,34⟩
/-- Rotation entry 621 in the panel certificates modulo 83. -/
noncomputable def e83x621 : Entry := ⟨((810,-30,945),(-186,1215,198),(927,270,-786)),0,3,40⟩
/-- Rotation entry 622 in the panel certificates modulo 83. -/
noncomputable def e83x622 : Entry := ⟨((-510,-945,630),(-1071,630,78),(378,510,1071)),0,3,51⟩
/-- Rotation entry 623 in the panel certificates modulo 83. -/
noncomputable def e83x623 : Entry := ⟨((-882,495,726),(726,990,207),(495,-570,990)),0,3,67⟩
/-- Rotation entry 624 in the panel certificates modulo 83. -/
noncomputable def e83x624 : Entry := ⟨((-207,990,726),(-726,495,-882),(-990,-570,495)),0,3,73⟩
/-- Rotation entry 625 in the panel certificates modulo 83. -/
noncomputable def e83x625 : Entry := ⟨((270,705,990),(591,810,-738),(-1062,630,-159)),0,3,83⟩
/-- Rotation entry 626 in the panel certificates modulo 83. -/
noncomputable def e83x626 : Entry := ⟨((1004,-340,653),(620,-205,-1060),(-397,-1180,-4)),1,3,33⟩
/-- Rotation entry 627 in the panel certificates modulo 83. -/
noncomputable def e83x627 : Entry := ⟨((990,705,270),(495,-270,-1110),(570,-990,495)),0,0,71⟩
/-- Rotation entry 628 in the panel certificates modulo 83. -/
noncomputable def e83x628 : Entry := ⟨((-395,1060,520),(920,620,-565),(740,-205,980)),1,0,28⟩
/-- Rotation entry 629 in the panel certificates modulo 83. -/
noncomputable def e83x629 : Entry := ⟨((-234,-975,738),(-450,-630,-975),(1137,-450,-234)),0,2,14⟩
/-- Rotation entry 630 in the panel certificates modulo 83. -/
noncomputable def e83x630 : Entry := ⟨((657,1050,126),(-1050,630,225),(126,-225,1218)),0,2,18⟩
/-- Rotation entry 631 in the panel certificates modulo 83. -/
noncomputable def e83x631 : Entry := ⟨((1215,-30,270),(198,945,-786),(-186,810,927)),0,2,32⟩
/-- Rotation entry 632 in the panel certificates modulo 83. -/
noncomputable def e83x632 : Entry := ⟨((945,30,810),(198,-1215,-186),(-786,-270,927)),0,2,51⟩
/-- Rotation entry 633 in the panel certificates modulo 83. -/
noncomputable def e83x633 : Entry := ⟨((558,-1050,369),(-81,-450,-1158),(-1110,-495,270)),0,2,67⟩
/-- Rotation entry 634 in the panel certificates modulo 83. -/
noncomputable def e83x634 : Entry := ⟨((495,270,1110),(-1134,-30,513),(138,-1215,234)),0,2,70⟩
/-- Rotation entry 635 in the panel certificates modulo 83. -/
noncomputable def e83x635 : Entry := ⟨((-270,705,990),(-591,810,-738),(1062,630,-159)),0,2,82⟩
/-- Rotation entry 636 in the panel certificates modulo 83. -/
noncomputable def e83x636 : Entry := ⟨((364,715,952),(1048,280,-611),(-565,980,-520)),1,2,33⟩
/-- Rotation entry 637 in the panel certificates modulo 83. -/
noncomputable def e83x637 : Entry := ⟨((1012,-725,16),(640,880,-605),(-341,-500,-1088)),1,2,35⟩
/-- Rotation entry 638 in the panel certificates modulo 83. -/
noncomputable def e83x638 : Entry := ⟨((-784,-835,488),(-875,880,100),(412,280,1141)),1,2,72⟩
/-- Rotation entry 639 in the panel certificates modulo 83. -/
noncomputable def e83x639 : Entry := ⟨((-495,-1110,270),(990,-270,705),(-570,495,990)),0,0,72⟩
/-- Rotation entry 640 in the panel certificates modulo 83. -/
noncomputable def e83x640 : Entry := ⟨((-990,-570,495),(-270,-495,-1110),(705,-990,270)),0,0,73⟩
/-- Rotation entry 641 in the panel certificates modulo 83. -/
noncomputable def e83x641 : Entry := ⟨((-835,80,920),(-880,-445,-760),(-280,1160,-355)),1,0,16⟩
/-- Rotation entry 642 in the panel certificates modulo 83. -/
noncomputable def e83x642 : Entry := ⟨((1045,220,640),(-380,1165,220),(560,380,-1045)),1,0,23⟩
/-- Rotation entry 643 in the panel certificates modulo 83. -/
noncomputable def e83x643 : Entry := ⟨((-620,-565,920),(205,980,740),(-1060,520,-395)),4,0,11⟩
/-- Rotation entry 644 in the panel certificates modulo 83. -/
noncomputable def e83x644 : Entry := ⟨((835,80,920),(880,-445,-760),(280,1160,-355)),4,0,17⟩
/-- Rotation entry 645 in the panel certificates modulo 83. -/
noncomputable def e83x645 : Entry := ⟨((-220,640,1045),(380,1045,-560),(1165,-220,380)),4,0,20⟩
/-- Rotation entry 646 in the panel certificates modulo 83. -/
noncomputable def e83x646 : Entry := ⟨((-1220,-235,80),(205,-1180,-340),(140,-320,1195)),4,0,24⟩
/-- Rotation entry 647 in the panel certificates modulo 83. -/
noncomputable def e83x647 : Entry := ⟨((1220,-140,205),(235,320,-1180),(-80,-1195,-340)),4,0,50⟩
/-- Rotation entry 648 in the panel certificates modulo 83. -/
noncomputable def e83x648 : Entry := ⟨((-500,-880,725),(-380,875,800),(-1075,100,-620)),4,0,54⟩
/-- Rotation entry 649 in the panel certificates modulo 83. -/
noncomputable def e83x649 : Entry := ⟨((657,-1050,-126),(126,225,-1218),(1050,630,225)),0,3,15⟩
/-- Rotation entry 650 in the panel certificates modulo 83. -/
noncomputable def e83x650 : Entry := ⟨((18,-705,1026),(774,810,543),(975,-630,-450)),0,3,21⟩
/-- Rotation entry 651 in the panel certificates modulo 83. -/
noncomputable def e83x651 : Entry := ⟨((975,630,450),(-738,975,234),(-234,-450,1137)),0,3,28⟩
/-- Rotation entry 652 in the panel certificates modulo 83. -/
noncomputable def e83x652 : Entry := ⟨((-270,-270,1185),(-954,-705,-378),(753,-990,-54)),0,3,32⟩
/-- Rotation entry 653 in the panel certificates modulo 83. -/
noncomputable def e83x653 : Entry := ⟨((954,270,753),(378,-1185,-54),(-705,-270,990)),0,3,79⟩
/-- Rotation entry 654 in the panel certificates modulo 83. -/
noncomputable def e83x654 : Entry := ⟨((560,-380,1045),(931,800,-208),(608,-875,-644)),4,3,26⟩
/-- Rotation entry 655 in the panel certificates modulo 83. -/
noncomputable def e83x655 : Entry := ⟨((-450,1050,-495),(975,630,450),(-630,225,1050)),0,0,28⟩
/-- Rotation entry 656 in the panel certificates modulo 83. -/
noncomputable def e83x656 : Entry := ⟨((-810,945,30),(705,630,-810),(-630,-510,-945)),0,0,38⟩
/-- Rotation entry 657 in the panel certificates modulo 83. -/
noncomputable def e83x657 : Entry := ⟨((-945,810,-30),(-510,-630,-945),(-630,-705,810)),0,0,55⟩
/-- Rotation entry 658 in the panel certificates modulo 83. -/
noncomputable def e83x658 : Entry := ⟨((-1110,-495,270),(-495,570,-990),(-270,990,705)),0,0,67⟩
/-- Rotation entry 659 in the panel certificates modulo 83. -/
noncomputable def e83x659 : Entry := ⟨((-990,570,-495),(-705,-990,270),(-270,495,1110)),0,0,80⟩
/-- Rotation entry 660 in the panel certificates modulo 83. -/
noncomputable def e83x660 : Entry := ⟨((-920,835,-80),(760,880,445),(-355,-280,1160)),1,0,12⟩
/-- Rotation entry 661 in the panel certificates modulo 83. -/
noncomputable def e83x661 : Entry := ⟨((-980,280,715),(-755,-140,-980),(-140,-1205,280)),1,0,62⟩
/-- Rotation entry 662 in the panel certificates modulo 83. -/
noncomputable def e83x662 : Entry := ⟨((-1040,445,520),(-605,-1040,-320),(-320,520,-1085)),1,0,73⟩
/-- Rotation entry 663 in the panel certificates modulo 83. -/
noncomputable def e83x663 : Entry := ⟨((980,755,140),(280,-140,-1205),(-715,980,-280)),1,0,76⟩
/-- Rotation entry 664 in the panel certificates modulo 83. -/
noncomputable def e83x664 : Entry := ⟨((755,980,140),(140,-280,1205),(-980,715,280)),1,0,83⟩
/-- Rotation entry 665 in the panel certificates modulo 83. -/
noncomputable def e83x665 : Entry := ⟨((-760,880,445),(-355,280,-1160),(920,835,-80)),4,0,5⟩
/-- Rotation entry 666 in the panel certificates modulo 83. -/
noncomputable def e83x666 : Entry := ⟨((1075,380,500),(100,875,-880),(-620,800,725)),4,0,73⟩
/-- Rotation entry 667 in the panel certificates modulo 83. -/
noncomputable def e83x667 : Entry := ⟨((-245,1160,380),(1220,220,115),(-40,-395,1180)),4,0,76⟩
/-- Rotation entry 668 in the panel certificates modulo 83. -/
noncomputable def e83x668 : Entry := ⟨((-810,942,-81),(30,-81,-1242),(-945,-810,30)),0,6,50⟩
/-- Rotation entry 669 in the panel certificates modulo 83. -/
noncomputable def e83x669 : Entry := ⟨((495,990,-570),(1050,-639,-198),(450,402,1089)),0,6,82⟩
/-- Rotation entry 670 in the panel certificates modulo 83. -/
noncomputable def e83x670 : Entry := ⟨((-1050,-450,495),(-225,-630,-1050),(-630,975,-450)),0,0,7⟩
/-- Rotation entry 671 in the panel certificates modulo 83. -/
noncomputable def e83x671 : Entry := ⟨((-495,1050,450),(1050,225,630),(-450,-630,975)),0,0,13⟩
/-- Rotation entry 672 in the panel certificates modulo 83. -/
noncomputable def e83x672 : Entry := ⟨((-1050,630,225),(450,975,-630),(495,450,1050)),0,0,18⟩
/-- Rotation entry 673 in the panel certificates modulo 83. -/
noncomputable def e83x673 : Entry := ⟨((-510,630,945),(945,810,-30),(-630,705,-810)),0,0,50⟩
/-- Rotation entry 674 in the panel certificates modulo 83. -/
noncomputable def e83x674 : Entry := ⟨((-630,945,510),(810,30,945),(-705,-810,630)),0,0,59⟩
/-- Rotation entry 675 in the panel certificates modulo 83. -/
noncomputable def e83x675 : Entry := ⟨((-990,705,270),(-495,-270,-1110),(-570,-990,495)),0,0,70⟩
/-- Rotation entry 676 in the panel certificates modulo 83. -/
noncomputable def e83x676 : Entry := ⟨((270,1110,495),(-990,495,-570),(-705,-270,990)),0,0,79⟩
/-- Rotation entry 677 in the panel certificates modulo 83. -/
noncomputable def e83x677 : Entry := ⟨((-495,570,990),(1110,495,270),(-270,990,-705)),0,0,84⟩
/-- Rotation entry 678 in the panel certificates modulo 83. -/
noncomputable def e83x678 : Entry := ⟨((320,-140,1195),(-235,-1220,-80),(1180,-205,-340)),4,0,15⟩
/-- Rotation entry 679 in the panel certificates modulo 83. -/
noncomputable def e83x679 : Entry := ⟨((395,1060,520),(-920,620,-565),(-740,-205,980)),4,0,21⟩
/-- Rotation entry 680 in the panel certificates modulo 83. -/
noncomputable def e83x680 : Entry := ⟨((-1045,220,640),(380,1165,220),(-560,380,-1045)),4,0,26⟩
/-- Rotation entry 681 in the panel certificates modulo 83. -/
noncomputable def e83x681 : Entry := ⟨((-1045,640,220),(-380,-220,-1165),(-560,-1045,380)),4,0,28⟩
/-- Rotation entry 682 in the panel certificates modulo 83. -/
noncomputable def e83x682 : Entry := ⟨((40,245,1220),(-395,1160,-220),(1180,380,-115)),4,0,51⟩
/-- Rotation entry 683 in the panel certificates modulo 83. -/
noncomputable def e83x683 : Entry := ⟨((543,-810,774),(1026,705,18),(450,-630,-975)),0,2,19⟩
/-- Rotation entry 684 in the panel certificates modulo 83. -/
noncomputable def e83x684 : Entry := ⟨((510,-945,630),(1071,630,78),(-378,510,1071)),0,2,54⟩
/-- Rotation entry 685 in the panel certificates modulo 83. -/
noncomputable def e83x685 : Entry := ⟨((882,495,726),(-726,990,207),(-495,-570,990)),0,2,62⟩
/-- Rotation entry 686 in the panel certificates modulo 83. -/
noncomputable def e83x686 : Entry := ⟨((-1050,630,-225),(-450,-975,-630),(-495,-450,1050)),0,0,17⟩
/-- Rotation entry 687 in the panel certificates modulo 83. -/
noncomputable def e83x687 : Entry := ⟨((-975,630,450),(450,1050,-495),(-630,-225,-1050)),0,0,21⟩
/-- Rotation entry 688 in the panel certificates modulo 83. -/
noncomputable def e83x688 : Entry := ⟨((-945,810,-30),(510,630,945),(-630,-705,810)),0,0,55⟩
/-- Rotation entry 689 in the panel certificates modulo 83. -/
noncomputable def e83x689 : Entry := ⟨((-990,-270,705),(495,-1110,270),(-570,-495,-990)),0,0,69⟩
/-- Rotation entry 690 in the panel certificates modulo 83. -/
noncomputable def e83x690 : Entry := ⟨((700,-700,755),(-245,-1000,-700),(1000,245,-700)),4,0,34⟩
/-- Rotation entry 691 in the panel certificates modulo 83. -/
noncomputable def e83x691 : Entry := ⟨((-920,395,740),(-620,-1060,-205),(-565,520,-980)),4,0,35⟩
/-- Rotation entry 692 in the panel certificates modulo 83. -/
noncomputable def e83x692 : Entry := ⟨((355,-760,920),(1160,445,-80),(-280,880,835)),4,0,60⟩
/-- Rotation entry 693 in the panel certificates modulo 83. -/
noncomputable def e83x693 : Entry := ⟨((880,-100,875),(-500,-1075,380),(-725,620,800)),4,0,83⟩
/-- Rotation entry 694 in the panel certificates modulo 83. -/
noncomputable def e83x694 : Entry := ⟨((-402,990,639),(-1089,-570,198),(450,-495,1050)),0,2,23⟩
/-- Rotation entry 695 in the panel certificates modulo 83. -/
noncomputable def e83x695 : Entry := ⟨((270,270,1185),(753,-990,54),(-954,-705,378)),0,2,31⟩
/-- Rotation entry 696 in the panel certificates modulo 83. -/
noncomputable def e83x696 : Entry := ⟨((-810,-30,945),(186,1215,198),(-927,270,-786)),0,2,37⟩
/-- Rotation entry 697 in the panel certificates modulo 83. -/
noncomputable def e83x697 : Entry := ⟨((207,990,726),(726,495,-882),(990,-570,495)),0,2,80⟩
/-- Rotation entry 698 in the panel certificates modulo 83. -/
noncomputable def e83x698 : Entry := ⟨((-1004,-340,653),(-620,-205,-1060),(397,-1180,-4)),4,2,32⟩
/-- Rotation entry 699 in the panel certificates modulo 83. -/
noncomputable def e83x699 : Entry := ⟨((-657,1050,126),(1050,630,225),(-126,-225,1218)),0,3,15⟩
/-- Rotation entry 700 in the panel certificates modulo 83. -/
noncomputable def e83x700 : Entry := ⟨((234,-975,738),(450,-630,-975),(-1137,-450,-234)),0,3,19⟩
/-- Rotation entry 701 in the panel certificates modulo 83. -/
noncomputable def e83x701 : Entry := ⟨((-1215,-30,270),(-198,945,-786),(186,810,927)),0,3,33⟩
/-- Rotation entry 702 in the panel certificates modulo 83. -/
noncomputable def e83x702 : Entry := ⟨((-945,30,810),(-198,-1215,-186),(786,-270,927)),0,3,54⟩
/-- Rotation entry 703 in the panel certificates modulo 83. -/
noncomputable def e83x703 : Entry := ⟨((-558,-1050,369),(81,-450,-1158),(1110,-495,270)),0,3,62⟩
/-- Rotation entry 704 in the panel certificates modulo 83. -/
noncomputable def e83x704 : Entry := ⟨((-495,270,1110),(1134,-30,513),(-138,-1215,234)),0,3,71⟩
/-- Rotation entry 705 in the panel certificates modulo 83. -/
noncomputable def e83x705 : Entry := ⟨((-1012,-725,16),(-640,880,-605),(341,-500,-1088)),4,3,30⟩
/-- Rotation entry 706 in the panel certificates modulo 83. -/
noncomputable def e83x706 : Entry := ⟨((-364,715,952),(-1048,280,-611),(565,980,-520)),4,3,32⟩
/-- Rotation entry 707 in the panel certificates modulo 83. -/
noncomputable def e83x707 : Entry := ⟨((784,-835,488),(875,880,100),(-412,280,1141)),4,3,69⟩
/-- Rotation entry 708 in the panel certificates modulo 83. -/
noncomputable def e83x708 : Entry := ⟨((620,-565,920),(-205,980,740),(1060,520,-395)),1,0,6⟩
/-- Rotation entry 709 in the panel certificates modulo 83. -/
noncomputable def e83x709 : Entry := ⟨((220,640,1045),(-380,1045,-560),(-1165,-220,380)),1,0,13⟩
/-- Rotation entry 710 in the panel certificates modulo 83. -/
noncomputable def e83x710 : Entry := ⟨((500,-880,725),(380,875,800),(-1075,-100,620)),1,0,51⟩
/-- Rotation entry 711 in the panel certificates modulo 83. -/
noncomputable def e83x711 : Entry := ⟨((-1220,-140,205),(-235,320,-1180),(80,-1195,-340)),1,0,55⟩
/-- Rotation entry 712 in the panel certificates modulo 83. -/
noncomputable def e83x712 : Entry := ⟨((-657,-1050,-126),(-126,225,-1218),(-1050,630,225)),0,2,18⟩
/-- Rotation entry 713 in the panel certificates modulo 83. -/
noncomputable def e83x713 : Entry := ⟨((-975,630,450),(738,975,234),(234,-450,1137)),0,2,21⟩
/-- Rotation entry 714 in the panel certificates modulo 83. -/
noncomputable def e83x714 : Entry := ⟨((-18,-705,1026),(-774,810,543),(975,630,450)),0,2,28⟩
/-- Rotation entry 715 in the panel certificates modulo 83. -/
noncomputable def e83x715 : Entry := ⟨((270,-270,1185),(954,-705,-378),(-753,-990,-54)),0,2,33⟩
/-- Rotation entry 716 in the panel certificates modulo 83. -/
noncomputable def e83x716 : Entry := ⟨((-954,270,753),(-378,-1185,-54),(705,-270,990)),0,2,74⟩
/-- Rotation entry 717 in the panel certificates modulo 83. -/
noncomputable def e83x717 : Entry := ⟨((-560,-380,1045),(-931,800,-208),(-608,-875,-644)),1,2,23⟩
/-- Rotation entry 718 in the panel certificates modulo 83. -/
noncomputable def e83x718 : Entry := ⟨((830,830,415),(-415,-166,1162),(830,-913,166)),2,5,0⟩
/-- Rotation entry 719 in the panel certificates modulo 83. -/
noncomputable def e83x719 : Entry := ⟨((913,-166,-830),(-830,-415,-830),(166,-1162,415)),3,1,0⟩
/-- Rotation entry 720 in the panel certificates modulo 83. -/
noncomputable def e83x720 : Entry := ⟨((913,-166,830),(166,-1162,-415),(830,415,-830)),4,1,0⟩
/-- Rotation entry 721 in the panel certificates modulo 83. -/
noncomputable def e83x721 : Entry := ⟨((630,975,450),(225,-630,1050),(1050,-450,-495)),0,0,9⟩
/-- Rotation entry 722 in the panel certificates modulo 83. -/
noncomputable def e83x722 : Entry := ⟨((630,-450,-975),(-1050,-495,-450),(-225,1050,-630)),0,0,11⟩
/-- Rotation entry 723 in the panel certificates modulo 83. -/
noncomputable def e83x723 : Entry := ⟨((450,-630,-975),(-1050,225,-630),(495,1050,-450)),0,0,19⟩
/-- Rotation entry 724 in the panel certificates modulo 83. -/
noncomputable def e83x724 : Entry := ⟨((630,1050,-225),(-450,495,1050),(975,-450,630)),0,0,24⟩
/-- Rotation entry 725 in the panel certificates modulo 83. -/
noncomputable def e83x725 : Entry := ⟨((450,-1050,-495),(630,-225,1050),(975,630,-450)),0,0,27⟩
/-- Rotation entry 726 in the panel certificates modulo 83. -/
noncomputable def e83x726 : Entry := ⟨((270,-270,-1185),(-30,-1215,270),(1215,30,270)),0,0,34⟩
/-- Rotation entry 727 in the panel certificates modulo 83. -/
noncomputable def e83x727 : Entry := ⟨((705,630,-810),(-810,945,30),(630,510,945)),0,0,38⟩
/-- Rotation entry 728 in the panel certificates modulo 83. -/
noncomputable def e83x728 : Entry := ⟨((945,630,-510),(-810,705,-630),(30,-810,-945)),0,0,47⟩
/-- Rotation entry 729 in the panel certificates modulo 83. -/
noncomputable def e83x729 : Entry := ⟨((945,630,510),(30,-810,945),(810,-705,-630)),0,0,49⟩
/-- Rotation entry 730 in the panel certificates modulo 83. -/
noncomputable def e83x730 : Entry := ⟨((945,-510,630),(-810,-630,705),(-30,945,810)),0,0,53⟩
/-- Rotation entry 731 in the panel certificates modulo 83. -/
noncomputable def e83x731 : Entry := ⟨((630,510,-945),(-705,-630,-810),(810,-945,30)),0,0,60⟩
/-- Rotation entry 732 in the panel certificates modulo 83. -/
noncomputable def e83x732 : Entry := ⟨((990,705,-270),(-570,990,495),(-495,270,-1110)),0,0,65⟩
/-- Rotation entry 733 in the panel certificates modulo 83. -/
noncomputable def e83x733 : Entry := ⟨((495,-990,-570),(-270,-705,990),(1110,270,495)),0,0,66⟩
/-- Rotation entry 734 in the panel certificates modulo 83. -/
noncomputable def e83x734 : Entry := ⟨((495,-1110,-270),(-570,-495,990),(990,270,705)),0,0,68⟩
/-- Rotation entry 735 in the panel certificates modulo 83. -/
noncomputable def e83x735 : Entry := ⟨((990,495,-570),(-270,1110,495),(-705,270,-990)),0,0,74⟩
/-- Rotation entry 736 in the panel certificates modulo 83. -/
noncomputable def e83x736 : Entry := ⟨((270,495,-1110),(-990,-570,-495),(705,-990,-270)),0,0,75⟩
/-- Rotation entry 737 in the panel certificates modulo 83. -/
noncomputable def e83x737 : Entry := ⟨((1110,270,-495),(-270,-705,-990),(-495,990,-570)),0,0,83⟩
/-- Rotation entry 738 in the panel certificates modulo 83. -/
noncomputable def e83x738 : Entry := ⟨((495,-570,-990),(270,-990,705),(1110,495,270)),0,0,84⟩
/-- Rotation entry 739 in the panel certificates modulo 83. -/
noncomputable def e83x739 : Entry := ⟨((755,700,-700),(-700,1000,245),(700,245,1000)),3,0,3⟩
/-- Rotation entry 740 in the panel certificates modulo 83. -/
noncomputable def e83x740 : Entry := ⟨((1060,620,205),(395,-920,740),(520,-565,-980)),3,0,4⟩
/-- Rotation entry 741 in the panel certificates modulo 83. -/
noncomputable def e83x741 : Entry := ⟨((920,-80,-835),(-760,445,-880),(-355,-1160,-280)),3,0,8⟩
/-- Rotation entry 742 in the panel certificates modulo 83. -/
noncomputable def e83x742 : Entry := ⟨((1180,-340,205),(-235,-80,1220),(-320,-1195,-140)),3,0,14⟩
/-- Rotation entry 743 in the panel certificates modulo 83. -/
noncomputable def e83x743 : Entry := ⟨((1165,380,220),(-380,560,1045),(220,-1045,640)),3,0,17⟩
/-- Rotation entry 744 in the panel certificates modulo 83. -/
noncomputable def e83x744 : Entry := ⟨((520,-1060,-395),(-565,-620,920),(980,205,740)),3,0,20⟩
/-- Rotation entry 745 in the panel certificates modulo 83. -/
noncomputable def e83x745 : Entry := ⟨((740,-395,920),(-205,1060,620),(980,520,-565)),3,0,30⟩
/-- Rotation entry 746 in the panel certificates modulo 83. -/
noncomputable def e83x746 : Entry := ⟨((980,565,-520),(-740,920,-395),(-205,-620,-1060)),3,0,32⟩
/-- Rotation entry 747 in the panel certificates modulo 83. -/
noncomputable def e83x747 : Entry := ⟨((700,-700,-755),(-245,-1000,700),(-1000,-245,-700)),3,0,33⟩
/-- Rotation entry 748 in the panel certificates modulo 83. -/
noncomputable def e83x748 : Entry := ⟨((920,-395,740),(-565,520,980),(620,1060,-205)),3,0,36⟩
/-- Rotation entry 749 in the panel certificates modulo 83. -/
noncomputable def e83x749 : Entry := ⟨((-140,-205,-1220),(-320,-1180,235),(1195,-340,-80)),3,0,37⟩
/-- Rotation entry 750 in the panel certificates modulo 83. -/
noncomputable def e83x750 : Entry := ⟨((725,880,500),(-620,-100,1075),(800,-875,380)),3,0,40⟩
/-- Rotation entry 751 in the panel certificates modulo 83. -/
noncomputable def e83x751 : Entry := ⟨((100,-1075,-620),(-880,-500,725),(875,-380,800)),3,0,43⟩
/-- Rotation entry 752 in the panel certificates modulo 83. -/
noncomputable def e83x752 : Entry := ⟨((500,-725,-880),(-1075,-620,-100),(380,-800,875)),3,0,55⟩
/-- Rotation entry 753 in the panel certificates modulo 83. -/
noncomputable def e83x753 : Entry := ⟨((920,355,-760),(-835,280,-880),(80,-1160,-445)),3,0,56⟩
/-- Rotation entry 754 in the panel certificates modulo 83. -/
noncomputable def e83x754 : Entry := ⟨((1160,-380,245),(-220,115,1220),(395,1180,-40)),3,0,67⟩
/-- Rotation entry 755 in the panel certificates modulo 83. -/
noncomputable def e83x755 : Entry := ⟨((800,-620,725),(380,1075,500),(875,100,-880)),3,0,70⟩
/-- Rotation entry 756 in the panel certificates modulo 83. -/
noncomputable def e83x756 : Entry := ⟨((1040,445,-520),(-320,-520,-1085),(-605,1040,-320)),3,0,78⟩
/-- Rotation entry 757 in the panel certificates modulo 83. -/
noncomputable def e83x757 : Entry := ⟨((1220,115,-220),(-40,1180,395),(245,-380,1160)),3,0,80⟩
/-- Rotation entry 758 in the panel certificates modulo 83. -/
noncomputable def e83x758 : Entry := ⟨((500,-380,-1075),(-880,-875,-100),(725,-800,620)),3,0,81⟩
/-- Rotation entry 759 in the panel certificates modulo 83. -/
noncomputable def e83x759 : Entry := ⟨((1060,-205,620),(-520,-980,565),(395,-740,-920)),4,0,2⟩
/-- Rotation entry 760 in the panel certificates modulo 83. -/
noncomputable def e83x760 : Entry := ⟨((880,-760,-445),(-280,355,-1160),(-835,-920,-80)),4,0,14⟩
/-- Rotation entry 761 in the panel certificates modulo 83. -/
noncomputable def e83x761 : Entry := ⟨((620,205,1060),(-565,-980,520),(920,-740,-395)),4,0,32⟩
/-- Rotation entry 762 in the panel certificates modulo 83. -/
noncomputable def e83x762 : Entry := ⟨((640,605,-880),(-880,880,-35),(605,640,880)),4,0,33⟩
/-- Rotation entry 763 in the panel certificates modulo 83. -/
noncomputable def e83x763 : Entry := ⟨((1000,-700,245),(-700,-755,700),(-245,-700,-1000)),4,0,36⟩
/-- Rotation entry 764 in the panel certificates modulo 83. -/
noncomputable def e83x764 : Entry := ⟨((1220,205,-140),(-235,1180,-320),(80,340,1195)),4,0,44⟩
/-- Rotation entry 765 in the panel certificates modulo 83. -/
noncomputable def e83x765 : Entry := ⟨((760,920,-355),(445,80,1160),(880,-835,-280)),4,0,45⟩
/-- Rotation entry 766 in the panel certificates modulo 83. -/
noncomputable def e83x766 : Entry := ⟨((875,100,880),(380,1075,-500),(800,-620,-725)),4,0,64⟩
/-- Rotation entry 767 in the panel certificates modulo 83. -/
noncomputable def e83x767 : Entry := ⟨((980,280,715),(-755,140,980),(140,-1205,280)),4,0,67⟩
/-- Rotation entry 768 in the panel certificates modulo 83. -/
noncomputable def e83x768 : Entry := ⟨((980,-755,-140),(-715,-980,280),(-280,-140,-1205)),4,0,77⟩
/-- Rotation entry 769 in the panel certificates modulo 83. -/
noncomputable def e83x769 : Entry := ⟨((1185,-270,270),(54,990,753),(378,705,-954)),0,3,3⟩
/-- Rotation entry 770 in the panel certificates modulo 83. -/
noncomputable def e83x770 : Entry := ⟨((786,-945,-198),(-270,30,-1215),(927,810,-186)),0,3,4⟩
/-- Rotation entry 771 in the panel certificates modulo 83. -/
noncomputable def e83x771 : Entry := ⟨((126,-225,-1218),(657,1050,-126),(1050,-630,225)),0,3,17⟩
/-- Rotation entry 772 in the panel certificates modulo 83. -/
noncomputable def e83x772 : Entry := ⟨((774,810,543),(18,-705,1026),(975,-630,-450)),0,3,21⟩
/-- Rotation entry 773 in the panel certificates modulo 83. -/
noncomputable def e83x773 : Entry := ⟨((975,-630,450),(-234,450,1137),(738,975,-234)),0,3,22⟩
/-- Rotation entry 774 in the panel certificates modulo 83. -/
noncomputable def e83x774 : Entry := ⟨((-78,-630,-1071),(-630,945,-510),(1071,510,-378)),0,3,37⟩
/-- Rotation entry 775 in the panel certificates modulo 83. -/
noncomputable def e83x775 : Entry := ⟨((945,30,-810),(-786,-270,-927),(-198,1215,-186)),0,3,45⟩
/-- Rotation entry 776 in the panel certificates modulo 83. -/
noncomputable def e83x776 : Entry := ⟨((159,630,-1062),(738,810,591),(990,-705,-270)),0,3,70⟩
/-- Rotation entry 777 in the panel certificates modulo 83. -/
noncomputable def e83x777 : Entry := ⟨((1134,-30,513),(-495,270,1110),(138,1215,-234)),0,3,71⟩
/-- Rotation entry 778 in the panel certificates modulo 83. -/
noncomputable def e83x778 : Entry := ⟨((705,-270,-990),(378,1185,-54),(954,-270,753)),0,3,77⟩
/-- Rotation entry 779 in the panel certificates modulo 83. -/
noncomputable def e83x779 : Entry := ⟨((369,-1050,558),(-270,495,1110),(1158,450,81)),0,3,80⟩
/-- Rotation entry 780 in the panel certificates modulo 83. -/
noncomputable def e83x780 : Entry := ⟨((726,-990,207),(-882,-495,726),(495,570,990)),0,3,81⟩
/-- Rotation entry 781 in the panel certificates modulo 83. -/
noncomputable def e83x781 : Entry := ⟨((1110,-513,-234),(-270,-30,-1215),(-495,-1134,138)),0,5,2⟩
/-- Rotation entry 782 in the panel certificates modulo 83. -/
noncomputable def e83x782 : Entry := ⟨((810,543,774),(-630,-450,975),(705,-1026,-18)),0,5,5⟩
/-- Rotation entry 783 in the panel certificates modulo 83. -/
noncomputable def e83x783 : Entry := ⟨((630,-975,-450),(-705,18,-1026),(810,774,-543)),0,5,8⟩
/-- Rotation entry 784 in the panel certificates modulo 83. -/
noncomputable def e83x784 : Entry := ⟨((810,81,-942),(-30,1242,81),(-945,30,-810)),0,5,44⟩
/-- Rotation entry 785 in the panel certificates modulo 83. -/
noncomputable def e83x785 : Entry := ⟨((630,705,-810),(-975,-18,-774),(450,-1026,-543)),0,5,55⟩
/-- Rotation entry 786 in the panel certificates modulo 83. -/
noncomputable def e83x786 : Entry := ⟨((1050,198,639),(-495,-570,990),(450,-1089,-402)),0,5,62⟩
/-- Rotation entry 787 in the panel certificates modulo 83. -/
noncomputable def e83x787 : Entry := ⟨((570,990,495),(-495,726,-882),(990,-207,-726)),0,5,64⟩
/-- Rotation entry 788 in the panel certificates modulo 83. -/
noncomputable def e83x788 : Entry := ⟨((810,-738,591),(-705,-990,-270),(630,-159,-1062)),0,5,78⟩
/-- Rotation entry 789 in the panel certificates modulo 83. -/
noncomputable def e83x789 : Entry := ⟨((1108,500,-269),(115,380,1180),(556,-1075,292)),3,3,58⟩
/-- Rotation entry 790 in the panel certificates modulo 83. -/
noncomputable def e83x790 : Entry := ⟨((821,-920,172),(-872,-835,-304),(340,80,-1195)),4,3,43⟩
/-- Rotation entry 791 in the panel certificates modulo 83. -/
noncomputable def e83x791 : Entry := ⟨((544,80,-1117),(-340,1195,-80),(1067,340,544)),4,3,56⟩
/-- Rotation entry 792 in the panel certificates modulo 83. -/
noncomputable def e83x792 : Entry := ⟨((268,-760,-949),(-725,-880,500),(976,-445,632)),4,3,58⟩
/-- Rotation entry 793 in the panel certificates modulo 83. -/
noncomputable def e83x793 : Entry := ⟨((556,-115,-1108),(-1075,-380,-500),(292,-1180,269)),4,3,73⟩
/-- Rotation entry 794 in the panel certificates modulo 83. -/
noncomputable def e83x794 : Entry := ⟨((830,166,-913),(-415,1162,-166),(-830,-415,-830)),3,6,0⟩
/-- Rotation entry 795 in the panel certificates modulo 83. -/
noncomputable def e83x795 : Entry := ⟨((-913,-166,830),(-166,-1162,-415),(-830,415,-830)),1,4,0⟩
/-- Rotation entry 796 in the panel certificates modulo 83. -/
noncomputable def e83x796 : Entry := ⟨((-913,-166,-830),(830,-415,-830),(-166,-1162,415)),2,4,0⟩
/-- Rotation entry 797 in the panel certificates modulo 83. -/
noncomputable def e83x797 : Entry := ⟨((-830,830,415),(415,-166,1162),(-830,-913,166)),3,5,0⟩
/-- Rotation entry 798 in the panel certificates modulo 83. -/
noncomputable def e83x798 : Entry := ⟨((-630,-450,-975),(1050,-495,-450),(225,1050,-630)),0,0,6⟩
/-- Rotation entry 799 in the panel certificates modulo 83. -/
noncomputable def e83x799 : Entry := ⟨((-630,975,450),(-225,-630,1050),(-1050,-450,-495)),0,0,8⟩
/-- Rotation entry 800 in the panel certificates modulo 83. -/
noncomputable def e83x800 : Entry := ⟨((-450,-630,-975),(1050,225,-630),(-495,1050,-450)),0,0,14⟩
/-- Rotation entry 801 in the panel certificates modulo 83. -/
noncomputable def e83x801 : Entry := ⟨((-450,-1050,-495),(-630,-225,1050),(-975,630,-450)),0,0,22⟩
/-- Rotation entry 802 in the panel certificates modulo 83. -/
noncomputable def e83x802 : Entry := ⟨((-630,1050,-225),(450,495,1050),(-975,-450,630)),0,0,25⟩
/-- Rotation entry 803 in the panel certificates modulo 83. -/
noncomputable def e83x803 : Entry := ⟨((-270,-270,-1185),(30,-1215,270),(-1215,30,270)),0,0,31⟩
/-- Rotation entry 804 in the panel certificates modulo 83. -/
noncomputable def e83x804 : Entry := ⟨((-705,630,-810),(810,945,30),(-630,510,945)),0,0,39⟩
/-- Rotation entry 805 in the panel certificates modulo 83. -/
noncomputable def e83x805 : Entry := ⟨((-945,630,-510),(810,705,-630),(-30,-810,-945)),0,0,42⟩
/-- Rotation entry 806 in the panel certificates modulo 83. -/
noncomputable def e83x806 : Entry := ⟨((-945,-510,630),(810,-630,705),(30,945,810)),0,0,52⟩
/-- Rotation entry 807 in the panel certificates modulo 83. -/
noncomputable def e83x807 : Entry := ⟨((-945,630,510),(-30,-810,945),(-810,-705,-630)),0,0,56⟩
/-- Rotation entry 808 in the panel certificates modulo 83. -/
noncomputable def e83x808 : Entry := ⟨((-630,510,-945),(705,-630,-810),(-810,-945,30)),0,0,57⟩
/-- Rotation entry 809 in the panel certificates modulo 83. -/
noncomputable def e83x809 : Entry := ⟨((-495,-1110,-270),(570,-495,990),(-990,270,705)),0,0,61⟩
/-- Rotation entry 810 in the panel certificates modulo 83. -/
noncomputable def e83x810 : Entry := ⟨((-495,-990,-570),(270,-705,990),(-1110,270,495)),0,0,63⟩
/-- Rotation entry 811 in the panel certificates modulo 83. -/
noncomputable def e83x811 : Entry := ⟨((-990,705,-270),(570,990,495),(495,270,-1110)),0,0,64⟩
/-- Rotation entry 812 in the panel certificates modulo 83. -/
noncomputable def e83x812 : Entry := ⟨((-270,495,-1110),(990,-570,-495),(-705,-990,-270)),0,0,78⟩
/-- Rotation entry 813 in the panel certificates modulo 83. -/
noncomputable def e83x813 : Entry := ⟨((-990,495,-570),(270,1110,495),(705,270,-990)),0,0,79⟩
/-- Rotation entry 814 in the panel certificates modulo 83. -/
noncomputable def e83x814 : Entry := ⟨((-495,-570,-990),(-270,-990,705),(-1110,495,270)),0,0,81⟩
/-- Rotation entry 815 in the panel certificates modulo 83. -/
noncomputable def e83x815 : Entry := ⟨((-1110,270,-495),(270,-705,-990),(495,990,-570)),0,0,82⟩
/-- Rotation entry 816 in the panel certificates modulo 83. -/
noncomputable def e83x816 : Entry := ⟨((-1060,-205,620),(520,-980,565),(-395,-740,-920)),1,0,3⟩
/-- Rotation entry 817 in the panel certificates modulo 83. -/
noncomputable def e83x817 : Entry := ⟨((-880,-760,-445),(280,355,-1160),(835,-920,-80)),1,0,19⟩
/-- Rotation entry 818 in the panel certificates modulo 83. -/
noncomputable def e83x818 : Entry := ⟨((-1000,-700,245),(700,-755,700),(245,-700,-1000)),1,0,29⟩
/-- Rotation entry 819 in the panel certificates modulo 83. -/
noncomputable def e83x819 : Entry := ⟨((-640,605,-880),(880,880,-35),(-605,640,880)),1,0,32⟩
/-- Rotation entry 820 in the panel certificates modulo 83. -/
noncomputable def e83x820 : Entry := ⟨((-620,205,1060),(565,-980,520),(-920,-740,-395)),1,0,33⟩
/-- Rotation entry 821 in the panel certificates modulo 83. -/
noncomputable def e83x821 : Entry := ⟨((-760,920,-355),(-445,80,1160),(-880,-835,-280)),1,0,44⟩
/-- Rotation entry 822 in the panel certificates modulo 83. -/
noncomputable def e83x822 : Entry := ⟨((-1220,205,-140),(235,1180,-320),(-80,340,1195)),1,0,45⟩
/-- Rotation entry 823 in the panel certificates modulo 83. -/
noncomputable def e83x823 : Entry := ⟨((-980,280,715),(755,140,980),(-140,-1205,280)),1,0,62⟩
/-- Rotation entry 824 in the panel certificates modulo 83. -/
noncomputable def e83x824 : Entry := ⟨((-875,100,880),(-380,1075,-500),(-800,-620,-725)),1,0,65⟩
/-- Rotation entry 825 in the panel certificates modulo 83. -/
noncomputable def e83x825 : Entry := ⟨((-980,-755,-140),(715,-980,280),(280,-140,-1205)),1,0,76⟩
/-- Rotation entry 826 in the panel certificates modulo 83. -/
noncomputable def e83x826 : Entry := ⟨((-1060,620,205),(-395,-920,740),(-520,-565,-980)),2,0,1⟩
/-- Rotation entry 827 in the panel certificates modulo 83. -/
noncomputable def e83x827 : Entry := ⟨((-755,700,-700),(700,1000,245),(-700,245,1000)),2,0,2⟩
/-- Rotation entry 828 in the panel certificates modulo 83. -/
noncomputable def e83x828 : Entry := ⟨((-920,-80,-835),(760,445,-880),(355,-1160,-280)),2,0,9⟩
/-- Rotation entry 829 in the panel certificates modulo 83. -/
noncomputable def e83x829 : Entry := ⟨((-520,-1060,-395),(565,-620,920),(-980,205,740)),2,0,13⟩
/-- Rotation entry 830 in the panel certificates modulo 83. -/
noncomputable def e83x830 : Entry := ⟨((-1165,380,220),(380,560,1045),(-220,-1045,640)),2,0,16⟩
/-- Rotation entry 831 in the panel certificates modulo 83. -/
noncomputable def e83x831 : Entry := ⟨((-1180,-340,205),(235,-80,1220),(320,-1195,-140)),2,0,19⟩
/-- Rotation entry 832 in the panel certificates modulo 83. -/
noncomputable def e83x832 : Entry := ⟨((-920,-395,740),(565,520,980),(-620,1060,-205)),2,0,29⟩
/-- Rotation entry 833 in the panel certificates modulo 83. -/
noncomputable def e83x833 : Entry := ⟨((-700,-700,-755),(245,-1000,700),(1000,-245,-700)),2,0,32⟩
/-- Rotation entry 834 in the panel certificates modulo 83. -/
noncomputable def e83x834 : Entry := ⟨((-980,565,-520),(740,920,-395),(205,-620,-1060)),2,0,33⟩
/-- Rotation entry 835 in the panel certificates modulo 83. -/
noncomputable def e83x835 : Entry := ⟨((-740,-395,920),(205,1060,620),(-980,520,-565)),2,0,35⟩
/-- Rotation entry 836 in the panel certificates modulo 83. -/
noncomputable def e83x836 : Entry := ⟨((-725,880,500),(620,-100,1075),(-800,-875,380)),2,0,37⟩
/-- Rotation entry 837 in the panel certificates modulo 83. -/
noncomputable def e83x837 : Entry := ⟨((140,-205,-1220),(320,-1180,235),(-1195,-340,-80)),2,0,40⟩
/-- Rotation entry 838 in the panel certificates modulo 83. -/
noncomputable def e83x838 : Entry := ⟨((-100,-1075,-620),(880,-500,725),(-875,-380,800)),2,0,46⟩
/-- Rotation entry 839 in the panel certificates modulo 83. -/
noncomputable def e83x839 : Entry := ⟨((-920,355,-760),(835,280,-880),(-80,-1160,-445)),2,0,49⟩
/-- Rotation entry 840 in the panel certificates modulo 83. -/
noncomputable def e83x840 : Entry := ⟨((-500,-725,-880),(1075,-620,-100),(-380,-800,875)),2,0,50⟩
/-- Rotation entry 841 in the panel certificates modulo 83. -/
noncomputable def e83x841 : Entry := ⟨((-1160,-380,245),(220,115,1220),(-395,1180,-40)),2,0,62⟩
/-- Rotation entry 842 in the panel certificates modulo 83. -/
noncomputable def e83x842 : Entry := ⟨((-800,-620,725),(-380,1075,500),(-875,100,-880)),2,0,71⟩
/-- Rotation entry 843 in the panel certificates modulo 83. -/
noncomputable def e83x843 : Entry := ⟨((-1220,115,-220),(40,1180,395),(-245,-380,1160)),2,0,73⟩
/-- Rotation entry 844 in the panel certificates modulo 83. -/
noncomputable def e83x844 : Entry := ⟨((-1040,445,-520),(320,-520,-1085),(605,1040,-320)),2,0,75⟩
/-- Rotation entry 845 in the panel certificates modulo 83. -/
noncomputable def e83x845 : Entry := ⟨((-500,-380,-1075),(880,-875,-100),(-725,-800,620)),2,0,84⟩
/-- Rotation entry 846 in the panel certificates modulo 83. -/
noncomputable def e83x846 : Entry := ⟨((-786,-945,-198),(270,30,-1215),(-927,810,-186)),0,2,1⟩
/-- Rotation entry 847 in the panel certificates modulo 83. -/
noncomputable def e83x847 : Entry := ⟨((-1185,-270,270),(-54,990,753),(-378,705,-954)),0,2,2⟩
/-- Rotation entry 848 in the panel certificates modulo 83. -/
noncomputable def e83x848 : Entry := ⟨((-126,-225,-1218),(-657,1050,-126),(-1050,-630,225)),0,2,16⟩
/-- Rotation entry 849 in the panel certificates modulo 83. -/
noncomputable def e83x849 : Entry := ⟨((-975,-630,450),(234,450,1137),(-738,975,-234)),0,2,27⟩
/-- Rotation entry 850 in the panel certificates modulo 83. -/
noncomputable def e83x850 : Entry := ⟨((-774,810,543),(-18,-705,1026),(-975,-630,-450)),0,2,28⟩
/-- Rotation entry 851 in the panel certificates modulo 83. -/
noncomputable def e83x851 : Entry := ⟨((78,-630,-1071),(630,945,-510),(-1071,510,-378)),0,2,40⟩
/-- Rotation entry 852 in the panel certificates modulo 83. -/
noncomputable def e83x852 : Entry := ⟨((-945,30,-810),(786,-270,-927),(198,1215,-186)),0,2,44⟩
/-- Rotation entry 853 in the panel certificates modulo 83. -/
noncomputable def e83x853 : Entry := ⟨((-1134,-30,513),(495,270,1110),(-138,1215,-234)),0,2,70⟩
/-- Rotation entry 854 in the panel certificates modulo 83. -/
noncomputable def e83x854 : Entry := ⟨((-159,630,-1062),(-738,810,591),(-990,-705,-270)),0,2,71⟩
/-- Rotation entry 855 in the panel certificates modulo 83. -/
noncomputable def e83x855 : Entry := ⟨((-369,-1050,558),(270,495,1110),(-1158,450,81)),0,2,73⟩
/-- Rotation entry 856 in the panel certificates modulo 83. -/
noncomputable def e83x856 : Entry := ⟨((-705,-270,-990),(-378,1185,-54),(-954,-270,753)),0,2,76⟩
/-- Rotation entry 857 in the panel certificates modulo 83. -/
noncomputable def e83x857 : Entry := ⟨((-726,-990,207),(882,-495,726),(-495,570,990)),0,2,84⟩
/-- Rotation entry 858 in the panel certificates modulo 83. -/
noncomputable def e83x858 : Entry := ⟨((-1110,-513,-234),(270,-30,-1215),(495,-1134,138)),0,5,3⟩
/-- Rotation entry 859 in the panel certificates modulo 83. -/
noncomputable def e83x859 : Entry := ⟨((-630,-975,-450),(705,18,-1026),(-810,774,-543)),0,5,9⟩
/-- Rotation entry 860 in the panel certificates modulo 83. -/
noncomputable def e83x860 : Entry := ⟨((-810,543,774),(630,-450,975),(-705,-1026,-18)),0,5,12⟩
/-- Rotation entry 861 in the panel certificates modulo 83. -/
noncomputable def e83x861 : Entry := ⟨((-810,81,-942),(30,1242,81),(945,30,-810)),0,5,45⟩
/-- Rotation entry 862 in the panel certificates modulo 83. -/
noncomputable def e83x862 : Entry := ⟨((-630,705,-810),(975,-18,-774),(-450,-1026,-543)),0,5,50⟩
/-- Rotation entry 863 in the panel certificates modulo 83. -/
noncomputable def e83x863 : Entry := ⟨((-570,990,495),(495,726,-882),(-990,-207,-726)),0,5,65⟩
/-- Rotation entry 864 in the panel certificates modulo 83. -/
noncomputable def e83x864 : Entry := ⟨((-1050,198,639),(495,-570,990),(-450,-1089,-402)),0,5,67⟩
/-- Rotation entry 865 in the panel certificates modulo 83. -/
noncomputable def e83x865 : Entry := ⟨((-810,-738,591),(705,-990,-270),(-630,-159,-1062)),0,5,75⟩
/-- Rotation entry 866 in the panel certificates modulo 83. -/
noncomputable def e83x866 : Entry := ⟨((-821,-920,172),(872,-835,-304),(-340,80,-1195)),1,2,46⟩
/-- Rotation entry 867 in the panel certificates modulo 83. -/
noncomputable def e83x867 : Entry := ⟨((-544,80,-1117),(340,1195,-80),(-1067,340,544)),1,2,49⟩
/-- Rotation entry 868 in the panel certificates modulo 83. -/
noncomputable def e83x868 : Entry := ⟨((-268,-760,-949),(725,-880,500),(-976,-445,632)),1,2,59⟩
/-- Rotation entry 869 in the panel certificates modulo 83. -/
noncomputable def e83x869 : Entry := ⟨((-556,-115,-1108),(1075,-380,-500),(-292,-1180,269)),1,2,80⟩
/-- Rotation entry 870 in the panel certificates modulo 83. -/
noncomputable def e83x870 : Entry := ⟨((-1108,500,-269),(-115,380,1180),(-556,-1075,292)),2,2,59⟩
/-- Rotation entry 871 in the panel certificates modulo 83. -/
noncomputable def e83x871 : Entry := ⟨((-830,166,-913),(415,1162,-166),(830,-415,-830)),2,6,0⟩
/-- Rotation entry 872 in the panel certificates modulo 83. -/
noncomputable def e83x872 : Entry := ⟨((80,-920,835),(-1160,-355,-280),(445,-760,-880)),4,0,22⟩
/-- Rotation entry 873 in the panel certificates modulo 83. -/
noncomputable def e83x873 : Entry := ⟨((880,-280,-835),(760,-355,920),(-445,-1160,-80)),4,0,55⟩
/-- Rotation entry 874 in the panel certificates modulo 83. -/
noncomputable def e83x874 : Entry := ⟨((-140,-205,1220),(320,1180,235),(1195,-340,80)),4,0,59⟩
/-- Rotation entry 875 in the panel certificates modulo 83. -/
noncomputable def e83x875 : Entry := ⟨((1137,-234,450),(-234,738,975),(450,975,-630)),0,1,18⟩
/-- Rotation entry 876 in the panel certificates modulo 83. -/
noncomputable def e83x876 : Entry := ⟨((-81,-558,-1110),(1158,369,-270),(450,-1050,495)),0,1,28⟩
/-- Rotation entry 877 in the panel certificates modulo 83. -/
noncomputable def e83x877 : Entry := ⟨((-753,-954,-270),(54,-378,1185),(990,-705,-270)),0,1,70⟩
/-- Rotation entry 878 in the panel certificates modulo 83. -/
noncomputable def e83x878 : Entry := ⟨((1050,495,450),(369,270,-1158),(558,-1110,-81)),0,2,11⟩
/-- Rotation entry 879 in the panel certificates modulo 83. -/
noncomputable def e83x879 : Entry := ⟨((591,-270,-1062),(-738,-990,-159),(810,-705,630)),0,2,47⟩
/-- Rotation entry 880 in the panel certificates modulo 83. -/
noncomputable def e83x880 : Entry := ⟨((1195,-80,-340),(320,-235,1180),(-140,-1220,-205)),2,0,60⟩
/-- Rotation entry 881 in the panel certificates modulo 83. -/
noncomputable def e83x881 : Entry := ⟨((198,-786,945),(-186,927,810),(1215,270,-30)),0,1,35⟩
/-- Rotation entry 882 in the panel certificates modulo 83. -/
noncomputable def e83x882 : Entry := ⟨((378,-1071,510),(-1071,-78,630),(-510,-630,-945)),0,1,55⟩
/-- Rotation entry 883 in the panel certificates modulo 83. -/
noncomputable def e83x883 : Entry := ⟨((753,-54,-990),(-954,-378,-705),(270,-1185,270)),0,4,35⟩
/-- Rotation entry 884 in the panel certificates modulo 83. -/
noncomputable def e83x884 : Entry := ⟨((945,-810,30),(786,927,270),(198,186,-1215)),0,4,55⟩
/-- Rotation entry 885 in the panel certificates modulo 83. -/
noncomputable def e83x885 : Entry := ⟨((945,-786,198),(-30,270,1215),(810,927,-186)),0,6,35⟩
/-- Rotation entry 886 in the panel certificates modulo 83. -/
noncomputable def e83x886 : Entry := ⟨((980,-715,280),(-140,280,1205),(-755,-980,140)),2,0,66⟩
/-- Rotation entry 887 in the panel certificates modulo 83. -/
noncomputable def e83x887 : Entry := ⟨((640,-1045,-220),(-1045,-560,-380),(-220,-380,1165)),4,0,10⟩
/-- Rotation entry 888 in the panel certificates modulo 83. -/
noncomputable def e83x888 : Entry := ⟨((-198,-1089,-570),(-1050,450,-495),(639,402,-990)),0,1,10⟩
/-- Rotation entry 889 in the panel certificates modulo 83. -/
noncomputable def e83x889 : Entry := ⟨((-1134,-510,63),(-225,630,1050),(462,-945,666)),0,2,10⟩
/-- Rotation entry 890 in the panel certificates modulo 83. -/
noncomputable def e83x890 : Entry := ⟨((270,-1110,-495),(369,558,-1050),(-1158,-81,-450)),0,4,74⟩
/-- Rotation entry 891 in the panel certificates modulo 83. -/
noncomputable def e83x891 : Entry := ⟨((270,-1110,495),(-1158,-81,450),(-369,-558,-1050)),0,4,77⟩
/-- Rotation entry 892 in the panel certificates modulo 83. -/
noncomputable def e83x892 : Entry := ⟨((990,-495,570),(207,-726,-990),(-726,-882,495)),0,4,79⟩
/-- Rotation entry 893 in the panel certificates modulo 83. -/
noncomputable def e83x893 : Entry := ⟨((990,-495,-570),(270,1110,-495),(705,270,990)),0,0,76⟩
/-- Rotation entry 894 in the panel certificates modulo 83. -/
noncomputable def e83x894 : Entry := ⟨((880,-875,-100),(-500,-380,-1075),(725,800,-620)),2,0,84⟩
/-- Rotation entry 895 in the panel certificates modulo 83. -/
noncomputable def e83x895 : Entry := ⟨((-1096,-172,565),(355,760,920),(472,-971,620)),2,4,39⟩
/-- Rotation entry 896 in the panel certificates modulo 83. -/
noncomputable def e83x896 : Entry := ⟨((380,-1045,-560),(220,640,-1045),(-1165,-220,-380)),2,0,14⟩
/-- Rotation entry 897 in the panel certificates modulo 83. -/
noncomputable def e83x897 : Entry := ⟨((-220,-1045,640),(380,560,1045),(-1165,380,220)),2,0,16⟩
/-- Rotation entry 898 in the panel certificates modulo 83. -/
noncomputable def e83x898 : Entry := ⟨((560,380,1045),(-380,1165,-220),(-1045,-220,640)),2,0,24⟩
/-- Rotation entry 899 in the panel certificates modulo 83. -/
noncomputable def e83x899 : Entry := ⟨((-875,-380,800),(100,1075,620),(880,-500,725)),2,0,46⟩
/-- Rotation entry 900 in the panel certificates modulo 83. -/
noncomputable def e83x900 : Entry := ⟨((1180,235,320),(340,-80,-1195),(205,-1220,140)),2,0,52⟩
/-- Rotation entry 901 in the panel certificates modulo 83. -/
noncomputable def e83x901 : Entry := ⟨((-800,-620,725),(-875,100,-880),(-380,1075,500)),2,0,71⟩
/-- Rotation entry 902 in the panel certificates modulo 83. -/
noncomputable def e83x902 : Entry := ⟨((100,-875,-880),(620,800,-725),(1075,-380,500)),2,0,78⟩
/-- Rotation entry 903 in the panel certificates modulo 83. -/
noncomputable def e83x903 : Entry := ⟨((207,-990,726),(726,-495,-882),(-990,-570,-495)),0,2,75⟩
/-- Rotation entry 904 in the panel certificates modulo 83. -/
noncomputable def e83x904 : Entry := ⟨((450,-1050,495),(-402,-639,-990),(1089,198,-570)),0,4,28⟩
/-- Rotation entry 905 in the panel certificates modulo 83. -/
noncomputable def e83x905 : Entry := ⟨((30,-1215,-270),(-513,234,-1110),(-1134,-138,495)),0,4,32⟩
/-- Rotation entry 906 in the panel certificates modulo 83. -/
noncomputable def e83x906 : Entry := ⟨((700,-1000,245),(755,700,700),(-700,-245,1000)),4,0,4⟩
/-- Rotation entry 907 in the panel certificates modulo 83. -/
noncomputable def e83x907 : Entry := ⟨((-700,-1000,245),(-755,700,700),(700,-245,1000)),1,0,1⟩
/-- Rotation entry 908 in the panel certificates modulo 83. -/
noncomputable def e83x908 : Entry := ⟨((220,-1045,640),(-380,560,1045),(1165,380,220)),3,0,17⟩
/-- Rotation entry 909 in the panel certificates modulo 83. -/
noncomputable def e83x909 : Entry := ⟨((-380,-1045,-560),(-220,640,-1045),(1165,-220,-380)),3,0,19⟩
/-- Rotation entry 910 in the panel certificates modulo 83. -/
noncomputable def e83x910 : Entry := ⟨((-560,380,1045),(380,1165,-220),(1045,-220,640)),3,0,25⟩
/-- Rotation entry 911 in the panel certificates modulo 83. -/
noncomputable def e83x911 : Entry := ⟨((875,-380,800),(-100,1075,620),(-880,-500,725)),3,0,43⟩
/-- Rotation entry 912 in the panel certificates modulo 83. -/
noncomputable def e83x912 : Entry := ⟨((-1180,235,320),(-340,-80,-1195),(-205,-1220,140)),3,0,53⟩
/-- Rotation entry 913 in the panel certificates modulo 83. -/
noncomputable def e83x913 : Entry := ⟨((800,-620,725),(875,100,-880),(380,1075,500)),3,0,70⟩
/-- Rotation entry 914 in the panel certificates modulo 83. -/
noncomputable def e83x914 : Entry := ⟨((-100,-875,-880),(-620,800,-725),(-1075,-380,500)),3,0,75⟩
/-- Rotation entry 915 in the panel certificates modulo 83. -/
noncomputable def e83x915 : Entry := ⟨((-450,-1050,495),(402,-639,-990),(-1089,198,-570)),0,1,21⟩
/-- Rotation entry 916 in the panel certificates modulo 83. -/
noncomputable def e83x916 : Entry := ⟨((-30,-1215,-270),(513,234,-1110),(1134,-138,495)),0,1,33⟩
/-- Rotation entry 917 in the panel certificates modulo 83. -/
noncomputable def e83x917 : Entry := ⟨((-207,-990,726),(-726,-495,-882),(990,-570,-495)),0,3,78⟩
/-- Rotation entry 918 in the panel certificates modulo 83. -/
noncomputable def e83x918 : Entry := ⟨((-945,-786,198),(30,270,1215),(-810,927,-186)),0,6,30⟩
/-- Rotation entry 919 in the panel certificates modulo 83. -/
noncomputable def e83x919 : Entry := ⟨((-990,-495,-570),(-270,1110,-495),(-705,270,990)),0,0,77⟩
/-- Rotation entry 920 in the panel certificates modulo 83. -/
noncomputable def e83x920 : Entry := ⟨((-980,-715,280),(140,280,1205),(755,-980,140)),3,0,63⟩
/-- Rotation entry 921 in the panel certificates modulo 83. -/
noncomputable def e83x921 : Entry := ⟨((-880,-875,-100),(500,-380,-1075),(-725,800,-620)),3,0,81⟩
/-- Rotation entry 922 in the panel certificates modulo 83. -/
noncomputable def e83x922 : Entry := ⟨((1096,-172,565),(-355,760,920),(-472,-971,620)),3,1,38⟩
/-- Rotation entry 923 in the panel certificates modulo 83. -/
noncomputable def e83x923 : Entry := ⟨((-640,-1045,-220),(1045,-560,-380),(220,-380,1165)),1,0,7⟩
/-- Rotation entry 924 in the panel certificates modulo 83. -/
noncomputable def e83x924 : Entry := ⟨((-945,-810,30),(-786,927,270),(-198,186,-1215)),0,1,50⟩
/-- Rotation entry 925 in the panel certificates modulo 83. -/
noncomputable def e83x925 : Entry := ⟨((-270,-1110,-495),(-369,558,-1050),(1158,-81,-450)),0,1,79⟩
/-- Rotation entry 926 in the panel certificates modulo 83. -/
noncomputable def e83x926 : Entry := ⟨((1134,-510,63),(225,630,1050),(-462,-945,666)),0,3,7⟩
/-- Rotation entry 927 in the panel certificates modulo 83. -/
noncomputable def e83x927 : Entry := ⟨((198,-1089,-570),(1050,450,-495),(-639,402,-990)),0,4,7⟩
/-- Rotation entry 928 in the panel certificates modulo 83. -/
noncomputable def e83x928 : Entry := ⟨((-1195,-80,-340),(-320,-235,1180),(140,-1220,-205)),3,0,57⟩
/-- Rotation entry 929 in the panel certificates modulo 83. -/
noncomputable def e83x929 : Entry := ⟨((-753,-54,-990),(954,-378,-705),(-270,-1185,270)),0,1,30⟩
/-- Rotation entry 930 in the panel certificates modulo 83. -/
noncomputable def e83x930 : Entry := ⟨((-1137,-234,450),(234,738,975),(-450,975,-630)),0,4,15⟩
/-- Rotation entry 931 in the panel certificates modulo 83. -/
noncomputable def e83x931 : Entry := ⟨((81,-558,-1110),(-1158,369,-270),(-450,-1050,495)),0,4,21⟩
/-- Rotation entry 932 in the panel certificates modulo 83. -/
noncomputable def e83x932 : Entry := ⟨((-198,-786,945),(186,927,810),(-1215,270,-30)),0,4,30⟩
/-- Rotation entry 933 in the panel certificates modulo 83. -/
noncomputable def e83x933 : Entry := ⟨((-378,-1071,510),(1071,-78,630),(510,-630,-945)),0,4,50⟩
/-- Rotation entry 934 in the panel certificates modulo 83. -/
noncomputable def e83x934 : Entry := ⟨((753,-954,-270),(-54,-378,1185),(-990,-705,-270)),0,4,71⟩
/-- Rotation entry 935 in the panel certificates modulo 83. -/
noncomputable def e83x935 : Entry := ⟨((-80,-920,835),(1160,-355,-280),(-445,-760,-880)),1,0,27⟩
/-- Rotation entry 936 in the panel certificates modulo 83. -/
noncomputable def e83x936 : Entry := ⟨((-880,-280,-835),(-760,-355,920),(445,-1160,-80)),1,0,50⟩
/-- Rotation entry 937 in the panel certificates modulo 83. -/
noncomputable def e83x937 : Entry := ⟨((140,-205,1220),(-320,1180,235),(-1195,-340,80)),1,0,58⟩
/-- Rotation entry 938 in the panel certificates modulo 83. -/
noncomputable def e83x938 : Entry := ⟨((-1050,495,450),(-369,270,-1158),(-558,-1110,-81)),0,3,6⟩
/-- Rotation entry 939 in the panel certificates modulo 83. -/
noncomputable def e83x939 : Entry := ⟨((-591,-270,-1062),(738,-990,-159),(-810,-705,630)),0,3,42⟩
/-- Rotation entry 940 in the panel certificates modulo 83. -/
noncomputable def e83x940 : Entry := ⟨((415,830,830),(-166,913,-830),(1162,-166,-415)),4,4,0⟩
/-- Rotation entry 941 in the panel certificates modulo 83. -/
noncomputable def e83x941 : Entry := ⟨((-35,880,880),(-880,605,-640),(880,640,-605)),1,0,4⟩
/-- Rotation entry 942 in the panel certificates modulo 83. -/
noncomputable def e83x942 : Entry := ⟨((100,-620,1075),(-875,-800,-380),(880,-725,-500)),1,0,42⟩
/-- Rotation entry 943 in the panel certificates modulo 83. -/
noncomputable def e83x943 : Entry := ⟨((-450,630,975),(-1137,-450,-234),(234,-975,738)),0,3,19⟩
/-- Rotation entry 944 in the panel certificates modulo 83. -/
noncomputable def e83x944 : Entry := ⟨((513,1110,-234),(-1134,495,-138),(-30,270,1215)),0,3,35⟩
/-- Rotation entry 945 in the panel certificates modulo 83. -/
noncomputable def e83x945 : Entry := ⟨((-1062,270,591),(-159,990,-738),(630,705,810)),0,3,41⟩
/-- Rotation entry 946 in the panel certificates modulo 83. -/
noncomputable def e83x946 : Entry := ⟨((990,270,705),(-54,1185,-378),(-753,270,954)),0,3,68⟩
/-- Rotation entry 947 in the panel certificates modulo 83. -/
noncomputable def e83x947 : Entry := ⟨((738,810,591),(159,630,-1062),(-990,705,270)),0,3,70⟩
/-- Rotation entry 948 in the panel certificates modulo 83. -/
noncomputable def e83x948 : Entry := ⟨((-558,1050,369),(-1110,-495,-270),(-81,-450,1158)),0,3,84⟩
/-- Rotation entry 949 in the panel certificates modulo 83. -/
noncomputable def e83x949 : Entry := ⟨((-558,-81,1110),(-369,-1158,-270),(1050,-450,495)),0,4,10⟩
/-- Rotation entry 950 in the panel certificates modulo 83. -/
noncomputable def e83x950 : Entry := ⟨((-126,1218,225),(-1050,-225,630),(657,-126,1050)),0,4,14⟩
/-- Rotation entry 951 in the panel certificates modulo 83. -/
noncomputable def e83x951 : Entry := ⟨((-513,234,1110),(-1134,-138,-495),(30,-1215,270)),0,4,31⟩
/-- Rotation entry 952 in the panel certificates modulo 83. -/
noncomputable def e83x952 : Entry := ⟨((234,513,1110),(1215,30,-270),(-138,1134,-495)),0,4,33⟩
/-- Rotation entry 953 in the panel certificates modulo 83. -/
noncomputable def e83x953 : Entry := ⟨((81,1242,-30),(942,-81,-810),(810,-30,945)),0,4,40⟩
/-- Rotation entry 954 in the panel certificates modulo 83. -/
noncomputable def e83x954 : Entry := ⟨((952,-611,520),(715,280,-980),(364,1048,565)),1,4,78⟩
/-- Rotation entry 955 in the panel certificates modulo 83. -/
noncomputable def e83x955 : Entry := ⟨((100,-875,880),(488,-784,-835),(1141,412,280)),1,4,80⟩
/-- Rotation entry 956 in the panel certificates modulo 83. -/
noncomputable def e83x956 : Entry := ⟨((340,205,1180),(1195,-140,-320),(80,1220,-235)),1,0,8⟩
/-- Rotation entry 957 in the panel certificates modulo 83. -/
noncomputable def e83x957 : Entry := ⟨((1205,-280,140),(280,715,-980),(140,980,755)),1,0,71⟩
/-- Rotation entry 958 in the panel certificates modulo 83. -/
noncomputable def e83x958 : Entry := ⟨((-954,705,378),(-753,-990,-54),(270,-270,1185)),0,2,33⟩
/-- Rotation entry 959 in the panel certificates modulo 83. -/
noncomputable def e83x959 : Entry := ⟨((-415,830,830),(166,913,-830),(-1162,-166,-415)),1,1,0⟩
/-- Rotation entry 960 in the panel certificates modulo 83. -/
noncomputable def e83x960 : Entry := ⟨((35,880,880),(880,605,-640),(-880,640,-605)),4,0,1⟩
/-- Rotation entry 961 in the panel certificates modulo 83. -/
noncomputable def e83x961 : Entry := ⟨((-100,-620,1075),(875,-800,-380),(-880,-725,-500)),4,0,47⟩
/-- Rotation entry 962 in the panel certificates modulo 83. -/
noncomputable def e83x962 : Entry := ⟨((558,-81,1110),(369,-1158,-270),(-1050,-450,495)),0,1,7⟩
/-- Rotation entry 963 in the panel certificates modulo 83. -/
noncomputable def e83x963 : Entry := ⟨((126,1218,225),(1050,-225,630),(-657,-126,1050)),0,1,19⟩
/-- Rotation entry 964 in the panel certificates modulo 83. -/
noncomputable def e83x964 : Entry := ⟨((738,234,975),(975,-450,-630),(234,1137,-450)),0,1,23⟩
/-- Rotation entry 965 in the panel certificates modulo 83. -/
noncomputable def e83x965 : Entry := ⟨((-234,513,1110),(-1215,30,-270),(138,1134,-495)),0,1,32⟩
/-- Rotation entry 966 in the panel certificates modulo 83. -/
noncomputable def e83x966 : Entry := ⟨((513,234,1110),(1134,-138,-495),(-30,-1215,270)),0,1,34⟩
/-- Rotation entry 967 in the panel certificates modulo 83. -/
noncomputable def e83x967 : Entry := ⟨((-81,1242,-30),(-942,-81,-810),(-810,-30,945)),0,1,37⟩
/-- Rotation entry 968 in the panel certificates modulo 83. -/
noncomputable def e83x968 : Entry := ⟨((-786,927,-270),(945,810,30),(-198,186,1215)),0,1,48⟩
/-- Rotation entry 969 in the panel certificates modulo 83. -/
noncomputable def e83x969 : Entry := ⟨((198,639,1050),(-570,990,-495),(1089,402,-450)),0,1,71⟩
/-- Rotation entry 970 in the panel certificates modulo 83. -/
noncomputable def e83x970 : Entry := ⟨((378,54,1185),(705,990,-270),(954,-753,-270)),0,1,80⟩
/-- Rotation entry 971 in the panel certificates modulo 83. -/
noncomputable def e83x971 : Entry := ⟨((450,630,975),(1137,-450,-234),(-234,-975,738)),0,2,14⟩
/-- Rotation entry 972 in the panel certificates modulo 83. -/
noncomputable def e83x972 : Entry := ⟨((-513,1110,-234),(1134,495,-138),(30,270,1215)),0,2,30⟩
/-- Rotation entry 973 in the panel certificates modulo 83. -/
noncomputable def e83x973 : Entry := ⟨((-990,270,705),(54,1185,-378),(753,270,954)),0,2,61⟩
/-- Rotation entry 974 in the panel certificates modulo 83. -/
noncomputable def e83x974 : Entry := ⟨((558,1050,369),(1110,-495,-270),(81,-450,1158)),0,2,81⟩
/-- Rotation entry 975 in the panel certificates modulo 83. -/
noncomputable def e83x975 : Entry := ⟨((-100,-875,880),(-488,-784,-835),(-1141,412,280)),4,1,73⟩
/-- Rotation entry 976 in the panel certificates modulo 83. -/
noncomputable def e83x976 : Entry := ⟨((-952,-611,520),(-715,280,-980),(-364,1048,565)),4,1,75⟩
/-- Rotation entry 977 in the panel certificates modulo 83. -/
noncomputable def e83x977 : Entry := ⟨((-340,205,1180),(1195,140,320),(-80,1220,-235)),4,0,9⟩
/-- Rotation entry 978 in the panel certificates modulo 83. -/
noncomputable def e83x978 : Entry := ⟨((-1205,-280,140),(-280,715,-980),(-140,980,755)),4,0,70⟩
/-- Rotation entry 979 in the panel certificates modulo 83. -/
noncomputable def e83x979 : Entry := ⟨((1215,-30,270),(186,-810,-927),(-198,-945,786)),0,2,32⟩
/-- Rotation entry 980 in the panel certificates modulo 83. -/
noncomputable def e83x980 : Entry := ⟨((0,1245,0),(0,0,1245),(1245,0,0)),0,0,0⟩
/-- Rotation entry 981 in the panel certificates modulo 83. -/
noncomputable def e83x981 : Entry := ⟨((0,0,1245),(0,1245,0),(1245,0,0)),0,0,0⟩
/-- Rotation entry 982 in the panel certificates modulo 83. -/
noncomputable def e83x982 : Entry := ⟨((415,-830,-830),(-830,415,-830),(-830,-830,415)),1,0,0⟩
/-- Rotation entry 983 in the panel certificates modulo 83. -/
noncomputable def e83x983 : Entry := ⟨((830,830,415),(-830,415,830),(415,-830,830)),2,0,0⟩
/-- Rotation entry 984 in the panel certificates modulo 83. -/
noncomputable def e83x984 : Entry := ⟨((830,415,830),(-830,830,415),(415,830,-830)),3,0,0⟩
/-- Rotation entry 985 in the panel certificates modulo 83. -/
noncomputable def e83x985 : Entry := ⟨((830,415,-830),(-415,-830,-830),(-830,830,-415)),4,0,0⟩
/-- Rotation entry 986 in the panel certificates modulo 83. -/
noncomputable def e83x986 : Entry := ⟨((-415,-830,-830),(830,415,-830),(830,-830,415)),4,0,0⟩
/-- Rotation entry 987 in the panel certificates modulo 83. -/
noncomputable def e83x987 : Entry := ⟨((0,0,-1245),(747,996,0),(996,-747,0)),0,1,0⟩
/-- Rotation entry 988 in the panel certificates modulo 83. -/
noncomputable def e83x988 : Entry := ⟨((0,-1245,0),(747,0,996),(996,0,-747)),0,2,0⟩
/-- Rotation entry 989 in the panel certificates modulo 83. -/
noncomputable def e83x989 : Entry := ⟨((0,-1245,0),(-747,0,996),(-996,0,-747)),0,3,0⟩
/-- Rotation entry 990 in the panel certificates modulo 83. -/
noncomputable def e83x990 : Entry := ⟨((0,0,-1245),(-747,996,0),(-996,-747,0)),0,4,0⟩
/-- Rotation entry 991 in the panel certificates modulo 83. -/
noncomputable def e83x991 : Entry := ⟨((1245,0,0),(0,-996,747),(0,-747,-996)),0,5,0⟩
/-- Rotation entry 992 in the panel certificates modulo 83. -/
noncomputable def e83x992 : Entry := ⟨((1245,0,0),(0,747,-996),(0,-996,-747)),0,6,0⟩
/-- Rotation entry 993 in the panel certificates modulo 83. -/
noncomputable def e83x993 : Entry := ⟨((830,-830,415),(-415,-830,-830),(-830,-415,830)),4,0,0⟩
/-- Rotation entry 994 in the panel certificates modulo 83. -/
noncomputable def e83x994 : Entry := ⟨((747,0,-996),(996,0,747),(0,1245,0)),0,3,0⟩
/-- Rotation entry 995 in the panel certificates modulo 83. -/
noncomputable def e83x995 : Entry := ⟨((747,-996,0),(996,747,0),(0,0,1245)),0,4,0⟩
/-- Rotation entry 996 in the panel certificates modulo 83. -/
noncomputable def e83x996 : Entry := ⟨((-415,-830,-830),(830,-830,415),(830,415,-830)),4,0,0⟩
/-- Rotation entry 997 in the panel certificates modulo 83. -/
noncomputable def e83x997 : Entry := ⟨((830,-166,913),(-415,-1162,166),(830,-415,-830)),2,6,0⟩
/-- Rotation entry 998 in the panel certificates modulo 83. -/
noncomputable def e83x998 : Entry := ⟨((1185,270,270),(270,-1215,30),(270,30,-1215)),0,0,1⟩
/-- Rotation entry 999 in the panel certificates modulo 83. -/
noncomputable def e83x999 : Entry := ⟨((630,450,-975),(-1050,495,-450),(225,1050,630)),0,0,5⟩
/-- Rotation entry 1000 in the panel certificates modulo 83. -/
noncomputable def e83x1000 : Entry := ⟨((225,630,-1050),(-630,975,450),(-1050,-450,-495)),0,0,8⟩
/-- Rotation entry 1001 in the panel certificates modulo 83. -/
noncomputable def e83x1001 : Entry := ⟨((-225,630,-1050),(630,975,450),(1050,-450,-495)),0,0,9⟩
/-- Rotation entry 1002 in the panel certificates modulo 83. -/
noncomputable def e83x1002 : Entry := ⟨((1050,-450,495),(-630,-975,450),(225,-630,-1050)),0,0,10⟩
/-- Rotation entry 1003 in the panel certificates modulo 83. -/
noncomputable def e83x1003 : Entry := ⟨((1050,495,-450),(-630,450,-975),(225,-1050,-630)),0,0,12⟩
/-- Rotation entry 1004 in the panel certificates modulo 83. -/
noncomputable def e83x1004 : Entry := ⟨((495,-1050,-450),(1050,225,630),(450,630,-975)),0,0,13⟩
/-- Rotation entry 1005 in the panel certificates modulo 83. -/
noncomputable def e83x1005 : Entry := ⟨((495,-1050,450),(450,630,975),(1050,225,-630)),0,0,14⟩
/-- Rotation entry 1006 in the panel certificates modulo 83. -/
noncomputable def e83x1006 : Entry := ⟨((1050,630,-225),(495,-450,1050),(450,-975,-630)),0,0,16⟩
/-- Rotation entry 1007 in the panel certificates modulo 83. -/
noncomputable def e83x1007 : Entry := ⟨((495,450,-1050),(450,975,630),(1050,-630,225)),0,0,17⟩
/-- Rotation entry 1008 in the panel certificates modulo 83. -/
noncomputable def e83x1008 : Entry := ⟨((1050,-225,630),(495,1050,-450),(450,-630,-975)),0,0,19⟩
/-- Rotation entry 1009 in the panel certificates modulo 83. -/
noncomputable def e83x1009 : Entry := ⟨((975,-630,-450),(-450,-1050,495),(-630,-225,-1050)),0,0,21⟩
/-- Rotation entry 1010 in the panel certificates modulo 83. -/
noncomputable def e83x1010 : Entry := ⟨((630,225,-1050),(-975,630,-450),(-450,-1050,-495)),0,0,22⟩
/-- Rotation entry 1011 in the panel certificates modulo 83. -/
noncomputable def e83x1011 : Entry := ⟨((975,-450,-630),(-450,495,-1050),(-630,-1050,-225)),0,0,23⟩
/-- Rotation entry 1012 in the panel certificates modulo 83. -/
noncomputable def e83x1012 : Entry := ⟨((630,1050,-225),(975,-450,630),(450,-495,-1050)),0,0,24⟩
/-- Rotation entry 1013 in the panel certificates modulo 83. -/
noncomputable def e83x1013 : Entry := ⟨((630,-1050,225),(-975,-450,630),(-450,-495,-1050)),0,0,25⟩
/-- Rotation entry 1014 in the panel certificates modulo 83. -/
noncomputable def e83x1014 : Entry := ⟨((450,495,-1050),(-975,-450,-630),(-630,1050,225)),0,0,26⟩
/-- Rotation entry 1015 in the panel certificates modulo 83. -/
noncomputable def e83x1015 : Entry := ⟨((975,630,-450),(630,-225,1050),(-450,1050,495)),0,0,27⟩
/-- Rotation entry 1016 in the panel certificates modulo 83. -/
noncomputable def e83x1016 : Entry := ⟨((30,270,-1215),(-1215,270,30),(270,1185,270)),0,0,29⟩
/-- Rotation entry 1017 in the panel certificates modulo 83. -/
noncomputable def e83x1017 : Entry := ⟨((1215,-270,30),(270,1185,-270),(30,270,1215)),0,0,30⟩
/-- Rotation entry 1018 in the panel certificates modulo 83. -/
noncomputable def e83x1018 : Entry := ⟨((1215,30,-270),(270,-270,1185),(30,1215,270)),0,0,33⟩
/-- Rotation entry 1019 in the panel certificates modulo 83. -/
noncomputable def e83x1019 : Entry := ⟨((1215,30,270),(-30,-1215,270),(270,-270,-1185)),0,0,34⟩
/-- Rotation entry 1020 in the panel certificates modulo 83. -/
noncomputable def e83x1020 : Entry := ⟨((-30,270,-1215),(-270,1185,270),(1215,270,30)),0,0,36⟩
/-- Rotation entry 1021 in the panel certificates modulo 83. -/
noncomputable def e83x1021 : Entry := ⟨((705,810,630),(630,-945,510),(810,30,-945)),0,0,37⟩
/-- Rotation entry 1022 in the panel certificates modulo 83. -/
noncomputable def e83x1022 : Entry := ⟨((705,630,-810),(-630,-510,-945),(-810,945,30)),0,0,38⟩
/-- Rotation entry 1023 in the panel certificates modulo 83. -/
noncomputable def e83x1023 : Entry := ⟨((630,-510,-945),(-705,630,-810),(-810,-945,-30)),0,0,39⟩
/-- Rotation entry 1024 in the panel certificates modulo 83. -/
noncomputable def e83x1024 : Entry := ⟨((945,-810,-30),(630,705,810),(-510,-630,945)),0,0,41⟩
/-- Rotation entry 1025 in the panel certificates modulo 83. -/
noncomputable def e83x1025 : Entry := ⟨((810,705,-630),(30,810,945),(945,-630,510)),0,0,42⟩
/-- Rotation entry 1026 in the panel certificates modulo 83. -/
noncomputable def e83x1026 : Entry := ⟨((945,-30,810),(-630,-810,705),(510,-945,-630)),0,0,44⟩
/-- Rotation entry 1027 in the panel certificates modulo 83. -/
noncomputable def e83x1027 : Entry := ⟨((-510,-945,-630),(-630,810,-705),(945,30,-810)),0,0,45⟩
/-- Rotation entry 1028 in the panel certificates modulo 83. -/
noncomputable def e83x1028 : Entry := ⟨((945,510,630),(-30,-945,810),(810,-630,-705)),0,0,46⟩
/-- Rotation entry 1029 in the panel certificates modulo 83. -/
noncomputable def e83x1029 : Entry := ⟨((945,630,510),(-30,810,-945),(810,-705,-630)),0,0,49⟩
/-- Rotation entry 1030 in the panel certificates modulo 83. -/
noncomputable def e83x1030 : Entry := ⟨((945,810,-30),(-630,705,-810),(510,-630,-945)),0,0,50⟩
/-- Rotation entry 1031 in the panel certificates modulo 83. -/
noncomputable def e83x1031 : Entry := ⟨((510,945,-630),(-630,810,705),(-945,-30,-810)),0,0,51⟩
/-- Rotation entry 1032 in the panel certificates modulo 83. -/
noncomputable def e83x1032 : Entry := ⟨((810,-630,705),(30,945,810),(945,510,-630)),0,0,52⟩
/-- Rotation entry 1033 in the panel certificates modulo 83. -/
noncomputable def e83x1033 : Entry := ⟨((30,-945,-810),(945,-510,630),(810,630,-705)),0,0,53⟩
/-- Rotation entry 1034 in the panel certificates modulo 83. -/
noncomputable def e83x1034 : Entry := ⟨((945,-30,-810),(630,810,705),(-510,945,-630)),0,0,54⟩
/-- Rotation entry 1035 in the panel certificates modulo 83. -/
noncomputable def e83x1035 : Entry := ⟨((630,705,-810),(-945,810,-30),(510,630,945)),0,0,55⟩
/-- Rotation entry 1036 in the panel certificates modulo 83. -/
noncomputable def e83x1036 : Entry := ⟨((30,810,-945),(-945,630,510),(810,705,630)),0,0,56⟩
/-- Rotation entry 1037 in the panel certificates modulo 83. -/
noncomputable def e83x1037 : Entry := ⟨((630,-945,-510),(-705,-810,630),(-810,-30,-945)),0,0,59⟩
/-- Rotation entry 1038 in the panel certificates modulo 83. -/
noncomputable def e83x1038 : Entry := ⟨((810,-945,30),(-630,-510,945),(-705,-630,-810)),0,0,60⟩
/-- Rotation entry 1039 in the panel certificates modulo 83. -/
noncomputable def e83x1039 : Entry := ⟨((990,-270,-705),(-570,495,-990),(495,1110,270)),0,0,61⟩
/-- Rotation entry 1040 in the panel certificates modulo 83. -/
noncomputable def e83x1040 : Entry := ⟨((-270,-990,-705),(-1110,495,-270),(495,570,-990)),0,0,62⟩
/-- Rotation entry 1041 in the panel certificates modulo 83. -/
noncomputable def e83x1041 : Entry := ⟨((1110,-270,-495),(270,-705,990),(-495,-990,-570)),0,0,63⟩
/-- Rotation entry 1042 in the panel certificates modulo 83. -/
noncomputable def e83x1042 : Entry := ⟨((570,-990,-495),(495,-270,1110),(990,705,-270)),0,0,65⟩
/-- Rotation entry 1043 in the panel certificates modulo 83. -/
noncomputable def e83x1043 : Entry := ⟨((1110,270,495),(-495,990,570),(-270,-705,990)),0,0,66⟩
/-- Rotation entry 1044 in the panel certificates modulo 83. -/
noncomputable def e83x1044 : Entry := ⟨((570,495,-990),(-990,-270,-705),(495,-1110,-270)),0,0,68⟩
/-- Rotation entry 1045 in the panel certificates modulo 83. -/
noncomputable def e83x1045 : Entry := ⟨((990,-705,-270),(-570,-990,495),(495,270,1110)),0,0,70⟩
/-- Rotation entry 1046 in the panel certificates modulo 83. -/
noncomputable def e83x1046 : Entry := ⟨((570,-990,495),(-990,-705,-270),(495,-270,-1110)),0,0,71⟩
/-- Rotation entry 1047 in the panel certificates modulo 83. -/
noncomputable def e83x1047 : Entry := ⟨((705,-270,990),(-270,1110,495),(990,495,-570)),0,0,74⟩
/-- Rotation entry 1048 in the panel certificates modulo 83. -/
noncomputable def e83x1048 : Entry := ⟨((705,-990,-270),(-270,-495,1110),(-990,-570,-495)),0,0,75⟩
/-- Rotation entry 1049 in the panel certificates modulo 83. -/
noncomputable def e83x1049 : Entry := ⟨((705,-270,-990),(-270,1110,-495),(-990,-495,-570)),0,0,77⟩
/-- Rotation entry 1050 in the panel certificates modulo 83. -/
noncomputable def e83x1050 : Entry := ⟨((705,990,-270),(-270,495,1110),(990,-570,495)),0,0,80⟩
/-- Rotation entry 1051 in the panel certificates modulo 83. -/
noncomputable def e83x1051 : Entry := ⟨((1110,495,270),(-495,570,990),(-270,990,-705)),0,0,84⟩
/-- Rotation entry 1052 in the panel certificates modulo 83. -/
noncomputable def e83x1052 : Entry := ⟨((1060,205,620),(-395,-740,920),(520,-980,-565)),2,0,4⟩
/-- Rotation entry 1053 in the panel certificates modulo 83. -/
noncomputable def e83x1053 : Entry := ⟨((1045,-380,560),(-640,-220,1045),(220,1165,380)),2,0,6⟩
/-- Rotation entry 1054 in the panel certificates modulo 83. -/
noncomputable def e83x1054 : Entry := ⟨((-80,-1220,-235),(-1195,140,-320),(340,205,-1180)),2,0,7⟩
/-- Rotation entry 1055 in the panel certificates modulo 83. -/
noncomputable def e83x1055 : Entry := ⟨((835,-920,80),(280,355,1160),(880,760,-445)),2,0,20⟩
/-- Rotation entry 1056 in the panel certificates modulo 83. -/
noncomputable def e83x1056 : Entry := ⟨((-80,-920,-835),(-445,-760,880),(1160,-355,280)),2,0,28⟩
/-- Rotation entry 1057 in the panel certificates modulo 83. -/
noncomputable def e83x1057 : Entry := ⟨((880,880,35),(-605,640,-880),(640,-605,-880)),2,0,31⟩
/-- Rotation entry 1058 in the panel certificates modulo 83. -/
noncomputable def e83x1058 : Entry := ⟨((1000,-245,-700),(-245,1000,-700),(700,700,755)),2,0,32⟩
/-- Rotation entry 1059 in the panel certificates modulo 83. -/
noncomputable def e83x1059 : Entry := ⟨((980,-520,565),(-205,-1060,-620),(740,395,-920)),2,0,35⟩
/-- Rotation entry 1060 in the panel certificates modulo 83. -/
noncomputable def e83x1060 : Entry := ⟨((140,-205,-1220),(-320,1180,-235),(1195,340,80)),2,0,40⟩
/-- Rotation entry 1061 in the panel certificates modulo 83. -/
noncomputable def e83x1061 : Entry := ⟨((835,880,-280),(-920,760,-355),(-80,445,1160)),2,0,43⟩
/-- Rotation entry 1062 in the panel certificates modulo 83. -/
noncomputable def e83x1062 : Entry := ⟨((620,-1075,100),(-800,-380,875),(725,500,880)),2,0,57⟩
/-- Rotation entry 1063 in the panel certificates modulo 83. -/
noncomputable def e83x1063 : Entry := ⟨((355,-920,-760),(-280,-835,880),(1160,80,445)),2,0,58⟩
/-- Rotation entry 1064 in the panel certificates modulo 83. -/
noncomputable def e83x1064 : Entry := ⟨((1040,605,-320),(-520,320,-1085),(-445,1040,520)),2,0,64⟩
/-- Rotation entry 1065 in the panel certificates modulo 83. -/
noncomputable def e83x1065 : Entry := ⟨((140,755,-980),(-1205,-140,-280),(280,-980,-715)),2,0,69⟩
/-- Rotation entry 1066 in the panel certificates modulo 83. -/
noncomputable def e83x1066 : Entry := ⟨((1220,-115,220),(-40,-1180,-395),(-245,-380,1160)),2,0,73⟩
/-- Rotation entry 1067 in the panel certificates modulo 83. -/
noncomputable def e83x1067 : Entry := ⟨((605,320,-1040),(-1040,520,-445),(320,1085,520)),2,0,76⟩
/-- Rotation entry 1068 in the panel certificates modulo 83. -/
noncomputable def e83x1068 : Entry := ⟨((1075,-380,500),(100,-875,-880),(620,800,-725)),2,0,78⟩
/-- Rotation entry 1069 in the panel certificates modulo 83. -/
noncomputable def e83x1069 : Entry := ⟨((1160,245,-380),(395,-40,1180),(-220,1220,115)),2,0,82⟩
/-- Rotation entry 1070 in the panel certificates modulo 83. -/
noncomputable def e83x1070 : Entry := ⟨((1085,320,520),(520,-1040,-445),(320,605,-1040)),2,0,83⟩
/-- Rotation entry 1071 in the panel certificates modulo 83. -/
noncomputable def e83x1071 : Entry := ⟨((1060,620,205),(-395,920,-740),(520,-565,-980)),3,0,4⟩
/-- Rotation entry 1072 in the panel certificates modulo 83. -/
noncomputable def e83x1072 : Entry := ⟨((760,-880,445),(-355,280,1160),(920,835,80)),3,0,6⟩
/-- Rotation entry 1073 in the panel certificates modulo 83. -/
noncomputable def e83x1073 : Entry := ⟨((205,740,-980),(1060,395,520),(620,-920,-565)),3,0,7⟩
/-- Rotation entry 1074 in the panel certificates modulo 83. -/
noncomputable def e83x1074 : Entry := ⟨((980,-740,-205),(520,395,1060),(565,920,-620)),3,0,15⟩
/-- Rotation entry 1075 in the panel certificates modulo 83. -/
noncomputable def e83x1075 : Entry := ⟨((880,-445,760),(280,1160,355),(835,80,-920)),3,0,18⟩
/-- Rotation entry 1076 in the panel certificates modulo 83. -/
noncomputable def e83x1076 : Entry := ⟨((920,-740,395),(-620,-205,1060),(-565,-980,-520)),3,0,31⟩
/-- Rotation entry 1077 in the panel certificates modulo 83. -/
noncomputable def e83x1077 : Entry := ⟨((1000,-700,-245),(-245,-700,1000),(700,755,700)),3,0,35⟩
/-- Rotation entry 1078 in the panel certificates modulo 83. -/
noncomputable def e83x1078 : Entry := ⟨((620,100,-1075),(-800,875,-380),(725,880,500)),3,0,40⟩
/-- Rotation entry 1079 in the panel certificates modulo 83. -/
noncomputable def e83x1079 : Entry := ⟨((880,500,-725),(-875,380,-800),(100,-1075,-620)),3,0,43⟩
/-- Rotation entry 1080 in the panel certificates modulo 83. -/
noncomputable def e83x1080 : Entry := ⟨((245,-1220,-40),(1160,220,395),(380,115,-1180)),3,0,47⟩
/-- Rotation entry 1081 in the panel certificates modulo 83. -/
noncomputable def e83x1081 : Entry := ⟨((-235,-320,-1180),(80,1195,-340),(1220,-140,-205)),3,0,48⟩
/-- Rotation entry 1082 in the panel certificates modulo 83. -/
noncomputable def e83x1082 : Entry := ⟨((140,-1220,-205),(-320,-235,1180),(1195,80,340)),3,0,57⟩
/-- Rotation entry 1083 in the panel certificates modulo 83. -/
noncomputable def e83x1083 : Entry := ⟨((520,1085,-320),(-445,520,1040),(1040,-320,605)),3,0,69⟩
/-- Rotation entry 1084 in the panel certificates modulo 83. -/
noncomputable def e83x1084 : Entry := ⟨((-280,-980,-715),(140,-755,980),(1205,-140,-280)),3,0,72⟩
/-- Rotation entry 1085 in the panel certificates modulo 83. -/
noncomputable def e83x1085 : Entry := ⟨((378,705,-954),(-1185,270,-270),(54,990,753)),0,3,3⟩
/-- Rotation entry 1086 in the panel certificates modulo 83. -/
noncomputable def e83x1086 : Entry := ⟨((198,570,-1089),(-639,990,402),(-1050,-495,-450)),0,3,11⟩
/-- Rotation entry 1087 in the panel certificates modulo 83. -/
noncomputable def e83x1087 : Entry := ⟨((657,-1050,-126),(-126,-225,1218),(-1050,-630,-225)),0,3,15⟩
/-- Rotation entry 1088 in the panel certificates modulo 83. -/
noncomputable def e83x1088 : Entry := ⟨((1050,-630,-225),(-666,-945,-462),(-63,-510,1134)),0,3,18⟩
/-- Rotation entry 1089 in the panel certificates modulo 83. -/
noncomputable def e83x1089 : Entry := ⟨((543,-810,-774),(450,-630,975),(-1026,-705,18)),0,3,20⟩
/-- Rotation entry 1090 in the panel certificates modulo 83. -/
noncomputable def e83x1090 : Entry := ⟨((234,450,-1137),(-975,-630,-450),(-738,975,234)),0,3,28⟩
/-- Rotation entry 1091 in the panel certificates modulo 83. -/
noncomputable def e83x1091 : Entry := ⟨((270,270,-1185),(-954,-705,-378),(753,-990,-54)),0,3,32⟩
/-- Rotation entry 1092 in the panel certificates modulo 83. -/
noncomputable def e83x1092 : Entry := ⟨((945,630,-510),(-462,-225,-1134),(666,-1050,-63)),0,3,47⟩
/-- Rotation entry 1093 in the panel certificates modulo 83. -/
noncomputable def e83x1093 : Entry := ⟨((1071,-510,-378),(78,-630,1071),(-630,-945,-510)),0,3,58⟩
/-- Rotation entry 1094 in the panel certificates modulo 83. -/
noncomputable def e83x1094 : Entry := ⟨((495,270,-1110),(-138,1215,234),(-1134,-30,-513)),0,3,64⟩
/-- Rotation entry 1095 in the panel certificates modulo 83. -/
noncomputable def e83x1095 : Entry := ⟨((-54,-1185,-378),(-990,270,-705),(753,270,-954)),0,3,72⟩
/-- Rotation entry 1096 in the panel certificates modulo 83. -/
noncomputable def e83x1096 : Entry := ⟨((639,1050,198),(-402,450,-1089),(990,-495,-570)),0,3,76⟩
/-- Rotation entry 1097 in the panel certificates modulo 83. -/
noncomputable def e83x1097 : Entry := ⟨((990,-570,-495),(726,495,882),(-207,-990,726)),0,3,78⟩
/-- Rotation entry 1098 in the panel certificates modulo 83. -/
noncomputable def e83x1098 : Entry := ⟨((954,270,753),(378,-1185,-54),(705,270,-990)),0,3,79⟩
/-- Rotation entry 1099 in the panel certificates modulo 83. -/
noncomputable def e83x1099 : Entry := ⟨((-495,-570,-990),(-726,990,-207),(882,495,-726)),0,3,81⟩
/-- Rotation entry 1100 in the panel certificates modulo 83. -/
noncomputable def e83x1100 : Entry := ⟨((591,810,-738),(-1062,630,-159),(-270,-705,-990)),0,3,83⟩
/-- Rotation entry 1101 in the panel certificates modulo 83. -/
noncomputable def e83x1101 : Entry := ⟨((-270,-1215,-30),(495,-138,1134),(1110,-234,-513)),0,6,3⟩
/-- Rotation entry 1102 in the panel certificates modulo 83. -/
noncomputable def e83x1102 : Entry := ⟨((570,198,-1089),(495,1050,450),(-990,639,-402)),0,6,20⟩
/-- Rotation entry 1103 in the panel certificates modulo 83. -/
noncomputable def e83x1103 : Entry := ⟨((510,1134,63),(945,-462,666),(630,-225,-1050)),0,6,28⟩
/-- Rotation entry 1104 in the panel certificates modulo 83. -/
noncomputable def e83x1104 : Entry := ⟨((990,-753,54),(-705,-954,-378),(-270,-270,1185)),0,6,32⟩
/-- Rotation entry 1105 in the panel certificates modulo 83. -/
noncomputable def e83x1105 : Entry := ⟨((705,-810,630),(270,-591,-1062),(990,738,-159)),0,6,58⟩
/-- Rotation entry 1106 in the panel certificates modulo 83. -/
noncomputable def e83x1106 : Entry := ⟨((495,270,-1110),(-1050,-369,-558),(-450,1158,81)),0,6,64⟩
/-- Rotation entry 1107 in the panel certificates modulo 83. -/
noncomputable def e83x1107 : Entry := ⟨((1185,54,378),(-270,990,705),(270,753,-954)),0,6,67⟩
/-- Rotation entry 1108 in the panel certificates modulo 83. -/
noncomputable def e83x1108 : Entry := ⟨((705,-990,270),(810,738,591),(630,159,-1062)),0,6,73⟩
/-- Rotation entry 1109 in the panel certificates modulo 83. -/
noncomputable def e83x1109 : Entry := ⟨((630,-1062,-159),(-810,-591,738),(705,270,990)),0,6,76⟩
/-- Rotation entry 1110 in the panel certificates modulo 83. -/
noncomputable def e83x1110 : Entry := ⟨((-270,495,-1110),(30,-1134,-513),(1215,138,-234)),0,6,78⟩
/-- Rotation entry 1111 in the panel certificates modulo 83. -/
noncomputable def e83x1111 : Entry := ⟨((-30,513,-1134),(-1215,234,138),(270,1110,495)),0,6,79⟩
/-- Rotation entry 1112 in the panel certificates modulo 83. -/
noncomputable def e83x1112 : Entry := ⟨((450,-1089,402),(495,570,990),(1050,198,-639)),0,6,81⟩
/-- Rotation entry 1113 in the panel certificates modulo 83. -/
noncomputable def e83x1113 : Entry := ⟨((1050,-639,-198),(-450,-402,-1089),(-495,-990,570)),0,6,82⟩
/-- Rotation entry 1114 in the panel certificates modulo 83. -/
noncomputable def e83x1114 : Entry := ⟨((450,-402,-1089),(-1050,-639,-198),(-495,990,-570)),0,6,83⟩
/-- Rotation entry 1115 in the panel certificates modulo 83. -/
noncomputable def e83x1115 : Entry := ⟨((437,920,-716),(-884,760,437),(760,355,920)),2,3,48⟩
/-- Rotation entry 1116 in the panel certificates modulo 83. -/
noncomputable def e83x1116 : Entry := ⟨((676,-1040,107),(-907,-520,676),(-520,-445,-1040)),2,3,67⟩
/-- Rotation entry 1117 in the panel certificates modulo 83. -/
noncomputable def e83x1117 : Entry := ⟨((35,880,-880),(-1232,-100,-149),(176,-875,-868)),3,3,2⟩
/-- Rotation entry 1118 in the panel certificates modulo 83. -/
noncomputable def e83x1118 : Entry := ⟨((448,875,-764),(61,800,952),(-1160,380,-245)),3,3,67⟩
/-- Rotation entry 1119 in the panel certificates modulo 83. -/
noncomputable def e83x1119 : Entry := ⟨((556,-880,-683),(-320,605,-1040),(-1067,-640,-44)),3,3,82⟩
/-- Rotation entry 1120 in the panel certificates modulo 83. -/
noncomputable def e83x1120 : Entry := ⟨((220,-1165,-380),(-115,-404,1172),(1220,172,179)),3,6,11⟩
/-- Rotation entry 1121 in the panel certificates modulo 83. -/
noncomputable def e83x1121 : Entry := ⟨((996,747,0),(747,-996,0),(0,0,-1245)),0,4,0⟩
/-- Rotation entry 1122 in the panel certificates modulo 83. -/
noncomputable def e83x1122 : Entry := ⟨((830,830,415),(-830,415,830),(-415,830,-830)),2,0,0⟩
/-- Rotation entry 1123 in the panel certificates modulo 83. -/
noncomputable def e83x1123 : Entry := ⟨((0,747,-996),(-1245,0,0),(0,996,747)),0,6,0⟩
/-- Rotation entry 1124 in the panel certificates modulo 83. -/
noncomputable def e83x1124 : Entry := ⟨((830,-830,-415),(913,830,166),(-166,415,-1162)),3,3,0⟩
/-- Rotation entry 1125 in the panel certificates modulo 83. -/
noncomputable def e83x1125 : Entry := ⟨((415,-830,830),(-1162,-415,166),(166,-830,-913)),2,3,0⟩
/-- Rotation entry 1126 in the panel certificates modulo 83. -/
noncomputable def e83x1126 : Entry := ⟨((630,-975,450),(-1050,-450,495),(225,630,1050)),0,0,7⟩
/-- Rotation entry 1127 in the panel certificates modulo 83. -/
noncomputable def e83x1127 : Entry := ⟨((450,-975,630),(1050,630,225),(495,-450,-1050)),0,0,15⟩
/-- Rotation entry 1128 in the panel certificates modulo 83. -/
noncomputable def e83x1128 : Entry := ⟨((975,-450,630),(-630,-1050,225),(-450,495,1050)),0,0,24⟩
/-- Rotation entry 1129 in the panel certificates modulo 83. -/
noncomputable def e83x1129 : Entry := ⟨((1215,270,30),(-30,270,-1215),(270,-1185,-270)),0,0,36⟩
/-- Rotation entry 1130 in the panel certificates modulo 83. -/
noncomputable def e83x1130 : Entry := ⟨((30,-945,810),(-810,-630,-705),(945,-510,-630)),0,0,43⟩
/-- Rotation entry 1131 in the panel certificates modulo 83. -/
noncomputable def e83x1131 : Entry := ⟨((-30,-945,-810),(-945,-510,630),(-810,630,-705)),0,0,52⟩
/-- Rotation entry 1132 in the panel certificates modulo 83. -/
noncomputable def e83x1132 : Entry := ⟨((30,810,-945),(-810,-705,-630),(945,-630,-510)),0,0,56⟩
/-- Rotation entry 1133 in the panel certificates modulo 83. -/
noncomputable def e83x1133 : Entry := ⟨((-630,-945,-510),(705,-810,630),(810,-30,-945)),0,0,58⟩
/-- Rotation entry 1134 in the panel certificates modulo 83. -/
noncomputable def e83x1134 : Entry := ⟨((570,-495,-990),(495,1110,-270),(990,-270,705)),0,0,72⟩
/-- Rotation entry 1135 in the panel certificates modulo 83. -/
noncomputable def e83x1135 : Entry := ⟨((-705,-270,-990),(270,1110,-495),(990,-495,-570)),0,0,76⟩
/-- Rotation entry 1136 in the panel certificates modulo 83. -/
noncomputable def e83x1136 : Entry := ⟨((-270,-705,-990),(-1110,-270,495),(495,-990,570)),0,0,83⟩
/-- Rotation entry 1137 in the panel certificates modulo 83. -/
noncomputable def e83x1137 : Entry := ⟨((835,80,-920),(280,1160,355),(880,-445,760)),3,0,18⟩
/-- Rotation entry 1138 in the panel certificates modulo 83. -/
noncomputable def e83x1138 : Entry := ⟨((980,565,-520),(-205,-620,-1060),(740,-920,395)),3,0,32⟩
/-- Rotation entry 1139 in the panel certificates modulo 83. -/
noncomputable def e83x1139 : Entry := ⟨((280,-715,-980),(-140,980,-755),(-1205,-280,-140)),3,0,64⟩
/-- Rotation entry 1140 in the panel certificates modulo 83. -/
noncomputable def e83x1140 : Entry := ⟨((1160,-380,245),(395,1180,-40),(-220,115,1220)),3,0,67⟩
/-- Rotation entry 1141 in the panel certificates modulo 83. -/
noncomputable def e83x1141 : Entry := ⟨((605,-1040,320),(-1040,-445,520),(320,520,1085)),3,0,78⟩
/-- Rotation entry 1142 in the panel certificates modulo 83. -/
noncomputable def e83x1142 : Entry := ⟨((726,-495,882),(-990,-570,495),(207,-990,-726)),0,3,73⟩
/-- Rotation entry 1143 in the panel certificates modulo 83. -/
noncomputable def e83x1143 : Entry := ⟨((378,-1185,-54),(-954,-270,-753),(-705,-270,990)),0,3,79⟩
/-- Rotation entry 1144 in the panel certificates modulo 83. -/
noncomputable def e83x1144 : Entry := ⟨((-270,30,-1215),(-1185,270,270),(270,1215,-30)),0,0,4⟩
/-- Rotation entry 1145 in the panel certificates modulo 83. -/
noncomputable def e83x1145 : Entry := ⟨((-225,-630,-1050),(-1050,-450,495),(-630,975,-450)),0,0,7⟩
/-- Rotation entry 1146 in the panel certificates modulo 83. -/
noncomputable def e83x1146 : Entry := ⟨((520,-1085,320),(-1040,-320,605),(-445,-520,-1040)),2,0,72⟩
/-- Rotation entry 1147 in the panel certificates modulo 83. -/
noncomputable def e83x1147 : Entry := ⟨((-140,-1205,-280),(-755,-140,980),(980,-280,715)),2,0,81⟩
/-- Rotation entry 1148 in the panel certificates modulo 83. -/
noncomputable def e83x1148 : Entry := ⟨((1205,-140,-280),(-140,755,-980),(280,980,715)),3,0,72⟩
/-- Rotation entry 1149 in the panel certificates modulo 83. -/
noncomputable def e83x1149 : Entry := ⟨((-270,-30,-1215),(-927,810,186),(-786,-945,198)),0,3,2⟩
/-- Rotation entry 1150 in the panel certificates modulo 83. -/
noncomputable def e83x1150 : Entry := ⟨((639,-990,-402),(1050,495,450),(-198,-570,1089)),0,3,11⟩
/-- Rotation entry 1151 in the panel certificates modulo 83. -/
noncomputable def e83x1151 : Entry := ⟨((495,-570,990),(-726,-990,-207),(882,-495,-726)),0,3,67⟩
/-- Rotation entry 1152 in the panel certificates modulo 83. -/
noncomputable def e83x1152 : Entry := ⟨((-225,-1050,630),(630,450,975),(1050,-495,-450)),0,0,6⟩
/-- Rotation entry 1153 in the panel certificates modulo 83. -/
noncomputable def e83x1153 : Entry := ⟨((30,-810,-945),(945,630,-510),(810,-705,630)),0,0,47⟩
/-- Rotation entry 1154 in the panel certificates modulo 83. -/
noncomputable def e83x1154 : Entry := ⟨((-705,-990,-270),(270,-495,1110),(990,-570,-495)),0,0,78⟩
/-- Rotation entry 1155 in the panel certificates modulo 83. -/
noncomputable def e83x1155 : Entry := ⟨((640,-220,1045),(-1045,-380,560),(220,-1165,-380)),3,0,11⟩
/-- Rotation entry 1156 in the panel certificates modulo 83. -/
noncomputable def e83x1156 : Entry := ⟨((-565,-980,-520),(-620,-205,1060),(920,-740,395)),3,0,31⟩
/-- Rotation entry 1157 in the panel certificates modulo 83. -/
noncomputable def e83x1157 : Entry := ⟨((355,-760,-920),(-280,880,-835),(1160,445,80)),3,0,38⟩
/-- Rotation entry 1158 in the panel certificates modulo 83. -/
noncomputable def e83x1158 : Entry := ⟨((760,920,355),(-880,835,-280),(445,80,-1160)),3,0,51⟩
/-- Rotation entry 1159 in the panel certificates modulo 83. -/
noncomputable def e83x1159 : Entry := ⟨((500,-380,-1075),(880,875,100),(-725,800,-620)),3,0,81⟩
/-- Rotation entry 1160 in the panel certificates modulo 83. -/
noncomputable def e83x1160 : Entry := ⟨((1185,-270,270),(378,705,-954),(-54,-990,-753)),0,3,3⟩
/-- Rotation entry 1161 in the panel certificates modulo 83. -/
noncomputable def e83x1161 : Entry := ⟨((320,-605,1040),(-1067,-640,-44),(556,-880,-683)),3,3,82⟩
/-- Rotation entry 1162 in the panel certificates modulo 83. -/
noncomputable def e83x1162 : Entry := ⟨((-225,-1050,-630),(-1050,495,-450),(-630,-450,975)),0,0,5⟩
/-- Rotation entry 1163 in the panel certificates modulo 83. -/
noncomputable def e83x1163 : Entry := ⟨((-630,-510,-945),(705,630,-810),(810,-945,-30)),0,0,38⟩
/-- Rotation entry 1164 in the panel certificates modulo 83. -/
noncomputable def e83x1164 : Entry := ⟨((927,-810,-186),(786,945,-198),(270,30,1215)),0,3,2⟩
/-- Rotation entry 1165 in the panel certificates modulo 83. -/
noncomputable def e83x1165 : Entry := ⟨((830,913,-166),(-415,166,-1162),(830,-830,-415)),3,5,0⟩
/-- Rotation entry 1166 in the panel certificates modulo 83. -/
noncomputable def e83x1166 : Entry := ⟨((1185,270,270),(270,30,-1215),(270,-1215,30)),0,0,1⟩
/-- Rotation entry 1167 in the panel certificates modulo 83. -/
noncomputable def e83x1167 : Entry := ⟨((225,-1050,630),(-630,450,975),(-1050,-495,-450)),0,0,11⟩
/-- Rotation entry 1168 in the panel certificates modulo 83. -/
noncomputable def e83x1168 : Entry := ⟨((495,-450,-1050),(1050,630,225),(450,-975,630)),0,0,15⟩
/-- Rotation entry 1169 in the panel certificates modulo 83. -/
noncomputable def e83x1169 : Entry := ⟨((975,-450,630),(630,1050,-225),(-450,495,1050)),0,0,24⟩
/-- Rotation entry 1170 in the panel certificates modulo 83. -/
noncomputable def e83x1170 : Entry := ⟨((630,-225,1050),(975,630,-450),(450,-1050,-495)),0,0,27⟩
/-- Rotation entry 1171 in the panel certificates modulo 83. -/
noncomputable def e83x1171 : Entry := ⟨((450,-1050,495),(-975,-630,-450),(-630,225,1050)),0,0,28⟩
/-- Rotation entry 1172 in the panel certificates modulo 83. -/
noncomputable def e83x1172 : Entry := ⟨((30,-1215,270),(-1215,30,270),(270,270,1185)),0,0,31⟩
/-- Rotation entry 1173 in the panel certificates modulo 83. -/
noncomputable def e83x1173 : Entry := ⟨((-30,-1215,270),(-270,270,1185),(1215,30,270)),0,0,34⟩
/-- Rotation entry 1174 in the panel certificates modulo 83. -/
noncomputable def e83x1174 : Entry := ⟨((630,-945,510),(705,810,630),(-810,-30,945)),0,0,37⟩
/-- Rotation entry 1175 in the panel certificates modulo 83. -/
noncomputable def e83x1175 : Entry := ⟨((30,-945,810),(-945,510,630),(810,630,705)),0,0,43⟩
/-- Rotation entry 1176 in the panel certificates modulo 83. -/
noncomputable def e83x1176 : Entry := ⟨((630,-810,705),(-945,-30,810),(510,945,630)),0,0,45⟩
/-- Rotation entry 1177 in the panel certificates modulo 83. -/
noncomputable def e83x1177 : Entry := ⟨((510,-630,945),(-630,705,810),(-945,-810,-30)),0,0,48⟩
/-- Rotation entry 1178 in the panel certificates modulo 83. -/
noncomputable def e83x1178 : Entry := ⟨((-510,-630,-945),(-630,-705,810),(945,-810,30)),0,0,55⟩
/-- Rotation entry 1179 in the panel certificates modulo 83. -/
noncomputable def e83x1179 : Entry := ⟨((705,-810,630),(-630,-945,-510),(-810,30,945)),0,0,58⟩
/-- Rotation entry 1180 in the panel certificates modulo 83. -/
noncomputable def e83x1180 : Entry := ⟨((705,630,810),(630,510,-945),(810,-945,30)),0,0,60⟩
/-- Rotation entry 1181 in the panel certificates modulo 83. -/
noncomputable def e83x1181 : Entry := ⟨((990,-705,-270),(570,990,-495),(495,270,1110)),0,0,70⟩
/-- Rotation entry 1182 in the panel certificates modulo 83. -/
noncomputable def e83x1182 : Entry := ⟨((1110,-495,-270),(270,990,-705),(-495,-570,-990)),0,0,81⟩
/-- Rotation entry 1183 in the panel certificates modulo 83. -/
noncomputable def e83x1183 : Entry := ⟨((205,-980,740),(1060,520,395),(620,-565,-920)),2,0,5⟩
/-- Rotation entry 1184 in the panel certificates modulo 83. -/
noncomputable def e83x1184 : Entry := ⟨((760,445,-880),(-355,1160,280),(920,80,835)),2,0,9⟩
/-- Rotation entry 1185 in the panel certificates modulo 83. -/
noncomputable def e83x1185 : Entry := ⟨((980,-205,-740),(520,1060,395),(565,-620,920)),2,0,13⟩
/-- Rotation entry 1186 in the panel certificates modulo 83. -/
noncomputable def e83x1186 : Entry := ⟨((880,760,-445),(280,355,1160),(835,-920,80)),2,0,20⟩
/-- Rotation entry 1187 in the panel certificates modulo 83. -/
noncomputable def e83x1187 : Entry := ⟨((920,395,-740),(-620,1060,-205),(-565,-520,-980)),2,0,29⟩
/-- Rotation entry 1188 in the panel certificates modulo 83. -/
noncomputable def e83x1188 : Entry := ⟨((-235,-1180,-320),(80,-340,1195),(1220,-205,-140)),2,0,51⟩
/-- Rotation entry 1189 in the panel certificates modulo 83. -/
noncomputable def e83x1189 : Entry := ⟨((245,-40,-1220),(1160,395,220),(380,-1180,115)),2,0,53⟩
/-- Rotation entry 1190 in the panel certificates modulo 83. -/
noncomputable def e83x1190 : Entry := ⟨((880,-725,500),(-875,-800,380),(100,-620,-1075)),2,0,56⟩
/-- Rotation entry 1191 in the panel certificates modulo 83. -/
noncomputable def e83x1191 : Entry := ⟨((-280,-715,-980),(140,980,-755),(1205,-280,-140)),2,0,65⟩
/-- Rotation entry 1192 in the panel certificates modulo 83. -/
noncomputable def e83x1192 : Entry := ⟨((-80,-235,-1220),(-1195,-320,140),(340,-1180,205)),3,0,5⟩
/-- Rotation entry 1193 in the panel certificates modulo 83. -/
noncomputable def e83x1193 : Entry := ⟨((1045,560,-380),(-640,1045,-220),(220,380,1165)),3,0,9⟩
/-- Rotation entry 1194 in the panel certificates modulo 83. -/
noncomputable def e83x1194 : Entry := ⟨((-80,-835,-920),(-445,880,-760),(1160,280,-355)),3,0,26⟩
/-- Rotation entry 1195 in the panel certificates modulo 83. -/
noncomputable def e83x1195 : Entry := ⟨((880,35,880),(-605,-880,640),(640,-880,-605)),3,0,29⟩
/-- Rotation entry 1196 in the panel certificates modulo 83. -/
noncomputable def e83x1196 : Entry := ⟨((835,-280,880),(-920,-355,760),(-80,1160,445)),3,0,56⟩
/-- Rotation entry 1197 in the panel certificates modulo 83. -/
noncomputable def e83x1197 : Entry := ⟨((1085,520,320),(-520,445,1040),(320,-1040,605)),3,0,62⟩
/-- Rotation entry 1198 in the panel certificates modulo 83. -/
noncomputable def e83x1198 : Entry := ⟨((1040,-320,605),(-520,-1085,320),(-445,520,1040)),3,0,69⟩
/-- Rotation entry 1199 in the panel certificates modulo 83. -/
noncomputable def e83x1199 : Entry := ⟨((1075,500,-380),(100,-880,-875),(620,-725,800)),3,0,76⟩
/-- Rotation entry 1200 in the panel certificates modulo 83. -/
noncomputable def e83x1200 : Entry := ⟨((1220,220,-115),(-40,-395,-1180),(-245,1160,-380)),3,0,79⟩
/-- Rotation entry 1201 in the panel certificates modulo 83. -/
noncomputable def e83x1201 : Entry := ⟨((378,-954,705),(-1185,-270,270),(54,753,990)),0,4,2⟩
/-- Rotation entry 1202 in the panel certificates modulo 83. -/
noncomputable def e83x1202 : Entry := ⟨((198,-1089,570),(-639,402,990),(-1050,-450,-495)),0,4,8⟩
/-- Rotation entry 1203 in the panel certificates modulo 83. -/
noncomputable def e83x1203 : Entry := ⟨((657,-126,-1050),(-1050,-225,-630),(-126,1218,-225)),0,4,13⟩
/-- Rotation entry 1204 in the panel certificates modulo 83. -/
noncomputable def e83x1204 : Entry := ⟨((543,-774,-810),(450,975,-630),(-1026,18,-705)),0,4,18⟩
/-- Rotation entry 1205 in the panel certificates modulo 83. -/
noncomputable def e83x1205 : Entry := ⟨((1050,-225,-630),(-666,-462,-945),(-63,1134,-510)),0,4,20⟩
/-- Rotation entry 1206 in the panel certificates modulo 83. -/
noncomputable def e83x1206 : Entry := ⟨((234,-1137,450),(-975,-450,-630),(-738,234,975)),0,4,26⟩
/-- Rotation entry 1207 in the panel certificates modulo 83. -/
noncomputable def e83x1207 : Entry := ⟨((270,-1185,270),(-954,-378,-705),(753,-54,-990)),0,4,35⟩
/-- Rotation entry 1208 in the panel certificates modulo 83. -/
noncomputable def e83x1208 : Entry := ⟨((1071,-378,-510),(78,1071,-630),(-630,-510,-945)),0,4,38⟩
/-- Rotation entry 1209 in the panel certificates modulo 83. -/
noncomputable def e83x1209 : Entry := ⟨((945,-510,630),(-462,-1134,-225),(666,-63,-1050)),0,4,53⟩
/-- Rotation entry 1210 in the panel certificates modulo 83. -/
noncomputable def e83x1210 : Entry := ⟨((591,-738,810),(-1062,-159,630),(-270,-990,-705)),0,4,62⟩
/-- Rotation entry 1211 in the panel certificates modulo 83. -/
noncomputable def e83x1211 : Entry := ⟨((-495,-990,-570),(-726,-207,990),(882,-726,495)),0,4,63⟩
/-- Rotation entry 1212 in the panel certificates modulo 83. -/
noncomputable def e83x1212 : Entry := ⟨((-54,-378,-1185),(-990,-705,270),(753,-954,270)),0,4,65⟩
/-- Rotation entry 1213 in the panel certificates modulo 83. -/
noncomputable def e83x1213 : Entry := ⟨((495,-1110,270),(-138,234,1215),(-1134,-513,-30)),0,4,69⟩
/-- Rotation entry 1214 in the panel certificates modulo 83. -/
noncomputable def e83x1214 : Entry := ⟨((954,753,270),(378,-54,-1185),(705,-990,270)),0,4,73⟩
/-- Rotation entry 1215 in the panel certificates modulo 83. -/
noncomputable def e83x1215 : Entry := ⟨((990,-495,-570),(726,882,495),(-207,726,-990)),0,4,76⟩
/-- Rotation entry 1216 in the panel certificates modulo 83. -/
noncomputable def e83x1216 : Entry := ⟨((639,198,1050),(-402,-1089,450),(990,-570,-495)),0,4,78⟩
/-- Rotation entry 1217 in the panel certificates modulo 83. -/
noncomputable def e83x1217 : Entry := ⟨((-270,-30,-1215),(495,1134,-138),(1110,-513,-234)),0,5,2⟩
/-- Rotation entry 1218 in the panel certificates modulo 83. -/
noncomputable def e83x1218 : Entry := ⟨((570,-1089,198),(495,450,1050),(-990,-402,639)),0,5,18⟩
/-- Rotation entry 1219 in the panel certificates modulo 83. -/
noncomputable def e83x1219 : Entry := ⟨((510,63,1134),(945,666,-462),(630,-1050,-225)),0,5,26⟩
/-- Rotation entry 1220 in the panel certificates modulo 83. -/
noncomputable def e83x1220 : Entry := ⟨((270,-1185,270),(-990,-54,753),(705,378,954)),0,5,35⟩
/-- Rotation entry 1221 in the panel certificates modulo 83. -/
noncomputable def e83x1221 : Entry := ⟨((705,630,-810),(270,-1062,-591),(990,-159,738)),0,5,38⟩
/-- Rotation entry 1222 in the panel certificates modulo 83. -/
noncomputable def e83x1222 : Entry := ⟨((450,-1089,-402),(-1050,-198,-639),(-495,-570,990)),0,5,62⟩
/-- Rotation entry 1223 in the panel certificates modulo 83. -/
noncomputable def e83x1223 : Entry := ⟨((1050,-639,198),(-450,-402,1089),(495,990,570)),0,5,63⟩
/-- Rotation entry 1224 in the panel certificates modulo 83. -/
noncomputable def e83x1224 : Entry := ⟨((1050,-198,-639),(-450,-1089,-402),(-495,570,-990)),0,5,67⟩
/-- Rotation entry 1225 in the panel certificates modulo 83. -/
noncomputable def e83x1225 : Entry := ⟨((495,-1110,270),(-1050,-558,-369),(-450,81,1158)),0,5,69⟩
/-- Rotation entry 1226 in the panel certificates modulo 83. -/
noncomputable def e83x1226 : Entry := ⟨((-30,-1134,513),(-1215,138,234),(270,495,1110)),0,5,73⟩
/-- Rotation entry 1227 in the panel certificates modulo 83. -/
noncomputable def e83x1227 : Entry := ⟨((-270,-1110,495),(30,-513,-1134),(1215,-234,138)),0,5,76⟩
/-- Rotation entry 1228 in the panel certificates modulo 83. -/
noncomputable def e83x1228 : Entry := ⟨((630,-159,-1062),(-810,738,-591),(705,990,270)),0,5,78⟩
/-- Rotation entry 1229 in the panel certificates modulo 83. -/
noncomputable def e83x1229 : Entry := ⟨((705,270,-990),(810,591,738),(630,-1062,159)),0,5,79⟩
/-- Rotation entry 1230 in the panel certificates modulo 83. -/
noncomputable def e83x1230 : Entry := ⟨((1185,378,54),(-270,705,990),(270,-954,753)),0,5,82⟩
/-- Rotation entry 1231 in the panel certificates modulo 83. -/
noncomputable def e83x1231 : Entry := ⟨((35,-880,880),(-1232,-149,-100),(176,-868,-875)),2,4,3⟩
/-- Rotation entry 1232 in the panel certificates modulo 83. -/
noncomputable def e83x1232 : Entry := ⟨((556,-683,-880),(-320,-1040,605),(-1067,-44,-640)),2,4,67⟩
/-- Rotation entry 1233 in the panel certificates modulo 83. -/
noncomputable def e83x1233 : Entry := ⟨((448,-764,875),(61,952,800),(-1160,-245,380)),2,4,82⟩
/-- Rotation entry 1234 in the panel certificates modulo 83. -/
noncomputable def e83x1234 : Entry := ⟨((1220,179,172),(-220,380,1165),(-115,1172,-404)),2,5,8⟩
/-- Rotation entry 1235 in the panel certificates modulo 83. -/
noncomputable def e83x1235 : Entry := ⟨((437,-716,920),(-884,437,760),(760,920,355)),3,4,51⟩
/-- Rotation entry 1236 in the panel certificates modulo 83. -/
noncomputable def e83x1236 : Entry := ⟨((676,107,-1040),(-907,676,-520),(-520,-1040,-445)),3,4,82⟩
/-- Rotation entry 1237 in the panel certificates modulo 83. -/
noncomputable def e83x1237 : Entry := ⟨((415,830,-830),(-1162,166,-415),(166,-913,-830)),3,4,0⟩
/-- Rotation entry 1238 in the panel certificates modulo 83. -/
noncomputable def e83x1238 : Entry := ⟨((450,630,-975),(1050,225,630),(495,-1050,-450)),0,0,13⟩
/-- Rotation entry 1239 in the panel certificates modulo 83. -/
noncomputable def e83x1239 : Entry := ⟨((975,630,-450),(-630,225,-1050),(-450,1050,495)),0,0,27⟩
/-- Rotation entry 1240 in the panel certificates modulo 83. -/
noncomputable def e83x1240 : Entry := ⟨((280,-980,-715),(-140,-755,980),(-1205,-140,-280)),2,0,69⟩
/-- Rotation entry 1241 in the panel certificates modulo 83. -/
noncomputable def e83x1241 : Entry := ⟨((726,882,-495),(-990,495,-570),(207,-726,-990)),0,4,79⟩
/-- Rotation entry 1242 in the panel certificates modulo 83. -/
noncomputable def e83x1242 : Entry := ⟨((640,1045,-220),(-1045,560,-380),(220,-380,-1165)),2,0,8⟩
/-- Rotation entry 1243 in the panel certificates modulo 83. -/
noncomputable def e83x1243 : Entry := ⟨((-565,-520,-980),(-620,1060,-205),(920,395,-740)),2,0,29⟩
/-- Rotation entry 1244 in the panel certificates modulo 83. -/
noncomputable def e83x1244 : Entry := ⟨((760,355,920),(-880,-280,835),(445,-1160,80)),2,0,48⟩
/-- Rotation entry 1245 in the panel certificates modulo 83. -/
noncomputable def e83x1245 : Entry := ⟨((500,-1075,-380),(880,100,875),(-725,-620,800)),2,0,63⟩
/-- Rotation entry 1246 in the panel certificates modulo 83. -/
noncomputable def e83x1246 : Entry := ⟨((1185,270,-270),(378,-954,705),(-54,-753,-990)),0,4,2⟩
/-- Rotation entry 1247 in the panel certificates modulo 83. -/
noncomputable def e83x1247 : Entry := ⟨((927,-186,-810),(786,-198,945),(270,1215,30)),0,4,3⟩
/-- Rotation entry 1248 in the panel certificates modulo 83. -/
noncomputable def e83x1248 : Entry := ⟨((-270,-1215,30),(-1185,270,270),(270,-30,1215)),0,0,4⟩
/-- Rotation entry 1249 in the panel certificates modulo 83. -/
noncomputable def e83x1249 : Entry := ⟨((520,-320,1085),(-445,1040,520),(1040,605,-320)),2,0,64⟩
/-- Rotation entry 1250 in the panel certificates modulo 83. -/
noncomputable def e83x1250 : Entry := ⟨((1205,-280,-140),(-140,-980,755),(280,715,980)),2,0,65⟩
/-- Rotation entry 1251 in the panel certificates modulo 83. -/
noncomputable def e83x1251 : Entry := ⟨((-140,-280,-1205),(-755,980,-140),(980,715,-280)),3,0,63⟩
/-- Rotation entry 1252 in the panel certificates modulo 83. -/
noncomputable def e83x1252 : Entry := ⟨((520,320,-1085),(-1040,605,-320),(-445,-1040,-520)),3,0,65⟩
/-- Rotation entry 1253 in the panel certificates modulo 83. -/
noncomputable def e83x1253 : Entry := ⟨((-40,-395,-1180),(1220,220,-115),(245,-1160,380)),3,0,79⟩
/-- Rotation entry 1254 in the panel certificates modulo 83. -/
noncomputable def e83x1254 : Entry := ⟨((-270,-1215,-30),(-927,186,810),(-786,198,-945)),0,4,3⟩
/-- Rotation entry 1255 in the panel certificates modulo 83. -/
noncomputable def e83x1255 : Entry := ⟨((639,-402,-990),(1050,450,495),(-198,1089,-570)),0,4,8⟩
/-- Rotation entry 1256 in the panel certificates modulo 83. -/
noncomputable def e83x1256 : Entry := ⟨((495,990,-570),(-726,-207,-990),(882,-726,-495)),0,4,82⟩
/-- Rotation entry 1257 in the panel certificates modulo 83. -/
noncomputable def e83x1257 : Entry := ⟨((830,415,830),(-830,830,415),(-415,-830,830)),3,0,0⟩
/-- Rotation entry 1258 in the panel certificates modulo 83. -/
noncomputable def e83x1258 : Entry := ⟨((0,-996,747),(-1245,0,0),(0,747,996)),0,5,0⟩
/-- Rotation entry 1259 in the panel certificates modulo 83. -/
noncomputable def e83x1259 : Entry := ⟨((830,-415,-830),(913,166,830),(-166,-1162,415)),2,4,0⟩
/-- Rotation entry 1260 in the panel certificates modulo 83. -/
noncomputable def e83x1260 : Entry := ⟨((0,1245,0),(0,0,1245),(-1245,0,0)),0,0,0⟩
/-- Rotation entry 1261 in the panel certificates modulo 83. -/
noncomputable def e83x1261 : Entry := ⟨((0,0,1245),(0,1245,0),(-1245,0,0)),0,0,0⟩
/-- Rotation entry 1262 in the panel certificates modulo 83. -/
noncomputable def e83x1262 : Entry := ⟨((-830,415,-830),(415,-830,-830),(830,830,-415)),1,0,0⟩
/-- Rotation entry 1263 in the panel certificates modulo 83. -/
noncomputable def e83x1263 : Entry := ⟨((-830,415,830),(830,830,415),(415,-830,830)),2,0,0⟩
/-- Rotation entry 1264 in the panel certificates modulo 83. -/
noncomputable def e83x1264 : Entry := ⟨((-830,830,415),(830,415,830),(415,830,-830)),3,0,0⟩
/-- Rotation entry 1265 in the panel certificates modulo 83. -/
noncomputable def e83x1265 : Entry := ⟨((-830,415,830),(830,830,415),(-415,830,-830)),2,0,0⟩
/-- Rotation entry 1266 in the panel certificates modulo 83. -/
noncomputable def e83x1266 : Entry := ⟨((-830,830,415),(830,415,830),(-415,-830,830)),3,0,0⟩
/-- Rotation entry 1267 in the panel certificates modulo 83. -/
noncomputable def e83x1267 : Entry := ⟨((-1245,0,0),(0,-996,747),(0,-747,-996)),0,5,0⟩
/-- Rotation entry 1268 in the panel certificates modulo 83. -/
noncomputable def e83x1268 : Entry := ⟨((-1245,0,0),(0,747,-996),(0,-996,-747)),0,6,0⟩
/-- Rotation entry 1269 in the panel certificates modulo 83. -/
noncomputable def e83x1269 : Entry := ⟨((-830,-830,415),(415,-830,-830),(830,-415,830)),1,0,0⟩
/-- Rotation entry 1270 in the panel certificates modulo 83. -/
noncomputable def e83x1270 : Entry := ⟨((-747,-996,0),(-996,747,0),(0,0,1245)),0,1,0⟩
/-- Rotation entry 1271 in the panel certificates modulo 83. -/
noncomputable def e83x1271 : Entry := ⟨((-747,0,-996),(-996,0,747),(0,1245,0)),0,2,0⟩
/-- Rotation entry 1272 in the panel certificates modulo 83. -/
noncomputable def e83x1272 : Entry := ⟨((415,-830,-830),(-830,-830,415),(-830,415,-830)),1,0,0⟩
/-- Rotation entry 1273 in the panel certificates modulo 83. -/
noncomputable def e83x1273 : Entry := ⟨((-830,-166,913),(415,-1162,166),(-830,-415,-830)),3,6,0⟩
/-- Rotation entry 1274 in the panel certificates modulo 83. -/
noncomputable def e83x1274 : Entry := ⟨((-1185,270,270),(-270,-1215,30),(-270,30,-1215)),0,0,4⟩
/-- Rotation entry 1275 in the panel certificates modulo 83. -/
noncomputable def e83x1275 : Entry := ⟨((-1050,495,-450),(630,450,-975),(-225,-1050,-630)),0,0,5⟩
/-- Rotation entry 1276 in the panel certificates modulo 83. -/
noncomputable def e83x1276 : Entry := ⟨((-1050,-450,495),(630,-975,450),(-225,-630,-1050)),0,0,7⟩
/-- Rotation entry 1277 in the panel certificates modulo 83. -/
noncomputable def e83x1277 : Entry := ⟨((-630,450,-975),(1050,495,-450),(-225,1050,630)),0,0,12⟩
/-- Rotation entry 1278 in the panel certificates modulo 83. -/
noncomputable def e83x1278 : Entry := ⟨((-1050,-225,630),(-495,1050,-450),(-450,-630,-975)),0,0,14⟩
/-- Rotation entry 1279 in the panel certificates modulo 83. -/
noncomputable def e83x1279 : Entry := ⟨((-495,450,-1050),(-450,975,630),(-1050,-630,225)),0,0,16⟩
/-- Rotation entry 1280 in the panel certificates modulo 83. -/
noncomputable def e83x1280 : Entry := ⟨((-1050,630,-225),(-495,-450,1050),(-450,-975,-630)),0,0,17⟩
/-- Rotation entry 1281 in the panel certificates modulo 83. -/
noncomputable def e83x1281 : Entry := ⟨((-495,-1050,450),(-450,630,975),(-1050,225,-630)),0,0,19⟩
/-- Rotation entry 1282 in the panel certificates modulo 83. -/
noncomputable def e83x1282 : Entry := ⟨((-495,-1050,-450),(-1050,225,630),(-450,630,-975)),0,0,20⟩
/-- Rotation entry 1283 in the panel certificates modulo 83. -/
noncomputable def e83x1283 : Entry := ⟨((-975,630,-450),(-630,-225,1050),(450,1050,495)),0,0,22⟩
/-- Rotation entry 1284 in the panel certificates modulo 83. -/
noncomputable def e83x1284 : Entry := ⟨((-450,495,-1050),(975,-450,-630),(630,1050,225)),0,0,23⟩
/-- Rotation entry 1285 in the panel certificates modulo 83. -/
noncomputable def e83x1285 : Entry := ⟨((-630,-1050,225),(975,-450,630),(450,-495,-1050)),0,0,24⟩
/-- Rotation entry 1286 in the panel certificates modulo 83. -/
noncomputable def e83x1286 : Entry := ⟨((-630,1050,-225),(-975,-450,630),(-450,-495,-1050)),0,0,25⟩
/-- Rotation entry 1287 in the panel certificates modulo 83. -/
noncomputable def e83x1287 : Entry := ⟨((-975,-450,-630),(450,495,-1050),(630,-1050,-225)),0,0,26⟩
/-- Rotation entry 1288 in the panel certificates modulo 83. -/
noncomputable def e83x1288 : Entry := ⟨((-630,225,-1050),(975,630,-450),(450,-1050,-495)),0,0,27⟩
/-- Rotation entry 1289 in the panel certificates modulo 83. -/
noncomputable def e83x1289 : Entry := ⟨((-975,-630,-450),(450,-1050,495),(630,-225,-1050)),0,0,28⟩
/-- Rotation entry 1290 in the panel certificates modulo 83. -/
noncomputable def e83x1290 : Entry := ⟨((30,270,-1215),(270,1185,270),(-1215,270,30)),0,0,29⟩
/-- Rotation entry 1291 in the panel certificates modulo 83. -/
noncomputable def e83x1291 : Entry := ⟨((-1215,30,270),(30,-1215,270),(-270,-270,-1185)),0,0,31⟩
/-- Rotation entry 1292 in the panel certificates modulo 83. -/
noncomputable def e83x1292 : Entry := ⟨((-1215,30,-270),(-270,-270,1185),(-30,1215,270)),0,0,32⟩
/-- Rotation entry 1293 in the panel certificates modulo 83. -/
noncomputable def e83x1293 : Entry := ⟨((-1215,-270,30),(-270,1185,-270),(-30,270,1215)),0,0,35⟩
/-- Rotation entry 1294 in the panel certificates modulo 83. -/
noncomputable def e83x1294 : Entry := ⟨((-30,270,-1215),(1215,270,30),(-270,1185,270)),0,0,36⟩
/-- Rotation entry 1295 in the panel certificates modulo 83. -/
noncomputable def e83x1295 : Entry := ⟨((-705,630,-810),(630,-510,-945),(810,945,30)),0,0,39⟩
/-- Rotation entry 1296 in the panel certificates modulo 83. -/
noncomputable def e83x1296 : Entry := ⟨((-705,810,630),(-630,-945,510),(-810,30,-945)),0,0,40⟩
/-- Rotation entry 1297 in the panel certificates modulo 83. -/
noncomputable def e83x1297 : Entry := ⟨((-945,510,630),(30,-945,810),(-810,-630,-705)),0,0,43⟩
/-- Rotation entry 1298 in the panel certificates modulo 83. -/
noncomputable def e83x1298 : Entry := ⟨((510,-945,-630),(630,810,-705),(-945,30,-810)),0,0,44⟩
/-- Rotation entry 1299 in the panel certificates modulo 83. -/
noncomputable def e83x1299 : Entry := ⟨((-945,-30,810),(630,-810,705),(-510,-945,-630)),0,0,45⟩
/-- Rotation entry 1300 in the panel certificates modulo 83. -/
noncomputable def e83x1300 : Entry := ⟨((-810,705,-630),(-30,810,945),(-945,-630,510)),0,0,47⟩
/-- Rotation entry 1301 in the panel certificates modulo 83. -/
noncomputable def e83x1301 : Entry := ⟨((-945,-810,-30),(-630,705,810),(510,-630,945)),0,0,48⟩
/-- Rotation entry 1302 in the panel certificates modulo 83. -/
noncomputable def e83x1302 : Entry := ⟨((-30,810,-945),(945,630,510),(-810,705,630)),0,0,49⟩
/-- Rotation entry 1303 in the panel certificates modulo 83. -/
noncomputable def e83x1303 : Entry := ⟨((-630,705,-810),(945,810,-30),(-510,630,945)),0,0,50⟩
/-- Rotation entry 1304 in the panel certificates modulo 83. -/
noncomputable def e83x1304 : Entry := ⟨((-945,-30,-810),(-630,810,705),(510,945,-630)),0,0,51⟩
/-- Rotation entry 1305 in the panel certificates modulo 83. -/
noncomputable def e83x1305 : Entry := ⟨((-810,-630,705),(-30,945,810),(-945,510,-630)),0,0,53⟩
/-- Rotation entry 1306 in the panel certificates modulo 83. -/
noncomputable def e83x1306 : Entry := ⟨((-510,945,-630),(630,810,705),(945,-30,-810)),0,0,54⟩
/-- Rotation entry 1307 in the panel certificates modulo 83. -/
noncomputable def e83x1307 : Entry := ⟨((-945,810,-30),(630,705,-810),(-510,-630,-945)),0,0,55⟩
/-- Rotation entry 1308 in the panel certificates modulo 83. -/
noncomputable def e83x1308 : Entry := ⟨((-945,630,510),(30,810,-945),(-810,-705,-630)),0,0,56⟩
/-- Rotation entry 1309 in the panel certificates modulo 83. -/
noncomputable def e83x1309 : Entry := ⟨((-810,-945,30),(630,-510,945),(705,-630,-810)),0,0,57⟩
/-- Rotation entry 1310 in the panel certificates modulo 83. -/
noncomputable def e83x1310 : Entry := ⟨((-570,495,-990),(990,-270,-705),(-495,-1110,-270)),0,0,61⟩
/-- Rotation entry 1311 in the panel certificates modulo 83. -/
noncomputable def e83x1311 : Entry := ⟨((-1110,270,495),(495,990,570),(270,-705,990)),0,0,63⟩
/-- Rotation entry 1312 in the panel certificates modulo 83. -/
noncomputable def e83x1312 : Entry := ⟨((-570,-990,-495),(-495,-270,1110),(-990,705,-270)),0,0,64⟩
/-- Rotation entry 1313 in the panel certificates modulo 83. -/
noncomputable def e83x1313 : Entry := ⟨((-1110,-270,-495),(-270,-705,990),(495,-990,-570)),0,0,66⟩
/-- Rotation entry 1314 in the panel certificates modulo 83. -/
noncomputable def e83x1314 : Entry := ⟨((270,-990,-705),(1110,495,-270),(-495,570,-990)),0,0,67⟩
/-- Rotation entry 1315 in the panel certificates modulo 83. -/
noncomputable def e83x1315 : Entry := ⟨((-990,-270,-705),(570,495,-990),(-495,1110,270)),0,0,68⟩
/-- Rotation entry 1316 in the panel certificates modulo 83. -/
noncomputable def e83x1316 : Entry := ⟨((-570,-990,495),(990,-705,-270),(-495,-270,-1110)),0,0,70⟩
/-- Rotation entry 1317 in the panel certificates modulo 83. -/
noncomputable def e83x1317 : Entry := ⟨((-990,-705,-270),(570,-990,495),(-495,270,1110)),0,0,71⟩
/-- Rotation entry 1318 in the panel certificates modulo 83. -/
noncomputable def e83x1318 : Entry := ⟨((-705,990,-270),(270,495,1110),(-990,-570,495)),0,0,73⟩
/-- Rotation entry 1319 in the panel certificates modulo 83. -/
noncomputable def e83x1319 : Entry := ⟨((-705,-270,990),(270,1110,495),(-990,495,-570)),0,0,79⟩
/-- Rotation entry 1320 in the panel certificates modulo 83. -/
noncomputable def e83x1320 : Entry := ⟨((-1110,495,270),(495,570,990),(270,990,-705)),0,0,81⟩
/-- Rotation entry 1321 in the panel certificates modulo 83. -/
noncomputable def e83x1321 : Entry := ⟨((-1060,620,205),(395,920,-740),(-520,-565,-980)),2,0,1⟩
/-- Rotation entry 1322 in the panel certificates modulo 83. -/
noncomputable def e83x1322 : Entry := ⟨((-205,740,-980),(-1060,395,520),(-620,-920,-565)),2,0,10⟩
/-- Rotation entry 1323 in the panel certificates modulo 83. -/
noncomputable def e83x1323 : Entry := ⟨((-760,-880,445),(355,280,1160),(-920,835,80)),2,0,11⟩
/-- Rotation entry 1324 in the panel certificates modulo 83. -/
noncomputable def e83x1324 : Entry := ⟨((-880,-445,760),(-280,1160,355),(-835,80,-920)),2,0,15⟩
/-- Rotation entry 1325 in the panel certificates modulo 83. -/
noncomputable def e83x1325 : Entry := ⟨((-980,-740,-205),(-520,395,1060),(-565,920,-620)),2,0,18⟩
/-- Rotation entry 1326 in the panel certificates modulo 83. -/
noncomputable def e83x1326 : Entry := ⟨((-1000,-700,-245),(245,-700,1000),(-700,755,700)),2,0,30⟩
/-- Rotation entry 1327 in the panel certificates modulo 83. -/
noncomputable def e83x1327 : Entry := ⟨((-920,-740,395),(620,-205,1060),(565,-980,-520)),2,0,34⟩
/-- Rotation entry 1328 in the panel certificates modulo 83. -/
noncomputable def e83x1328 : Entry := ⟨((-620,100,-1075),(800,875,-380),(-725,880,500)),2,0,37⟩
/-- Rotation entry 1329 in the panel certificates modulo 83. -/
noncomputable def e83x1329 : Entry := ⟨((235,-320,-1180),(-80,1195,-340),(-1220,-140,-205)),2,0,41⟩
/-- Rotation entry 1330 in the panel certificates modulo 83. -/
noncomputable def e83x1330 : Entry := ⟨((-245,-1220,-40),(-1160,220,395),(-380,115,-1180)),2,0,42⟩
/-- Rotation entry 1331 in the panel certificates modulo 83. -/
noncomputable def e83x1331 : Entry := ⟨((-880,500,-725),(875,380,-800),(-100,-1075,-620)),2,0,46⟩
/-- Rotation entry 1332 in the panel certificates modulo 83. -/
noncomputable def e83x1332 : Entry := ⟨((-140,-1220,-205),(320,-235,1180),(-1195,80,340)),2,0,60⟩
/-- Rotation entry 1333 in the panel certificates modulo 83. -/
noncomputable def e83x1333 : Entry := ⟨((-520,1085,-320),(445,520,1040),(-1040,-320,605)),2,0,72⟩
/-- Rotation entry 1334 in the panel certificates modulo 83. -/
noncomputable def e83x1334 : Entry := ⟨((-1060,205,620),(395,-740,920),(-520,-980,-565)),3,0,1⟩
/-- Rotation entry 1335 in the panel certificates modulo 83. -/
noncomputable def e83x1335 : Entry := ⟨((80,-1220,-235),(1195,140,-320),(-340,205,-1180)),3,0,10⟩
/-- Rotation entry 1336 in the panel certificates modulo 83. -/
noncomputable def e83x1336 : Entry := ⟨((-1045,-380,560),(640,-220,1045),(-220,1165,380)),3,0,11⟩
/-- Rotation entry 1337 in the panel certificates modulo 83. -/
noncomputable def e83x1337 : Entry := ⟨((-835,-920,80),(-280,355,1160),(-880,760,-445)),3,0,13⟩
/-- Rotation entry 1338 in the panel certificates modulo 83. -/
noncomputable def e83x1338 : Entry := ⟨((80,-920,-835),(445,-760,880),(-1160,-355,280)),3,0,21⟩
/-- Rotation entry 1339 in the panel certificates modulo 83. -/
noncomputable def e83x1339 : Entry := ⟨((-980,-520,565),(205,-1060,-620),(-740,395,-920)),3,0,30⟩
/-- Rotation entry 1340 in the panel certificates modulo 83. -/
noncomputable def e83x1340 : Entry := ⟨((-1000,-245,-700),(245,1000,-700),(-700,700,755)),3,0,33⟩
/-- Rotation entry 1341 in the panel certificates modulo 83. -/
noncomputable def e83x1341 : Entry := ⟨((-880,880,35),(605,640,-880),(-640,-605,-880)),3,0,34⟩
/-- Rotation entry 1342 in the panel certificates modulo 83. -/
noncomputable def e83x1342 : Entry := ⟨((-140,-205,-1220),(320,1180,-235),(-1195,340,80)),3,0,37⟩
/-- Rotation entry 1343 in the panel certificates modulo 83. -/
noncomputable def e83x1343 : Entry := ⟨((-835,880,-280),(920,760,-355),(80,445,1160)),3,0,46⟩
/-- Rotation entry 1344 in the panel certificates modulo 83. -/
noncomputable def e83x1344 : Entry := ⟨((-355,-920,-760),(280,-835,880),(-1160,80,445)),3,0,59⟩
/-- Rotation entry 1345 in the panel certificates modulo 83. -/
noncomputable def e83x1345 : Entry := ⟨((-620,-1075,100),(800,-380,875),(-725,500,880)),3,0,60⟩
/-- Rotation entry 1346 in the panel certificates modulo 83. -/
noncomputable def e83x1346 : Entry := ⟨((-1040,605,-320),(520,320,-1085),(445,1040,520)),3,0,65⟩
/-- Rotation entry 1347 in the panel certificates modulo 83. -/
noncomputable def e83x1347 : Entry := ⟨((-140,755,-980),(1205,-140,-280),(-280,-980,-715)),3,0,72⟩
/-- Rotation entry 1348 in the panel certificates modulo 83. -/
noncomputable def e83x1348 : Entry := ⟨((-1075,-380,500),(-100,-875,-880),(-620,800,-725)),3,0,75⟩
/-- Rotation entry 1349 in the panel certificates modulo 83. -/
noncomputable def e83x1349 : Entry := ⟨((-605,320,-1040),(1040,520,-445),(-320,1085,520)),3,0,77⟩
/-- Rotation entry 1350 in the panel certificates modulo 83. -/
noncomputable def e83x1350 : Entry := ⟨((-1220,-115,220),(40,-1180,-395),(245,-380,1160)),3,0,80⟩
/-- Rotation entry 1351 in the panel certificates modulo 83. -/
noncomputable def e83x1351 : Entry := ⟨((-1085,320,520),(-520,-1040,-445),(-320,605,-1040)),3,0,82⟩
/-- Rotation entry 1352 in the panel certificates modulo 83. -/
noncomputable def e83x1352 : Entry := ⟨((-1160,245,-380),(-395,-40,1180),(220,1220,115)),3,0,83⟩
/-- Rotation entry 1353 in the panel certificates modulo 83. -/
noncomputable def e83x1353 : Entry := ⟨((-378,705,-954),(1185,270,-270),(-54,990,753)),0,2,2⟩
/-- Rotation entry 1354 in the panel certificates modulo 83. -/
noncomputable def e83x1354 : Entry := ⟨((-198,570,-1089),(639,990,402),(1050,-495,-450)),0,2,6⟩
/-- Rotation entry 1355 in the panel certificates modulo 83. -/
noncomputable def e83x1355 : Entry := ⟨((-543,-810,-774),(-450,-630,975),(1026,-705,18)),0,2,13⟩
/-- Rotation entry 1356 in the panel certificates modulo 83. -/
noncomputable def e83x1356 : Entry := ⟨((-1050,-630,-225),(666,-945,-462),(63,-510,1134)),0,2,15⟩
/-- Rotation entry 1357 in the panel certificates modulo 83. -/
noncomputable def e83x1357 : Entry := ⟨((-657,-1050,-126),(126,-225,1218),(1050,-630,-225)),0,2,18⟩
/-- Rotation entry 1358 in the panel certificates modulo 83. -/
noncomputable def e83x1358 : Entry := ⟨((-234,450,-1137),(975,-630,-450),(738,975,234)),0,2,21⟩
/-- Rotation entry 1359 in the panel certificates modulo 83. -/
noncomputable def e83x1359 : Entry := ⟨((-270,270,-1185),(954,-705,-378),(-753,-990,-54)),0,2,33⟩
/-- Rotation entry 1360 in the panel certificates modulo 83. -/
noncomputable def e83x1360 : Entry := ⟨((-945,630,-510),(462,-225,-1134),(-666,-1050,-63)),0,2,42⟩
/-- Rotation entry 1361 in the panel certificates modulo 83. -/
noncomputable def e83x1361 : Entry := ⟨((-1071,-510,-378),(-78,-630,1071),(630,-945,-510)),0,2,59⟩
/-- Rotation entry 1362 in the panel certificates modulo 83. -/
noncomputable def e83x1362 : Entry := ⟨((-495,270,-1110),(138,1215,234),(1134,-30,-513)),0,2,65⟩
/-- Rotation entry 1363 in the panel certificates modulo 83. -/
noncomputable def e83x1363 : Entry := ⟨((54,-1185,-378),(990,270,-705),(-753,270,-954)),0,2,69⟩
/-- Rotation entry 1364 in the panel certificates modulo 83. -/
noncomputable def e83x1364 : Entry := ⟨((-954,270,753),(-378,-1185,-54),(-705,270,-990)),0,2,74⟩
/-- Rotation entry 1365 in the panel certificates modulo 83. -/
noncomputable def e83x1365 : Entry := ⟨((-990,-570,-495),(-726,495,882),(207,-990,726)),0,2,75⟩
/-- Rotation entry 1366 in the panel certificates modulo 83. -/
noncomputable def e83x1366 : Entry := ⟨((-639,1050,198),(402,450,-1089),(-990,-495,-570)),0,2,77⟩
/-- Rotation entry 1367 in the panel certificates modulo 83. -/
noncomputable def e83x1367 : Entry := ⟨((-591,810,-738),(1062,630,-159),(270,-705,-990)),0,2,82⟩
/-- Rotation entry 1368 in the panel certificates modulo 83. -/
noncomputable def e83x1368 : Entry := ⟨((495,-570,-990),(726,990,-207),(-882,495,-726)),0,2,84⟩
/-- Rotation entry 1369 in the panel certificates modulo 83. -/
noncomputable def e83x1369 : Entry := ⟨((270,-1215,-30),(-495,-138,1134),(-1110,-234,-513)),0,6,2⟩
/-- Rotation entry 1370 in the panel certificates modulo 83. -/
noncomputable def e83x1370 : Entry := ⟨((-570,198,-1089),(-495,1050,450),(990,639,-402)),0,6,13⟩
/-- Rotation entry 1371 in the panel certificates modulo 83. -/
noncomputable def e83x1371 : Entry := ⟨((-510,1134,63),(-945,-462,666),(-630,-225,-1050)),0,6,21⟩
/-- Rotation entry 1372 in the panel certificates modulo 83. -/
noncomputable def e83x1372 : Entry := ⟨((-990,-753,54),(705,-954,-378),(270,-270,1185)),0,6,33⟩
/-- Rotation entry 1373 in the panel certificates modulo 83. -/
noncomputable def e83x1373 : Entry := ⟨((-705,-810,630),(-270,-591,-1062),(-990,738,-159)),0,6,59⟩
/-- Rotation entry 1374 in the panel certificates modulo 83. -/
noncomputable def e83x1374 : Entry := ⟨((-1185,54,378),(270,990,705),(-270,753,-954)),0,6,62⟩
/-- Rotation entry 1375 in the panel certificates modulo 83. -/
noncomputable def e83x1375 : Entry := ⟨((-495,270,-1110),(1050,-369,-558),(450,1158,81)),0,6,65⟩
/-- Rotation entry 1376 in the panel certificates modulo 83. -/
noncomputable def e83x1376 : Entry := ⟨((30,513,-1134),(1215,234,138),(-270,1110,495)),0,6,74⟩
/-- Rotation entry 1377 in the panel certificates modulo 83. -/
noncomputable def e83x1377 : Entry := ⟨((270,495,-1110),(-30,-1134,-513),(-1215,138,-234)),0,6,75⟩
/-- Rotation entry 1378 in the panel certificates modulo 83. -/
noncomputable def e83x1378 : Entry := ⟨((-630,-1062,-159),(810,-591,738),(-705,270,990)),0,6,77⟩
/-- Rotation entry 1379 in the panel certificates modulo 83. -/
noncomputable def e83x1379 : Entry := ⟨((-705,-990,270),(-810,738,591),(-630,159,-1062)),0,6,80⟩
/-- Rotation entry 1380 in the panel certificates modulo 83. -/
noncomputable def e83x1380 : Entry := ⟨((-450,-402,-1089),(1050,-639,-198),(495,990,-570)),0,6,82⟩
/-- Rotation entry 1381 in the panel certificates modulo 83. -/
noncomputable def e83x1381 : Entry := ⟨((-1050,-639,-198),(450,-402,-1089),(495,-990,570)),0,6,83⟩
/-- Rotation entry 1382 in the panel certificates modulo 83. -/
noncomputable def e83x1382 : Entry := ⟨((-450,-1089,402),(-495,570,990),(-1050,198,-639)),0,6,84⟩
/-- Rotation entry 1383 in the panel certificates modulo 83. -/
noncomputable def e83x1383 : Entry := ⟨((-35,880,-880),(1232,-100,-149),(-176,-875,-868)),2,2,3⟩
/-- Rotation entry 1384 in the panel certificates modulo 83. -/
noncomputable def e83x1384 : Entry := ⟨((-448,875,-764),(-61,800,952),(1160,380,-245)),2,2,62⟩
/-- Rotation entry 1385 in the panel certificates modulo 83. -/
noncomputable def e83x1385 : Entry := ⟨((-556,-880,-683),(320,605,-1040),(1067,-640,-44)),2,2,83⟩
/-- Rotation entry 1386 in the panel certificates modulo 83. -/
noncomputable def e83x1386 : Entry := ⟨((-220,-1165,-380),(115,-404,1172),(-1220,172,179)),2,6,6⟩
/-- Rotation entry 1387 in the panel certificates modulo 83. -/
noncomputable def e83x1387 : Entry := ⟨((-437,920,-716),(884,760,437),(-760,355,920)),3,2,41⟩
/-- Rotation entry 1388 in the panel certificates modulo 83. -/
noncomputable def e83x1388 : Entry := ⟨((-676,-1040,107),(907,-520,676),(520,-445,-1040)),3,2,62⟩
/-- Rotation entry 1389 in the panel certificates modulo 83. -/
noncomputable def e83x1389 : Entry := ⟨((-996,747,0),(-747,-996,0),(0,0,-1245)),0,1,0⟩
/-- Rotation entry 1390 in the panel certificates modulo 83. -/
noncomputable def e83x1390 : Entry := ⟨((0,747,-996),(1245,0,0),(0,996,747)),0,6,0⟩
/-- Rotation entry 1391 in the panel certificates modulo 83. -/
noncomputable def e83x1391 : Entry := ⟨((-830,-830,-415),(-913,830,166),(166,415,-1162)),2,2,0⟩
/-- Rotation entry 1392 in the panel certificates modulo 83. -/
noncomputable def e83x1392 : Entry := ⟨((-415,-830,830),(1162,-415,166),(-166,-830,-913)),3,2,0⟩
/-- Rotation entry 1393 in the panel certificates modulo 83. -/
noncomputable def e83x1393 : Entry := ⟨((-630,-975,450),(1050,-450,495),(-225,630,1050)),0,0,10⟩
/-- Rotation entry 1394 in the panel certificates modulo 83. -/
noncomputable def e83x1394 : Entry := ⟨((-450,-975,630),(-1050,630,225),(-495,-450,-1050)),0,0,18⟩
/-- Rotation entry 1395 in the panel certificates modulo 83. -/
noncomputable def e83x1395 : Entry := ⟨((-975,-450,630),(630,-1050,225),(450,495,1050)),0,0,25⟩
/-- Rotation entry 1396 in the panel certificates modulo 83. -/
noncomputable def e83x1396 : Entry := ⟨((-1215,270,30),(30,270,-1215),(-270,-1185,-270)),0,0,29⟩
/-- Rotation entry 1397 in the panel certificates modulo 83. -/
noncomputable def e83x1397 : Entry := ⟨((-30,-945,810),(810,-630,-705),(-945,-510,-630)),0,0,46⟩
/-- Rotation entry 1398 in the panel certificates modulo 83. -/
noncomputable def e83x1398 : Entry := ⟨((-30,810,-945),(810,-705,-630),(-945,-630,-510)),0,0,49⟩
/-- Rotation entry 1399 in the panel certificates modulo 83. -/
noncomputable def e83x1399 : Entry := ⟨((-570,-495,-990),(-495,1110,-270),(-990,-270,705)),0,0,69⟩
/-- Rotation entry 1400 in the panel certificates modulo 83. -/
noncomputable def e83x1400 : Entry := ⟨((270,-705,-990),(1110,-270,495),(-495,-990,570)),0,0,82⟩
/-- Rotation entry 1401 in the panel certificates modulo 83. -/
noncomputable def e83x1401 : Entry := ⟨((-835,80,-920),(-280,1160,355),(-880,-445,760)),2,0,15⟩
/-- Rotation entry 1402 in the panel certificates modulo 83. -/
noncomputable def e83x1402 : Entry := ⟨((-980,565,-520),(205,-620,-1060),(-740,-920,395)),2,0,33⟩
/-- Rotation entry 1403 in the panel certificates modulo 83. -/
noncomputable def e83x1403 : Entry := ⟨((-1160,-380,245),(-395,1180,-40),(220,115,1220)),2,0,62⟩
/-- Rotation entry 1404 in the panel certificates modulo 83. -/
noncomputable def e83x1404 : Entry := ⟨((-605,-1040,320),(1040,-445,520),(-320,520,1085)),2,0,75⟩
/-- Rotation entry 1405 in the panel certificates modulo 83. -/
noncomputable def e83x1405 : Entry := ⟨((-378,-1185,-54),(954,-270,-753),(705,-270,990)),0,2,74⟩
/-- Rotation entry 1406 in the panel certificates modulo 83. -/
noncomputable def e83x1406 : Entry := ⟨((-726,-495,882),(990,-570,495),(-207,-990,-726)),0,2,80⟩
/-- Rotation entry 1407 in the panel certificates modulo 83. -/
noncomputable def e83x1407 : Entry := ⟨((270,30,-1215),(1185,270,270),(-270,1215,-30)),0,0,1⟩
/-- Rotation entry 1408 in the panel certificates modulo 83. -/
noncomputable def e83x1408 : Entry := ⟨((225,-630,-1050),(1050,-450,495),(630,975,-450)),0,0,10⟩
/-- Rotation entry 1409 in the panel certificates modulo 83. -/
noncomputable def e83x1409 : Entry := ⟨((-1205,-140,-280),(140,755,-980),(-280,980,715)),2,0,69⟩
/-- Rotation entry 1410 in the panel certificates modulo 83. -/
noncomputable def e83x1410 : Entry := ⟨((-520,-1085,320),(1040,-320,605),(445,-520,-1040)),3,0,69⟩
/-- Rotation entry 1411 in the panel certificates modulo 83. -/
noncomputable def e83x1411 : Entry := ⟨((140,-1205,-280),(755,-140,980),(-980,-280,715)),3,0,84⟩
/-- Rotation entry 1412 in the panel certificates modulo 83. -/
noncomputable def e83x1412 : Entry := ⟨((270,-30,-1215),(927,810,186),(786,-945,198)),0,2,3⟩
/-- Rotation entry 1413 in the panel certificates modulo 83. -/
noncomputable def e83x1413 : Entry := ⟨((-639,-990,-402),(-1050,495,450),(198,-570,1089)),0,2,6⟩
/-- Rotation entry 1414 in the panel certificates modulo 83. -/
noncomputable def e83x1414 : Entry := ⟨((-495,-570,990),(726,-990,-207),(-882,-495,-726)),0,2,62⟩
/-- Rotation entry 1415 in the panel certificates modulo 83. -/
noncomputable def e83x1415 : Entry := ⟨((-30,-810,-945),(-945,630,-510),(-810,-705,630)),0,0,42⟩
/-- Rotation entry 1416 in the panel certificates modulo 83. -/
noncomputable def e83x1416 : Entry := ⟨((-640,-220,1045),(1045,-380,560),(-220,-1165,-380)),2,0,6⟩
/-- Rotation entry 1417 in the panel certificates modulo 83. -/
noncomputable def e83x1417 : Entry := ⟨((565,-980,-520),(620,-205,1060),(-920,-740,395)),2,0,34⟩
/-- Rotation entry 1418 in the panel certificates modulo 83. -/
noncomputable def e83x1418 : Entry := ⟨((-355,-760,-920),(280,880,-835),(-1160,445,80)),2,0,39⟩
/-- Rotation entry 1419 in the panel certificates modulo 83. -/
noncomputable def e83x1419 : Entry := ⟨((-760,920,355),(880,835,-280),(-445,80,-1160)),2,0,54⟩
/-- Rotation entry 1420 in the panel certificates modulo 83. -/
noncomputable def e83x1420 : Entry := ⟨((-500,-380,-1075),(-880,875,100),(725,800,-620)),2,0,84⟩
/-- Rotation entry 1421 in the panel certificates modulo 83. -/
noncomputable def e83x1421 : Entry := ⟨((-1185,-270,270),(-378,705,-954),(54,-990,-753)),0,2,2⟩
/-- Rotation entry 1422 in the panel certificates modulo 83. -/
noncomputable def e83x1422 : Entry := ⟨((-320,-605,1040),(1067,-640,-44),(-556,-880,-683)),2,2,83⟩
/-- Rotation entry 1423 in the panel certificates modulo 83. -/
noncomputable def e83x1423 : Entry := ⟨((225,-1050,-630),(1050,495,-450),(630,-450,975)),0,0,12⟩
/-- Rotation entry 1424 in the panel certificates modulo 83. -/
noncomputable def e83x1424 : Entry := ⟨((-927,-810,-186),(-786,945,-198),(-270,30,1215)),0,2,3⟩
/-- Rotation entry 1425 in the panel certificates modulo 83. -/
noncomputable def e83x1425 : Entry := ⟨((-830,913,-166),(415,166,-1162),(-830,-830,-415)),2,5,0⟩
/-- Rotation entry 1426 in the panel certificates modulo 83. -/
noncomputable def e83x1426 : Entry := ⟨((-1185,270,270),(-270,30,-1215),(-270,-1215,30)),0,0,4⟩
/-- Rotation entry 1427 in the panel certificates modulo 83. -/
noncomputable def e83x1427 : Entry := ⟨((-495,-450,-1050),(-1050,630,225),(-450,-975,630)),0,0,18⟩
/-- Rotation entry 1428 in the panel certificates modulo 83. -/
noncomputable def e83x1428 : Entry := ⟨((-450,-1050,495),(975,-630,-450),(630,225,1050)),0,0,21⟩
/-- Rotation entry 1429 in the panel certificates modulo 83. -/
noncomputable def e83x1429 : Entry := ⟨((-630,-225,1050),(-975,630,-450),(-450,-1050,-495)),0,0,22⟩
/-- Rotation entry 1430 in the panel certificates modulo 83. -/
noncomputable def e83x1430 : Entry := ⟨((-975,-450,630),(-630,1050,-225),(450,495,1050)),0,0,25⟩
/-- Rotation entry 1431 in the panel certificates modulo 83. -/
noncomputable def e83x1431 : Entry := ⟨((30,-1215,270),(270,270,1185),(-1215,30,270)),0,0,31⟩
/-- Rotation entry 1432 in the panel certificates modulo 83. -/
noncomputable def e83x1432 : Entry := ⟨((-30,-1215,270),(1215,30,270),(-270,270,1185)),0,0,34⟩
/-- Rotation entry 1433 in the panel certificates modulo 83. -/
noncomputable def e83x1433 : Entry := ⟨((-630,-945,510),(-705,810,630),(810,-30,945)),0,0,40⟩
/-- Rotation entry 1434 in the panel certificates modulo 83. -/
noncomputable def e83x1434 : Entry := ⟨((-510,-630,945),(630,705,810),(945,-810,-30)),0,0,41⟩
/-- Rotation entry 1435 in the panel certificates modulo 83. -/
noncomputable def e83x1435 : Entry := ⟨((-630,-810,705),(945,-30,810),(-510,945,630)),0,0,44⟩
/-- Rotation entry 1436 in the panel certificates modulo 83. -/
noncomputable def e83x1436 : Entry := ⟨((-30,-945,810),(945,510,630),(-810,630,705)),0,0,46⟩
/-- Rotation entry 1437 in the panel certificates modulo 83. -/
noncomputable def e83x1437 : Entry := ⟨((510,-630,-945),(630,-705,810),(-945,-810,30)),0,0,50⟩
/-- Rotation entry 1438 in the panel certificates modulo 83. -/
noncomputable def e83x1438 : Entry := ⟨((-705,630,810),(-630,510,-945),(-810,-945,30)),0,0,57⟩
/-- Rotation entry 1439 in the panel certificates modulo 83. -/
noncomputable def e83x1439 : Entry := ⟨((-705,-810,630),(630,-945,-510),(810,30,945)),0,0,59⟩
/-- Rotation entry 1440 in the panel certificates modulo 83. -/
noncomputable def e83x1440 : Entry := ⟨((-990,-705,-270),(-570,990,-495),(-495,270,1110)),0,0,71⟩
/-- Rotation entry 1441 in the panel certificates modulo 83. -/
noncomputable def e83x1441 : Entry := ⟨((-1110,-495,-270),(-270,990,-705),(495,-570,-990)),0,0,84⟩
/-- Rotation entry 1442 in the panel certificates modulo 83. -/
noncomputable def e83x1442 : Entry := ⟨((-1045,560,-380),(640,1045,-220),(-220,380,1165)),2,0,8⟩
/-- Rotation entry 1443 in the panel certificates modulo 83. -/
noncomputable def e83x1443 : Entry := ⟨((80,-235,-1220),(1195,-320,140),(-340,-1180,205)),2,0,12⟩
/-- Rotation entry 1444 in the panel certificates modulo 83. -/
noncomputable def e83x1444 : Entry := ⟨((80,-835,-920),(445,880,-760),(-1160,280,-355)),2,0,23⟩
/-- Rotation entry 1445 in the panel certificates modulo 83. -/
noncomputable def e83x1445 : Entry := ⟨((-880,35,880),(605,-880,640),(-640,-880,-605)),2,0,36⟩
/-- Rotation entry 1446 in the panel certificates modulo 83. -/
noncomputable def e83x1446 : Entry := ⟨((-835,-280,880),(920,-355,760),(80,1160,445)),2,0,49⟩
/-- Rotation entry 1447 in the panel certificates modulo 83. -/
noncomputable def e83x1447 : Entry := ⟨((-1085,520,320),(520,445,1040),(-320,-1040,605)),2,0,67⟩
/-- Rotation entry 1448 in the panel certificates modulo 83. -/
noncomputable def e83x1448 : Entry := ⟨((-1040,-320,605),(520,-1085,320),(445,520,1040)),2,0,72⟩
/-- Rotation entry 1449 in the panel certificates modulo 83. -/
noncomputable def e83x1449 : Entry := ⟨((-1220,220,-115),(40,-395,-1180),(245,1160,-380)),2,0,74⟩
/-- Rotation entry 1450 in the panel certificates modulo 83. -/
noncomputable def e83x1450 : Entry := ⟨((-1075,500,-380),(-100,-880,-875),(-620,-725,800)),2,0,77⟩
/-- Rotation entry 1451 in the panel certificates modulo 83. -/
noncomputable def e83x1451 : Entry := ⟨((-760,445,-880),(355,1160,280),(-920,80,835)),3,0,8⟩
/-- Rotation entry 1452 in the panel certificates modulo 83. -/
noncomputable def e83x1452 : Entry := ⟨((-205,-980,740),(-1060,520,395),(-620,-565,-920)),3,0,12⟩
/-- Rotation entry 1453 in the panel certificates modulo 83. -/
noncomputable def e83x1453 : Entry := ⟨((-880,760,-445),(-280,355,1160),(-835,-920,80)),3,0,13⟩
/-- Rotation entry 1454 in the panel certificates modulo 83. -/
noncomputable def e83x1454 : Entry := ⟨((-980,-205,-740),(-520,1060,395),(-565,-620,920)),3,0,20⟩
/-- Rotation entry 1455 in the panel certificates modulo 83. -/
noncomputable def e83x1455 : Entry := ⟨((-920,395,-740),(620,1060,-205),(565,-520,-980)),3,0,36⟩
/-- Rotation entry 1456 in the panel certificates modulo 83. -/
noncomputable def e83x1456 : Entry := ⟨((-880,-725,500),(875,-800,380),(-100,-620,-1075)),3,0,49⟩
/-- Rotation entry 1457 in the panel certificates modulo 83. -/
noncomputable def e83x1457 : Entry := ⟨((-245,-40,-1220),(-1160,395,220),(-380,-1180,115)),3,0,52⟩
/-- Rotation entry 1458 in the panel certificates modulo 83. -/
noncomputable def e83x1458 : Entry := ⟨((235,-1180,-320),(-80,-340,1195),(-1220,-205,-140)),3,0,54⟩
/-- Rotation entry 1459 in the panel certificates modulo 83. -/
noncomputable def e83x1459 : Entry := ⟨((-378,-954,705),(1185,-270,270),(-54,753,990)),0,1,3⟩
/-- Rotation entry 1460 in the panel certificates modulo 83. -/
noncomputable def e83x1460 : Entry := ⟨((-198,-1089,570),(639,402,990),(1050,-450,-495)),0,1,9⟩
/-- Rotation entry 1461 in the panel certificates modulo 83. -/
noncomputable def e83x1461 : Entry := ⟨((-1050,-225,-630),(666,-462,-945),(63,1134,-510)),0,1,13⟩
/-- Rotation entry 1462 in the panel certificates modulo 83. -/
noncomputable def e83x1462 : Entry := ⟨((-543,-774,-810),(-450,975,-630),(1026,18,-705)),0,1,15⟩
/-- Rotation entry 1463 in the panel certificates modulo 83. -/
noncomputable def e83x1463 : Entry := ⟨((-657,-126,-1050),(1050,-225,-630),(126,1218,-225)),0,1,20⟩
/-- Rotation entry 1464 in the panel certificates modulo 83. -/
noncomputable def e83x1464 : Entry := ⟨((-234,-1137,450),(975,-450,-630),(738,234,975)),0,1,23⟩
/-- Rotation entry 1465 in the panel certificates modulo 83. -/
noncomputable def e83x1465 : Entry := ⟨((-270,-1185,270),(954,-378,-705),(-753,-54,-990)),0,1,30⟩
/-- Rotation entry 1466 in the panel certificates modulo 83. -/
noncomputable def e83x1466 : Entry := ⟨((-1071,-378,-510),(-78,1071,-630),(630,-510,-945)),0,1,39⟩
/-- Rotation entry 1467 in the panel certificates modulo 83. -/
noncomputable def e83x1467 : Entry := ⟨((-945,-510,630),(462,-1134,-225),(-666,-63,-1050)),0,1,52⟩
/-- Rotation entry 1468 in the panel certificates modulo 83. -/
noncomputable def e83x1468 : Entry := ⟨((54,-378,-1185),(990,-705,270),(-753,-954,270)),0,1,64⟩
/-- Rotation entry 1469 in the panel certificates modulo 83. -/
noncomputable def e83x1469 : Entry := ⟨((495,-990,-570),(726,-207,990),(-882,-726,495)),0,1,66⟩
/-- Rotation entry 1470 in the panel certificates modulo 83. -/
noncomputable def e83x1470 : Entry := ⟨((-591,-738,810),(1062,-159,630),(270,-990,-705)),0,1,67⟩
/-- Rotation entry 1471 in the panel certificates modulo 83. -/
noncomputable def e83x1471 : Entry := ⟨((-495,-1110,270),(138,234,1215),(1134,-513,-30)),0,1,72⟩
/-- Rotation entry 1472 in the panel certificates modulo 83. -/
noncomputable def e83x1472 : Entry := ⟨((-639,198,1050),(402,-1089,450),(-990,-570,-495)),0,1,75⟩
/-- Rotation entry 1473 in the panel certificates modulo 83. -/
noncomputable def e83x1473 : Entry := ⟨((-990,-495,-570),(-726,882,495),(207,726,-990)),0,1,77⟩
/-- Rotation entry 1474 in the panel certificates modulo 83. -/
noncomputable def e83x1474 : Entry := ⟨((-954,753,270),(-378,-54,-1185),(-705,-990,270)),0,1,80⟩
/-- Rotation entry 1475 in the panel certificates modulo 83. -/
noncomputable def e83x1475 : Entry := ⟨((270,-30,-1215),(-495,1134,-138),(-1110,-513,-234)),0,5,3⟩
/-- Rotation entry 1476 in the panel certificates modulo 83. -/
noncomputable def e83x1476 : Entry := ⟨((-570,-1089,198),(-495,450,1050),(990,-402,639)),0,5,15⟩
/-- Rotation entry 1477 in the panel certificates modulo 83. -/
noncomputable def e83x1477 : Entry := ⟨((-510,63,1134),(-945,666,-462),(-630,-1050,-225)),0,5,23⟩
/-- Rotation entry 1478 in the panel certificates modulo 83. -/
noncomputable def e83x1478 : Entry := ⟨((-270,-1185,270),(990,-54,753),(-705,378,954)),0,5,30⟩
/-- Rotation entry 1479 in the panel certificates modulo 83. -/
noncomputable def e83x1479 : Entry := ⟨((-705,630,-810),(-270,-1062,-591),(-990,-159,738)),0,5,39⟩
/-- Rotation entry 1480 in the panel certificates modulo 83. -/
noncomputable def e83x1480 : Entry := ⟨((-1050,-198,-639),(450,-1089,-402),(495,570,-990)),0,5,62⟩
/-- Rotation entry 1481 in the panel certificates modulo 83. -/
noncomputable def e83x1481 : Entry := ⟨((-1050,-639,198),(450,-402,1089),(-495,990,570)),0,5,66⟩
/-- Rotation entry 1482 in the panel certificates modulo 83. -/
noncomputable def e83x1482 : Entry := ⟨((-450,-1089,-402),(1050,-198,-639),(495,-570,990)),0,5,67⟩
/-- Rotation entry 1483 in the panel certificates modulo 83. -/
noncomputable def e83x1483 : Entry := ⟨((-495,-1110,270),(1050,-558,-369),(450,81,1158)),0,5,72⟩
/-- Rotation entry 1484 in the panel certificates modulo 83. -/
noncomputable def e83x1484 : Entry := ⟨((-705,270,-990),(-810,591,738),(-630,-1062,159)),0,5,74⟩
/-- Rotation entry 1485 in the panel certificates modulo 83. -/
noncomputable def e83x1485 : Entry := ⟨((-630,-159,-1062),(810,738,-591),(-705,990,270)),0,5,75⟩
/-- Rotation entry 1486 in the panel certificates modulo 83. -/
noncomputable def e83x1486 : Entry := ⟨((270,-1110,495),(-30,-513,-1134),(-1215,-234,138)),0,5,77⟩
/-- Rotation entry 1487 in the panel certificates modulo 83. -/
noncomputable def e83x1487 : Entry := ⟨((30,-1134,513),(1215,138,234),(-270,495,1110)),0,5,80⟩
/-- Rotation entry 1488 in the panel certificates modulo 83. -/
noncomputable def e83x1488 : Entry := ⟨((-1185,378,54),(270,705,990),(-270,-954,753)),0,5,83⟩
/-- Rotation entry 1489 in the panel certificates modulo 83. -/
noncomputable def e83x1489 : Entry := ⟨((-437,-716,920),(884,437,760),(-760,920,355)),2,1,54⟩
/-- Rotation entry 1490 in the panel certificates modulo 83. -/
noncomputable def e83x1490 : Entry := ⟨((-676,107,-1040),(907,676,-520),(520,-1040,-445)),2,1,83⟩
/-- Rotation entry 1491 in the panel certificates modulo 83. -/
noncomputable def e83x1491 : Entry := ⟨((-35,-880,880),(1232,-149,-100),(-176,-868,-875)),3,1,2⟩
/-- Rotation entry 1492 in the panel certificates modulo 83. -/
noncomputable def e83x1492 : Entry := ⟨((-556,-683,-880),(320,-1040,605),(1067,-44,-640)),3,1,62⟩
/-- Rotation entry 1493 in the panel certificates modulo 83. -/
noncomputable def e83x1493 : Entry := ⟨((-448,-764,875),(-61,952,800),(1160,-245,380)),3,1,83⟩
/-- Rotation entry 1494 in the panel certificates modulo 83. -/
noncomputable def e83x1494 : Entry := ⟨((-1220,179,172),(220,380,1165),(115,1172,-404)),3,5,9⟩
/-- Rotation entry 1495 in the panel certificates modulo 83. -/
noncomputable def e83x1495 : Entry := ⟨((-415,830,-830),(1162,166,-415),(-166,-913,-830)),2,1,0⟩
/-- Rotation entry 1496 in the panel certificates modulo 83. -/
noncomputable def e83x1496 : Entry := ⟨((-450,630,-975),(-1050,225,630),(-495,-1050,-450)),0,0,20⟩
/-- Rotation entry 1497 in the panel certificates modulo 83. -/
noncomputable def e83x1497 : Entry := ⟨((-975,630,-450),(630,225,-1050),(450,1050,495)),0,0,22⟩
/-- Rotation entry 1498 in the panel certificates modulo 83. -/
noncomputable def e83x1498 : Entry := ⟨((-726,882,-495),(990,495,-570),(-207,-726,-990)),0,1,74⟩
/-- Rotation entry 1499 in the panel certificates modulo 83. -/
noncomputable def e83x1499 : Entry := ⟨((-640,1045,-220),(1045,560,-380),(-220,-380,-1165)),3,0,9⟩
/-- Rotation entry 1500 in the panel certificates modulo 83. -/
noncomputable def e83x1500 : Entry := ⟨((565,-520,-980),(620,1060,-205),(-920,395,-740)),3,0,36⟩
/-- Rotation entry 1501 in the panel certificates modulo 83. -/
noncomputable def e83x1501 : Entry := ⟨((-760,355,920),(880,-280,835),(-445,-1160,80)),3,0,41⟩
/-- Rotation entry 1502 in the panel certificates modulo 83. -/
noncomputable def e83x1502 : Entry := ⟨((-500,-1075,-380),(-880,100,875),(725,-620,800)),3,0,66⟩
/-- Rotation entry 1503 in the panel certificates modulo 83. -/
noncomputable def e83x1503 : Entry := ⟨((-1185,270,-270),(-378,-954,705),(54,-753,-990)),0,1,3⟩
/-- Rotation entry 1504 in the panel certificates modulo 83. -/
noncomputable def e83x1504 : Entry := ⟨((-927,-186,-810),(-786,-198,945),(-270,1215,30)),0,1,2⟩
/-- Rotation entry 1505 in the panel certificates modulo 83. -/
noncomputable def e83x1505 : Entry := ⟨((270,-1215,30),(1185,270,270),(-270,-30,1215)),0,0,1⟩
/-- Rotation entry 1506 in the panel certificates modulo 83. -/
noncomputable def e83x1506 : Entry := ⟨((-520,320,-1085),(1040,605,-320),(445,-1040,-520)),2,0,64⟩
/-- Rotation entry 1507 in the panel certificates modulo 83. -/
noncomputable def e83x1507 : Entry := ⟨((140,-280,-1205),(755,980,-140),(-980,715,-280)),2,0,66⟩
/-- Rotation entry 1508 in the panel certificates modulo 83. -/
noncomputable def e83x1508 : Entry := ⟨((40,-395,-1180),(-1220,220,-115),(-245,-1160,380)),2,0,74⟩
/-- Rotation entry 1509 in the panel certificates modulo 83. -/
noncomputable def e83x1509 : Entry := ⟨((-1205,-280,-140),(140,-980,755),(-280,715,980)),3,0,64⟩
/-- Rotation entry 1510 in the panel certificates modulo 83. -/
noncomputable def e83x1510 : Entry := ⟨((-520,-320,1085),(445,1040,520),(-1040,605,-320)),3,0,65⟩
/-- Rotation entry 1511 in the panel certificates modulo 83. -/
noncomputable def e83x1511 : Entry := ⟨((270,-1215,-30),(927,186,810),(786,198,-945)),0,1,2⟩
/-- Rotation entry 1512 in the panel certificates modulo 83. -/
noncomputable def e83x1512 : Entry := ⟨((-639,-402,-990),(-1050,450,495),(198,1089,-570)),0,1,9⟩
/-- Rotation entry 1513 in the panel certificates modulo 83. -/
noncomputable def e83x1513 : Entry := ⟨((-495,990,-570),(726,-207,-990),(-882,-726,-495)),0,1,83⟩
/-- Rotation entry 1514 in the panel certificates modulo 83. -/
noncomputable def e83x1514 : Entry := ⟨((0,-996,747),(1245,0,0),(0,747,996)),0,5,0⟩
/-- Rotation entry 1515 in the panel certificates modulo 83. -/
noncomputable def e83x1515 : Entry := ⟨((-830,-415,-830),(-913,166,830),(166,-1162,415)),3,1,0⟩
/-- Rotation entry 1516 in the panel certificates modulo 83. -/
noncomputable def e83x1516 : Entry := ⟨((747,996,0),(0,0,-1245),(-996,747,0)),0,1,0⟩
/-- Rotation entry 1517 in the panel certificates modulo 83. -/
noncomputable def e83x1517 : Entry := ⟨((747,0,996),(0,-1245,0),(-996,0,747)),0,2,0⟩
/-- Rotation entry 1518 in the panel certificates modulo 83. -/
noncomputable def e83x1518 : Entry := ⟨((996,0,747),(747,0,-996),(0,-1245,0)),0,3,0⟩
/-- Rotation entry 1519 in the panel certificates modulo 83. -/
noncomputable def e83x1519 : Entry := ⟨((-747,996,0),(0,0,-1245),(996,747,0)),0,4,0⟩
/-- Rotation entry 1520 in the panel certificates modulo 83. -/
noncomputable def e83x1520 : Entry := ⟨((415,-166,1162),(830,-830,-415),(830,913,-166)),3,5,0⟩
/-- Rotation entry 1521 in the panel certificates modulo 83. -/
noncomputable def e83x1521 : Entry := ⟨((830,166,913),(415,-1162,-166),(830,415,-830)),4,5,0⟩
/-- Rotation entry 1522 in the panel certificates modulo 83. -/
noncomputable def e83x1522 : Entry := ⟨((630,450,975),(-225,-1050,630),(-1050,495,450)),0,0,6⟩
/-- Rotation entry 1523 in the panel certificates modulo 83. -/
noncomputable def e83x1523 : Entry := ⟨((-630,975,450),(225,630,-1050),(1050,450,495)),0,0,8⟩
/-- Rotation entry 1524 in the panel certificates modulo 83. -/
noncomputable def e83x1524 : Entry := ⟨((630,975,450),(-225,630,-1050),(-1050,450,495)),0,0,9⟩
/-- Rotation entry 1525 in the panel certificates modulo 83. -/
noncomputable def e83x1525 : Entry := ⟨((1050,495,450),(630,-450,-975),(225,-1050,630)),0,0,11⟩
/-- Rotation entry 1526 in the panel certificates modulo 83. -/
noncomputable def e83x1526 : Entry := ⟨((1050,495,-450),(225,-1050,-630),(-630,450,-975)),0,0,12⟩
/-- Rotation entry 1527 in the panel certificates modulo 83. -/
noncomputable def e83x1527 : Entry := ⟨((1050,225,630),(495,-1050,-450),(-450,-630,975)),0,0,13⟩
/-- Rotation entry 1528 in the panel certificates modulo 83. -/
noncomputable def e83x1528 : Entry := ⟨((-495,1050,-450),(-1050,-225,630),(450,630,975)),0,0,14⟩
/-- Rotation entry 1529 in the panel certificates modulo 83. -/
noncomputable def e83x1529 : Entry := ⟨((1050,630,225),(495,-450,-1050),(-450,975,-630)),0,0,15⟩
/-- Rotation entry 1530 in the panel certificates modulo 83. -/
noncomputable def e83x1530 : Entry := ⟨((495,-450,1050),(1050,630,-225),(-450,975,630)),0,0,16⟩
/-- Rotation entry 1531 in the panel certificates modulo 83. -/
noncomputable def e83x1531 : Entry := ⟨((-495,-450,1050),(-1050,630,-225),(450,975,630)),0,0,17⟩
/-- Rotation entry 1532 in the panel certificates modulo 83. -/
noncomputable def e83x1532 : Entry := ⟨((-1050,630,225),(-450,-975,630),(495,450,1050)),0,0,18⟩
/-- Rotation entry 1533 in the panel certificates modulo 83. -/
noncomputable def e83x1533 : Entry := ⟨((495,1050,-450),(1050,-225,630),(-450,630,975)),0,0,19⟩
/-- Rotation entry 1534 in the panel certificates modulo 83. -/
noncomputable def e83x1534 : Entry := ⟨((-1050,225,630),(-450,630,-975),(495,1050,450)),0,0,20⟩
/-- Rotation entry 1535 in the panel certificates modulo 83. -/
noncomputable def e83x1535 : Entry := ⟨((-450,1050,-495),(-630,225,1050),(975,630,450)),0,0,28⟩
/-- Rotation entry 1536 in the panel certificates modulo 83. -/
noncomputable def e83x1536 : Entry := ⟨((270,1185,270),(30,270,-1215),(1215,-270,-30)),0,0,29⟩
/-- Rotation entry 1537 in the panel certificates modulo 83. -/
noncomputable def e83x1537 : Entry := ⟨((270,1185,-270),(1215,-270,30),(30,270,1215)),0,0,30⟩
/-- Rotation entry 1538 in the panel certificates modulo 83. -/
noncomputable def e83x1538 : Entry := ⟨((270,270,1185),(30,-1215,270),(1215,-30,-270)),0,0,31⟩
/-- Rotation entry 1539 in the panel certificates modulo 83. -/
noncomputable def e83x1539 : Entry := ⟨((-270,-270,1185),(-1215,30,-270),(-30,1215,270)),0,0,32⟩
/-- Rotation entry 1540 in the panel certificates modulo 83. -/
noncomputable def e83x1540 : Entry := ⟨((-270,1185,-270),(-1215,-270,30),(-30,270,1215)),0,0,35⟩
/-- Rotation entry 1541 in the panel certificates modulo 83. -/
noncomputable def e83x1541 : Entry := ⟨((810,945,30),(630,-510,-945),(-705,630,-810)),0,0,39⟩
/-- Rotation entry 1542 in the panel certificates modulo 83. -/
noncomputable def e83x1542 : Entry := ⟨((630,705,810),(945,-810,-30),(510,630,-945)),0,0,41⟩
/-- Rotation entry 1543 in the panel certificates modulo 83. -/
noncomputable def e83x1543 : Entry := ⟨((945,630,-510),(30,-810,-945),(-810,705,-630)),0,0,47⟩
/-- Rotation entry 1544 in the panel certificates modulo 83. -/
noncomputable def e83x1544 : Entry := ⟨((-630,705,810),(-945,-810,-30),(-510,630,-945)),0,0,48⟩
/-- Rotation entry 1545 in the panel certificates modulo 83. -/
noncomputable def e83x1545 : Entry := ⟨((-630,810,705),(-945,-30,-810),(-510,-945,630)),0,0,51⟩
/-- Rotation entry 1546 in the panel certificates modulo 83. -/
noncomputable def e83x1546 : Entry := ⟨((30,945,810),(810,-630,705),(-945,-510,630)),0,0,52⟩
/-- Rotation entry 1547 in the panel certificates modulo 83. -/
noncomputable def e83x1547 : Entry := ⟨((-30,945,810),(-810,-630,705),(945,-510,630)),0,0,53⟩
/-- Rotation entry 1548 in the panel certificates modulo 83. -/
noncomputable def e83x1548 : Entry := ⟨((630,810,705),(945,-30,-810),(510,-945,630)),0,0,54⟩
/-- Rotation entry 1549 in the panel certificates modulo 83. -/
noncomputable def e83x1549 : Entry := ⟨((630,-510,945),(-810,-945,30),(-705,630,810)),0,0,57⟩
/-- Rotation entry 1550 in the panel certificates modulo 83. -/
noncomputable def e83x1550 : Entry := ⟨((810,30,945),(630,-945,-510),(-705,-810,630)),0,0,59⟩
/-- Rotation entry 1551 in the panel certificates modulo 83. -/
noncomputable def e83x1551 : Entry := ⟨((495,570,-990),(1110,-495,270),(270,990,705)),0,0,62⟩
/-- Rotation entry 1552 in the panel certificates modulo 83. -/
noncomputable def e83x1552 : Entry := ⟨((495,990,570),(-1110,270,495),(-270,705,-990)),0,0,63⟩
/-- Rotation entry 1553 in the panel certificates modulo 83. -/
noncomputable def e83x1553 : Entry := ⟨((570,990,495),(-495,-270,1110),(-990,705,-270)),0,0,64⟩
/-- Rotation entry 1554 in the panel certificates modulo 83. -/
noncomputable def e83x1554 : Entry := ⟨((495,-270,1110),(570,-990,-495),(-990,-705,270)),0,0,65⟩
/-- Rotation entry 1555 in the panel certificates modulo 83. -/
noncomputable def e83x1555 : Entry := ⟨((1110,495,-270),(270,-990,-705),(495,-570,990)),0,0,67⟩
/-- Rotation entry 1556 in the panel certificates modulo 83. -/
noncomputable def e83x1556 : Entry := ⟨((-495,1110,-270),(-570,-495,-990),(990,270,-705)),0,0,69⟩
/-- Rotation entry 1557 in the panel certificates modulo 83. -/
noncomputable def e83x1557 : Entry := ⟨((570,990,-495),(990,-705,-270),(-495,-270,-1110)),0,0,70⟩
/-- Rotation entry 1558 in the panel certificates modulo 83. -/
noncomputable def e83x1558 : Entry := ⟨((495,1110,-270),(570,-495,-990),(-990,270,-705)),0,0,72⟩
/-- Rotation entry 1559 in the panel certificates modulo 83. -/
noncomputable def e83x1559 : Entry := ⟨((270,495,1110),(-705,990,-270),(990,570,-495)),0,0,73⟩
/-- Rotation entry 1560 in the panel certificates modulo 83. -/
noncomputable def e83x1560 : Entry := ⟨((-270,-495,1110),(705,-990,-270),(990,570,495)),0,0,75⟩
/-- Rotation entry 1561 in the panel certificates modulo 83. -/
noncomputable def e83x1561 : Entry := ⟨((705,270,990),(-990,495,570),(270,1110,-495)),0,0,76⟩
/-- Rotation entry 1562 in the panel certificates modulo 83. -/
noncomputable def e83x1562 : Entry := ⟨((-270,1110,-495),(705,-270,-990),(990,495,570)),0,0,77⟩
/-- Rotation entry 1563 in the panel certificates modulo 83. -/
noncomputable def e83x1563 : Entry := ⟨((705,270,-990),(990,-495,570),(270,1110,495)),0,0,79⟩
/-- Rotation entry 1564 in the panel certificates modulo 83. -/
noncomputable def e83x1564 : Entry := ⟨((495,570,990),(-1110,495,270),(-270,-990,705)),0,0,81⟩
/-- Rotation entry 1565 in the panel certificates modulo 83. -/
noncomputable def e83x1565 : Entry := ⟨((1110,-270,495),(270,-705,-990),(495,990,-570)),0,0,82⟩
/-- Rotation entry 1566 in the panel certificates modulo 83. -/
noncomputable def e83x1566 : Entry := ⟨((-270,990,-705),(-1110,-495,-270),(-495,570,990)),0,0,84⟩
/-- Rotation entry 1567 in the panel certificates modulo 83. -/
noncomputable def e83x1567 : Entry := ⟨((880,-605,640),(880,640,-605),(-35,880,880)),1,0,4⟩
/-- Rotation entry 1568 in the panel certificates modulo 83. -/
noncomputable def e83x1568 : Entry := ⟨((920,80,-835),(355,-1160,280),(760,445,880)),1,0,10⟩
/-- Rotation entry 1569 in the panel certificates modulo 83. -/
noncomputable def e83x1569 : Entry := ⟨((-560,1045,-380),(-380,220,1165),(1045,640,220)),1,0,21⟩
/-- Rotation entry 1570 in the panel certificates modulo 83. -/
noncomputable def e83x1570 : Entry := ⟨((-380,1165,220),(-560,-380,1045),(-1045,-220,-640)),1,0,23⟩
/-- Rotation entry 1571 in the panel certificates modulo 83. -/
noncomputable def e83x1571 : Entry := ⟨((245,-40,1220),(-1160,-395,220),(-380,1180,115)),1,0,43⟩
/-- Rotation entry 1572 in the panel certificates modulo 83. -/
noncomputable def e83x1572 : Entry := ⟨((1195,340,-80),(-140,205,-1220),(-320,1180,235)),1,0,58⟩
/-- Rotation entry 1573 in the panel certificates modulo 83. -/
noncomputable def e83x1573 : Entry := ⟨((1040,320,605),(-445,-520,1040),(520,-1085,-320)),1,0,61⟩
/-- Rotation entry 1574 in the panel certificates modulo 83. -/
noncomputable def e83x1574 : Entry := ⟨((1205,140,-280),(-280,980,-715),(140,755,980)),1,0,68⟩
/-- Rotation entry 1575 in the panel certificates modulo 83. -/
noncomputable def e83x1575 : Entry := ⟨((1205,-280,140),(-280,-715,980),(140,980,755)),1,0,71⟩
/-- Rotation entry 1576 in the panel certificates modulo 83. -/
noncomputable def e83x1576 : Entry := ⟨((755,980,140),(980,-715,-280),(140,-280,1205)),1,0,83⟩
/-- Rotation entry 1577 in the panel certificates modulo 83. -/
noncomputable def e83x1577 : Entry := ⟨((-205,740,-980),(-1060,395,520),(620,920,565)),2,0,10⟩
/-- Rotation entry 1578 in the panel certificates modulo 83. -/
noncomputable def e83x1578 : Entry := ⟨((-140,1195,320),(205,340,-1180),(-1220,-80,-235)),2,0,21⟩
/-- Rotation entry 1579 in the panel certificates modulo 83. -/
noncomputable def e83x1579 : Entry := ⟨((445,880,-760),(80,-835,-920),(1160,-280,355)),2,0,23⟩
/-- Rotation entry 1580 in the panel certificates modulo 83. -/
noncomputable def e83x1580 : Entry := ⟨((140,320,1195),(-205,-1180,340),(1220,-235,-80)),2,0,26⟩
/-- Rotation entry 1581 in the panel certificates modulo 83. -/
noncomputable def e83x1581 : Entry := ⟨((800,725,-620),(-380,-500,-1075),(-875,880,-100)),2,0,61⟩
/-- Rotation entry 1582 in the panel certificates modulo 83. -/
noncomputable def e83x1582 : Entry := ⟨((755,980,-140),(140,-280,-1205),(980,-715,280)),2,0,66⟩
/-- Rotation entry 1583 in the panel certificates modulo 83. -/
noncomputable def e83x1583 : Entry := ⟨((800,620,-725),(875,-100,880),(-380,1075,500)),2,0,71⟩
/-- Rotation entry 1584 in the panel certificates modulo 83. -/
noncomputable def e83x1584 : Entry := ⟨((1220,-220,115),(245,1160,-380),(-40,395,1180)),2,0,74⟩
/-- Rotation entry 1585 in the panel certificates modulo 83. -/
noncomputable def e83x1585 : Entry := ⟨((495,1134,-138),(-270,-30,-1215),(-1110,513,234)),0,5,2⟩
/-- Rotation entry 1586 in the panel certificates modulo 83. -/
noncomputable def e83x1586 : Entry := ⟨((-495,1134,-138),(270,-30,-1215),(1110,513,234)),0,5,3⟩
/-- Rotation entry 1587 in the panel certificates modulo 83. -/
noncomputable def e83x1587 : Entry := ⟨((-630,975,-450),(-450,234,1137),(975,738,234)),0,5,7⟩
/-- Rotation entry 1588 in the panel certificates modulo 83. -/
noncomputable def e83x1588 : Entry := ⟨((-630,1050,225),(-945,-666,462),(510,63,1134)),0,5,26⟩
/-- Rotation entry 1589 in the panel certificates modulo 83. -/
noncomputable def e83x1589 : Entry := ⟨((-630,-78,1071),(945,-630,510),(510,1071,378)),0,5,42⟩
/-- Rotation entry 1590 in the panel certificates modulo 83. -/
noncomputable def e83x1590 : Entry := ⟨((-225,-462,1134),(-1050,666,63),(630,945,510)),0,5,58⟩
/-- Rotation entry 1591 in the panel certificates modulo 83. -/
noncomputable def e83x1591 : Entry := ⟨((-495,990,570),(-450,402,-1089),(1050,639,-198)),0,5,66⟩
/-- Rotation entry 1592 in the panel certificates modulo 83. -/
noncomputable def e83x1592 : Entry := ⟨((495,882,726),(-990,726,-207),(-570,-495,990)),0,5,68⟩
/-- Rotation entry 1593 in the panel certificates modulo 83. -/
noncomputable def e83x1593 : Entry := ⟨((705,-270,990),(-630,-1062,159),(810,-591,-738)),0,5,74⟩
/-- Rotation entry 1594 in the panel certificates modulo 83. -/
noncomputable def e83x1594 : Entry := ⟨((-630,159,1062),(-810,738,-591),(705,990,270)),0,5,78⟩
/-- Rotation entry 1595 in the panel certificates modulo 83. -/
noncomputable def e83x1595 : Entry := ⟨((1215,138,234),(30,-1134,513),(270,-495,-1110)),0,5,80⟩
/-- Rotation entry 1596 in the panel certificates modulo 83. -/
noncomputable def e83x1596 : Entry := ⟨((-747,0,996),(0,-1245,0),(996,0,747)),0,3,0⟩
/-- Rotation entry 1597 in the panel certificates modulo 83. -/
noncomputable def e83x1597 : Entry := ⟨((-415,-166,1162),(-830,-830,-415),(-830,913,-166)),2,5,0⟩
/-- Rotation entry 1598 in the panel certificates modulo 83. -/
noncomputable def e83x1598 : Entry := ⟨((415,1162,-166),(830,-415,-830),(830,-166,913)),2,6,0⟩
/-- Rotation entry 1599 in the panel certificates modulo 83. -/
noncomputable def e83x1599 : Entry := ⟨((-415,1162,-166),(-830,-415,-830),(-830,-166,913)),3,6,0⟩
/-- Rotation entry 1600 in the panel certificates modulo 83. -/
noncomputable def e83x1600 : Entry := ⟨((830,913,166),(415,-166,-1162),(830,-830,415)),4,6,0⟩
/-- Rotation entry 1601 in the panel certificates modulo 83. -/
noncomputable def e83x1601 : Entry := ⟨((1050,-450,495),(225,-630,-1050),(-630,-975,450)),0,0,10⟩
/-- Rotation entry 1602 in the panel certificates modulo 83. -/
noncomputable def e83x1602 : Entry := ⟨((-450,-495,1050),(-630,1050,225),(975,450,630)),0,0,26⟩
/-- Rotation entry 1603 in the panel certificates modulo 83. -/
noncomputable def e83x1603 : Entry := ⟨((945,-510,630),(30,-945,-810),(-810,-630,705)),0,0,53⟩
/-- Rotation entry 1604 in the panel certificates modulo 83. -/
noncomputable def e83x1604 : Entry := ⟨((705,990,270),(-990,570,495),(270,-495,1110)),0,0,78⟩
/-- Rotation entry 1605 in the panel certificates modulo 83. -/
noncomputable def e83x1605 : Entry := ⟨((270,1110,495),(-705,-270,990),(990,-495,570)),0,0,79⟩
/-- Rotation entry 1606 in the panel certificates modulo 83. -/
noncomputable def e83x1606 : Entry := ⟨((495,-990,570),(1110,270,-495),(270,705,990)),0,0,83⟩
/-- Rotation entry 1607 in the panel certificates modulo 83. -/
noncomputable def e83x1607 : Entry := ⟨((-140,1195,-320),(-205,-340,-1180),(1220,80,-235)),1,0,22⟩
/-- Rotation entry 1608 in the panel certificates modulo 83. -/
noncomputable def e83x1608 : Entry := ⟨((-560,-380,1045),(-380,1165,220),(1045,220,640)),1,0,23⟩
/-- Rotation entry 1609 in the panel certificates modulo 83. -/
noncomputable def e83x1609 : Entry := ⟨((-140,-320,1195),(-205,-1180,-340),(1220,-235,80)),1,0,25⟩
/-- Rotation entry 1610 in the panel certificates modulo 83. -/
noncomputable def e83x1610 : Entry := ⟨((1195,-80,340),(-140,-1220,205),(-320,235,1180)),1,0,38⟩
/-- Rotation entry 1611 in the panel certificates modulo 83. -/
noncomputable def e83x1611 : Entry := ⟨((1040,605,320),(-445,1040,-520),(520,-320,-1085)),1,0,70⟩
/-- Rotation entry 1612 in the panel certificates modulo 83. -/
noncomputable def e83x1612 : Entry := ⟨((945,-630,510),(-510,-1071,-378),(-630,-78,1071)),0,5,42⟩
/-- Rotation entry 1613 in the panel certificates modulo 83. -/
noncomputable def e83x1613 : Entry := ⟨((-495,-138,1134),(270,-1215,-30),(1110,234,513)),0,6,2⟩
/-- Rotation entry 1614 in the panel certificates modulo 83. -/
noncomputable def e83x1614 : Entry := ⟨((495,-138,1134),(-270,-1215,-30),(-1110,234,513)),0,6,3⟩
/-- Rotation entry 1615 in the panel certificates modulo 83. -/
noncomputable def e83x1615 : Entry := ⟨((1215,186,-198),(-30,-810,-945),(-270,927,-786)),0,6,42⟩
/-- Rotation entry 1616 in the panel certificates modulo 83. -/
noncomputable def e83x1616 : Entry := ⟨((1215,234,138),(30,513,-1134),(270,-1110,-495)),0,6,74⟩
/-- Rotation entry 1617 in the panel certificates modulo 83. -/
noncomputable def e83x1617 : Entry := ⟨((705,990,-270),(-630,159,-1062),(810,-738,-591)),0,6,80⟩
/-- Rotation entry 1618 in the panel certificates modulo 83. -/
noncomputable def e83x1618 : Entry := ⟨((-495,570,990),(-450,-1089,402),(1050,-198,639)),0,6,84⟩
/-- Rotation entry 1619 in the panel certificates modulo 83. -/
noncomputable def e83x1619 : Entry := ⟨((270,-495,1110),(-705,-990,-270),(-990,570,495)),0,0,78⟩
/-- Rotation entry 1620 in the panel certificates modulo 83. -/
noncomputable def e83x1620 : Entry := ⟨((220,-380,1165),(-640,-1045,-220),(-1045,560,380)),1,0,7⟩
/-- Rotation entry 1621 in the panel certificates modulo 83. -/
noncomputable def e83x1621 : Entry := ⟨((395,-520,1060),(-740,-980,-205),(920,-565,-620)),2,0,25⟩
/-- Rotation entry 1622 in the panel certificates modulo 83. -/
noncomputable def e83x1622 : Entry := ⟨((115,220,1220),(1180,-395,-40),(-380,-1160,245)),2,0,68⟩
/-- Rotation entry 1623 in the panel certificates modulo 83. -/
noncomputable def e83x1623 : Entry := ⟨((495,-726,882),(990,-207,-726),(570,990,495)),0,5,64⟩
/-- Rotation entry 1624 in the panel certificates modulo 83. -/
noncomputable def e83x1624 : Entry := ⟨((-810,945,30),(-630,-510,-945),(705,630,-810)),0,0,38⟩
/-- Rotation entry 1625 in the panel certificates modulo 83. -/
noncomputable def e83x1625 : Entry := ⟨((30,810,945),(810,705,-630),(-945,630,-510)),0,0,42⟩
/-- Rotation entry 1626 in the panel certificates modulo 83. -/
noncomputable def e83x1626 : Entry := ⟨((-810,30,945),(-630,-945,-510),(705,-810,630)),0,0,58⟩
/-- Rotation entry 1627 in the panel certificates modulo 83. -/
noncomputable def e83x1627 : Entry := ⟨((-495,-270,1110),(-570,-990,-495),(990,-705,270)),0,0,64⟩
/-- Rotation entry 1628 in the panel certificates modulo 83. -/
noncomputable def e83x1628 : Entry := ⟨((-270,-705,990),(-1110,-270,-495),(-495,990,570)),0,0,66⟩
/-- Rotation entry 1629 in the panel certificates modulo 83. -/
noncomputable def e83x1629 : Entry := ⟨((320,605,1040),(1085,320,-520),(520,-1040,445)),1,0,66⟩
/-- Rotation entry 1630 in the panel certificates modulo 83. -/
noncomputable def e83x1630 : Entry := ⟨((605,1040,320),(-1040,445,520),(-320,520,-1085)),1,0,73⟩
/-- Rotation entry 1631 in the panel certificates modulo 83. -/
noncomputable def e83x1631 : Entry := ⟨((630,975,-450),(975,-738,-234),(-450,-234,-1137)),0,5,10⟩
/-- Rotation entry 1632 in the panel certificates modulo 83. -/
noncomputable def e83x1632 : Entry := ⟨((605,320,1040),(-1040,520,445),(-320,-1085,520)),1,0,79⟩
/-- Rotation entry 1633 in the panel certificates modulo 83. -/
noncomputable def e83x1633 : Entry := ⟨((830,830,-415),(913,-830,166),(166,415,1162)),1,3,0⟩
/-- Rotation entry 1634 in the panel certificates modulo 83. -/
noncomputable def e83x1634 : Entry := ⟨((-830,415,-830),(-830,166,913),(415,1162,166)),1,5,0⟩
/-- Rotation entry 1635 in the panel certificates modulo 83. -/
noncomputable def e83x1635 : Entry := ⟨((913,830,166),(830,-830,-415),(166,-415,1162)),3,3,0⟩
/-- Rotation entry 1636 in the panel certificates modulo 83. -/
noncomputable def e83x1636 : Entry := ⟨((830,415,-830),(830,166,913),(-415,1162,166)),4,5,0⟩
/-- Rotation entry 1637 in the panel certificates modulo 83. -/
noncomputable def e83x1637 : Entry := ⟨((-450,975,630),(-495,450,-1050),(1050,630,-225)),0,0,16⟩
/-- Rotation entry 1638 in the panel certificates modulo 83. -/
noncomputable def e83x1638 : Entry := ⟨((-1050,630,225),(-495,-450,-1050),(450,975,-630)),0,0,18⟩
/-- Rotation entry 1639 in the panel certificates modulo 83. -/
noncomputable def e83x1639 : Entry := ⟨((-270,1185,270),(-30,270,-1215),(-1215,-270,-30)),0,0,36⟩
/-- Rotation entry 1640 in the panel certificates modulo 83. -/
noncomputable def e83x1640 : Entry := ⟨((630,810,-705),(510,-945,-630),(945,-30,810)),0,0,44⟩
/-- Rotation entry 1641 in the panel certificates modulo 83. -/
noncomputable def e83x1641 : Entry := ⟨((990,-270,-705),(570,-495,990),(495,1110,270)),0,0,61⟩
/-- Rotation entry 1642 in the panel certificates modulo 83. -/
noncomputable def e83x1642 : Entry := ⟨((-570,990,495),(495,-270,1110),(990,705,-270)),0,0,65⟩
/-- Rotation entry 1643 in the panel certificates modulo 83. -/
noncomputable def e83x1643 : Entry := ⟨((990,570,-495),(705,-990,270),(-270,-495,-1110)),0,0,73⟩
/-- Rotation entry 1644 in the panel certificates modulo 83. -/
noncomputable def e83x1644 : Entry := ⟨((-270,1110,495),(705,-270,990),(-990,-495,570)),0,0,74⟩
/-- Rotation entry 1645 in the panel certificates modulo 83. -/
noncomputable def e83x1645 : Entry := ⟨((990,495,570),(-705,270,990),(270,-1110,495)),0,0,77⟩
/-- Rotation entry 1646 in the panel certificates modulo 83. -/
noncomputable def e83x1646 : Entry := ⟨((-355,1160,280),(760,445,-880),(-920,-80,-835)),2,0,9⟩
/-- Rotation entry 1647 in the panel certificates modulo 83. -/
noncomputable def e83x1647 : Entry := ⟨((620,-205,1060),(565,-980,-520),(920,740,-395)),2,0,34⟩
/-- Rotation entry 1648 in the panel certificates modulo 83. -/
noncomputable def e83x1648 : Entry := ⟨((380,875,-800),(-1075,-100,-620),(500,-880,-725)),2,0,45⟩
/-- Rotation entry 1649 in the panel certificates modulo 83. -/
noncomputable def e83x1649 : Entry := ⟨((-700,1000,-245),(-755,-700,-700),(-700,-245,1000)),4,0,4⟩
/-- Rotation entry 1650 in the panel certificates modulo 83. -/
noncomputable def e83x1650 : Entry := ⟨((355,1160,-280),(-920,80,-835),(760,-445,-880)),4,0,7⟩
/-- Rotation entry 1651 in the panel certificates modulo 83. -/
noncomputable def e83x1651 : Entry := ⟨((-340,205,1180),(80,-1220,235),(1195,140,320)),4,0,9⟩
/-- Rotation entry 1652 in the panel certificates modulo 83. -/
noncomputable def e83x1652 : Entry := ⟨((-880,445,760),(-280,-1160,355),(835,80,920)),4,0,17⟩
/-- Rotation entry 1653 in the panel certificates modulo 83. -/
noncomputable def e83x1653 : Entry := ⟨((-700,700,-755),(-1000,-245,700),(245,1000,700)),4,0,34⟩
/-- Rotation entry 1654 in the panel certificates modulo 83. -/
noncomputable def e83x1654 : Entry := ⟨((920,355,760),(80,-1160,445),(-835,280,880)),4,0,42⟩
/-- Rotation entry 1655 in the panel certificates modulo 83. -/
noncomputable def e83x1655 : Entry := ⟨((445,80,1160),(880,-835,-280),(760,920,-355)),4,0,45⟩
/-- Rotation entry 1656 in the panel certificates modulo 83. -/
noncomputable def e83x1656 : Entry := ⟨((1160,220,-395),(-380,-115,-1180),(-245,1220,-40)),4,0,49⟩
/-- Rotation entry 1657 in the panel certificates modulo 83. -/
noncomputable def e83x1657 : Entry := ⟨((-115,1180,-380),(-220,-395,-1160),(1220,40,-245)),4,0,57⟩
/-- Rotation entry 1658 in the panel certificates modulo 83. -/
noncomputable def e83x1658 : Entry := ⟨((-280,880,835),(-355,760,-920),(-1160,-445,80)),4,0,60⟩
/-- Rotation entry 1659 in the panel certificates modulo 83. -/
noncomputable def e83x1659 : Entry := ⟨((445,-520,1040),(-1040,320,605),(520,1085,320)),4,0,68⟩
/-- Rotation entry 1660 in the panel certificates modulo 83. -/
noncomputable def e83x1660 : Entry := ⟨((445,1040,-520),(-1040,605,320),(520,320,1085)),4,0,71⟩
/-- Rotation entry 1661 in the panel certificates modulo 83. -/
noncomputable def e83x1661 : Entry := ⟨((-40,1180,-395),(245,-380,-1160),(1220,115,220)),4,0,78⟩
/-- Rotation entry 1662 in the panel certificates modulo 83. -/
noncomputable def e83x1662 : Entry := ⟨((880,-100,875),(725,-620,-800),(500,1075,-380)),4,0,83⟩
/-- Rotation entry 1663 in the panel certificates modulo 83. -/
noncomputable def e83x1663 : Entry := ⟨((-927,810,186),(-270,-30,-1215),(786,945,-198)),0,3,2⟩
/-- Rotation entry 1664 in the panel certificates modulo 83. -/
noncomputable def e83x1664 : Entry := ⟨((225,630,1050),(-462,-945,666),(1134,-510,63)),0,3,7⟩
/-- Rotation entry 1665 in the panel certificates modulo 83. -/
noncomputable def e83x1665 : Entry := ⟨((-126,225,1218),(1050,-630,225),(657,1050,-126)),0,3,17⟩
/-- Rotation entry 1666 in the panel certificates modulo 83. -/
noncomputable def e83x1666 : Entry := ⟨((-975,630,450),(18,-705,1026),(774,810,543)),0,3,21⟩
/-- Rotation entry 1667 in the panel certificates modulo 83. -/
noncomputable def e83x1667 : Entry := ⟨((810,705,-630),(738,-990,-159),(591,270,1062)),0,3,42⟩
/-- Rotation entry 1668 in the panel certificates modulo 83. -/
noncomputable def e83x1668 : Entry := ⟨((81,810,942),(-1242,30,81),(30,-945,810)),0,3,43⟩
/-- Rotation entry 1669 in the panel certificates modulo 83. -/
noncomputable def e83x1669 : Entry := ⟨((591,-270,1062),(-810,705,630),(738,990,-159)),0,3,49⟩
/-- Rotation entry 1670 in the panel certificates modulo 83. -/
noncomputable def e83x1670 : Entry := ⟨((630,945,510),(78,-630,1071),(-1071,510,378)),0,3,58⟩
/-- Rotation entry 1671 in the panel certificates modulo 83. -/
noncomputable def e83x1671 : Entry := ⟨((18,975,-774),(-705,-630,-810),(1026,-450,-543)),0,3,60⟩
/-- Rotation entry 1672 in the panel certificates modulo 83. -/
noncomputable def e83x1672 : Entry := ⟨((-234,1215,-138),(-1110,-270,-495),(-513,30,1134)),0,3,66⟩
/-- Rotation entry 1673 in the panel certificates modulo 83. -/
noncomputable def e83x1673 : Entry := ⟨((990,270,705),(753,-270,-954),(54,-1185,378)),0,3,68⟩
/-- Rotation entry 1674 in the panel certificates modulo 83. -/
noncomputable def e83x1674 : Entry := ⟨((1158,-450,81),(-270,-495,1110),(369,1050,558)),0,3,75⟩
/-- Rotation entry 1675 in the panel certificates modulo 83. -/
noncomputable def e83x1675 : Entry := ⟨((726,495,882),(990,-570,-495),(207,990,-726)),0,3,78⟩
/-- Rotation entry 1676 in the panel certificates modulo 83. -/
noncomputable def e83x1676 : Entry := ⟨((1158,450,81),(270,-495,-1110),(-369,1050,-558)),0,3,80⟩
/-- Rotation entry 1677 in the panel certificates modulo 83. -/
noncomputable def e83x1677 : Entry := ⟨((-270,1158,369),(-495,-450,1050),(1110,81,558)),0,5,17⟩
/-- Rotation entry 1678 in the panel certificates modulo 83. -/
noncomputable def e83x1678 : Entry := ⟨((630,945,510),(-225,-462,1134),(1050,-666,-63)),0,5,58⟩
/-- Rotation entry 1679 in the panel certificates modulo 83. -/
noncomputable def e83x1679 : Entry := ⟨((1050,-63,666),(-630,-510,945),(-225,1134,462)),0,5,60⟩
/-- Rotation entry 1680 in the panel certificates modulo 83. -/
noncomputable def e83x1680 : Entry := ⟨((630,159,1062),(810,738,-591),(-705,990,270)),0,5,75⟩
/-- Rotation entry 1681 in the panel certificates modulo 83. -/
noncomputable def e83x1681 : Entry := ⟨((-620,472,971),(-920,355,-760),(565,1096,-172)),2,5,49⟩
/-- Rotation entry 1682 in the panel certificates modulo 83. -/
noncomputable def e83x1682 : Entry := ⟨((-1050,450,495),(-630,-975,-450),(-225,630,-1050)),0,0,9⟩
/-- Rotation entry 1683 in the panel certificates modulo 83. -/
noncomputable def e83x1683 : Entry := ⟨((-270,270,1185),(-30,-1215,270),(-1215,-30,-270)),0,0,34⟩
/-- Rotation entry 1684 in the panel certificates modulo 83. -/
noncomputable def e83x1684 : Entry := ⟨((-945,630,-510),(-30,-810,-945),(810,705,-630)),0,0,42⟩
/-- Rotation entry 1685 in the panel certificates modulo 83. -/
noncomputable def e83x1685 : Entry := ⟨((-630,810,-705),(-510,-945,-630),(-945,-30,810)),0,0,45⟩
/-- Rotation entry 1686 in the panel certificates modulo 83. -/
noncomputable def e83x1686 : Entry := ⟨((-495,570,-990),(-1110,-495,270),(-270,990,705)),0,0,67⟩
/-- Rotation entry 1687 in the panel certificates modulo 83. -/
noncomputable def e83x1687 : Entry := ⟨((-570,990,-495),(-990,-705,-270),(495,-270,-1110)),0,0,71⟩
/-- Rotation entry 1688 in the panel certificates modulo 83. -/
noncomputable def e83x1688 : Entry := ⟨((-705,270,990),(990,495,570),(-270,1110,-495)),0,0,77⟩
/-- Rotation entry 1689 in the panel certificates modulo 83. -/
noncomputable def e83x1689 : Entry := ⟨((-235,1220,-80),(1180,205,-340),(-320,-140,-1195)),2,0,17⟩
/-- Rotation entry 1690 in the panel certificates modulo 83. -/
noncomputable def e83x1690 : Entry := ⟨((1220,245,40),(220,-1160,395),(-115,380,1180)),2,0,59⟩
/-- Rotation entry 1691 in the panel certificates modulo 83. -/
noncomputable def e83x1691 : Entry := ⟨((-875,880,-100),(-800,-725,620),(-380,-500,-1075)),2,0,61⟩
/-- Rotation entry 1692 in the panel certificates modulo 83. -/
noncomputable def e83x1692 : Entry := ⟨((725,620,-800),(500,-1075,-380),(880,100,875)),2,0,63⟩
/-- Rotation entry 1693 in the panel certificates modulo 83. -/
noncomputable def e83x1693 : Entry := ⟨((810,945,-30),(81,-30,1242),(942,-810,-81)),0,3,57⟩
/-- Rotation entry 1694 in the panel certificates modulo 83. -/
noncomputable def e83x1694 : Entry := ⟨((-630,975,-450),(-975,-738,-234),(450,-234,-1137)),0,5,7⟩
/-- Rotation entry 1695 in the panel certificates modulo 83. -/
noncomputable def e83x1695 : Entry := ⟨((-1050,-63,666),(630,-510,945),(225,1134,462)),0,5,57⟩
/-- Rotation entry 1696 in the panel certificates modulo 83. -/
noncomputable def e83x1696 : Entry := ⟨((-740,499,-868),(-980,-140,755),(205,1132,476)),2,5,80⟩
/-- Rotation entry 1697 in the panel certificates modulo 83. -/
noncomputable def e83x1697 : Entry := ⟨((-913,830,166),(-830,-830,-415),(-166,-415,1162)),2,2,0⟩
/-- Rotation entry 1698 in the panel certificates modulo 83. -/
noncomputable def e83x1698 : Entry := ⟨((-830,830,-415),(-913,-830,166),(-166,415,1162)),4,2,0⟩
/-- Rotation entry 1699 in the panel certificates modulo 83. -/
noncomputable def e83x1699 : Entry := ⟨((-1050,495,450),(-630,-450,-975),(-225,-1050,630)),0,0,6⟩
/-- Rotation entry 1700 in the panel certificates modulo 83. -/
noncomputable def e83x1700 : Entry := ⟨((1050,225,630),(450,630,-975),(-495,1050,450)),0,0,13⟩
/-- Rotation entry 1701 in the panel certificates modulo 83. -/
noncomputable def e83x1701 : Entry := ⟨((450,975,630),(495,450,-1050),(-1050,630,-225)),0,0,17⟩
/-- Rotation entry 1702 in the panel certificates modulo 83. -/
noncomputable def e83x1702 : Entry := ⟨((450,1050,-495),(630,225,1050),(-975,630,450)),0,0,21⟩
/-- Rotation entry 1703 in the panel certificates modulo 83. -/
noncomputable def e83x1703 : Entry := ⟨((-705,270,-990),(-990,-495,570),(-270,1110,495)),0,0,74⟩
/-- Rotation entry 1704 in the panel certificates modulo 83. -/
noncomputable def e83x1704 : Entry := ⟨((700,-245,1000),(755,-700,-700),(700,1000,-245)),1,0,1⟩
/-- Rotation entry 1705 in the panel certificates modulo 83. -/
noncomputable def e83x1705 : Entry := ⟨((520,565,-980),(-395,-920,-740),(-1060,620,-205)),1,0,2⟩
/-- Rotation entry 1706 in the panel certificates modulo 83. -/
noncomputable def e83x1706 : Entry := ⟨((880,640,-605),(880,-605,640),(-35,880,880)),1,0,4⟩
/-- Rotation entry 1707 in the panel certificates modulo 83. -/
noncomputable def e83x1707 : Entry := ⟨((640,1045,220),(220,-380,1165),(1045,-560,-380)),1,0,7⟩
/-- Rotation entry 1708 in the panel certificates modulo 83. -/
noncomputable def e83x1708 : Entry := ⟨((-355,1160,-280),(920,80,-835),(-760,-445,-880)),1,0,10⟩
/-- Rotation entry 1709 in the panel certificates modulo 83. -/
noncomputable def e83x1709 : Entry := ⟨((-620,100,1075),(-725,880,-500),(800,875,380)),1,0,59⟩
/-- Rotation entry 1710 in the panel certificates modulo 83. -/
noncomputable def e83x1710 : Entry := ⟨((1040,320,605),(520,-1085,-320),(-445,-520,1040)),1,0,61⟩
/-- Rotation entry 1711 in the panel certificates modulo 83. -/
noncomputable def e83x1711 : Entry := ⟨((-220,1220,-115),(-395,40,1180),(-1160,-245,-380)),1,0,63⟩
/-- Rotation entry 1712 in the panel certificates modulo 83. -/
noncomputable def e83x1712 : Entry := ⟨((-280,980,-715),(-140,-755,-980),(1205,140,-280)),1,0,68⟩
/-- Rotation entry 1713 in the panel certificates modulo 83. -/
noncomputable def e83x1713 : Entry := ⟨((-320,520,-1085),(-1040,445,520),(605,1040,320)),1,0,73⟩
/-- Rotation entry 1714 in the panel certificates modulo 83. -/
noncomputable def e83x1714 : Entry := ⟨((40,1180,-395),(-245,-380,-1160),(-1220,115,220)),1,0,75⟩
/-- Rotation entry 1715 in the panel certificates modulo 83. -/
noncomputable def e83x1715 : Entry := ⟨((-1075,380,500),(-620,-800,-725),(-100,875,-880)),1,0,80⟩
/-- Rotation entry 1716 in the panel certificates modulo 83. -/
noncomputable def e83x1716 : Entry := ⟨((-880,-100,875),(-725,-620,-800),(-500,1075,-380)),1,0,82⟩
/-- Rotation entry 1717 in the panel certificates modulo 83. -/
noncomputable def e83x1717 : Entry := ⟨((395,920,-740),(1060,-620,-205),(520,565,980)),2,0,1⟩
/-- Rotation entry 1718 in the panel certificates modulo 83. -/
noncomputable def e83x1718 : Entry := ⟨((-1180,395,40),(-380,-1160,245),(115,220,1220)),2,0,68⟩
/-- Rotation entry 1719 in the panel certificates modulo 83. -/
noncomputable def e83x1719 : Entry := ⟨((-1220,115,-220),(-245,-380,1160),(40,1180,395)),2,0,73⟩
/-- Rotation entry 1720 in the panel certificates modulo 83. -/
noncomputable def e83x1720 : Entry := ⟨((-980,-140,755),(-715,-280,-980),(-280,1205,-140)),2,0,80⟩
/-- Rotation entry 1721 in the panel certificates modulo 83. -/
noncomputable def e83x1721 : Entry := ⟨((-395,920,-740),(-1060,-620,-205),(-520,565,980)),3,0,4⟩
/-- Rotation entry 1722 in the panel certificates modulo 83. -/
noncomputable def e83x1722 : Entry := ⟨((205,740,-980),(1060,395,520),(-620,920,565)),3,0,7⟩
/-- Rotation entry 1723 in the panel certificates modulo 83. -/
noncomputable def e83x1723 : Entry := ⟨((-140,1220,205),(-1195,-80,-340),(-320,-235,1180)),3,0,57⟩
/-- Rotation entry 1724 in the panel certificates modulo 83. -/
noncomputable def e83x1724 : Entry := ⟨((-1220,245,40),(-220,-1160,395),(115,380,1180)),3,0,58⟩
/-- Rotation entry 1725 in the panel certificates modulo 83. -/
noncomputable def e83x1725 : Entry := ⟨((1180,395,40),(380,-1160,245),(-115,220,1220)),3,0,61⟩
/-- Rotation entry 1726 in the panel certificates modulo 83. -/
noncomputable def e83x1726 : Entry := ⟨((-755,980,-140),(-140,-280,-1205),(-980,-715,280)),3,0,63⟩
/-- Rotation entry 1727 in the panel certificates modulo 83. -/
noncomputable def e83x1727 : Entry := ⟨((875,880,-100),(800,-725,620),(380,-500,-1075)),3,0,68⟩
/-- Rotation entry 1728 in the panel certificates modulo 83. -/
noncomputable def e83x1728 : Entry := ⟨((980,-140,755),(715,-280,-980),(280,1205,-140)),3,0,73⟩
/-- Rotation entry 1729 in the panel certificates modulo 83. -/
noncomputable def e83x1729 : Entry := ⟨((1220,115,-220),(245,-380,1160),(-40,1180,395)),3,0,80⟩
/-- Rotation entry 1730 in the panel certificates modulo 83. -/
noncomputable def e83x1730 : Entry := ⟨((-880,640,-605),(-880,-605,640),(35,880,880)),4,0,1⟩
/-- Rotation entry 1731 in the panel certificates modulo 83. -/
noncomputable def e83x1731 : Entry := ⟨((-520,565,-980),(395,-920,-740),(1060,620,-205)),4,0,3⟩
/-- Rotation entry 1732 in the panel certificates modulo 83. -/
noncomputable def e83x1732 : Entry := ⟨((-640,1045,220),(-220,-380,1165),(-1045,-560,-380)),4,0,10⟩
/-- Rotation entry 1733 in the panel certificates modulo 83. -/
noncomputable def e83x1733 : Entry := ⟨((620,100,1075),(725,880,-500),(-800,875,380)),4,0,58⟩
/-- Rotation entry 1734 in the panel certificates modulo 83. -/
noncomputable def e83x1734 : Entry := ⟨((-1195,340,-80),(140,205,-1220),(320,1180,235)),4,0,59⟩
/-- Rotation entry 1735 in the panel certificates modulo 83. -/
noncomputable def e83x1735 : Entry := ⟨((280,980,-715),(140,-755,-980),(-1205,140,-280)),4,0,61⟩
/-- Rotation entry 1736 in the panel certificates modulo 83. -/
noncomputable def e83x1736 : Entry := ⟨((-320,605,1040),(-1085,320,-520),(-520,-1040,445)),4,0,63⟩
/-- Rotation entry 1737 in the panel certificates modulo 83. -/
noncomputable def e83x1737 : Entry := ⟨((1075,380,500),(620,-800,-725),(100,875,-880)),4,0,73⟩
/-- Rotation entry 1738 in the panel certificates modulo 83. -/
noncomputable def e83x1738 : Entry := ⟨((320,520,-1085),(1040,445,520),(-605,1040,320)),4,0,80⟩
/-- Rotation entry 1739 in the panel certificates modulo 83. -/
noncomputable def e83x1739 : Entry := ⟨((-755,980,140),(-980,-715,-280),(-140,-280,1205)),4,0,82⟩
/-- Rotation entry 1740 in the panel certificates modulo 83. -/
noncomputable def e83x1740 : Entry := ⟨((-378,705,-954),(-1185,-270,270),(-54,990,753)),0,2,2⟩
/-- Rotation entry 1741 in the panel certificates modulo 83. -/
noncomputable def e83x1741 : Entry := ⟨((927,810,186),(270,-30,-1215),(-786,945,-198)),0,2,3⟩
/-- Rotation entry 1742 in the panel certificates modulo 83. -/
noncomputable def e83x1742 : Entry := ⟨((-225,630,1050),(462,-945,666),(-1134,-510,63)),0,2,10⟩
/-- Rotation entry 1743 in the panel certificates modulo 83. -/
noncomputable def e83x1743 : Entry := ⟨((-18,975,-774),(705,-630,-810),(-1026,-450,-543)),0,2,57⟩
/-- Rotation entry 1744 in the panel certificates modulo 83. -/
noncomputable def e83x1744 : Entry := ⟨((-630,945,510),(-78,-630,1071),(1071,510,378)),0,2,59⟩
/-- Rotation entry 1745 in the panel certificates modulo 83. -/
noncomputable def e83x1745 : Entry := ⟨((-726,495,882),(-990,-570,-495),(207,-990,726)),0,2,75⟩
/-- Rotation entry 1746 in the panel certificates modulo 83. -/
noncomputable def e83x1746 : Entry := ⟨((1158,450,-81),(369,-1050,-558),(270,-495,1110)),0,2,78⟩
/-- Rotation entry 1747 in the panel certificates modulo 83. -/
noncomputable def e83x1747 : Entry := ⟨((-469,980,-608),(-1108,-565,-56),(320,-520,-1085)),2,3,75⟩
/-- Rotation entry 1748 in the panel certificates modulo 83. -/
noncomputable def e83x1748 : Entry := ⟨((-725,620,-800),(404,-725,-928),(928,800,-221)),3,2,66⟩
/-- Rotation entry 1749 in the panel certificates modulo 83. -/
noncomputable def e83x1749 : Entry := ⟨((-208,1060,619),(-445,520,-1040),(-1144,-395,292)),4,3,68⟩
/-- Rotation entry 1750 in the panel certificates modulo 83. -/
noncomputable def e83x1750 : Entry := ⟨((-30,810,945),(-810,705,-630),(945,630,-510)),0,0,47⟩
/-- Rotation entry 1751 in the panel certificates modulo 83. -/
noncomputable def e83x1751 : Entry := ⟨((270,1110,-495),(-705,-270,-990),(-990,495,570)),0,0,76⟩
/-- Rotation entry 1752 in the panel certificates modulo 83. -/
noncomputable def e83x1752 : Entry := ⟨((-830,166,913),(-415,-1162,-166),(-830,415,-830)),1,5,0⟩
/-- Rotation entry 1753 in the panel certificates modulo 83. -/
noncomputable def e83x1753 : Entry := ⟨((630,1050,225),(450,-495,1050),(975,-450,-630)),0,0,23⟩
/-- Rotation entry 1754 in the panel certificates modulo 83. -/
noncomputable def e83x1754 : Entry := ⟨((945,666,-462),(510,63,1134),(-630,1050,225)),0,5,26⟩
/-- Rotation entry 1755 in the panel certificates modulo 83. -/
noncomputable def e83x1755 : Entry := ⟨((-630,1050,225),(-450,-495,1050),(-975,-450,-630)),0,0,26⟩
/-- Rotation entry 1756 in the panel certificates modulo 83. -/
noncomputable def e83x1756 : Entry := ⟨((245,1160,-380),(1220,-220,115),(40,-395,-1180)),2,0,74⟩
/-- Rotation entry 1757 in the panel certificates modulo 83. -/
noncomputable def e83x1757 : Entry := ⟨((-810,591,738),(-705,270,-990),(630,1062,-159)),0,5,74⟩
/-- Rotation entry 1758 in the panel certificates modulo 83. -/
noncomputable def e83x1758 : Entry := ⟨((-640,44,1067),(-605,-1040,-320),(-880,683,-556)),1,5,73⟩
/-- Rotation entry 1759 in the panel certificates modulo 83. -/
noncomputable def e83x1759 : Entry := ⟨((-630,450,975),(225,-1050,630),(1050,495,450)),0,0,11⟩
/-- Rotation entry 1760 in the panel certificates modulo 83. -/
noncomputable def e83x1760 : Entry := ⟨((-1050,225,630),(-495,-1050,-450),(450,-630,975)),0,0,20⟩
/-- Rotation entry 1761 in the panel certificates modulo 83. -/
noncomputable def e83x1761 : Entry := ⟨((270,-270,1185),(1215,30,-270),(30,1215,270)),0,0,33⟩
/-- Rotation entry 1762 in the panel certificates modulo 83. -/
noncomputable def e83x1762 : Entry := ⟨((-1110,495,-270),(-270,-990,-705),(-495,-570,990)),0,0,62⟩
/-- Rotation entry 1763 in the panel certificates modulo 83. -/
noncomputable def e83x1763 : Entry := ⟨((-495,990,570),(1110,270,495),(270,705,-990)),0,0,66⟩
/-- Rotation entry 1764 in the panel certificates modulo 83. -/
noncomputable def e83x1764 : Entry := ⟨((270,990,-705),(1110,-495,-270),(495,570,990)),0,0,81⟩
/-- Rotation entry 1765 in the panel certificates modulo 83. -/
noncomputable def e83x1765 : Entry := ⟨((-1110,-270,495),(-270,-705,-990),(-495,990,-570)),0,0,83⟩
/-- Rotation entry 1766 in the panel certificates modulo 83. -/
noncomputable def e83x1766 : Entry := ⟨((-495,570,990),(1110,495,270),(270,-990,705)),0,0,84⟩
/-- Rotation entry 1767 in the panel certificates modulo 83. -/
noncomputable def e83x1767 : Entry := ⟨((-880,-605,640),(-880,640,-605),(35,880,880)),4,0,1⟩
/-- Rotation entry 1768 in the panel certificates modulo 83. -/
noncomputable def e83x1768 : Entry := ⟨((140,-320,1195),(205,-1180,-340),(-1220,-235,80)),4,0,24⟩
/-- Rotation entry 1769 in the panel certificates modulo 83. -/
noncomputable def e83x1769 : Entry := ⟨((560,1045,-380),(380,220,1165),(-1045,640,220)),4,0,28⟩
/-- Rotation entry 1770 in the panel certificates modulo 83. -/
noncomputable def e83x1770 : Entry := ⟨((-245,-40,1220),(1160,-395,220),(380,1180,115)),4,0,46⟩
/-- Rotation entry 1771 in the panel certificates modulo 83. -/
noncomputable def e83x1771 : Entry := ⟨((-1205,140,-280),(280,980,-715),(-140,755,980)),4,0,61⟩
/-- Rotation entry 1772 in the panel certificates modulo 83. -/
noncomputable def e83x1772 : Entry := ⟨((-1040,320,605),(445,-520,1040),(-520,-1085,-320)),4,0,68⟩
/-- Rotation entry 1773 in the panel certificates modulo 83. -/
noncomputable def e83x1773 : Entry := ⟨((-1205,-280,140),(280,-715,980),(-140,980,755)),4,0,70⟩
/-- Rotation entry 1774 in the panel certificates modulo 83. -/
noncomputable def e83x1774 : Entry := ⟨((630,-78,1071),(-945,-630,510),(-510,1071,378)),0,5,47⟩
/-- Rotation entry 1775 in the panel certificates modulo 83. -/
noncomputable def e83x1775 : Entry := ⟨((-495,-726,882),(-990,-207,-726),(-570,990,495)),0,5,65⟩
/-- Rotation entry 1776 in the panel certificates modulo 83. -/
noncomputable def e83x1776 : Entry := ⟨((-1215,138,234),(-30,-1134,513),(-270,-495,-1110)),0,5,73⟩
/-- Rotation entry 1777 in the panel certificates modulo 83. -/
noncomputable def e83x1777 : Entry := ⟨((-705,-270,990),(630,-1062,159),(-810,-591,-738)),0,5,79⟩
/-- Rotation entry 1778 in the panel certificates modulo 83. -/
noncomputable def e83x1778 : Entry := ⟨((640,44,1067),(605,-1040,-320),(880,683,-556)),4,5,80⟩
/-- Rotation entry 1779 in the panel certificates modulo 83. -/
noncomputable def e83x1779 : Entry := ⟨((-1050,495,-450),(-225,-1050,-630),(630,450,-975)),0,0,5⟩
/-- Rotation entry 1780 in the panel certificates modulo 83. -/
noncomputable def e83x1780 : Entry := ⟨((810,591,738),(705,270,-990),(-630,1062,-159)),0,5,79⟩
/-- Rotation entry 1781 in the panel certificates modulo 83. -/
noncomputable def e83x1781 : Entry := ⟨((-630,-510,945),(810,-945,30),(705,630,810)),0,0,60⟩
/-- Rotation entry 1782 in the panel certificates modulo 83. -/
noncomputable def e83x1782 : Entry := ⟨((-990,-270,-705),(-570,-495,990),(-495,1110,270)),0,0,68⟩
/-- Rotation entry 1783 in the panel certificates modulo 83. -/
noncomputable def e83x1783 : Entry := ⟨((-990,495,570),(705,270,990),(-270,-1110,495)),0,0,76⟩
/-- Rotation entry 1784 in the panel certificates modulo 83. -/
noncomputable def e83x1784 : Entry := ⟨((-270,495,1110),(705,990,-270),(-990,570,-495)),0,0,80⟩
/-- Rotation entry 1785 in the panel certificates modulo 83. -/
noncomputable def e83x1785 : Entry := ⟨((140,1195,320),(-205,340,-1180),(1220,-80,-235)),3,0,28⟩
/-- Rotation entry 1786 in the panel certificates modulo 83. -/
noncomputable def e83x1786 : Entry := ⟨((-800,620,-725),(-875,-100,880),(380,1075,500)),3,0,70⟩
/-- Rotation entry 1787 in the panel certificates modulo 83. -/
noncomputable def e83x1787 : Entry := ⟨((-245,1160,-380),(-1220,-220,115),(-40,-395,-1180)),3,0,79⟩
/-- Rotation entry 1788 in the panel certificates modulo 83. -/
noncomputable def e83x1788 : Entry := ⟨((-920,80,-835),(-355,-1160,280),(-760,445,880)),4,0,7⟩
/-- Rotation entry 1789 in the panel certificates modulo 83. -/
noncomputable def e83x1789 : Entry := ⟨((630,975,-450),(450,234,1137),(-975,738,234)),0,5,10⟩
/-- Rotation entry 1790 in the panel certificates modulo 83. -/
noncomputable def e83x1790 : Entry := ⟨((225,-462,1134),(1050,666,63),(-630,945,510)),0,5,59⟩
/-- Rotation entry 1791 in the panel certificates modulo 83. -/
noncomputable def e83x1791 : Entry := ⟨((-495,882,726),(990,726,-207),(570,-495,990)),0,5,61⟩
/-- Rotation entry 1792 in the panel certificates modulo 83. -/
noncomputable def e83x1792 : Entry := ⟨((495,990,570),(450,402,-1089),(-1050,639,-198)),0,5,63⟩
/-- Rotation entry 1793 in the panel certificates modulo 83. -/
noncomputable def e83x1793 : Entry := ⟨((-220,-380,1165),(640,-1045,-220),(1045,560,380)),4,0,10⟩
/-- Rotation entry 1794 in the panel certificates modulo 83. -/
noncomputable def e83x1794 : Entry := ⟨((-605,1040,320),(1040,445,520),(320,520,-1085)),4,0,80⟩
/-- Rotation entry 1795 in the panel certificates modulo 83. -/
noncomputable def e83x1795 : Entry := ⟨((-945,666,-462),(-510,63,1134),(630,1050,225)),0,5,23⟩
/-- Rotation entry 1796 in the panel certificates modulo 83. -/
noncomputable def e83x1796 : Entry := ⟨((450,-495,1050),(630,1050,225),(-975,450,630)),0,0,23⟩
/-- Rotation entry 1797 in the panel certificates modulo 83. -/
noncomputable def e83x1797 : Entry := ⟨((-495,-990,570),(-1110,270,-495),(-270,705,990)),0,0,82⟩
/-- Rotation entry 1798 in the panel certificates modulo 83. -/
noncomputable def e83x1798 : Entry := ⟨((380,1165,220),(560,-380,1045),(1045,-220,-640)),4,0,26⟩
/-- Rotation entry 1799 in the panel certificates modulo 83. -/
noncomputable def e83x1799 : Entry := ⟨((270,-705,990),(1110,-270,-495),(495,990,570)),0,0,63⟩
/-- Rotation entry 1800 in the panel certificates modulo 83. -/
noncomputable def e83x1800 : Entry := ⟨((-1040,605,320),(445,1040,-520),(-520,-320,-1085)),4,0,71⟩
/-- Rotation entry 1801 in the panel certificates modulo 83. -/
noncomputable def e83x1801 : Entry := ⟨((-605,320,1040),(1040,520,445),(320,-1085,520)),4,0,74⟩
/-- Rotation entry 1802 in the panel certificates modulo 83. -/
noncomputable def e83x1802 : Entry := ⟨((1050,450,495),(630,-975,-450),(225,630,-1050)),0,0,8⟩
/-- Rotation entry 1803 in the panel certificates modulo 83. -/
noncomputable def e83x1803 : Entry := ⟨((700,1000,-245),(755,-700,-700),(700,-245,1000)),1,0,1⟩
/-- Rotation entry 1804 in the panel certificates modulo 83. -/
noncomputable def e83x1804 : Entry := ⟨((115,1180,-380),(220,-395,-1160),(-1220,40,-245)),1,0,60⟩
/-- Rotation entry 1805 in the panel certificates modulo 83. -/
noncomputable def e83x1805 : Entry := ⟨((140,1220,205),(1195,-80,-340),(320,-235,1180)),2,0,60⟩
/-- Rotation entry 1806 in the panel certificates modulo 83. -/
noncomputable def e83x1806 : Entry := ⟨((-725,620,-800),(-500,-1075,-380),(-880,100,875)),3,0,66⟩
/-- Rotation entry 1807 in the panel certificates modulo 83. -/
noncomputable def e83x1807 : Entry := ⟨((-700,-245,1000),(-755,-700,-700),(-700,1000,-245)),4,0,4⟩
/-- Rotation entry 1808 in the panel certificates modulo 83. -/
noncomputable def e83x1808 : Entry := ⟨((220,1220,-115),(395,40,1180),(1160,-245,-380)),4,0,66⟩
/-- Rotation entry 1809 in the panel certificates modulo 83. -/
noncomputable def e83x1809 : Entry := ⟨((-1040,320,605),(-520,-1085,-320),(445,-520,1040)),4,0,68⟩
/-- Rotation entry 1810 in the panel certificates modulo 83. -/
noncomputable def e83x1810 : Entry := ⟨((-810,945,-30),(-81,-30,1242),(-942,-810,-81)),0,2,60⟩
/-- Rotation entry 1811 in the panel certificates modulo 83. -/
noncomputable def e83x1811 : Entry := ⟨((234,1215,-138),(1110,-270,-495),(513,30,1134)),0,2,63⟩
/-- Rotation entry 1812 in the panel certificates modulo 83. -/
noncomputable def e83x1812 : Entry := ⟨((-1158,450,-81),(-369,-1050,-558),(-270,-495,1110)),0,3,75⟩
/-- Rotation entry 1813 in the panel certificates modulo 83. -/
noncomputable def e83x1813 : Entry := ⟨((208,1060,619),(445,520,-1040),(1144,-395,292)),1,2,61⟩
/-- Rotation entry 1814 in the panel certificates modulo 83. -/
noncomputable def e83x1814 : Entry := ⟨((725,620,-800),(-404,-725,-928),(-928,800,-221)),2,3,63⟩
/-- Rotation entry 1815 in the panel certificates modulo 83. -/
noncomputable def e83x1815 : Entry := ⟨((469,980,-608),(1108,-565,-56),(-320,-520,-1085)),3,2,78⟩
/-- Rotation entry 1816 in the panel certificates modulo 83. -/
noncomputable def e83x1816 : Entry := ⟨((-990,570,-495),(-705,-990,270),(270,-495,-1110)),0,0,80⟩
/-- Rotation entry 1817 in the panel certificates modulo 83. -/
noncomputable def e83x1817 : Entry := ⟨((235,1220,-80),(-1180,205,-340),(320,-140,-1195)),3,0,16⟩
/-- Rotation entry 1818 in the panel certificates modulo 83. -/
noncomputable def e83x1818 : Entry := ⟨((-990,270,705),(-753,-270,-954),(-54,-1185,378)),0,2,61⟩
/-- Rotation entry 1819 in the panel certificates modulo 83. -/
noncomputable def e83x1819 : Entry := ⟨((-1158,450,81),(-270,-495,-1110),(369,1050,-558)),0,2,73⟩
/-- Rotation entry 1820 in the panel certificates modulo 83. -/
noncomputable def e83x1820 : Entry := ⟨((-630,945,510),(225,-462,1134),(-1050,-666,-63)),0,5,59⟩
/-- Rotation entry 1821 in the panel certificates modulo 83. -/
noncomputable def e83x1821 : Entry := ⟨((740,499,-868),(980,-140,755),(-205,1132,476)),3,5,73⟩
/-- Rotation entry 1822 in the panel certificates modulo 83. -/
noncomputable def e83x1822 : Entry := ⟨((340,205,1180),(-80,-1220,235),(-1195,140,320)),1,0,8⟩
/-- Rotation entry 1823 in the panel certificates modulo 83. -/
noncomputable def e83x1823 : Entry := ⟨((880,445,760),(280,-1160,355),(-835,80,920)),1,0,16⟩
/-- Rotation entry 1824 in the panel certificates modulo 83. -/
noncomputable def e83x1824 : Entry := ⟨((700,700,-755),(1000,-245,700),(-245,1000,700)),1,0,31⟩
/-- Rotation entry 1825 in the panel certificates modulo 83. -/
noncomputable def e83x1825 : Entry := ⟨((-445,80,1160),(-880,-835,-280),(-760,920,-355)),1,0,44⟩
/-- Rotation entry 1826 in the panel certificates modulo 83. -/
noncomputable def e83x1826 : Entry := ⟨((-920,355,760),(-80,-1160,445),(835,280,880)),1,0,47⟩
/-- Rotation entry 1827 in the panel certificates modulo 83. -/
noncomputable def e83x1827 : Entry := ⟨((-1160,220,-395),(380,-115,-1180),(245,1220,-40)),1,0,56⟩
/-- Rotation entry 1828 in the panel certificates modulo 83. -/
noncomputable def e83x1828 : Entry := ⟨((280,880,835),(355,760,-920),(1160,-445,80)),1,0,57⟩
/-- Rotation entry 1829 in the panel certificates modulo 83. -/
noncomputable def e83x1829 : Entry := ⟨((-445,-520,1040),(1040,320,605),(-520,1085,320)),1,0,61⟩
/-- Rotation entry 1830 in the panel certificates modulo 83. -/
noncomputable def e83x1830 : Entry := ⟨((-445,1040,-520),(1040,605,320),(-520,320,1085)),1,0,70⟩
/-- Rotation entry 1831 in the panel certificates modulo 83. -/
noncomputable def e83x1831 : Entry := ⟨((355,1160,280),(-760,445,-880),(920,-80,-835)),3,0,8⟩
/-- Rotation entry 1832 in the panel certificates modulo 83. -/
noncomputable def e83x1832 : Entry := ⟨((-620,-205,1060),(-565,-980,-520),(-920,740,-395)),3,0,31⟩
/-- Rotation entry 1833 in the panel certificates modulo 83. -/
noncomputable def e83x1833 : Entry := ⟨((-380,875,-800),(1075,-100,-620),(-500,-880,-725)),3,0,44⟩
/-- Rotation entry 1834 in the panel certificates modulo 83. -/
noncomputable def e83x1834 : Entry := ⟨((126,225,1218),(-1050,-630,225),(-657,1050,-126)),0,2,16⟩
/-- Rotation entry 1835 in the panel certificates modulo 83. -/
noncomputable def e83x1835 : Entry := ⟨((975,630,450),(-18,-705,1026),(-774,810,543)),0,2,28⟩
/-- Rotation entry 1836 in the panel certificates modulo 83. -/
noncomputable def e83x1836 : Entry := ⟨((-81,810,942),(1242,30,81),(-30,-945,810)),0,2,46⟩
/-- Rotation entry 1837 in the panel certificates modulo 83. -/
noncomputable def e83x1837 : Entry := ⟨((-810,705,-630),(-738,-990,-159),(-591,270,1062)),0,2,47⟩
/-- Rotation entry 1838 in the panel certificates modulo 83. -/
noncomputable def e83x1838 : Entry := ⟨((-591,-270,1062),(810,705,630),(-738,990,-159)),0,2,56⟩
/-- Rotation entry 1839 in the panel certificates modulo 83. -/
noncomputable def e83x1839 : Entry := ⟨((-1158,-450,81),(270,-495,1110),(-369,1050,558)),0,2,78⟩
/-- Rotation entry 1840 in the panel certificates modulo 83. -/
noncomputable def e83x1840 : Entry := ⟨((270,1158,369),(495,-450,1050),(-1110,81,558)),0,5,16⟩
/-- Rotation entry 1841 in the panel certificates modulo 83. -/
noncomputable def e83x1841 : Entry := ⟨((620,472,971),(920,355,-760),(-565,1096,-172)),3,5,56⟩
/-- Rotation entry 1842 in the panel certificates modulo 83. -/
noncomputable def e83x1842 : Entry := ⟨((1050,630,225),(450,-975,630),(-495,450,1050)),0,0,15⟩
/-- Rotation entry 1843 in the panel certificates modulo 83. -/
noncomputable def e83x1843 : Entry := ⟨((-945,-510,630),(-30,-945,-810),(810,-630,705)),0,0,52⟩
/-- Rotation entry 1844 in the panel certificates modulo 83. -/
noncomputable def e83x1844 : Entry := ⟨((-705,990,270),(990,570,495),(-270,-495,1110)),0,0,75⟩
/-- Rotation entry 1845 in the panel certificates modulo 83. -/
noncomputable def e83x1845 : Entry := ⟨((-945,-630,510),(510,-1071,-378),(630,-78,1071)),0,5,47⟩
/-- Rotation entry 1846 in the panel certificates modulo 83. -/
noncomputable def e83x1846 : Entry := ⟨((-920,80,-835),(355,1160,-280),(-760,445,880)),4,0,7⟩
/-- Rotation entry 1847 in the panel certificates modulo 83. -/
noncomputable def e83x1847 : Entry := ⟨((-830,913,166),(-415,-166,-1162),(-830,-830,415)),1,6,0⟩
/-- Rotation entry 1848 in the panel certificates modulo 83. -/
noncomputable def e83x1848 : Entry := ⟨((-1050,-450,495),(-225,-630,-1050),(630,-975,450)),0,0,7⟩
/-- Rotation entry 1849 in the panel certificates modulo 83. -/
noncomputable def e83x1849 : Entry := ⟨((560,-380,1045),(380,1165,220),(-1045,220,640)),4,0,26⟩
/-- Rotation entry 1850 in the panel certificates modulo 83. -/
noncomputable def e83x1850 : Entry := ⟨((-705,990,-270),(630,159,-1062),(-810,-738,-591)),0,6,73⟩
/-- Rotation entry 1851 in the panel certificates modulo 83. -/
noncomputable def e83x1851 : Entry := ⟨((-395,-520,1060),(740,-980,-205),(-920,-565,-620)),3,0,24⟩
/-- Rotation entry 1852 in the panel certificates modulo 83. -/
noncomputable def e83x1852 : Entry := ⟨((-445,880,-760),(-80,-835,-920),(-1160,-280,355)),3,0,26⟩
/-- Rotation entry 1853 in the panel certificates modulo 83. -/
noncomputable def e83x1853 : Entry := ⟨((-115,220,1220),(-1180,-395,-40),(380,-1160,245)),3,0,61⟩
/-- Rotation entry 1854 in the panel certificates modulo 83. -/
noncomputable def e83x1854 : Entry := ⟨((-800,725,-620),(380,-500,-1075),(875,880,-100)),3,0,68⟩
/-- Rotation entry 1855 in the panel certificates modulo 83. -/
noncomputable def e83x1855 : Entry := ⟨((-1220,-220,115),(-245,1160,-380),(40,395,1180)),3,0,79⟩
/-- Rotation entry 1856 in the panel certificates modulo 83. -/
noncomputable def e83x1856 : Entry := ⟨((140,1195,-320),(205,-340,-1180),(-1220,80,-235)),4,0,27⟩
/-- Rotation entry 1857 in the panel certificates modulo 83. -/
noncomputable def e83x1857 : Entry := ⟨((-1195,-80,340),(140,-1220,205),(320,235,1180)),4,0,39⟩
/-- Rotation entry 1858 in the panel certificates modulo 83. -/
noncomputable def e83x1858 : Entry := ⟨((-1215,186,-198),(30,-810,-945),(270,927,-786)),0,6,47⟩
/-- Rotation entry 1859 in the panel certificates modulo 83. -/
noncomputable def e83x1859 : Entry := ⟨((-1215,234,138),(-30,513,-1134),(-270,-1110,-495)),0,6,79⟩
/-- Rotation entry 1860 in the panel certificates modulo 83. -/
noncomputable def e83x1860 : Entry := ⟨((495,570,990),(450,-1089,402),(-1050,-198,639)),0,6,81⟩
/-- Rotation entry 1861 in the panel certificates modulo 83. -/
noncomputable def e83x1861 : Entry := ⟨((-996,0,747),(-747,0,-996),(0,-1245,0)),0,2,0⟩
/-- Rotation entry 1862 in the panel certificates modulo 83. -/
noncomputable def e83x1862 : Entry := ⟨((-140,320,1195),(205,-1180,340),(-1220,-235,-80)),3,0,23⟩
/-- Rotation entry 1863 in the panel certificates modulo 83. -/
noncomputable def e83x1863 : Entry := ⟨((630,1050,225),(945,-666,462),(-510,63,1134)),0,5,23⟩
/-- Rotation entry 1864 in the panel certificates modulo 83. -/
noncomputable def e83x1864 : Entry := ⟨((1162,-415,166),(415,830,-830),(166,830,913)),3,2,0⟩
/-- Rotation entry 1865 in the panel certificates modulo 83. -/
noncomputable def e83x1865 : Entry := ⟨((-630,-975,-450),(-1050,450,495),(225,-630,1050)),0,0,9⟩
/-- Rotation entry 1866 in the panel certificates modulo 83. -/
noncomputable def e83x1866 : Entry := ⟨((630,225,1050),(450,1050,-495),(975,-630,-450)),0,0,21⟩
/-- Rotation entry 1867 in the panel certificates modulo 83. -/
noncomputable def e83x1867 : Entry := ⟨((-270,-270,1185),(-1215,30,-270),(30,-1215,-270)),0,0,32⟩
/-- Rotation entry 1868 in the panel certificates modulo 83. -/
noncomputable def e83x1868 : Entry := ⟨((1215,30,-270),(270,-270,1185),(-30,-1215,-270)),0,0,33⟩
/-- Rotation entry 1869 in the panel certificates modulo 83. -/
noncomputable def e83x1869 : Entry := ⟨((810,-705,-630),(-30,810,-945),(945,630,510)),0,0,49⟩
/-- Rotation entry 1870 in the panel certificates modulo 83. -/
noncomputable def e83x1870 : Entry := ⟨((1110,-495,270),(495,570,-990),(-270,-990,-705)),0,0,62⟩
/-- Rotation entry 1871 in the panel certificates modulo 83. -/
noncomputable def e83x1871 : Entry := ⟨((-495,-270,1110),(570,990,495),(990,-705,270)),0,0,64⟩
/-- Rotation entry 1872 in the panel certificates modulo 83. -/
noncomputable def e83x1872 : Entry := ⟨((495,-270,1110),(-570,990,495),(-990,-705,270)),0,0,65⟩
/-- Rotation entry 1873 in the panel certificates modulo 83. -/
noncomputable def e83x1873 : Entry := ⟨((-570,-495,990),(-990,-270,-705),(495,-1110,-270)),0,0,68⟩
/-- Rotation entry 1874 in the panel certificates modulo 83. -/
noncomputable def e83x1874 : Entry := ⟨((705,-990,270),(990,570,-495),(270,495,1110)),0,0,73⟩
/-- Rotation entry 1875 in the panel certificates modulo 83. -/
noncomputable def e83x1875 : Entry := ⟨((990,-495,570),(705,270,-990),(-270,-1110,-495)),0,0,79⟩
/-- Rotation entry 1876 in the panel certificates modulo 83. -/
noncomputable def e83x1876 : Entry := ⟨((-640,-1045,220),(-1045,560,-380),(220,-380,-1165)),2,0,8⟩
/-- Rotation entry 1877 in the panel certificates modulo 83. -/
noncomputable def e83x1877 : Entry := ⟨((1165,-380,-220),(380,560,1045),(-220,-1045,640)),2,0,16⟩
/-- Rotation entry 1878 in the panel certificates modulo 83. -/
noncomputable def e83x1878 : Entry := ⟨((1180,205,-340),(-235,1220,-80),(320,140,1195)),2,0,17⟩
/-- Rotation entry 1879 in the panel certificates modulo 83. -/
noncomputable def e83x1879 : Entry := ⟨((-205,-1180,340),(140,320,1195),(-1220,235,80)),2,0,26⟩
/-- Rotation entry 1880 in the panel certificates modulo 83. -/
noncomputable def e83x1880 : Entry := ⟨((980,-520,565),(740,395,-920),(-205,-1060,-620)),2,0,35⟩
/-- Rotation entry 1881 in the panel certificates modulo 83. -/
noncomputable def e83x1881 : Entry := ⟨((100,-620,-1075),(-880,725,-500),(-875,-800,380)),2,0,56⟩
/-- Rotation entry 1882 in the panel certificates modulo 83. -/
noncomputable def e83x1882 : Entry := ⟨((-280,-835,880),(-1160,-80,-445),(355,-920,-760)),2,0,58⟩
/-- Rotation entry 1883 in the panel certificates modulo 83. -/
noncomputable def e83x1883 : Entry := ⟨((500,-1075,-380),(725,620,-800),(-880,-100,-875)),2,0,63⟩
/-- Rotation entry 1884 in the panel certificates modulo 83. -/
noncomputable def e83x1884 : Entry := ⟨((875,-100,880),(800,620,-725),(380,-1075,-500)),2,0,71⟩
/-- Rotation entry 1885 in the panel certificates modulo 83. -/
noncomputable def e83x1885 : Entry := ⟨((1185,270,-270),(-378,705,-954),(54,-990,-753)),0,2,2⟩
/-- Rotation entry 1886 in the panel certificates modulo 83. -/
noncomputable def e83x1886 : Entry := ⟨((462,-945,666),(-225,630,1050),(1134,510,-63)),0,2,10⟩
/-- Rotation entry 1887 in the panel certificates modulo 83. -/
noncomputable def e83x1887 : Entry := ⟨((18,-705,-1026),(-774,-810,543),(975,-630,450)),0,2,22⟩
/-- Rotation entry 1888 in the panel certificates modulo 83. -/
noncomputable def e83x1888 : Entry := ⟨((1242,30,81),(-81,810,942),(30,945,-810)),0,2,46⟩
/-- Rotation entry 1889 in the panel certificates modulo 83. -/
noncomputable def e83x1889 : Entry := ⟨((510,-630,-945),(-1134,-225,-462),(-63,-1050,666)),0,2,50⟩
/-- Rotation entry 1890 in the panel certificates modulo 83. -/
noncomputable def e83x1890 : Entry := ⟨((-78,-630,1071),(-630,945,510),(-1071,-510,-378)),0,2,59⟩
/-- Rotation entry 1891 in the panel certificates modulo 83. -/
noncomputable def e83x1891 : Entry := ⟨((990,-570,495),(-726,-495,882),(207,990,726)),0,2,80⟩
/-- Rotation entry 1892 in the panel certificates modulo 83. -/
noncomputable def e83x1892 : Entry := ⟨((157,-1160,-424),(-920,-395,740),(-824,220,-907)),2,2,29⟩
/-- Rotation entry 1893 in the panel certificates modulo 83. -/
noncomputable def e83x1893 : Entry := ⟨((1136,-235,-452),(-445,80,-1160),(248,1220,-11)),2,2,54⟩
/-- Rotation entry 1894 in the panel certificates modulo 83. -/
noncomputable def e83x1894 : Entry := ⟨((-619,-1060,208),(-1040,520,-445),(-292,395,1144)),2,2,76⟩
/-- Rotation entry 1895 in the panel certificates modulo 83. -/
noncomputable def e83x1895 : Entry := ⟨((630,-975,-450),(1050,450,495),(-225,-630,1050)),0,0,8⟩
/-- Rotation entry 1896 in the panel certificates modulo 83. -/
noncomputable def e83x1896 : Entry := ⟨((570,-495,990),(990,-270,-705),(-495,-1110,-270)),0,0,61⟩
/-- Rotation entry 1897 in the panel certificates modulo 83. -/
noncomputable def e83x1897 : Entry := ⟨((-705,-990,270),(-990,570,-495),(-270,495,1110)),0,0,80⟩
/-- Rotation entry 1898 in the panel certificates modulo 83. -/
noncomputable def e83x1898 : Entry := ⟨((1180,205,-340),(-320,-140,-1195),(235,-1220,80)),2,0,17⟩
/-- Rotation entry 1899 in the panel certificates modulo 83. -/
noncomputable def e83x1899 : Entry := ⟨((1195,-80,-340),(140,1220,205),(-320,235,-1180)),2,0,60⟩
/-- Rotation entry 1900 in the panel certificates modulo 83. -/
noncomputable def e83x1900 : Entry := ⟨((-605,-320,1040),(320,1085,520),(1040,-520,445)),2,0,76⟩
/-- Rotation entry 1901 in the panel certificates modulo 83. -/
noncomputable def e83x1901 : Entry := ⟨((913,-830,-166),(-166,-415,1162),(830,830,415)),2,2,0⟩
/-- Rotation entry 1902 in the panel certificates modulo 83. -/
noncomputable def e83x1902 : Entry := ⟨((415,-1162,166),(-830,-166,913),(830,415,830)),3,6,0⟩
/-- Rotation entry 1903 in the panel certificates modulo 83. -/
noncomputable def e83x1903 : Entry := ⟨((-810,-705,-630),(30,810,-945),(-945,630,510)),0,0,56⟩
/-- Rotation entry 1904 in the panel certificates modulo 83. -/
noncomputable def e83x1904 : Entry := ⟨((630,-945,-510),(810,30,945),(705,810,-630)),0,0,59⟩
/-- Rotation entry 1905 in the panel certificates modulo 83. -/
noncomputable def e83x1905 : Entry := ⟨((-1110,-495,270),(-495,570,-990),(270,-990,-705)),0,0,67⟩
/-- Rotation entry 1906 in the panel certificates modulo 83. -/
noncomputable def e83x1906 : Entry := ⟨((-990,-495,570),(-705,270,-990),(270,-1110,-495)),0,0,74⟩
/-- Rotation entry 1907 in the panel certificates modulo 83. -/
noncomputable def e83x1907 : Entry := ⟨((245,-700,1000),(-1000,-700,-245),(700,-755,-700)),2,0,30⟩
/-- Rotation entry 1908 in the panel certificates modulo 83. -/
noncomputable def e83x1908 : Entry := ⟨((605,-880,640),(-880,35,880),(-640,-880,-605)),2,0,36⟩
/-- Rotation entry 1909 in the panel certificates modulo 83. -/
noncomputable def e83x1909 : Entry := ⟨((1220,-205,-140),(80,-340,1195),(-235,-1180,-320)),2,0,51⟩
/-- Rotation entry 1910 in the panel certificates modulo 83. -/
noncomputable def e83x1910 : Entry := ⟨((-880,-835,280),(-445,80,-1160),(-760,920,355)),2,0,54⟩
/-- Rotation entry 1911 in the panel certificates modulo 83. -/
noncomputable def e83x1911 : Entry := ⟨((620,-1075,100),(800,380,-875),(725,500,880)),2,0,57⟩
/-- Rotation entry 1912 in the panel certificates modulo 83. -/
noncomputable def e83x1912 : Entry := ⟨((-620,-725,800),(100,880,875),(1075,-500,380)),2,0,77⟩
/-- Rotation entry 1913 in the panel certificates modulo 83. -/
noncomputable def e83x1913 : Entry := ⟨((100,-875,-880),(1075,-380,500),(-620,-800,725)),2,0,78⟩
/-- Rotation entry 1914 in the panel certificates modulo 83. -/
noncomputable def e83x1914 : Entry := ⟨((1110,234,513),(495,138,-1134),(270,-1215,-30)),0,6,2⟩
/-- Rotation entry 1915 in the panel certificates modulo 83. -/
noncomputable def e83x1915 : Entry := ⟨((-945,-462,666),(-510,1134,63),(630,225,1050)),0,6,21⟩
/-- Rotation entry 1916 in the panel certificates modulo 83. -/
noncomputable def e83x1916 : Entry := ⟨((945,-462,666),(510,1134,63),(-630,225,1050)),0,6,28⟩
/-- Rotation entry 1917 in the panel certificates modulo 83. -/
noncomputable def e83x1917 : Entry := ⟨((-270,-1185,-270),(-705,378,-954),(-990,54,753)),0,6,29⟩
/-- Rotation entry 1918 in the panel certificates modulo 83. -/
noncomputable def e83x1918 : Entry := ⟨((990,-159,-738),(705,630,810),(270,-1062,591)),0,6,60⟩
/-- Rotation entry 1919 in the panel certificates modulo 83. -/
noncomputable def e83x1919 : Entry := ⟨((990,-726,-207),(495,882,-726),(570,495,990)),0,6,69⟩
/-- Rotation entry 1920 in the panel certificates modulo 83. -/
noncomputable def e83x1920 : Entry := ⟨((-30,-1134,-513),(270,495,-1110),(1215,-138,234)),0,6,75⟩
/-- Rotation entry 1921 in the panel certificates modulo 83. -/
noncomputable def e83x1921 : Entry := ⟨((-830,-830,-415),(-415,-166,1162),(830,-913,166)),2,5,0⟩
/-- Rotation entry 1922 in the panel certificates modulo 83. -/
noncomputable def e83x1922 : Entry := ⟨((830,-830,-415),(415,-166,1162),(-830,-913,166)),3,5,0⟩
/-- Rotation entry 1923 in the panel certificates modulo 83. -/
noncomputable def e83x1923 : Entry := ⟨((-913,-830,-166),(166,-415,1162),(-830,830,415)),3,3,0⟩
/-- Rotation entry 1924 in the panel certificates modulo 83. -/
noncomputable def e83x1924 : Entry := ⟨((-415,-1162,166),(830,-166,913),(-830,415,830)),2,6,0⟩
/-- Rotation entry 1925 in the panel certificates modulo 83. -/
noncomputable def e83x1925 : Entry := ⟨((-1215,30,-270),(-270,-270,1185),(30,-1215,-270)),0,0,32⟩
/-- Rotation entry 1926 in the panel certificates modulo 83. -/
noncomputable def e83x1926 : Entry := ⟨((270,-270,1185),(1215,30,-270),(-30,-1215,-270)),0,0,33⟩
/-- Rotation entry 1927 in the panel certificates modulo 83. -/
noncomputable def e83x1927 : Entry := ⟨((-630,-945,-510),(-810,30,945),(-705,810,-630)),0,0,58⟩
/-- Rotation entry 1928 in the panel certificates modulo 83. -/
noncomputable def e83x1928 : Entry := ⟨((-605,-880,640),(880,35,880),(640,-880,-605)),3,0,29⟩
/-- Rotation entry 1929 in the panel certificates modulo 83. -/
noncomputable def e83x1929 : Entry := ⟨((-980,-520,565),(-740,395,-920),(205,-1060,-620)),3,0,30⟩
/-- Rotation entry 1930 in the panel certificates modulo 83. -/
noncomputable def e83x1930 : Entry := ⟨((-245,-700,1000),(1000,-700,-245),(-700,-755,-700)),3,0,35⟩
/-- Rotation entry 1931 in the panel certificates modulo 83. -/
noncomputable def e83x1931 : Entry := ⟨((880,-835,280),(445,80,-1160),(760,920,355)),3,0,51⟩
/-- Rotation entry 1932 in the panel certificates modulo 83. -/
noncomputable def e83x1932 : Entry := ⟨((-1220,-205,-140),(-80,-340,1195),(235,-1180,-320)),3,0,54⟩
/-- Rotation entry 1933 in the panel certificates modulo 83. -/
noncomputable def e83x1933 : Entry := ⟨((280,-835,880),(1160,-80,-445),(-355,-920,-760)),3,0,59⟩
/-- Rotation entry 1934 in the panel certificates modulo 83. -/
noncomputable def e83x1934 : Entry := ⟨((-620,-1075,100),(-800,380,-875),(-725,500,880)),3,0,60⟩
/-- Rotation entry 1935 in the panel certificates modulo 83. -/
noncomputable def e83x1935 : Entry := ⟨((-100,-875,-880),(-1075,-380,500),(620,-800,725)),3,0,75⟩
/-- Rotation entry 1936 in the panel certificates modulo 83. -/
noncomputable def e83x1936 : Entry := ⟨((620,-725,800),(-100,880,875),(-1075,-500,380)),3,0,76⟩
/-- Rotation entry 1937 in the panel certificates modulo 83. -/
noncomputable def e83x1937 : Entry := ⟨((605,-320,1040),(-320,1085,520),(-1040,-520,445)),3,0,77⟩
/-- Rotation entry 1938 in the panel certificates modulo 83. -/
noncomputable def e83x1938 : Entry := ⟨((-1110,234,513),(-495,138,-1134),(-270,-1215,-30)),0,6,3⟩
/-- Rotation entry 1939 in the panel certificates modulo 83. -/
noncomputable def e83x1939 : Entry := ⟨((270,-1185,-270),(705,378,-954),(990,54,753)),0,6,36⟩
/-- Rotation entry 1940 in the panel certificates modulo 83. -/
noncomputable def e83x1940 : Entry := ⟨((-990,-159,-738),(-705,630,810),(-270,-1062,591)),0,6,57⟩
/-- Rotation entry 1941 in the panel certificates modulo 83. -/
noncomputable def e83x1941 : Entry := ⟨((-990,-726,-207),(-495,882,-726),(-570,495,990)),0,6,72⟩
/-- Rotation entry 1942 in the panel certificates modulo 83. -/
noncomputable def e83x1942 : Entry := ⟨((30,-1134,-513),(-270,495,-1110),(-1215,-138,234)),0,6,78⟩
/-- Rotation entry 1943 in the panel certificates modulo 83. -/
noncomputable def e83x1943 : Entry := ⟨((-1162,-415,166),(-415,830,-830),(-166,830,913)),2,3,0⟩
/-- Rotation entry 1944 in the panel certificates modulo 83. -/
noncomputable def e83x1944 : Entry := ⟨((-630,225,1050),(-450,1050,-495),(-975,-630,-450)),0,0,28⟩
/-- Rotation entry 1945 in the panel certificates modulo 83. -/
noncomputable def e83x1945 : Entry := ⟨((-1180,205,-340),(320,-140,-1195),(-235,-1220,80)),3,0,16⟩
/-- Rotation entry 1946 in the panel certificates modulo 83. -/
noncomputable def e83x1946 : Entry := ⟨((-100,-620,-1075),(880,725,-500),(875,-800,380)),3,0,49⟩
/-- Rotation entry 1947 in the panel certificates modulo 83. -/
noncomputable def e83x1947 : Entry := ⟨((-1195,-80,-340),(-140,1220,205),(320,235,-1180)),3,0,57⟩
/-- Rotation entry 1948 in the panel certificates modulo 83. -/
noncomputable def e83x1948 : Entry := ⟨((-500,-1075,-380),(-725,620,-800),(880,-100,-875)),3,0,66⟩
/-- Rotation entry 1949 in the panel certificates modulo 83. -/
noncomputable def e83x1949 : Entry := ⟨((-875,-100,880),(-800,620,-725),(-380,-1075,-500)),3,0,70⟩
/-- Rotation entry 1950 in the panel certificates modulo 83. -/
noncomputable def e83x1950 : Entry := ⟨((-1185,270,-270),(378,705,-954),(-54,-990,-753)),0,3,3⟩
/-- Rotation entry 1951 in the panel certificates modulo 83. -/
noncomputable def e83x1951 : Entry := ⟨((-18,-705,-1026),(774,-810,543),(-975,-630,450)),0,3,27⟩
/-- Rotation entry 1952 in the panel certificates modulo 83. -/
noncomputable def e83x1952 : Entry := ⟨((-510,-630,-945),(1134,-225,-462),(63,-1050,666)),0,3,55⟩
/-- Rotation entry 1953 in the panel certificates modulo 83. -/
noncomputable def e83x1953 : Entry := ⟨((78,-630,1071),(630,945,510),(1071,-510,-378)),0,3,58⟩
/-- Rotation entry 1954 in the panel certificates modulo 83. -/
noncomputable def e83x1954 : Entry := ⟨((-157,-1160,-424),(920,-395,740),(824,220,-907)),3,3,36⟩
/-- Rotation entry 1955 in the panel certificates modulo 83. -/
noncomputable def e83x1955 : Entry := ⟨((640,-1045,220),(1045,560,-380),(-220,-380,-1165)),3,0,9⟩
/-- Rotation entry 1956 in the panel certificates modulo 83. -/
noncomputable def e83x1956 : Entry := ⟨((-1180,205,-340),(235,1220,-80),(-320,140,1195)),3,0,16⟩
/-- Rotation entry 1957 in the panel certificates modulo 83. -/
noncomputable def e83x1957 : Entry := ⟨((-1165,-380,-220),(-380,560,1045),(220,-1045,640)),3,0,17⟩
/-- Rotation entry 1958 in the panel certificates modulo 83. -/
noncomputable def e83x1958 : Entry := ⟨((205,-1180,340),(-140,320,1195),(1220,235,80)),3,0,23⟩
/-- Rotation entry 1959 in the panel certificates modulo 83. -/
noncomputable def e83x1959 : Entry := ⟨((-462,-945,666),(225,630,1050),(-1134,510,-63)),0,3,7⟩
/-- Rotation entry 1960 in the panel certificates modulo 83. -/
noncomputable def e83x1960 : Entry := ⟨((-1242,30,81),(81,810,942),(-30,945,-810)),0,3,43⟩
/-- Rotation entry 1961 in the panel certificates modulo 83. -/
noncomputable def e83x1961 : Entry := ⟨((-990,-570,495),(726,-495,882),(207,-990,-726)),0,3,73⟩
/-- Rotation entry 1962 in the panel certificates modulo 83. -/
noncomputable def e83x1962 : Entry := ⟨((-1136,-235,-452),(445,80,-1160),(-248,1220,-11)),3,3,51⟩
/-- Rotation entry 1963 in the panel certificates modulo 83. -/
noncomputable def e83x1963 : Entry := ⟨((619,-1060,208),(1040,520,-445),(292,395,1144)),3,3,77⟩
/-- Rotation entry 1964 in the panel certificates modulo 83. -/
noncomputable def e83x1964 : Entry := ⟨((570,495,990),(-495,1110,-270),(-990,-270,705)),0,0,69⟩
/-- Rotation entry 1965 in the panel certificates modulo 83. -/
noncomputable def e83x1965 : Entry := ⟨((1215,-198,186),(-30,-945,-810),(-270,-786,927)),0,5,52⟩
/-- Rotation entry 1966 in the panel certificates modulo 83. -/
noncomputable def e83x1966 : Entry := ⟨((945,510,-630),(-510,-378,-1071),(-630,1071,-78)),0,6,52⟩
/-- Rotation entry 1967 in the panel certificates modulo 83. -/
noncomputable def e83x1967 : Entry := ⟨((220,1165,-380),(-640,-220,-1045),(-1045,380,560)),1,0,5⟩
/-- Rotation entry 1968 in the panel certificates modulo 83. -/
noncomputable def e83x1968 : Entry := ⟨((445,-760,880),(80,-920,-835),(1160,355,-280)),3,0,21⟩
/-- Rotation entry 1969 in the panel certificates modulo 83. -/
noncomputable def e83x1969 : Entry := ⟨((395,1060,-520),(-740,-205,-980),(920,-620,-565)),3,0,22⟩
/-- Rotation entry 1970 in the panel certificates modulo 83. -/
noncomputable def e83x1970 : Entry := ⟨((800,-725,620),(875,880,-100),(-380,500,1075)),3,0,68⟩
/-- Rotation entry 1971 in the panel certificates modulo 83. -/
noncomputable def e83x1971 : Entry := ⟨((800,-620,725),(-380,-1075,-500),(-875,-100,880)),3,0,70⟩
/-- Rotation entry 1972 in the panel certificates modulo 83. -/
noncomputable def e83x1972 : Entry := ⟨((115,1220,220),(1180,-40,-395),(-380,245,-1160)),3,0,71⟩
/-- Rotation entry 1973 in the panel certificates modulo 83. -/
noncomputable def e83x1973 : Entry := ⟨((755,-140,980),(140,-1205,-280),(980,280,-715)),3,0,84⟩
/-- Rotation entry 1974 in the panel certificates modulo 83. -/
noncomputable def e83x1974 : Entry := ⟨((-630,-450,975),(-450,1137,234),(975,234,738)),0,6,5⟩
/-- Rotation entry 1975 in the panel certificates modulo 83. -/
noncomputable def e83x1975 : Entry := ⟨((-225,1134,-462),(-1050,63,666),(630,510,945)),0,6,38⟩
/-- Rotation entry 1976 in the panel certificates modulo 83. -/
noncomputable def e83x1976 : Entry := ⟨((920,-835,80),(355,280,-1160),(760,880,445)),1,0,12⟩
/-- Rotation entry 1977 in the panel certificates modulo 83. -/
noncomputable def e83x1977 : Entry := ⟨((320,1040,605),(1085,-520,320),(520,445,-1040)),1,0,84⟩
/-- Rotation entry 1978 in the panel certificates modulo 83. -/
noncomputable def e83x1978 : Entry := ⟨((630,-450,975),(975,-234,-738),(-450,-1137,-234)),0,6,12⟩
/-- Rotation entry 1979 in the panel certificates modulo 83. -/
noncomputable def e83x1979 : Entry := ⟨((-380,220,1165),(-560,1045,-380),(-1045,-640,-220)),1,0,21⟩
/-- Rotation entry 1980 in the panel certificates modulo 83. -/
noncomputable def e83x1980 : Entry := ⟨((245,1220,-40),(-1160,220,-395),(-380,115,1180)),1,0,56⟩
/-- Rotation entry 1981 in the panel certificates modulo 83. -/
noncomputable def e83x1981 : Entry := ⟨((-630,1071,-78),(945,510,-630),(510,378,1071)),0,6,52⟩
/-- Rotation entry 1982 in the panel certificates modulo 83. -/
noncomputable def e83x1982 : Entry := ⟨((495,882,-726),(990,-726,-207),(570,495,990)),0,6,69⟩
/-- Rotation entry 1983 in the panel certificates modulo 83. -/
noncomputable def e83x1983 : Entry := ⟨((630,945,-510),(-810,30,-945),(-705,810,630)),0,0,40⟩
/-- Rotation entry 1984 in the panel certificates modulo 83. -/
noncomputable def e83x1984 : Entry := ⟨((755,140,980),(980,-280,-715),(140,1205,-280)),1,0,62⟩
/-- Rotation entry 1985 in the panel certificates modulo 83. -/
noncomputable def e83x1985 : Entry := ⟨((-205,-980,740),(-1060,520,395),(620,565,920)),3,0,12⟩
/-- Rotation entry 1986 in the panel certificates modulo 83. -/
noncomputable def e83x1986 : Entry := ⟨((1085,520,320),(520,-445,-1040),(320,-1040,605)),3,0,62⟩
/-- Rotation entry 1987 in the panel certificates modulo 83. -/
noncomputable def e83x1987 : Entry := ⟨((-630,225,1050),(-945,462,-666),(510,1134,63)),0,6,28⟩
/-- Rotation entry 1988 in the panel certificates modulo 83. -/
noncomputable def e83x1988 : Entry := ⟨((495,726,882),(-990,-207,726),(-570,990,-495)),0,6,71⟩
/-- Rotation entry 1989 in the panel certificates modulo 83. -/
noncomputable def e83x1989 : Entry := ⟨((-630,1062,159),(-810,-591,738),(705,270,990)),0,6,76⟩
/-- Rotation entry 1990 in the panel certificates modulo 83. -/
noncomputable def e83x1990 : Entry := ⟨((-570,495,990),(495,1110,-270),(990,-270,705)),0,0,72⟩
/-- Rotation entry 1991 in the panel certificates modulo 83. -/
noncomputable def e83x1991 : Entry := ⟨((245,-380,1160),(1220,115,-220),(40,-1180,-395)),3,0,80⟩
/-- Rotation entry 1992 in the panel certificates modulo 83. -/
noncomputable def e83x1992 : Entry := ⟨((-355,-280,1160),(920,-835,80),(-760,-880,-445)),1,0,12⟩
/-- Rotation entry 1993 in the panel certificates modulo 83. -/
noncomputable def e83x1993 : Entry := ⟨((-640,1067,44),(-605,-320,-1040),(-880,-556,683)),1,6,79⟩
/-- Rotation entry 1994 in the panel certificates modulo 83. -/
noncomputable def e83x1994 : Entry := ⟨((-810,738,591),(-705,-990,270),(630,-159,1062)),0,6,80⟩
/-- Rotation entry 1995 in the panel certificates modulo 83. -/
noncomputable def e83x1995 : Entry := ⟨((830,-415,830),(913,166,-830),(166,1162,415)),1,4,0⟩
/-- Rotation entry 1996 in the panel certificates modulo 83. -/
noncomputable def e83x1996 : Entry := ⟨((-830,-830,415),(-830,913,166),(415,166,1162)),1,6,0⟩
/-- Rotation entry 1997 in the panel certificates modulo 83. -/
noncomputable def e83x1997 : Entry := ⟨((913,166,830),(830,-415,-830),(166,1162,-415)),2,4,0⟩
/-- Rotation entry 1998 in the panel certificates modulo 83. -/
noncomputable def e83x1998 : Entry := ⟨((-450,630,975),(-495,-1050,450),(1050,-225,630)),0,0,19⟩
/-- Rotation entry 1999 in the panel certificates modulo 83. -/
noncomputable def e83x1999 : Entry := ⟨((630,-705,810),(510,-630,-945),(945,810,-30)),0,0,50⟩
/-- Rotation entry 2000 in the panel certificates modulo 83. -/
noncomputable def e83x2000 : Entry := ⟨((-355,280,1160),(760,-880,445),(-920,-835,-80)),3,0,6⟩
/-- Rotation entry 2001 in the panel certificates modulo 83. -/
noncomputable def e83x2001 : Entry := ⟨((620,1060,-205),(565,-520,-980),(920,-395,740)),3,0,36⟩
/-- Rotation entry 2002 in the panel certificates modulo 83. -/
noncomputable def e83x2002 : Entry := ⟨((380,-800,875),(-1075,-620,-100),(500,-725,-880)),3,0,55⟩
/-- Rotation entry 2003 in the panel certificates modulo 83. -/
noncomputable def e83x2003 : Entry := ⟨((355,-280,1160),(-920,-835,80),(760,-880,-445)),4,0,5⟩
/-- Rotation entry 2004 in the panel certificates modulo 83. -/
noncomputable def e83x2004 : Entry := ⟨((-340,1180,205),(80,235,-1220),(1195,320,140)),4,0,6⟩
/-- Rotation entry 2005 in the panel certificates modulo 83. -/
noncomputable def e83x2005 : Entry := ⟨((-880,760,445),(-280,355,-1160),(835,920,80)),4,0,14⟩
/-- Rotation entry 2006 in the panel certificates modulo 83. -/
noncomputable def e83x2006 : Entry := ⟨((-700,-755,700),(-1000,700,-245),(245,700,1000)),4,0,36⟩
/-- Rotation entry 2007 in the panel certificates modulo 83. -/
noncomputable def e83x2007 : Entry := ⟨((-280,835,880),(-355,-920,760),(-1160,80,-445)),4,0,37⟩
/-- Rotation entry 2008 in the panel certificates modulo 83. -/
noncomputable def e83x2008 : Entry := ⟨((-115,-380,1180),(-1220,245,-40),(220,1160,395)),4,0,40⟩
/-- Rotation entry 2009 in the panel certificates modulo 83. -/
noncomputable def e83x2009 : Entry := ⟨((1160,-395,220),(-380,-1180,-115),(-245,-40,1220)),4,0,46⟩
/-- Rotation entry 2010 in the panel certificates modulo 83. -/
noncomputable def e83x2010 : Entry := ⟨((920,760,355),(80,445,-1160),(-835,880,280)),4,0,52⟩
/-- Rotation entry 2011 in the panel certificates modulo 83. -/
noncomputable def e83x2011 : Entry := ⟨((445,1160,80),(-760,355,-920),(-880,280,835)),4,0,55⟩
/-- Rotation entry 2012 in the panel certificates modulo 83. -/
noncomputable def e83x2012 : Entry := ⟨((880,875,-100),(725,-800,-620),(500,-380,1075)),4,0,62⟩
/-- Rotation entry 2013 in the panel certificates modulo 83. -/
noncomputable def e83x2013 : Entry := ⟨((-40,-395,1180),(245,-1160,-380),(1220,220,115)),4,0,76⟩
/-- Rotation entry 2014 in the panel certificates modulo 83. -/
noncomputable def e83x2014 : Entry := ⟨((378,-954,705),(1185,270,-270),(54,753,990)),0,4,2⟩
/-- Rotation entry 2015 in the panel certificates modulo 83. -/
noncomputable def e83x2015 : Entry := ⟨((-927,186,810),(-270,-1215,-30),(786,-198,945)),0,4,3⟩
/-- Rotation entry 2016 in the panel certificates modulo 83. -/
noncomputable def e83x2016 : Entry := ⟨((225,1050,630),(-1134,-63,510),(462,-666,945)),0,4,5⟩
/-- Rotation entry 2017 in the panel certificates modulo 83. -/
noncomputable def e83x2017 : Entry := ⟨((-126,1218,225),(1050,225,-630),(657,-126,1050)),0,4,14⟩
/-- Rotation entry 2018 in the panel certificates modulo 83. -/
noncomputable def e83x2018 : Entry := ⟨((-975,450,630),(18,1026,-705),(774,543,810)),0,4,23⟩
/-- Rotation entry 2019 in the panel certificates modulo 83. -/
noncomputable def e83x2019 : Entry := ⟨((18,-774,975),(-705,-810,-630),(1026,-543,-450)),0,4,37⟩
/-- Rotation entry 2020 in the panel certificates modulo 83. -/
noncomputable def e83x2020 : Entry := ⟨((630,510,945),(78,1071,-630),(-1071,378,510)),0,4,38⟩
/-- Rotation entry 2021 in the panel certificates modulo 83. -/
noncomputable def e83x2021 : Entry := ⟨((591,1062,-270),(-810,630,705),(738,-159,990)),0,4,46⟩
/-- Rotation entry 2022 in the panel certificates modulo 83. -/
noncomputable def e83x2022 : Entry := ⟨((-738,159,990),(-591,-1062,-270),(-810,630,-705)),0,4,52⟩
/-- Rotation entry 2023 in the panel certificates modulo 83. -/
noncomputable def e83x2023 : Entry := ⟨((81,942,810),(-1242,81,30),(30,810,-945)),0,4,56⟩
/-- Rotation entry 2024 in the panel certificates modulo 83. -/
noncomputable def e83x2024 : Entry := ⟨((990,705,270),(753,-954,-270),(54,378,-1185)),0,4,71⟩
/-- Rotation entry 2025 in the panel certificates modulo 83. -/
noncomputable def e83x2025 : Entry := ⟨((1158,81,450),(270,-1110,-495),(-369,-558,1050)),0,4,74⟩
/-- Rotation entry 2026 in the panel certificates modulo 83. -/
noncomputable def e83x2026 : Entry := ⟨((726,882,495),(990,-495,-570),(207,-726,990)),0,4,76⟩
/-- Rotation entry 2027 in the panel certificates modulo 83. -/
noncomputable def e83x2027 : Entry := ⟨((1158,81,-450),(-270,1110,-495),(369,558,1050)),0,4,77⟩
/-- Rotation entry 2028 in the panel certificates modulo 83. -/
noncomputable def e83x2028 : Entry := ⟨((1110,495,270),(-513,1134,30),(-234,-138,1215)),0,4,84⟩
/-- Rotation entry 2029 in the panel certificates modulo 83. -/
noncomputable def e83x2029 : Entry := ⟨((-270,369,1158),(-495,1050,-450),(1110,558,81)),0,6,14⟩
/-- Rotation entry 2030 in the panel certificates modulo 83. -/
noncomputable def e83x2030 : Entry := ⟨((1050,666,-63),(-630,945,-510),(-225,462,1134)),0,6,37⟩
/-- Rotation entry 2031 in the panel certificates modulo 83. -/
noncomputable def e83x2031 : Entry := ⟨((630,510,945),(-225,1134,-462),(1050,-63,-666)),0,6,38⟩
/-- Rotation entry 2032 in the panel certificates modulo 83. -/
noncomputable def e83x2032 : Entry := ⟨((810,-591,738),(-630,-1062,-159),(705,-270,-990)),0,6,77⟩
/-- Rotation entry 2033 in the panel certificates modulo 83. -/
noncomputable def e83x2033 : Entry := ⟨((-620,-100,1075),(205,-1228,4),(-1060,-179,-628)),3,6,40⟩
/-- Rotation entry 2034 in the panel certificates modulo 83. -/
noncomputable def e83x2034 : Entry := ⟨((-630,-705,810),(-510,-630,-945),(-945,810,-30)),0,0,55⟩
/-- Rotation entry 2035 in the panel certificates modulo 83. -/
noncomputable def e83x2035 : Entry := ⟨((-235,-80,1220),(1180,-340,205),(-320,-1195,-140)),3,0,14⟩
/-- Rotation entry 2036 in the panel certificates modulo 83. -/
noncomputable def e83x2036 : Entry := ⟨((1220,40,245),(220,395,-1160),(-115,1180,380)),3,0,39⟩
/-- Rotation entry 2037 in the panel certificates modulo 83. -/
noncomputable def e83x2037 : Entry := ⟨((725,-800,620),(500,-380,-1075),(880,875,100)),3,0,81⟩
/-- Rotation entry 2038 in the panel certificates modulo 83. -/
noncomputable def e83x2038 : Entry := ⟨((810,-30,945),(81,1242,-30),(942,-81,-810)),0,4,40⟩
/-- Rotation entry 2039 in the panel certificates modulo 83. -/
noncomputable def e83x2039 : Entry := ⟨((-630,-450,975),(-975,-234,-738),(450,-1137,-234)),0,6,5⟩
/-- Rotation entry 2040 in the panel certificates modulo 83. -/
noncomputable def e83x2040 : Entry := ⟨((-1050,666,-63),(630,945,-510),(225,462,1134)),0,6,40⟩
/-- Rotation entry 2041 in the panel certificates modulo 83. -/
noncomputable def e83x2041 : Entry := ⟨((-740,-868,499),(-980,755,-140),(205,476,1132)),3,6,74⟩
/-- Rotation entry 2042 in the panel certificates modulo 83. -/
noncomputable def e83x2042 : Entry := ⟨((-913,166,830),(-830,-415,-830),(-166,1162,-415)),3,1,0⟩
/-- Rotation entry 2043 in the panel certificates modulo 83. -/
noncomputable def e83x2043 : Entry := ⟨((-830,-415,830),(-913,166,-830),(-166,1162,415)),4,1,0⟩
/-- Rotation entry 2044 in the panel certificates modulo 83. -/
noncomputable def e83x2044 : Entry := ⟨((450,630,975),(495,-1050,450),(-1050,-225,630)),0,0,14⟩
/-- Rotation entry 2045 in the panel certificates modulo 83. -/
noncomputable def e83x2045 : Entry := ⟨((520,-980,565),(-395,-740,-920),(-1060,-205,620)),1,0,3⟩
/-- Rotation entry 2046 in the panel certificates modulo 83. -/
noncomputable def e83x2046 : Entry := ⟨((640,220,1045),(220,1165,-380),(1045,-380,-560)),1,0,5⟩
/-- Rotation entry 2047 in the panel certificates modulo 83. -/
noncomputable def e83x2047 : Entry := ⟨((-620,1075,100),(-725,-500,880),(800,380,875)),1,0,39⟩
/-- Rotation entry 2048 in the panel certificates modulo 83. -/
noncomputable def e83x2048 : Entry := ⟨((-880,875,-100),(-725,-800,-620),(-500,-380,1075)),1,0,67⟩
/-- Rotation entry 2049 in the panel certificates modulo 83. -/
noncomputable def e83x2049 : Entry := ⟨((1040,605,320),(520,-320,-1085),(-445,1040,-520)),1,0,70⟩
/-- Rotation entry 2050 in the panel certificates modulo 83. -/
noncomputable def e83x2050 : Entry := ⟨((-280,-715,980),(-140,-980,-755),(1205,-280,140)),1,0,71⟩
/-- Rotation entry 2051 in the panel certificates modulo 83. -/
noncomputable def e83x2051 : Entry := ⟨((-1075,500,380),(-620,-725,-800),(-100,-880,875)),1,0,74⟩
/-- Rotation entry 2052 in the panel certificates modulo 83. -/
noncomputable def e83x2052 : Entry := ⟨((40,-395,1180),(-245,-1160,-380),(-1220,220,115)),1,0,77⟩
/-- Rotation entry 2053 in the panel certificates modulo 83. -/
noncomputable def e83x2053 : Entry := ⟨((-320,-1085,520),(-1040,520,445),(605,320,1040)),1,0,79⟩
/-- Rotation entry 2054 in the panel certificates modulo 83. -/
noncomputable def e83x2054 : Entry := ⟨((-220,-115,1220),(-395,1180,40),(-1160,-380,-245)),1,0,81⟩
/-- Rotation entry 2055 in the panel certificates modulo 83. -/
noncomputable def e83x2055 : Entry := ⟨((-395,-740,920),(-1060,-205,-620),(-520,980,565)),2,0,4⟩
/-- Rotation entry 2056 in the panel certificates modulo 83. -/
noncomputable def e83x2056 : Entry := ⟨((205,-980,740),(1060,520,395),(-620,565,920)),2,0,5⟩
/-- Rotation entry 2057 in the panel certificates modulo 83. -/
noncomputable def e83x2057 : Entry := ⟨((-1220,40,245),(-220,395,-1160),(115,1180,380)),2,0,38⟩
/-- Rotation entry 2058 in the panel certificates modulo 83. -/
noncomputable def e83x2058 : Entry := ⟨((-140,205,1220),(-1195,-340,-80),(-320,1180,-235)),2,0,40⟩
/-- Rotation entry 2059 in the panel certificates modulo 83. -/
noncomputable def e83x2059 : Entry := ⟨((-1085,520,320),(-520,-445,-1040),(-320,-1040,605)),2,0,67⟩
/-- Rotation entry 2060 in the panel certificates modulo 83. -/
noncomputable def e83x2060 : Entry := ⟨((1180,40,395),(380,245,-1160),(-115,1220,220)),2,0,70⟩
/-- Rotation entry 2061 in the panel certificates modulo 83. -/
noncomputable def e83x2061 : Entry := ⟨((980,755,-140),(715,-980,-280),(280,-140,1205)),2,0,79⟩
/-- Rotation entry 2062 in the panel certificates modulo 83. -/
noncomputable def e83x2062 : Entry := ⟨((-755,-140,980),(-140,-1205,-280),(-980,280,-715)),2,0,81⟩
/-- Rotation entry 2063 in the panel certificates modulo 83. -/
noncomputable def e83x2063 : Entry := ⟨((395,-740,920),(1060,-205,-620),(520,980,565)),3,0,1⟩
/-- Rotation entry 2064 in the panel certificates modulo 83. -/
noncomputable def e83x2064 : Entry := ⟨((-1180,40,395),(-380,245,-1160),(115,1220,220)),3,0,71⟩
/-- Rotation entry 2065 in the panel certificates modulo 83. -/
noncomputable def e83x2065 : Entry := ⟨((-980,755,-140),(-715,-980,-280),(-280,-140,1205)),3,0,74⟩
/-- Rotation entry 2066 in the panel certificates modulo 83. -/
noncomputable def e83x2066 : Entry := ⟨((-520,-980,565),(395,-740,-920),(1060,-205,620)),4,0,2⟩
/-- Rotation entry 2067 in the panel certificates modulo 83. -/
noncomputable def e83x2067 : Entry := ⟨((-640,220,1045),(-220,1165,-380),(-1045,-380,-560)),4,0,12⟩
/-- Rotation entry 2068 in the panel certificates modulo 83. -/
noncomputable def e83x2068 : Entry := ⟨((620,1075,100),(725,-500,880),(-800,380,875)),4,0,38⟩
/-- Rotation entry 2069 in the panel certificates modulo 83. -/
noncomputable def e83x2069 : Entry := ⟨((-755,140,980),(-980,-280,-715),(-140,1205,-280)),4,0,67⟩
/-- Rotation entry 2070 in the panel certificates modulo 83. -/
noncomputable def e83x2070 : Entry := ⟨((280,-715,980),(140,-980,-755),(-1205,-280,140)),4,0,70⟩
/-- Rotation entry 2071 in the panel certificates modulo 83. -/
noncomputable def e83x2071 : Entry := ⟨((320,-1085,520),(1040,520,445),(-605,320,1040)),4,0,74⟩
/-- Rotation entry 2072 in the panel certificates modulo 83. -/
noncomputable def e83x2072 : Entry := ⟨((1075,500,380),(620,-725,-800),(100,-880,875)),4,0,79⟩
/-- Rotation entry 2073 in the panel certificates modulo 83. -/
noncomputable def e83x2073 : Entry := ⟨((-320,1040,605),(-1085,-520,320),(-520,445,-1040)),4,0,81⟩
/-- Rotation entry 2074 in the panel certificates modulo 83. -/
noncomputable def e83x2074 : Entry := ⟨((927,186,810),(270,-1215,-30),(-786,-198,945)),0,1,2⟩
/-- Rotation entry 2075 in the panel certificates modulo 83. -/
noncomputable def e83x2075 : Entry := ⟨((-225,1050,630),(1134,-63,510),(-462,-666,945)),0,1,12⟩
/-- Rotation entry 2076 in the panel certificates modulo 83. -/
noncomputable def e83x2076 : Entry := ⟨((-630,510,945),(-78,1071,-630),(1071,378,510)),0,1,39⟩
/-- Rotation entry 2077 in the panel certificates modulo 83. -/
noncomputable def e83x2077 : Entry := ⟨((1026,543,450),(705,-810,-630),(18,774,-975)),0,1,40⟩
/-- Rotation entry 2078 in the panel certificates modulo 83. -/
noncomputable def e83x2078 : Entry := ⟨((1158,-81,450),(369,-558,-1050),(270,1110,-495)),0,1,76⟩
/-- Rotation entry 2079 in the panel certificates modulo 83. -/
noncomputable def e83x2079 : Entry := ⟨((-726,882,495),(-990,-495,-570),(207,726,-990)),0,1,77⟩
/-- Rotation entry 2080 in the panel certificates modulo 83. -/
noncomputable def e83x2080 : Entry := ⟨((-725,-800,620),(404,-928,-725),(928,-221,800)),2,1,84⟩
/-- Rotation entry 2081 in the panel certificates modulo 83. -/
noncomputable def e83x2081 : Entry := ⟨((-469,-608,980),(-1108,-56,-565),(320,-1085,-520)),3,4,77⟩
/-- Rotation entry 2082 in the panel certificates modulo 83. -/
noncomputable def e83x2082 : Entry := ⟨((-208,619,1060),(-445,-1040,520),(-1144,292,-395)),4,4,71⟩
/-- Rotation entry 2083 in the panel certificates modulo 83. -/
noncomputable def e83x2083 : Entry := ⟨((-220,1165,-380),(640,-220,-1045),(1045,380,560)),4,0,12⟩
/-- Rotation entry 2084 in the panel certificates modulo 83. -/
noncomputable def e83x2084 : Entry := ⟨((-245,1220,-40),(1160,220,-395),(380,115,1180)),4,0,49⟩
/-- Rotation entry 2085 in the panel certificates modulo 83. -/
noncomputable def e83x2085 : Entry := ⟨((630,1071,-78),(-945,510,-630),(-510,378,1071)),0,6,53⟩
/-- Rotation entry 2086 in the panel certificates modulo 83. -/
noncomputable def e83x2086 : Entry := ⟨((380,220,1165),(560,1045,-380),(1045,-640,-220)),4,0,28⟩
/-- Rotation entry 2087 in the panel certificates modulo 83. -/
noncomputable def e83x2087 : Entry := ⟨((-495,882,-726),(-990,-726,-207),(-570,495,990)),0,6,72⟩
/-- Rotation entry 2088 in the panel certificates modulo 83. -/
noncomputable def e83x2088 : Entry := ⟨((640,1067,44),(605,-320,-1040),(880,-556,683)),4,6,74⟩
/-- Rotation entry 2089 in the panel certificates modulo 83. -/
noncomputable def e83x2089 : Entry := ⟨((810,738,591),(705,-990,270),(-630,-159,1062)),0,6,73⟩
/-- Rotation entry 2090 in the panel certificates modulo 83. -/
noncomputable def e83x2090 : Entry := ⟨((630,1062,159),(810,-591,738),(-705,270,990)),0,6,77⟩
/-- Rotation entry 2091 in the panel certificates modulo 83. -/
noncomputable def e83x2091 : Entry := ⟨((-630,945,-510),(810,30,-945),(705,810,630)),0,0,37⟩
/-- Rotation entry 2092 in the panel certificates modulo 83. -/
noncomputable def e83x2092 : Entry := ⟨((-800,-725,620),(-875,880,-100),(380,500,1075)),2,0,61⟩
/-- Rotation entry 2093 in the panel certificates modulo 83. -/
noncomputable def e83x2093 : Entry := ⟨((-245,-380,1160),(-1220,115,-220),(-40,-1180,-395)),2,0,73⟩
/-- Rotation entry 2094 in the panel certificates modulo 83. -/
noncomputable def e83x2094 : Entry := ⟨((-920,-835,80),(-355,280,-1160),(-760,880,445)),4,0,5⟩
/-- Rotation entry 2095 in the panel certificates modulo 83. -/
noncomputable def e83x2095 : Entry := ⟨((630,-450,975),(450,1137,234),(-975,234,738)),0,6,12⟩
/-- Rotation entry 2096 in the panel certificates modulo 83. -/
noncomputable def e83x2096 : Entry := ⟨((225,1134,-462),(1050,63,666),(-630,510,945)),0,6,39⟩
/-- Rotation entry 2097 in the panel certificates modulo 83. -/
noncomputable def e83x2097 : Entry := ⟨((-495,726,882),(990,-207,726),(570,990,-495)),0,6,70⟩
/-- Rotation entry 2098 in the panel certificates modulo 83. -/
noncomputable def e83x2098 : Entry := ⟨((115,-380,1180),(1220,245,-40),(-220,1160,395)),1,0,37⟩
/-- Rotation entry 2099 in the panel certificates modulo 83. -/
noncomputable def e83x2099 : Entry := ⟨((-725,-800,620),(-500,-380,-1075),(-880,875,100)),2,0,84⟩
/-- Rotation entry 2100 in the panel certificates modulo 83. -/
noncomputable def e83x2100 : Entry := ⟨((140,205,1220),(1195,-340,-80),(320,1180,-235)),3,0,37⟩
/-- Rotation entry 2101 in the panel certificates modulo 83. -/
noncomputable def e83x2101 : Entry := ⟨((-1040,605,320),(-520,-320,-1085),(445,1040,-520)),4,0,71⟩
/-- Rotation entry 2102 in the panel certificates modulo 83. -/
noncomputable def e83x2102 : Entry := ⟨((220,-115,1220),(395,1180,40),(1160,-380,-245)),4,0,84⟩
/-- Rotation entry 2103 in the panel certificates modulo 83. -/
noncomputable def e83x2103 : Entry := ⟨((-810,-30,945),(-81,1242,-30),(-942,-81,-810)),0,1,37⟩
/-- Rotation entry 2104 in the panel certificates modulo 83. -/
noncomputable def e83x2104 : Entry := ⟨((-1110,495,270),(513,1134,30),(234,-138,1215)),0,1,81⟩
/-- Rotation entry 2105 in the panel certificates modulo 83. -/
noncomputable def e83x2105 : Entry := ⟨((-1026,543,450),(-705,-810,-630),(-18,774,-975)),0,4,37⟩
/-- Rotation entry 2106 in the panel certificates modulo 83. -/
noncomputable def e83x2106 : Entry := ⟨((-1158,-81,450),(-369,-558,-1050),(-270,1110,-495)),0,4,77⟩
/-- Rotation entry 2107 in the panel certificates modulo 83. -/
noncomputable def e83x2107 : Entry := ⟨((208,619,1060),(445,-1040,520),(1144,292,-395)),1,1,70⟩
/-- Rotation entry 2108 in the panel certificates modulo 83. -/
noncomputable def e83x2108 : Entry := ⟨((469,-608,980),(1108,-56,-565),(-320,-1085,-520)),2,1,76⟩
/-- Rotation entry 2109 in the panel certificates modulo 83. -/
noncomputable def e83x2109 : Entry := ⟨((725,-800,620),(-404,-928,-725),(-928,-221,800)),3,4,81⟩
/-- Rotation entry 2110 in the panel certificates modulo 83. -/
noncomputable def e83x2110 : Entry := ⟨((830,-830,415),(830,913,166),(-415,166,1162)),4,6,0⟩
/-- Rotation entry 2111 in the panel certificates modulo 83. -/
noncomputable def e83x2111 : Entry := ⟨((235,-80,1220),(-1180,-340,205),(320,-1195,-140)),2,0,19⟩
/-- Rotation entry 2112 in the panel certificates modulo 83. -/
noncomputable def e83x2112 : Entry := ⟨((-990,705,270),(-753,-954,-270),(-54,378,-1185)),0,1,70⟩
/-- Rotation entry 2113 in the panel certificates modulo 83. -/
noncomputable def e83x2113 : Entry := ⟨((-1158,81,450),(-270,-1110,-495),(369,-558,1050)),0,1,79⟩
/-- Rotation entry 2114 in the panel certificates modulo 83. -/
noncomputable def e83x2114 : Entry := ⟨((-630,510,945),(225,1134,-462),(-1050,-63,-666)),0,6,39⟩
/-- Rotation entry 2115 in the panel certificates modulo 83. -/
noncomputable def e83x2115 : Entry := ⟨((-810,-591,738),(630,-1062,-159),(-705,-270,-990)),0,6,76⟩
/-- Rotation entry 2116 in the panel certificates modulo 83. -/
noncomputable def e83x2116 : Entry := ⟨((740,-868,499),(980,755,-140),(-205,476,1132)),2,6,79⟩
/-- Rotation entry 2117 in the panel certificates modulo 83. -/
noncomputable def e83x2117 : Entry := ⟨((340,1180,205),(-80,235,-1220),(-1195,320,140)),1,0,11⟩
/-- Rotation entry 2118 in the panel certificates modulo 83. -/
noncomputable def e83x2118 : Entry := ⟨((880,760,445),(280,355,-1160),(-835,920,80)),1,0,19⟩
/-- Rotation entry 2119 in the panel certificates modulo 83. -/
noncomputable def e83x2119 : Entry := ⟨((700,-755,700),(1000,700,-245),(-245,700,1000)),1,0,29⟩
/-- Rotation entry 2120 in the panel certificates modulo 83. -/
noncomputable def e83x2120 : Entry := ⟨((280,835,880),(355,-920,760),(1160,80,-445)),1,0,40⟩
/-- Rotation entry 2121 in the panel certificates modulo 83. -/
noncomputable def e83x2121 : Entry := ⟨((-1160,-395,220),(380,-1180,-115),(245,-40,1220)),1,0,43⟩
/-- Rotation entry 2122 in the panel certificates modulo 83. -/
noncomputable def e83x2122 : Entry := ⟨((-445,1160,80),(760,355,-920),(880,280,835)),1,0,50⟩
/-- Rotation entry 2123 in the panel certificates modulo 83. -/
noncomputable def e83x2123 : Entry := ⟨((-920,760,355),(-80,445,-1160),(835,880,280)),1,0,53⟩
/-- Rotation entry 2124 in the panel certificates modulo 83. -/
noncomputable def e83x2124 : Entry := ⟨((355,280,1160),(-760,-880,445),(920,-835,-80)),2,0,11⟩
/-- Rotation entry 2125 in the panel certificates modulo 83. -/
noncomputable def e83x2125 : Entry := ⟨((-620,1060,-205),(-565,-520,-980),(-920,-395,740)),2,0,29⟩
/-- Rotation entry 2126 in the panel certificates modulo 83. -/
noncomputable def e83x2126 : Entry := ⟨((-380,-800,875),(1075,-620,-100),(-500,-725,-880)),2,0,50⟩
/-- Rotation entry 2127 in the panel certificates modulo 83. -/
noncomputable def e83x2127 : Entry := ⟨((126,1218,225),(-1050,225,-630),(-657,-126,1050)),0,1,19⟩
/-- Rotation entry 2128 in the panel certificates modulo 83. -/
noncomputable def e83x2128 : Entry := ⟨((975,450,630),(-18,1026,-705),(-774,543,810)),0,1,26⟩
/-- Rotation entry 2129 in the panel certificates modulo 83. -/
noncomputable def e83x2129 : Entry := ⟨((-18,-774,975),(705,-810,-630),(-1026,-543,-450)),0,1,40⟩
/-- Rotation entry 2130 in the panel certificates modulo 83. -/
noncomputable def e83x2130 : Entry := ⟨((-591,1062,-270),(810,630,705),(-738,-159,990)),0,1,43⟩
/-- Rotation entry 2131 in the panel certificates modulo 83. -/
noncomputable def e83x2131 : Entry := ⟨((-81,942,810),(1242,81,30),(-30,810,-945)),0,1,49⟩
/-- Rotation entry 2132 in the panel certificates modulo 83. -/
noncomputable def e83x2132 : Entry := ⟨((738,159,990),(591,-1062,-270),(810,630,-705)),0,1,53⟩
/-- Rotation entry 2133 in the panel certificates modulo 83. -/
noncomputable def e83x2133 : Entry := ⟨((-1158,81,-450),(270,1110,-495),(-369,558,1050)),0,1,76⟩
/-- Rotation entry 2134 in the panel certificates modulo 83. -/
noncomputable def e83x2134 : Entry := ⟨((270,369,1158),(495,1050,-450),(-1110,558,81)),0,6,19⟩
/-- Rotation entry 2135 in the panel certificates modulo 83. -/
noncomputable def e83x2135 : Entry := ⟨((620,-100,1075),(-205,-1228,4),(1060,-179,-628)),2,6,37⟩
/-- Rotation entry 2136 in the panel certificates modulo 83. -/
noncomputable def e83x2136 : Entry := ⟨((-945,510,-630),(510,-378,-1071),(630,1071,-78)),0,6,53⟩
/-- Rotation entry 2137 in the panel certificates modulo 83. -/
noncomputable def e83x2137 : Entry := ⟨((-920,-835,80),(355,-280,1160),(-760,880,445)),4,0,5⟩
/-- Rotation entry 2138 in the panel certificates modulo 83. -/
noncomputable def e83x2138 : Entry := ⟨((-1215,-198,186),(30,-945,-810),(270,-786,927)),0,5,53⟩
/-- Rotation entry 2139 in the panel certificates modulo 83. -/
noncomputable def e83x2139 : Entry := ⟨((-395,1060,-520),(740,-205,-980),(-920,-620,-565)),2,0,27⟩
/-- Rotation entry 2140 in the panel certificates modulo 83. -/
noncomputable def e83x2140 : Entry := ⟨((-445,-760,880),(-80,-920,-835),(-1160,355,-280)),2,0,28⟩
/-- Rotation entry 2141 in the panel certificates modulo 83. -/
noncomputable def e83x2141 : Entry := ⟨((-115,1220,220),(-1180,-40,-395),(380,245,-1160)),2,0,70⟩
/-- Rotation entry 2142 in the panel certificates modulo 83. -/
noncomputable def e83x2142 : Entry := ⟨((-800,-620,725),(380,-1075,-500),(875,-100,880)),2,0,71⟩
/-- Rotation entry 2143 in the panel certificates modulo 83. -/
noncomputable def e83x2143 : Entry := ⟨((630,225,1050),(945,462,-666),(-510,1134,63)),0,6,21⟩
/-- Rotation entry 2144 in the panel certificates modulo 83. -/
noncomputable def e83x2144 : Entry := ⟨((1162,166,-415),(415,-830,830),(166,913,830)),2,1,0⟩
/-- Rotation entry 2145 in the panel certificates modulo 83. -/
noncomputable def e83x2145 : Entry := ⟨((-630,-450,-975),(-1050,495,450),(225,1050,-630)),0,0,6⟩
/-- Rotation entry 2146 in the panel certificates modulo 83. -/
noncomputable def e83x2146 : Entry := ⟨((1215,-270,30),(270,1185,-270),(-30,-270,-1215)),0,0,30⟩
/-- Rotation entry 2147 in the panel certificates modulo 83. -/
noncomputable def e83x2147 : Entry := ⟨((-270,1185,-270),(-1215,-270,30),(30,-270,-1215)),0,0,35⟩
/-- Rotation entry 2148 in the panel certificates modulo 83. -/
noncomputable def e83x2148 : Entry := ⟨((-810,30,-945),(630,945,-510),(705,-810,-630)),0,0,40⟩
/-- Rotation entry 2149 in the panel certificates modulo 83. -/
noncomputable def e83x2149 : Entry := ⟨((810,-630,-705),(-30,-945,810),(945,510,630)),0,0,46⟩
/-- Rotation entry 2150 in the panel certificates modulo 83. -/
noncomputable def e83x2150 : Entry := ⟨((-630,510,-945),(-705,630,810),(810,945,-30)),0,0,57⟩
/-- Rotation entry 2151 in the panel certificates modulo 83. -/
noncomputable def e83x2151 : Entry := ⟨((630,510,-945),(705,630,810),(-810,945,-30)),0,0,60⟩
/-- Rotation entry 2152 in the panel certificates modulo 83. -/
noncomputable def e83x2152 : Entry := ⟨((495,1110,-270),(-570,495,990),(-990,270,-705)),0,0,72⟩
/-- Rotation entry 2153 in the panel certificates modulo 83. -/
noncomputable def e83x2153 : Entry := ⟨((990,570,495),(-705,990,270),(270,495,-1110)),0,0,75⟩
/-- Rotation entry 2154 in the panel certificates modulo 83. -/
noncomputable def e83x2154 : Entry := ⟨((-640,220,-1045),(-1045,-380,560),(220,-1165,-380)),3,0,11⟩
/-- Rotation entry 2155 in the panel certificates modulo 83. -/
noncomputable def e83x2155 : Entry := ⟨((1180,-340,205),(-235,-80,1220),(320,1195,140)),3,0,14⟩
/-- Rotation entry 2156 in the panel certificates modulo 83. -/
noncomputable def e83x2156 : Entry := ⟨((1165,-220,-380),(380,1045,560),(-220,640,-1045)),3,0,19⟩
/-- Rotation entry 2157 in the panel certificates modulo 83. -/
noncomputable def e83x2157 : Entry := ⟨((-205,340,-1180),(140,1195,320),(-1220,80,235)),3,0,28⟩
/-- Rotation entry 2158 in the panel certificates modulo 83. -/
noncomputable def e83x2158 : Entry := ⟨((980,565,-520),(740,-920,395),(-205,-620,-1060)),3,0,32⟩
/-- Rotation entry 2159 in the panel certificates modulo 83. -/
noncomputable def e83x2159 : Entry := ⟨((-280,880,-835),(-1160,-445,-80),(355,-760,-920)),3,0,38⟩
/-- Rotation entry 2160 in the panel certificates modulo 83. -/
noncomputable def e83x2160 : Entry := ⟨((100,-1075,-620),(-880,-500,725),(-875,380,-800)),3,0,43⟩
/-- Rotation entry 2161 in the panel certificates modulo 83. -/
noncomputable def e83x2161 : Entry := ⟨((500,-380,-1075),(725,-800,620),(-880,-875,-100)),3,0,81⟩
/-- Rotation entry 2162 in the panel certificates modulo 83. -/
noncomputable def e83x2162 : Entry := ⟨((1185,-270,270),(-378,-954,705),(54,-753,-990)),0,1,3⟩
/-- Rotation entry 2163 in the panel certificates modulo 83. -/
noncomputable def e83x2163 : Entry := ⟨((1134,-63,510),(-225,1050,630),(462,666,-945)),0,1,12⟩
/-- Rotation entry 2164 in the panel certificates modulo 83. -/
noncomputable def e83x2164 : Entry := ⟨((18,-1026,-705),(-774,543,-810),(975,450,-630)),0,1,25⟩
/-- Rotation entry 2165 in the panel certificates modulo 83. -/
noncomputable def e83x2165 : Entry := ⟨((-78,1071,-630),(-630,510,945),(-1071,-378,-510)),0,1,39⟩
/-- Rotation entry 2166 in the panel certificates modulo 83. -/
noncomputable def e83x2166 : Entry := ⟨((510,-945,-630),(-1134,-462,-225),(-63,666,-1050)),0,1,44⟩
/-- Rotation entry 2167 in the panel certificates modulo 83. -/
noncomputable def e83x2167 : Entry := ⟨((1242,81,30),(-81,942,810),(30,-810,945)),0,1,49⟩
/-- Rotation entry 2168 in the panel certificates modulo 83. -/
noncomputable def e83x2168 : Entry := ⟨((495,-990,-570),(726,-207,990),(882,726,-495)),0,1,66⟩
/-- Rotation entry 2169 in the panel certificates modulo 83. -/
noncomputable def e83x2169 : Entry := ⟨((990,495,-570),(-726,882,-495),(207,726,990)),0,1,74⟩
/-- Rotation entry 2170 in the panel certificates modulo 83. -/
noncomputable def e83x2170 : Entry := ⟨((157,-424,-1160),(-920,740,-395),(-824,-907,220)),3,1,31⟩
/-- Rotation entry 2171 in the panel certificates modulo 83. -/
noncomputable def e83x2171 : Entry := ⟨((1136,-452,-235),(-445,-1160,80),(248,-11,1220)),3,1,41⟩
/-- Rotation entry 2172 in the panel certificates modulo 83. -/
noncomputable def e83x2172 : Entry := ⟨((-619,208,-1060),(-1040,-445,520),(-292,1144,395)),3,1,78⟩
/-- Rotation entry 2173 in the panel certificates modulo 83. -/
noncomputable def e83x2173 : Entry := ⟨((630,-450,-975),(1050,495,450),(-225,1050,-630)),0,0,11⟩
/-- Rotation entry 2174 in the panel certificates modulo 83. -/
noncomputable def e83x2174 : Entry := ⟨((1180,-340,205),(-320,-1195,-140),(235,80,-1220)),3,0,14⟩
/-- Rotation entry 2175 in the panel certificates modulo 83. -/
noncomputable def e83x2175 : Entry := ⟨((1195,-340,-80),(140,205,1220),(-320,-1180,235)),3,0,37⟩
/-- Rotation entry 2176 in the panel certificates modulo 83. -/
noncomputable def e83x2176 : Entry := ⟨((-605,1040,-320),(320,520,1085),(1040,445,-520)),3,0,78⟩
/-- Rotation entry 2177 in the panel certificates modulo 83. -/
noncomputable def e83x2177 : Entry := ⟨((913,-166,-830),(-166,1162,-415),(830,415,830)),3,1,0⟩
/-- Rotation entry 2178 in the panel certificates modulo 83. -/
noncomputable def e83x2178 : Entry := ⟨((415,166,-1162),(-830,913,-166),(830,830,415)),2,5,0⟩
/-- Rotation entry 2179 in the panel certificates modulo 83. -/
noncomputable def e83x2179 : Entry := ⟨((630,-510,-945),(810,945,30),(705,-630,810)),0,0,39⟩
/-- Rotation entry 2180 in the panel certificates modulo 83. -/
noncomputable def e83x2180 : Entry := ⟨((-810,-630,-705),(30,-945,810),(-945,510,630)),0,0,43⟩
/-- Rotation entry 2181 in the panel certificates modulo 83. -/
noncomputable def e83x2181 : Entry := ⟨((245,1000,-700),(-1000,-245,-700),(700,-700,-755)),3,0,33⟩
/-- Rotation entry 2182 in the panel certificates modulo 83. -/
noncomputable def e83x2182 : Entry := ⟨((605,640,-880),(-880,880,35),(-640,-605,-880)),3,0,34⟩
/-- Rotation entry 2183 in the panel certificates modulo 83. -/
noncomputable def e83x2183 : Entry := ⟨((620,100,-1075),(800,-875,380),(725,880,500)),3,0,40⟩
/-- Rotation entry 2184 in the panel certificates modulo 83. -/
noncomputable def e83x2184 : Entry := ⟨((-880,280,-835),(-445,-1160,80),(-760,355,920)),3,0,41⟩
/-- Rotation entry 2185 in the panel certificates modulo 83. -/
noncomputable def e83x2185 : Entry := ⟨((1220,-140,-205),(80,1195,-340),(-235,-320,-1180)),3,0,48⟩
/-- Rotation entry 2186 in the panel certificates modulo 83. -/
noncomputable def e83x2186 : Entry := ⟨((100,-880,-875),(1075,500,-380),(-620,725,-800)),3,0,76⟩
/-- Rotation entry 2187 in the panel certificates modulo 83. -/
noncomputable def e83x2187 : Entry := ⟨((1110,513,234),(495,-1134,138),(270,-30,-1215)),0,5,3⟩
/-- Rotation entry 2188 in the panel certificates modulo 83. -/
noncomputable def e83x2188 : Entry := ⟨((-270,-270,-1185),(-705,-954,378),(-990,753,54)),0,5,31⟩
/-- Rotation entry 2189 in the panel certificates modulo 83. -/
noncomputable def e83x2189 : Entry := ⟨((990,-738,-159),(705,810,630),(270,591,-1062)),0,5,37⟩
/-- Rotation entry 2190 in the panel certificates modulo 83. -/
noncomputable def e83x2190 : Entry := ⟨((990,-207,-726),(495,-726,882),(570,990,495)),0,5,64⟩
/-- Rotation entry 2191 in the panel certificates modulo 83. -/
noncomputable def e83x2191 : Entry := ⟨((-30,-513,-1134),(270,-1110,495),(1215,234,-138)),0,5,77⟩
/-- Rotation entry 2192 in the panel certificates modulo 83. -/
noncomputable def e83x2192 : Entry := ⟨((830,-415,-830),(415,1162,-166),(-830,166,-913)),2,6,0⟩
/-- Rotation entry 2193 in the panel certificates modulo 83. -/
noncomputable def e83x2193 : Entry := ⟨((-830,-415,-830),(-415,1162,-166),(830,166,-913)),3,6,0⟩
/-- Rotation entry 2194 in the panel certificates modulo 83. -/
noncomputable def e83x2194 : Entry := ⟨((-415,166,-1162),(830,913,-166),(-830,830,415)),3,5,0⟩
/-- Rotation entry 2195 in the panel certificates modulo 83. -/
noncomputable def e83x2195 : Entry := ⟨((270,1185,-270),(1215,-270,30),(-30,-270,-1215)),0,0,30⟩
/-- Rotation entry 2196 in the panel certificates modulo 83. -/
noncomputable def e83x2196 : Entry := ⟨((-1215,-270,30),(-270,1185,-270),(30,-270,-1215)),0,0,35⟩
/-- Rotation entry 2197 in the panel certificates modulo 83. -/
noncomputable def e83x2197 : Entry := ⟨((-630,-510,-945),(-810,945,30),(-705,-630,810)),0,0,38⟩
/-- Rotation entry 2198 in the panel certificates modulo 83. -/
noncomputable def e83x2198 : Entry := ⟨((-495,1110,-270),(570,495,990),(990,270,-705)),0,0,69⟩
/-- Rotation entry 2199 in the panel certificates modulo 83. -/
noncomputable def e83x2199 : Entry := ⟨((-605,640,-880),(880,880,35),(640,-605,-880)),2,0,31⟩
/-- Rotation entry 2200 in the panel certificates modulo 83. -/
noncomputable def e83x2200 : Entry := ⟨((-245,1000,-700),(1000,-245,-700),(-700,-700,-755)),2,0,32⟩
/-- Rotation entry 2201 in the panel certificates modulo 83. -/
noncomputable def e83x2201 : Entry := ⟨((-980,565,-520),(-740,-920,395),(205,-620,-1060)),2,0,33⟩
/-- Rotation entry 2202 in the panel certificates modulo 83. -/
noncomputable def e83x2202 : Entry := ⟨((-620,100,-1075),(-800,-875,380),(-725,880,500)),2,0,37⟩
/-- Rotation entry 2203 in the panel certificates modulo 83. -/
noncomputable def e83x2203 : Entry := ⟨((280,880,-835),(1160,-445,-80),(-355,-760,-920)),2,0,39⟩
/-- Rotation entry 2204 in the panel certificates modulo 83. -/
noncomputable def e83x2204 : Entry := ⟨((-1220,-140,-205),(-80,1195,-340),(235,-320,-1180)),2,0,41⟩
/-- Rotation entry 2205 in the panel certificates modulo 83. -/
noncomputable def e83x2205 : Entry := ⟨((880,280,-835),(445,-1160,80),(760,355,920)),2,0,48⟩
/-- Rotation entry 2206 in the panel certificates modulo 83. -/
noncomputable def e83x2206 : Entry := ⟨((605,1040,-320),(-320,520,1085),(-1040,445,-520)),2,0,75⟩
/-- Rotation entry 2207 in the panel certificates modulo 83. -/
noncomputable def e83x2207 : Entry := ⟨((-100,-880,-875),(-1075,500,-380),(620,725,-800)),2,0,77⟩
/-- Rotation entry 2208 in the panel certificates modulo 83. -/
noncomputable def e83x2208 : Entry := ⟨((-1110,513,234),(-495,-1134,138),(-270,-30,-1215)),0,5,2⟩
/-- Rotation entry 2209 in the panel certificates modulo 83. -/
noncomputable def e83x2209 : Entry := ⟨((270,-270,-1185),(705,-954,378),(990,753,54)),0,5,34⟩
/-- Rotation entry 2210 in the panel certificates modulo 83. -/
noncomputable def e83x2210 : Entry := ⟨((-990,-738,-159),(-705,810,630),(-270,591,-1062)),0,5,40⟩
/-- Rotation entry 2211 in the panel certificates modulo 83. -/
noncomputable def e83x2211 : Entry := ⟨((-990,-207,-726),(-495,-726,882),(-570,990,495)),0,5,65⟩
/-- Rotation entry 2212 in the panel certificates modulo 83. -/
noncomputable def e83x2212 : Entry := ⟨((30,-513,-1134),(-270,-1110,495),(-1215,234,-138)),0,5,76⟩
/-- Rotation entry 2213 in the panel certificates modulo 83. -/
noncomputable def e83x2213 : Entry := ⟨((-1162,166,-415),(-415,-830,830),(-166,913,830)),3,4,0⟩
/-- Rotation entry 2214 in the panel certificates modulo 83. -/
noncomputable def e83x2214 : Entry := ⟨((-913,-166,-830),(166,1162,-415),(-830,415,830)),2,4,0⟩
/-- Rotation entry 2215 in the panel certificates modulo 83. -/
noncomputable def e83x2215 : Entry := ⟨((810,30,-945),(-630,945,-510),(-705,-810,-630)),0,0,37⟩
/-- Rotation entry 2216 in the panel certificates modulo 83. -/
noncomputable def e83x2216 : Entry := ⟨((-990,570,495),(705,990,270),(-270,495,-1110)),0,0,78⟩
/-- Rotation entry 2217 in the panel certificates modulo 83. -/
noncomputable def e83x2217 : Entry := ⟨((-1180,-340,205),(320,-1195,-140),(-235,80,-1220)),2,0,19⟩
/-- Rotation entry 2218 in the panel certificates modulo 83. -/
noncomputable def e83x2218 : Entry := ⟨((-1195,-340,-80),(-140,205,1220),(320,-1180,235)),2,0,40⟩
/-- Rotation entry 2219 in the panel certificates modulo 83. -/
noncomputable def e83x2219 : Entry := ⟨((-100,-1075,-620),(880,-500,725),(875,380,-800)),2,0,46⟩
/-- Rotation entry 2220 in the panel certificates modulo 83. -/
noncomputable def e83x2220 : Entry := ⟨((-500,-380,-1075),(-725,-800,620),(880,-875,-100)),2,0,84⟩
/-- Rotation entry 2221 in the panel certificates modulo 83. -/
noncomputable def e83x2221 : Entry := ⟨((-1185,-270,270),(378,-954,705),(-54,-753,-990)),0,4,2⟩
/-- Rotation entry 2222 in the panel certificates modulo 83. -/
noncomputable def e83x2222 : Entry := ⟨((-18,-1026,-705),(774,543,-810),(-975,450,-630)),0,4,24⟩
/-- Rotation entry 2223 in the panel certificates modulo 83. -/
noncomputable def e83x2223 : Entry := ⟨((78,1071,-630),(630,510,945),(1071,-378,-510)),0,4,38⟩
/-- Rotation entry 2224 in the panel certificates modulo 83. -/
noncomputable def e83x2224 : Entry := ⟨((-510,-945,-630),(1134,-462,-225),(63,666,-1050)),0,4,45⟩
/-- Rotation entry 2225 in the panel certificates modulo 83. -/
noncomputable def e83x2225 : Entry := ⟨((-495,-990,-570),(-726,-207,990),(-882,726,-495)),0,4,63⟩
/-- Rotation entry 2226 in the panel certificates modulo 83. -/
noncomputable def e83x2226 : Entry := ⟨((-157,-424,-1160),(920,740,-395),(824,-907,220)),2,4,34⟩
/-- Rotation entry 2227 in the panel certificates modulo 83. -/
noncomputable def e83x2227 : Entry := ⟨((640,220,-1045),(1045,-380,560),(-220,-1165,-380)),2,0,6⟩
/-- Rotation entry 2228 in the panel certificates modulo 83. -/
noncomputable def e83x2228 : Entry := ⟨((-1165,-220,-380),(-380,1045,560),(220,640,-1045)),2,0,14⟩
/-- Rotation entry 2229 in the panel certificates modulo 83. -/
noncomputable def e83x2229 : Entry := ⟨((-1180,-340,205),(235,-80,1220),(-320,1195,140)),2,0,19⟩
/-- Rotation entry 2230 in the panel certificates modulo 83. -/
noncomputable def e83x2230 : Entry := ⟨((205,340,-1180),(-140,1195,320),(1220,80,235)),2,0,21⟩
/-- Rotation entry 2231 in the panel certificates modulo 83. -/
noncomputable def e83x2231 : Entry := ⟨((-1134,-63,510),(225,1050,630),(-462,666,-945)),0,4,5⟩
/-- Rotation entry 2232 in the panel certificates modulo 83. -/
noncomputable def e83x2232 : Entry := ⟨((-1242,81,30),(81,942,810),(-30,-810,945)),0,4,56⟩
/-- Rotation entry 2233 in the panel certificates modulo 83. -/
noncomputable def e83x2233 : Entry := ⟨((-990,495,-570),(726,882,-495),(207,-726,-990)),0,4,79⟩
/-- Rotation entry 2234 in the panel certificates modulo 83. -/
noncomputable def e83x2234 : Entry := ⟨((-1136,-452,-235),(445,-1160,80),(-248,-11,1220)),2,4,48⟩
/-- Rotation entry 2235 in the panel certificates modulo 83. -/
noncomputable def e83x2235 : Entry := ⟨((619,208,-1060),(1040,-445,520),(292,1144,395)),2,4,75⟩
/-- Rotation entry 2236 in the panel certificates modulo 83. -/
noncomputable def e83x2236 : Entry := ⟨((166,830,-913),(415,830,830),(1162,-415,-166)),4,3,0⟩
/-- Rotation entry 2237 in the panel certificates modulo 83. -/
noncomputable def e83x2237 : Entry := ⟨((-166,-913,830),(-415,830,830),(-1162,-166,-415)),1,1,0⟩
/-- Rotation entry 2238 in the panel certificates modulo 83. -/
noncomputable def e83x2238 : Entry := ⟨((340,1180,-205),(80,-235,-1220),(1195,-320,140)),2,0,12⟩
/-- Rotation entry 2239 in the panel certificates modulo 83. -/
noncomputable def e83x2239 : Entry := ⟨((-445,1040,520),(520,-320,1085),(-1040,-605,320)),2,0,64⟩
/-- Rotation entry 2240 in the panel certificates modulo 83. -/
noncomputable def e83x2240 : Entry := ⟨((1062,270,-591),(630,-705,810),(159,990,738)),0,3,50⟩
/-- Rotation entry 2241 in the panel certificates modulo 83. -/
noncomputable def e83x2241 : Entry := ⟨((810,945,-30),(81,-30,1242),(-942,810,81)),0,3,57⟩
/-- Rotation entry 2242 in the panel certificates modulo 83. -/
noncomputable def e83x2242 : Entry := ⟨((270,1215,-30),(-1110,234,-513),(495,-138,-1134)),0,5,4⟩
/-- Rotation entry 2243 in the panel certificates modulo 83. -/
noncomputable def e83x2243 : Entry := ⟨((30,1242,81),(945,30,-810),(-810,81,-942)),0,5,45⟩
/-- Rotation entry 2244 in the panel certificates modulo 83. -/
noncomputable def e83x2244 : Entry := ⟨((-340,1180,-205),(-80,-235,-1220),(-1195,-320,140)),3,0,5⟩
/-- Rotation entry 2245 in the panel certificates modulo 83. -/
noncomputable def e83x2245 : Entry := ⟨((445,1040,520),(-520,-320,1085),(1040,-605,320)),3,0,65⟩
/-- Rotation entry 2246 in the panel certificates modulo 83. -/
noncomputable def e83x2246 : Entry := ⟨((-1062,270,-591),(-630,-705,810),(-159,990,738)),0,2,55⟩
/-- Rotation entry 2247 in the panel certificates modulo 83. -/
noncomputable def e83x2247 : Entry := ⟨((-810,945,-30),(-81,-30,1242),(942,810,81)),0,2,60⟩
/-- Rotation entry 2248 in the panel certificates modulo 83. -/
noncomputable def e83x2248 : Entry := ⟨((-270,1215,-30),(1110,234,-513),(-495,-138,-1134)),0,5,1⟩
/-- Rotation entry 2249 in the panel certificates modulo 83. -/
noncomputable def e83x2249 : Entry := ⟨((-30,1242,81),(-945,30,-810),(810,81,-942)),0,5,44⟩
/-- Rotation entry 2250 in the panel certificates modulo 83. -/
noncomputable def e83x2250 : Entry := ⟨((-415,-830,830),(-1162,166,-415),(166,-913,-830)),3,4,0⟩
/-- Rotation entry 2251 in the panel certificates modulo 83. -/
noncomputable def e83x2251 : Entry := ⟨((-220,-640,1045),(1165,220,380),(380,-1045,-560)),2,0,14⟩
/-- Rotation entry 2252 in the panel certificates modulo 83. -/
noncomputable def e83x2252 : Entry := ⟨((220,-395,1160),(115,1180,380),(-1220,40,245)),2,0,38⟩
/-- Rotation entry 2253 in the panel certificates modulo 83. -/
noncomputable def e83x2253 : Entry := ⟨((40,-1220,245),(-1180,-115,-380),(-395,220,1160)),2,0,55⟩
/-- Rotation entry 2254 in the panel certificates modulo 83. -/
noncomputable def e83x2254 : Entry := ⟨((395,-40,1180),(1160,245,-380),(220,-1220,-115)),2,0,82⟩
/-- Rotation entry 2255 in the panel certificates modulo 83. -/
noncomputable def e83x2255 : Entry := ⟨((-378,-954,705),(-1185,270,-270),(-54,753,990)),0,1,3⟩
/-- Rotation entry 2256 in the panel certificates modulo 83. -/
noncomputable def e83x2256 : Entry := ⟨((1050,-225,-630),(-657,-126,-1050),(-126,-1218,225)),0,1,20⟩
/-- Rotation entry 2257 in the panel certificates modulo 83. -/
noncomputable def e83x2257 : Entry := ⟨((402,-639,990),(450,1050,495),(-1089,198,570)),0,1,22⟩
/-- Rotation entry 2258 in the panel certificates modulo 83. -/
noncomputable def e83x2258 : Entry := ⟨((975,450,630),(-18,1026,-705),(774,-543,-810)),0,1,26⟩
/-- Rotation entry 2259 in the panel certificates modulo 83. -/
noncomputable def e83x2259 : Entry := ⟨((510,-945,630),(-63,666,1050),(-1134,-462,225)),0,1,54⟩
/-- Rotation entry 2260 in the panel certificates modulo 83. -/
noncomputable def e83x2260 : Entry := ⟨((270,-990,-705),(591,738,-810),(1062,-159,630)),0,1,67⟩
/-- Rotation entry 2261 in the panel certificates modulo 83. -/
noncomputable def e83x2261 : Entry := ⟨((738,-591,810),(990,270,-705),(159,1062,630)),0,1,69⟩
/-- Rotation entry 2262 in the panel certificates modulo 83. -/
noncomputable def e83x2262 : Entry := ⟨((639,-198,-1050),(990,570,495),(402,-1089,450)),0,1,75⟩
/-- Rotation entry 2263 in the panel certificates modulo 83. -/
noncomputable def e83x2263 : Entry := ⟨((-378,-54,1185),(705,990,270),(954,-753,270)),0,1,78⟩
/-- Rotation entry 2264 in the panel certificates modulo 83. -/
noncomputable def e83x2264 : Entry := ⟨((954,-753,-270),(-378,-54,-1185),(-705,-990,270)),0,1,80⟩
/-- Rotation entry 2265 in the panel certificates modulo 83. -/
noncomputable def e83x2265 : Entry := ⟨((1242,30,81),(30,945,-810),(-81,810,942)),0,2,46⟩
/-- Rotation entry 2266 in the panel certificates modulo 83. -/
noncomputable def e83x2266 : Entry := ⟨((-81,-810,942),(-1242,30,-81),(-30,945,810)),0,2,53⟩
/-- Rotation entry 2267 in the panel certificates modulo 83. -/
noncomputable def e83x2267 : Entry := ⟨((810,705,630),(591,270,-1062),(738,-990,159)),0,2,56⟩
/-- Rotation entry 2268 in the panel certificates modulo 83. -/
noncomputable def e83x2268 : Entry := ⟨((705,-630,-810),(-18,975,-774),(1026,450,543)),0,2,57⟩
/-- Rotation entry 2269 in the panel certificates modulo 83. -/
noncomputable def e83x2269 : Entry := ⟨((-54,-1185,378),(-753,-270,-954),(-990,270,705)),0,2,61⟩
/-- Rotation entry 2270 in the panel certificates modulo 83. -/
noncomputable def e83x2270 : Entry := ⟨((495,-570,-990),(726,990,-207),(882,-495,726)),0,2,84⟩
/-- Rotation entry 2271 in the panel certificates modulo 83. -/
noncomputable def e83x2271 : Entry := ⟨((1048,-611,-280),(565,520,980),(364,952,-715)),2,1,29⟩
/-- Rotation entry 2272 in the panel certificates modulo 83. -/
noncomputable def e83x2272 : Entry := ⟨((415,-830,830),(1162,166,-415),(-166,-913,-830)),2,1,0⟩
/-- Rotation entry 2273 in the panel certificates modulo 83. -/
noncomputable def e83x2273 : Entry := ⟨((220,-640,1045),(-1165,220,380),(-380,-1045,-560)),3,0,19⟩
/-- Rotation entry 2274 in the panel certificates modulo 83. -/
noncomputable def e83x2274 : Entry := ⟨((-220,-395,1160),(-115,1180,380),(1220,40,245)),3,0,39⟩
/-- Rotation entry 2275 in the panel certificates modulo 83. -/
noncomputable def e83x2275 : Entry := ⟨((-40,-1220,245),(1180,-115,-380),(395,220,1160)),3,0,50⟩
/-- Rotation entry 2276 in the panel certificates modulo 83. -/
noncomputable def e83x2276 : Entry := ⟨((-395,-40,1180),(-1160,245,-380),(-220,-1220,-115)),3,0,83⟩
/-- Rotation entry 2277 in the panel certificates modulo 83. -/
noncomputable def e83x2277 : Entry := ⟨((81,-1110,-558),(1158,270,-369),(450,-495,1050)),0,3,23⟩
/-- Rotation entry 2278 in the panel certificates modulo 83. -/
noncomputable def e83x2278 : Entry := ⟨((-1242,30,81),(-30,945,-810),(81,810,942)),0,3,43⟩
/-- Rotation entry 2279 in the panel certificates modulo 83. -/
noncomputable def e83x2279 : Entry := ⟨((-810,705,630),(591,-270,1062),(-738,-990,159)),0,3,49⟩
/-- Rotation entry 2280 in the panel certificates modulo 83. -/
noncomputable def e83x2280 : Entry := ⟨((81,-810,942),(1242,30,-81),(30,945,810)),0,3,52⟩
/-- Rotation entry 2281 in the panel certificates modulo 83. -/
noncomputable def e83x2281 : Entry := ⟨((-705,-630,-810),(18,975,-774),(-1026,450,543)),0,3,60⟩
/-- Rotation entry 2282 in the panel certificates modulo 83. -/
noncomputable def e83x2282 : Entry := ⟨((81,-450,-1158),(1110,-495,270),(-558,-1050,369)),0,3,62⟩
/-- Rotation entry 2283 in the panel certificates modulo 83. -/
noncomputable def e83x2283 : Entry := ⟨((54,-1185,378),(753,-270,-954),(990,270,705)),0,3,68⟩
/-- Rotation entry 2284 in the panel certificates modulo 83. -/
noncomputable def e83x2284 : Entry := ⟨((-990,-570,495),(726,-495,882),(-207,990,726)),0,3,73⟩
/-- Rotation entry 2285 in the panel certificates modulo 83. -/
noncomputable def e83x2285 : Entry := ⟨((-270,-495,1110),(1158,-450,81),(-369,-1050,-558)),0,3,75⟩
/-- Rotation entry 2286 in the panel certificates modulo 83. -/
noncomputable def e83x2286 : Entry := ⟨((-495,-570,-990),(-726,990,-207),(-882,-495,726)),0,3,81⟩
/-- Rotation entry 2287 in the panel certificates modulo 83. -/
noncomputable def e83x2287 : Entry := ⟨((-1050,-225,-630),(657,-126,-1050),(126,-1218,225)),0,4,13⟩
/-- Rotation entry 2288 in the panel certificates modulo 83. -/
noncomputable def e83x2288 : Entry := ⟨((-510,-945,630),(63,666,1050),(1134,-462,225)),0,4,51⟩
/-- Rotation entry 2289 in the panel certificates modulo 83. -/
noncomputable def e83x2289 : Entry := ⟨((-738,-591,810),(-990,270,-705),(-159,1062,630)),0,4,72⟩
/-- Rotation entry 2290 in the panel certificates modulo 83. -/
noncomputable def e83x2290 : Entry := ⟨((-639,-198,-1050),(-990,570,495),(-402,-1089,450)),0,4,78⟩
/-- Rotation entry 2291 in the panel certificates modulo 83. -/
noncomputable def e83x2291 : Entry := ⟨((340,-205,1180),(80,-1220,-235),(1195,140,-320)),3,0,10⟩
/-- Rotation entry 2292 in the panel certificates modulo 83. -/
noncomputable def e83x2292 : Entry := ⟨((-445,520,1040),(520,1085,-320),(-1040,320,-605)),3,0,69⟩
/-- Rotation entry 2293 in the panel certificates modulo 83. -/
noncomputable def e83x2293 : Entry := ⟨((810,-30,945),(81,1242,-30),(-942,81,810)),0,4,40⟩
/-- Rotation entry 2294 in the panel certificates modulo 83. -/
noncomputable def e83x2294 : Entry := ⟨((1062,-591,270),(630,810,-705),(159,738,990)),0,4,44⟩
/-- Rotation entry 2295 in the panel certificates modulo 83. -/
noncomputable def e83x2295 : Entry := ⟨((270,-30,1215),(-1110,-513,234),(495,-1134,-138)),0,6,4⟩
/-- Rotation entry 2296 in the panel certificates modulo 83. -/
noncomputable def e83x2296 : Entry := ⟨((30,81,1242),(945,-810,30),(-810,-942,81)),0,6,55⟩
/-- Rotation entry 2297 in the panel certificates modulo 83. -/
noncomputable def e83x2297 : Entry := ⟨((-340,-205,1180),(-80,-1220,-235),(-1195,140,-320)),2,0,7⟩
/-- Rotation entry 2298 in the panel certificates modulo 83. -/
noncomputable def e83x2298 : Entry := ⟨((445,520,1040),(-520,1085,-320),(1040,320,-605)),2,0,72⟩
/-- Rotation entry 2299 in the panel certificates modulo 83. -/
noncomputable def e83x2299 : Entry := ⟨((-810,-30,945),(-81,1242,-30),(942,81,810)),0,1,37⟩
/-- Rotation entry 2300 in the panel certificates modulo 83. -/
noncomputable def e83x2300 : Entry := ⟨((-1062,-591,270),(-630,810,-705),(-159,738,990)),0,1,45⟩
/-- Rotation entry 2301 in the panel certificates modulo 83. -/
noncomputable def e83x2301 : Entry := ⟨((-270,-30,1215),(1110,-513,234),(-495,-1134,-138)),0,6,1⟩
/-- Rotation entry 2302 in the panel certificates modulo 83. -/
noncomputable def e83x2302 : Entry := ⟨((-30,81,1242),(-945,-810,30),(810,-942,81)),0,6,50⟩
/-- Rotation entry 2303 in the panel certificates modulo 83. -/
noncomputable def e83x2303 : Entry := ⟨((-415,830,-830),(-1162,-415,166),(166,-830,-913)),2,3,0⟩
/-- Rotation entry 2304 in the panel certificates modulo 83. -/
noncomputable def e83x2304 : Entry := ⟨((1110,270,-495),(495,-990,570),(-270,-705,-990)),0,0,83⟩
/-- Rotation entry 2305 in the panel certificates modulo 83. -/
noncomputable def e83x2305 : Entry := ⟨((-220,1045,-640),(1165,380,220),(380,-560,-1045)),3,0,17⟩
/-- Rotation entry 2306 in the panel certificates modulo 83. -/
noncomputable def e83x2306 : Entry := ⟨((40,245,-1220),(-1180,-380,-115),(-395,1160,220)),3,0,45⟩
/-- Rotation entry 2307 in the panel certificates modulo 83. -/
noncomputable def e83x2307 : Entry := ⟨((220,1160,-395),(115,380,1180),(-1220,245,40)),3,0,58⟩
/-- Rotation entry 2308 in the panel certificates modulo 83. -/
noncomputable def e83x2308 : Entry := ⟨((395,1180,-40),(1160,-380,245),(220,-115,-1220)),3,0,67⟩
/-- Rotation entry 2309 in the panel certificates modulo 83. -/
noncomputable def e83x2309 : Entry := ⟨((-81,-558,-1110),(-1158,-369,270),(-450,1050,-495)),0,1,28⟩
/-- Rotation entry 2310 in the panel certificates modulo 83. -/
noncomputable def e83x2310 : Entry := ⟨((705,-810,-630),(-18,-774,975),(1026,543,450)),0,1,40⟩
/-- Rotation entry 2311 in the panel certificates modulo 83. -/
noncomputable def e83x2311 : Entry := ⟨((810,630,705),(-591,1062,-270),(738,159,-990)),0,1,43⟩
/-- Rotation entry 2312 in the panel certificates modulo 83. -/
noncomputable def e83x2312 : Entry := ⟨((-81,942,-810),(-1242,-81,30),(-30,810,945)),0,1,47⟩
/-- Rotation entry 2313 in the panel certificates modulo 83. -/
noncomputable def e83x2313 : Entry := ⟨((1242,81,30),(30,-810,945),(-81,942,810)),0,1,49⟩
/-- Rotation entry 2314 in the panel certificates modulo 83. -/
noncomputable def e83x2314 : Entry := ⟨((-54,378,-1185),(-753,-954,-270),(-990,705,270)),0,1,70⟩
/-- Rotation entry 2315 in the panel certificates modulo 83. -/
noncomputable def e83x2315 : Entry := ⟨((270,1110,-495),(-1158,81,-450),(369,-558,-1050)),0,1,76⟩
/-- Rotation entry 2316 in the panel certificates modulo 83. -/
noncomputable def e83x2316 : Entry := ⟨((-81,-1158,-450),(-1110,270,-495),(558,369,-1050)),0,1,82⟩
/-- Rotation entry 2317 in the panel certificates modulo 83. -/
noncomputable def e83x2317 : Entry := ⟨((1050,-630,-225),(-657,-1050,-126),(-126,225,-1218)),0,2,18⟩
/-- Rotation entry 2318 in the panel certificates modulo 83. -/
noncomputable def e83x2318 : Entry := ⟨((510,630,-945),(-63,1050,666),(-1134,225,-462)),0,2,41⟩
/-- Rotation entry 2319 in the panel certificates modulo 83. -/
noncomputable def e83x2319 : Entry := ⟨((738,810,-591),(990,-705,270),(159,630,1062)),0,2,64⟩
/-- Rotation entry 2320 in the panel certificates modulo 83. -/
noncomputable def e83x2320 : Entry := ⟨((639,-1050,-198),(990,495,570),(402,450,-1089)),0,2,77⟩
/-- Rotation entry 2321 in the panel certificates modulo 83. -/
noncomputable def e83x2321 : Entry := ⟨((415,830,-830),(1162,-415,166),(-166,-830,-913)),3,2,0⟩
/-- Rotation entry 2322 in the panel certificates modulo 83. -/
noncomputable def e83x2322 : Entry := ⟨((-1110,270,-495),(-495,-990,570),(270,-705,-990)),0,0,82⟩
/-- Rotation entry 2323 in the panel certificates modulo 83. -/
noncomputable def e83x2323 : Entry := ⟨((220,1045,-640),(-1165,380,220),(-380,-560,-1045)),2,0,16⟩
/-- Rotation entry 2324 in the panel certificates modulo 83. -/
noncomputable def e83x2324 : Entry := ⟨((-40,245,-1220),(1180,-380,-115),(395,1160,220)),2,0,44⟩
/-- Rotation entry 2325 in the panel certificates modulo 83. -/
noncomputable def e83x2325 : Entry := ⟨((-220,1160,-395),(-115,380,1180),(1220,245,40)),2,0,59⟩
/-- Rotation entry 2326 in the panel certificates modulo 83. -/
noncomputable def e83x2326 : Entry := ⟨((-395,1180,-40),(-1160,-380,245),(-220,-115,-1220)),2,0,62⟩
/-- Rotation entry 2327 in the panel certificates modulo 83. -/
noncomputable def e83x2327 : Entry := ⟨((378,705,-954),(1185,-270,270),(54,990,753)),0,3,3⟩
/-- Rotation entry 2328 in the panel certificates modulo 83. -/
noncomputable def e83x2328 : Entry := ⟨((-1050,-630,-225),(657,-1050,-126),(126,225,-1218)),0,3,15⟩
/-- Rotation entry 2329 in the panel certificates modulo 83. -/
noncomputable def e83x2329 : Entry := ⟨((-975,630,450),(18,-705,1026),(-774,-810,-543)),0,3,21⟩
/-- Rotation entry 2330 in the panel certificates modulo 83. -/
noncomputable def e83x2330 : Entry := ⟨((450,-495,-1050),(1089,570,198),(-402,990,-639)),0,3,24⟩
/-- Rotation entry 2331 in the panel certificates modulo 83. -/
noncomputable def e83x2331 : Entry := ⟨((-510,630,-945),(63,1050,666),(1134,225,-462)),0,3,48⟩
/-- Rotation entry 2332 in the panel certificates modulo 83. -/
noncomputable def e83x2332 : Entry := ⟨((-738,810,-591),(-990,-705,270),(-159,630,1062)),0,3,65⟩
/-- Rotation entry 2333 in the panel certificates modulo 83. -/
noncomputable def e83x2333 : Entry := ⟨((-639,-1050,-198),(-990,495,570),(-402,450,-1089)),0,3,76⟩
/-- Rotation entry 2334 in the panel certificates modulo 83. -/
noncomputable def e83x2334 : Entry := ⟨((378,1185,-54),(-705,270,990),(-954,270,-753)),0,3,77⟩
/-- Rotation entry 2335 in the panel certificates modulo 83. -/
noncomputable def e83x2335 : Entry := ⟨((-954,-270,-753),(378,-1185,-54),(705,270,-990)),0,3,79⟩
/-- Rotation entry 2336 in the panel certificates modulo 83. -/
noncomputable def e83x2336 : Entry := ⟨((-270,-705,-990),(-591,-810,738),(-1062,630,-159)),0,3,83⟩
/-- Rotation entry 2337 in the panel certificates modulo 83. -/
noncomputable def e83x2337 : Entry := ⟨((-705,-810,-630),(18,-774,975),(-1026,543,450)),0,4,37⟩
/-- Rotation entry 2338 in the panel certificates modulo 83. -/
noncomputable def e83x2338 : Entry := ⟨((81,942,-810),(1242,-81,30),(30,810,945)),0,4,42⟩
/-- Rotation entry 2339 in the panel certificates modulo 83. -/
noncomputable def e83x2339 : Entry := ⟨((-810,630,705),(-591,-1062,270),(-738,159,-990)),0,4,46⟩
/-- Rotation entry 2340 in the panel certificates modulo 83. -/
noncomputable def e83x2340 : Entry := ⟨((-1242,81,30),(-30,-810,945),(81,942,810)),0,4,56⟩
/-- Rotation entry 2341 in the panel certificates modulo 83. -/
noncomputable def e83x2341 : Entry := ⟨((54,378,-1185),(753,-954,-270),(990,705,270)),0,4,71⟩
/-- Rotation entry 2342 in the panel certificates modulo 83. -/
noncomputable def e83x2342 : Entry := ⟨((-1048,-280,-611),(-565,980,520),(-364,-715,952)),2,3,34⟩
/-- Rotation entry 2343 in the panel certificates modulo 83. -/
noncomputable def e83x2343 : Entry := ⟨((1245,0,0),(0,0,-1245),(0,-1245,0)),0,0,0⟩
/-- Rotation entry 2344 in the panel certificates modulo 83. -/
noncomputable def e83x2344 : Entry := ⟨((830,830,-415),(415,-830,-830),(830,-415,830)),1,0,0⟩
/-- Rotation entry 2345 in the panel certificates modulo 83. -/
noncomputable def e83x2345 : Entry := ⟨((415,-830,830),(-830,415,830),(830,830,415)),2,0,0⟩
/-- Rotation entry 2346 in the panel certificates modulo 83. -/
noncomputable def e83x2346 : Entry := ⟨((830,-830,-415),(415,830,-830),(-830,-415,-830)),3,0,0⟩
/-- Rotation entry 2347 in the panel certificates modulo 83. -/
noncomputable def e83x2347 : Entry := ⟨((996,-747,0),(0,0,1245),(-747,-996,0)),0,1,0⟩
/-- Rotation entry 2348 in the panel certificates modulo 83. -/
noncomputable def e83x2348 : Entry := ⟨((747,0,996),(0,1245,0),(996,0,-747)),0,2,0⟩
/-- Rotation entry 2349 in the panel certificates modulo 83. -/
noncomputable def e83x2349 : Entry := ⟨((996,0,747),(-747,0,996),(0,-1245,0)),0,3,0⟩
/-- Rotation entry 2350 in the panel certificates modulo 83. -/
noncomputable def e83x2350 : Entry := ⟨((747,-996,0),(-996,-747,0),(0,0,1245)),0,4,0⟩
/-- Rotation entry 2351 in the panel certificates modulo 83. -/
noncomputable def e83x2351 : Entry := ⟨((0,-747,-996),(0,996,-747),(1245,0,0)),0,5,0⟩
/-- Rotation entry 2352 in the panel certificates modulo 83. -/
noncomputable def e83x2352 : Entry := ⟨((830,-830,415),(-415,166,1162),(830,913,166)),4,6,0⟩
/-- Rotation entry 2353 in the panel certificates modulo 83. -/
noncomputable def e83x2353 : Entry := ⟨((830,166,-913),(415,-1162,166),(-830,-415,-830)),3,6,0⟩
/-- Rotation entry 2354 in the panel certificates modulo 83. -/
noncomputable def e83x2354 : Entry := ⟨((0,-1245,0),(-1245,0,0),(0,0,-1245)),0,0,0⟩
/-- Rotation entry 2355 in the panel certificates modulo 83. -/
noncomputable def e83x2355 : Entry := ⟨((830,830,-415),(-415,830,830),(830,-415,830)),1,0,0⟩
/-- Rotation entry 2356 in the panel certificates modulo 83. -/
noncomputable def e83x2356 : Entry := ⟨((415,1162,-166),(-830,415,830),(830,-166,913)),2,6,0⟩
/-- Rotation entry 2357 in the panel certificates modulo 83. -/
noncomputable def e83x2357 : Entry := ⟨((0,747,-996),(-1245,0,0),(0,-996,-747)),0,6,0⟩
/-- Rotation entry 2358 in the panel certificates modulo 83. -/
noncomputable def e83x2358 : Entry := ⟨((1185,270,270),(-270,1215,-30),(270,30,-1215)),0,0,1⟩
/-- Rotation entry 2359 in the panel certificates modulo 83. -/
noncomputable def e83x2359 : Entry := ⟨((1185,270,-270),(270,30,1215),(-270,1215,30)),0,0,2⟩
/-- Rotation entry 2360 in the panel certificates modulo 83. -/
noncomputable def e83x2360 : Entry := ⟨((1185,-270,270),(-270,-1215,-30),(-270,30,1215)),0,0,3⟩
/-- Rotation entry 2361 in the panel certificates modulo 83. -/
noncomputable def e83x2361 : Entry := ⟨((270,-30,1215),(270,1215,-30),(1185,-270,-270)),0,0,4⟩
/-- Rotation entry 2362 in the panel certificates modulo 83. -/
noncomputable def e83x2362 : Entry := ⟨((-225,-1050,-630),(-1050,495,-450),(630,450,-975)),0,0,5⟩
/-- Rotation entry 2363 in the panel certificates modulo 83. -/
noncomputable def e83x2363 : Entry := ⟨((1050,-495,-450),(630,450,975),(-225,-1050,630)),0,0,6⟩
/-- Rotation entry 2364 in the panel certificates modulo 83. -/
noncomputable def e83x2364 : Entry := ⟨((630,-975,450),(225,630,1050),(1050,450,-495)),0,0,7⟩
/-- Rotation entry 2365 in the panel certificates modulo 83. -/
noncomputable def e83x2365 : Entry := ⟨((1050,450,495),(225,630,-1050),(630,-975,-450)),0,0,8⟩
/-- Rotation entry 2366 in the panel certificates modulo 83. -/
noncomputable def e83x2366 : Entry := ⟨((630,975,450),(-225,630,-1050),(1050,-450,-495)),0,0,9⟩
/-- Rotation entry 2367 in the panel certificates modulo 83. -/
noncomputable def e83x2367 : Entry := ⟨((225,-630,-1050),(-1050,450,-495),(630,975,-450)),0,0,10⟩
/-- Rotation entry 2368 in the panel certificates modulo 83. -/
noncomputable def e83x2368 : Entry := ⟨((1050,495,450),(-225,1050,-630),(630,-450,-975)),0,0,11⟩
/-- Rotation entry 2369 in the panel certificates modulo 83. -/
noncomputable def e83x2369 : Entry := ⟨((225,-1050,-630),(630,-450,975),(1050,495,-450)),0,0,12⟩
/-- Rotation entry 2370 in the panel certificates modulo 83. -/
noncomputable def e83x2370 : Entry := ⟨((450,630,-975),(-495,1050,450),(1050,225,630)),0,0,13⟩
/-- Rotation entry 2371 in the panel certificates modulo 83. -/
noncomputable def e83x2371 : Entry := ⟨((495,-1050,450),(-1050,-225,630),(450,630,975)),0,0,14⟩
/-- Rotation entry 2372 in the panel certificates modulo 83. -/
noncomputable def e83x2372 : Entry := ⟨((1050,630,225),(-495,450,1050),(450,-975,630)),0,0,15⟩
/-- Rotation entry 2373 in the panel certificates modulo 83. -/
noncomputable def e83x2373 : Entry := ⟨((495,-450,1050),(-450,975,630),(1050,630,-225)),0,0,16⟩
/-- Rotation entry 2374 in the panel certificates modulo 83. -/
noncomputable def e83x2374 : Entry := ⟨((1050,-630,225),(-450,-975,-630),(495,450,-1050)),0,0,17⟩
/-- Rotation entry 2375 in the panel certificates modulo 83. -/
noncomputable def e83x2375 : Entry := ⟨((1050,-630,-225),(-495,-450,-1050),(-450,-975,630)),0,0,18⟩
/-- Rotation entry 2376 in the panel certificates modulo 83. -/
noncomputable def e83x2376 : Entry := ⟨((450,-630,975),(495,1050,450),(1050,-225,-630)),0,0,20⟩
/-- Rotation entry 2377 in the panel certificates modulo 83. -/
noncomputable def e83x2377 : Entry := ⟨((975,-630,-450),(-630,-225,-1050),(450,1050,-495)),0,0,21⟩
/-- Rotation entry 2378 in the panel certificates modulo 83. -/
noncomputable def e83x2378 : Entry := ⟨((450,1050,495),(-630,-225,1050),(975,-630,450)),0,0,22⟩
/-- Rotation entry 2379 in the panel certificates modulo 83. -/
noncomputable def e83x2379 : Entry := ⟨((975,-450,-630),(450,-495,1050),(-630,-1050,-225)),0,0,23⟩
/-- Rotation entry 2380 in the panel certificates modulo 83. -/
noncomputable def e83x2380 : Entry := ⟨((450,-495,-1050),(630,1050,-225),(975,-450,630)),0,0,24⟩
/-- Rotation entry 2381 in the panel certificates modulo 83. -/
noncomputable def e83x2381 : Entry := ⟨((975,450,630),(-450,-495,1050),(630,-1050,-225)),0,0,26⟩
/-- Rotation entry 2382 in the panel certificates modulo 83. -/
noncomputable def e83x2382 : Entry := ⟨((450,-1050,-495),(-975,-630,450),(630,-225,1050)),0,0,27⟩
/-- Rotation entry 2383 in the panel certificates modulo 83. -/
noncomputable def e83x2383 : Entry := ⟨((1215,-270,-30),(-30,-270,1215),(-270,-1185,-270)),0,0,29⟩
/-- Rotation entry 2384 in the panel certificates modulo 83. -/
noncomputable def e83x2384 : Entry := ⟨((1215,-270,30),(-270,-1185,270),(-30,-270,-1215)),0,0,30⟩
/-- Rotation entry 2385 in the panel certificates modulo 83. -/
noncomputable def e83x2385 : Entry := ⟨((-270,-270,-1185),(-30,1215,-270),(1215,-30,-270)),0,0,31⟩
/-- Rotation entry 2386 in the panel certificates modulo 83. -/
noncomputable def e83x2386 : Entry := ⟨((1215,-30,270),(-270,-270,1185),(30,-1215,-270)),0,0,32⟩
/-- Rotation entry 2387 in the panel certificates modulo 83. -/
noncomputable def e83x2387 : Entry := ⟨((30,1215,270),(-270,270,-1185),(1215,30,-270)),0,0,33⟩
/-- Rotation entry 2388 in the panel certificates modulo 83. -/
noncomputable def e83x2388 : Entry := ⟨((270,-270,-1185),(-1215,-30,-270),(-30,-1215,270)),0,0,34⟩
/-- Rotation entry 2389 in the panel certificates modulo 83. -/
noncomputable def e83x2389 : Entry := ⟨((270,-1185,-270),(-1215,-270,-30),(30,-270,1215)),0,0,36⟩
/-- Rotation entry 2390 in the panel certificates modulo 83. -/
noncomputable def e83x2390 : Entry := ⟨((630,-945,510),(-705,-810,-630),(810,30,-945)),0,0,37⟩
/-- Rotation entry 2391 in the panel certificates modulo 83. -/
noncomputable def e83x2391 : Entry := ⟨((705,630,-810),(-630,-510,-945),(810,-945,-30)),0,0,38⟩
/-- Rotation entry 2392 in the panel certificates modulo 83. -/
noncomputable def e83x2392 : Entry := ⟨((705,-630,810),(810,945,30),(630,-510,-945)),0,0,39⟩
/-- Rotation entry 2393 in the panel certificates modulo 83. -/
noncomputable def e83x2393 : Entry := ⟨((810,-30,945),(630,945,-510),(705,-810,-630)),0,0,40⟩
/-- Rotation entry 2394 in the panel certificates modulo 83. -/
noncomputable def e83x2394 : Entry := ⟨((945,-810,-30),(-510,-630,945),(-630,-705,-810)),0,0,41⟩
/-- Rotation entry 2395 in the panel certificates modulo 83. -/
noncomputable def e83x2395 : Entry := ⟨((945,-630,510),(30,810,945),(810,705,-630)),0,0,42⟩
/-- Rotation entry 2396 in the panel certificates modulo 83. -/
noncomputable def e83x2396 : Entry := ⟨((810,630,705),(-945,510,630),(-30,945,-810)),0,0,43⟩
/-- Rotation entry 2397 in the panel certificates modulo 83. -/
noncomputable def e83x2397 : Entry := ⟨((945,-30,810),(510,-945,-630),(630,810,-705)),0,0,44⟩
/-- Rotation entry 2398 in the panel certificates modulo 83. -/
noncomputable def e83x2398 : Entry := ⟨((945,30,-810),(-630,810,-705),(-510,-945,-630)),0,0,45⟩
/-- Rotation entry 2399 in the panel certificates modulo 83. -/
noncomputable def e83x2399 : Entry := ⟨((945,630,-510),(-810,705,-630),(-30,810,945)),0,0,47⟩
/-- Rotation entry 2400 in the panel certificates modulo 83. -/
noncomputable def e83x2400 : Entry := ⟨((630,-705,-810),(-945,-810,-30),(-510,630,-945)),0,0,48⟩
/-- Rotation entry 2401 in the panel certificates modulo 83. -/
noncomputable def e83x2401 : Entry := ⟨((810,-705,-630),(-945,-630,-510),(30,-810,945)),0,0,49⟩
/-- Rotation entry 2402 in the panel certificates modulo 83. -/
noncomputable def e83x2402 : Entry := ⟨((630,-705,810),(-510,630,945),(945,810,-30)),0,0,50⟩
/-- Rotation entry 2403 in the panel certificates modulo 83. -/
noncomputable def e83x2403 : Entry := ⟨((510,945,-630),(-630,810,705),(945,30,810)),0,0,51⟩
/-- Rotation entry 2404 in the panel certificates modulo 83. -/
noncomputable def e83x2404 : Entry := ⟨((945,510,-630),(-30,-945,-810),(-810,630,-705)),0,0,52⟩
/-- Rotation entry 2405 in the panel certificates modulo 83. -/
noncomputable def e83x2405 : Entry := ⟨((945,-510,630),(-810,-630,705),(30,-945,-810)),0,0,53⟩
/-- Rotation entry 2406 in the panel certificates modulo 83. -/
noncomputable def e83x2406 : Entry := ⟨((510,630,945),(630,705,-810),(945,-810,30)),0,0,55⟩
/-- Rotation entry 2407 in the panel certificates modulo 83. -/
noncomputable def e83x2407 : Entry := ⟨((705,-630,-810),(-810,-945,30),(630,-510,945)),0,0,57⟩
/-- Rotation entry 2408 in the panel certificates modulo 83. -/
noncomputable def e83x2408 : Entry := ⟨((630,945,510),(705,-810,630),(810,-30,-945)),0,0,58⟩
/-- Rotation entry 2409 in the panel certificates modulo 83. -/
noncomputable def e83x2409 : Entry := ⟨((810,30,945),(-705,-810,630),(-630,945,510)),0,0,59⟩
/-- Rotation entry 2410 in the panel certificates modulo 83. -/
noncomputable def e83x2410 : Entry := ⟨((1110,-495,270),(-495,-570,990),(270,990,705)),0,0,62⟩
/-- Rotation entry 2411 in the panel certificates modulo 83. -/
noncomputable def e83x2411 : Entry := ⟨((1110,-270,-495),(-270,705,-990),(-495,-990,-570)),0,0,63⟩
/-- Rotation entry 2412 in the panel certificates modulo 83. -/
noncomputable def e83x2412 : Entry := ⟨((495,270,-1110),(-990,705,-270),(570,990,495)),0,0,64⟩
/-- Rotation entry 2413 in the panel certificates modulo 83. -/
noncomputable def e83x2413 : Entry := ⟨((990,705,-270),(-495,270,-1110),(-570,990,495)),0,0,65⟩
/-- Rotation entry 2414 in the panel certificates modulo 83. -/
noncomputable def e83x2414 : Entry := ⟨((495,-990,-570),(270,705,-990),(1110,270,495)),0,0,66⟩
/-- Rotation entry 2415 in the panel certificates modulo 83. -/
noncomputable def e83x2415 : Entry := ⟨((270,-990,-705),(-1110,-495,270),(-495,570,-990)),0,0,67⟩
/-- Rotation entry 2416 in the panel certificates modulo 83. -/
noncomputable def e83x2416 : Entry := ⟨((990,270,705),(-495,1110,270),(570,495,-990)),0,0,68⟩
/-- Rotation entry 2417 in the panel certificates modulo 83. -/
noncomputable def e83x2417 : Entry := ⟨((570,495,990),(-495,1110,-270),(990,270,-705)),0,0,69⟩
/-- Rotation entry 2418 in the panel certificates modulo 83. -/
noncomputable def e83x2418 : Entry := ⟨((495,-270,-1110),(-570,990,-495),(990,705,270)),0,0,71⟩
/-- Rotation entry 2419 in the panel certificates modulo 83. -/
noncomputable def e83x2419 : Entry := ⟨((495,1110,-270),(570,-495,-990),(990,-270,705)),0,0,72⟩
/-- Rotation entry 2420 in the panel certificates modulo 83. -/
noncomputable def e83x2420 : Entry := ⟨((705,-990,270),(270,495,1110),(-990,-570,495)),0,0,73⟩
/-- Rotation entry 2421 in the panel certificates modulo 83. -/
noncomputable def e83x2421 : Entry := ⟨((270,-1110,495),(-990,-495,-570),(705,-270,-990)),0,0,77⟩
/-- Rotation entry 2422 in the panel certificates modulo 83. -/
noncomputable def e83x2422 : Entry := ⟨((705,990,270),(270,-495,1110),(990,-570,-495)),0,0,78⟩
/-- Rotation entry 2423 in the panel certificates modulo 83. -/
noncomputable def e83x2423 : Entry := ⟨((990,-570,495),(-705,-990,270),(-270,495,1110)),0,0,80⟩
/-- Rotation entry 2424 in the panel certificates modulo 83. -/
noncomputable def e83x2424 : Entry := ⟨((1110,-270,495),(-270,705,990),(495,990,-570)),0,0,82⟩
/-- Rotation entry 2425 in the panel certificates modulo 83. -/
noncomputable def e83x2425 : Entry := ⟨((270,705,990),(-495,990,-570),(1110,270,-495)),0,0,83⟩
/-- Rotation entry 2426 in the panel certificates modulo 83. -/
noncomputable def e83x2426 : Entry := ⟨((495,-570,-990),(-270,990,-705),(1110,495,270)),0,0,84⟩
/-- Rotation entry 2427 in the panel certificates modulo 83. -/
noncomputable def e83x2427 : Entry := ⟨((-380,-1045,-560),(220,-640,1045),(1165,-220,-380)),3,0,19⟩
/-- Rotation entry 2428 in the panel certificates modulo 83. -/
noncomputable def e83x2428 : Entry := ⟨((560,-380,-1045),(-380,-1165,220),(1045,-220,640)),3,0,25⟩
/-- Rotation entry 2429 in the panel certificates modulo 83. -/
noncomputable def e83x2429 : Entry := ⟨((-205,340,-1180),(140,1195,320),(1220,-80,-235)),3,0,28⟩
/-- Rotation entry 2430 in the panel certificates modulo 83. -/
noncomputable def e83x2430 : Entry := ⟨((1000,-700,-245),(245,700,-1000),(-700,-755,-700)),3,0,35⟩
/-- Rotation entry 2431 in the panel certificates modulo 83. -/
noncomputable def e83x2431 : Entry := ⟨((835,-280,880),(-80,1160,445),(-920,-355,760)),3,0,56⟩
/-- Rotation entry 2432 in the panel certificates modulo 83. -/
noncomputable def e83x2432 : Entry := ⟨((725,-500,-880),(620,1075,-100),(-800,380,-875)),3,0,60⟩
/-- Rotation entry 2433 in the panel certificates modulo 83. -/
noncomputable def e83x2433 : Entry := ⟨((380,1075,500),(800,-620,725),(875,100,-880)),3,0,70⟩
/-- Rotation entry 2434 in the panel certificates modulo 83. -/
noncomputable def e83x2434 : Entry := ⟨((1075,380,-500),(-620,800,-725),(100,875,880)),3,0,75⟩
/-- Rotation entry 2435 in the panel certificates modulo 83. -/
noncomputable def e83x2435 : Entry := ⟨((100,-880,-875),(-1075,-500,380),(620,-725,800)),3,0,76⟩
/-- Rotation entry 2436 in the panel certificates modulo 83. -/
noncomputable def e83x2436 : Entry := ⟨((725,-800,620),(-880,-875,-100),(500,-380,-1075)),3,0,81⟩
/-- Rotation entry 2437 in the panel certificates modulo 83. -/
noncomputable def e83x2437 : Entry := ⟨((-270,-786,-927),(30,945,-810),(1215,-198,-186)),0,6,46⟩
/-- Rotation entry 2438 in the panel certificates modulo 83. -/
noncomputable def e83x2438 : Entry := ⟨((495,1110,270),(-450,-81,1158),(1050,-558,369)),0,6,61⟩
/-- Rotation entry 2439 in the panel certificates modulo 83. -/
noncomputable def e83x2439 : Entry := ⟨((1215,234,138),(-270,1110,495),(30,513,-1134)),0,6,74⟩
/-- Rotation entry 2440 in the panel certificates modulo 83. -/
noncomputable def e83x2440 : Entry := ⟨((30,-513,1134),(-270,-1110,-495),(1215,-234,-138)),0,6,79⟩
/-- Rotation entry 2441 in the panel certificates modulo 83. -/
noncomputable def e83x2441 : Entry := ⟨((-495,-450,-1050),(450,975,-630),(1050,-630,-225)),0,0,18⟩
/-- Rotation entry 2442 in the panel certificates modulo 83. -/
noncomputable def e83x2442 : Entry := ⟨((270,990,-705),(-1110,495,270),(495,570,990)),0,0,81⟩
/-- Rotation entry 2443 in the panel certificates modulo 83. -/
noncomputable def e83x2443 : Entry := ⟨((395,40,-1180),(-220,-1220,-115),(-1160,245,-380)),3,0,83⟩
/-- Rotation entry 2444 in the panel certificates modulo 83. -/
noncomputable def e83x2444 : Entry := ⟨((945,-786,198),(-810,-927,186),(-30,270,1215)),0,6,35⟩
/-- Rotation entry 2445 in the panel certificates modulo 83. -/
noncomputable def e83x2445 : Entry := ⟨((945,-810,30),(-30,-81,-1242),(-810,-942,81)),0,6,55⟩
/-- Rotation entry 2446 in the panel certificates modulo 83. -/
noncomputable def e83x2446 : Entry := ⟨((835,872,304),(-80,-340,1195),(-920,821,172)),3,6,54⟩
/-- Rotation entry 2447 in the panel certificates modulo 83. -/
noncomputable def e83x2447 : Entry := ⟨((1245,0,0),(0,-996,-747),(0,747,-996)),0,6,0⟩
/-- Rotation entry 2448 in the panel certificates modulo 83. -/
noncomputable def e83x2448 : Entry := ⟨((166,-830,-913),(-1162,-415,166),(415,-830,830)),2,3,0⟩
/-- Rotation entry 2449 in the panel certificates modulo 83. -/
noncomputable def e83x2449 : Entry := ⟨((913,830,166),(166,-415,1162),(-830,830,415)),3,3,0⟩
/-- Rotation entry 2450 in the panel certificates modulo 83. -/
noncomputable def e83x2450 : Entry := ⟨((166,830,-913),(415,830,830),(-1162,415,166)),4,3,0⟩
/-- Rotation entry 2451 in the panel certificates modulo 83. -/
noncomputable def e83x2451 : Entry := ⟨((830,-415,-830),(830,830,415),(415,-830,830)),2,0,0⟩
/-- Rotation entry 2452 in the panel certificates modulo 83. -/
noncomputable def e83x2452 : Entry := ⟨((-996,0,-747),(0,-1245,0),(747,0,-996)),0,3,0⟩
/-- Rotation entry 2453 in the panel certificates modulo 83. -/
noncomputable def e83x2453 : Entry := ⟨((0,0,-1245),(-747,996,0),(996,747,0)),0,4,0⟩
/-- Rotation entry 2454 in the panel certificates modulo 83. -/
noncomputable def e83x2454 : Entry := ⟨((415,830,830),(-166,-830,913),(1162,-415,-166)),4,3,0⟩
/-- Rotation entry 2455 in the panel certificates modulo 83. -/
noncomputable def e83x2455 : Entry := ⟨((630,450,-975),(-1050,495,-450),(-225,-1050,-630)),0,0,5⟩
/-- Rotation entry 2456 in the panel certificates modulo 83. -/
noncomputable def e83x2456 : Entry := ⟨((225,1050,-630),(-1050,495,450),(-630,-450,-975)),0,0,6⟩
/-- Rotation entry 2457 in the panel certificates modulo 83. -/
noncomputable def e83x2457 : Entry := ⟨((-225,1050,-630),(-630,450,975),(1050,495,450)),0,0,11⟩
/-- Rotation entry 2458 in the panel certificates modulo 83. -/
noncomputable def e83x2458 : Entry := ⟨((-450,975,-630),(-1050,-630,-225),(495,-450,-1050)),0,0,15⟩
/-- Rotation entry 2459 in the panel certificates modulo 83. -/
noncomputable def e83x2459 : Entry := ⟨((-495,450,-1050),(-450,975,630),(1050,630,-225)),0,0,16⟩
/-- Rotation entry 2460 in the panel certificates modulo 83. -/
noncomputable def e83x2460 : Entry := ⟨((450,975,-630),(-495,-450,-1050),(-1050,630,225)),0,0,18⟩
/-- Rotation entry 2461 in the panel certificates modulo 83. -/
noncomputable def e83x2461 : Entry := ⟨((495,1050,-450),(-450,630,975),(-1050,225,-630)),0,0,19⟩
/-- Rotation entry 2462 in the panel certificates modulo 83. -/
noncomputable def e83x2462 : Entry := ⟨((630,1050,-225),(-975,450,-630),(450,-495,-1050)),0,0,24⟩
/-- Rotation entry 2463 in the panel certificates modulo 83. -/
noncomputable def e83x2463 : Entry := ⟨((-450,-495,-1050),(630,-1050,225),(975,450,-630)),0,0,25⟩
/-- Rotation entry 2464 in the panel certificates modulo 83. -/
noncomputable def e83x2464 : Entry := ⟨((810,945,30),(705,-630,810),(-630,510,945)),0,0,39⟩
/-- Rotation entry 2465 in the panel certificates modulo 83. -/
noncomputable def e83x2465 : Entry := ⟨((630,945,-510),(810,-30,945),(-705,810,630)),0,0,40⟩
/-- Rotation entry 2466 in the panel certificates modulo 83. -/
noncomputable def e83x2466 : Entry := ⟨((-30,945,-810),(-945,510,630),(810,630,705)),0,0,43⟩
/-- Rotation entry 2467 in the panel certificates modulo 83. -/
noncomputable def e83x2467 : Entry := ⟨((810,-630,-705),(945,510,630),(30,945,-810)),0,0,46⟩
/-- Rotation entry 2468 in the panel certificates modulo 83. -/
noncomputable def e83x2468 : Entry := ⟨((810,630,-705),(-30,945,810),(-945,510,-630)),0,0,53⟩
/-- Rotation entry 2469 in the panel certificates modulo 83. -/
noncomputable def e83x2469 : Entry := ⟨((630,705,-810),(510,630,945),(-945,810,-30)),0,0,55⟩
/-- Rotation entry 2470 in the panel certificates modulo 83. -/
noncomputable def e83x2470 : Entry := ⟨((30,810,-945),(-945,630,510),(-810,-705,-630)),0,0,56⟩
/-- Rotation entry 2471 in the panel certificates modulo 83. -/
noncomputable def e83x2471 : Entry := ⟨((495,1110,270),(-990,270,705),(-570,495,-990)),0,0,61⟩
/-- Rotation entry 2472 in the panel certificates modulo 83. -/
noncomputable def e83x2472 : Entry := ⟨((270,705,-990),(495,-990,-570),(1110,270,495)),0,0,66⟩
/-- Rotation entry 2473 in the panel certificates modulo 83. -/
noncomputable def e83x2473 : Entry := ⟨((990,495,-570),(270,-1110,-495),(705,-270,990)),0,0,74⟩
/-- Rotation entry 2474 in the panel certificates modulo 83. -/
noncomputable def e83x2474 : Entry := ⟨((-495,990,-570),(270,705,990),(1110,270,-495)),0,0,83⟩
/-- Rotation entry 2475 in the panel certificates modulo 83. -/
noncomputable def e83x2475 : Entry := ⟨((1060,205,620),(-520,980,565),(395,740,-920)),2,0,4⟩
/-- Rotation entry 2476 in the panel certificates modulo 83. -/
noncomputable def e83x2476 : Entry := ⟨((220,640,-1045),(-380,1045,560),(1165,220,380)),2,0,14⟩
/-- Rotation entry 2477 in the panel certificates modulo 83. -/
noncomputable def e83x2477 : Entry := ⟨((445,760,-880),(-80,-920,-835),(-1160,355,-280)),2,0,28⟩
/-- Rotation entry 2478 in the panel certificates modulo 83. -/
noncomputable def e83x2478 : Entry := ⟨((880,-35,-880),(-640,-880,-605),(-605,880,-640)),2,0,36⟩
/-- Rotation entry 2479 in the panel certificates modulo 83. -/
noncomputable def e83x2479 : Entry := ⟨((725,-880,-500),(-800,-875,380),(-620,100,-1075)),2,0,37⟩
/-- Rotation entry 2480 in the panel certificates modulo 83. -/
noncomputable def e83x2480 : Entry := ⟨((760,-920,-355),(445,-80,1160),(880,835,-280)),2,0,54⟩
/-- Rotation entry 2481 in the panel certificates modulo 83. -/
noncomputable def e83x2481 : Entry := ⟨((500,-1075,-380),(-880,-100,-875),(725,620,-800)),2,0,63⟩
/-- Rotation entry 2482 in the panel certificates modulo 83. -/
noncomputable def e83x2482 : Entry := ⟨((320,1040,-605),(-1085,520,320),(-520,-445,-1040)),2,0,67⟩
/-- Rotation entry 2483 in the panel certificates modulo 83. -/
noncomputable def e83x2483 : Entry := ⟨((-445,-520,-1040),(-520,1085,-320),(1040,320,-605)),2,0,72⟩
/-- Rotation entry 2484 in the panel certificates modulo 83. -/
noncomputable def e83x2484 : Entry := ⟨((1220,-115,220),(-245,-380,1160),(-40,-1180,-395)),2,0,73⟩
/-- Rotation entry 2485 in the panel certificates modulo 83. -/
noncomputable def e83x2485 : Entry := ⟨((605,1040,-320),(1040,-445,520),(320,-520,-1085)),2,0,75⟩
/-- Rotation entry 2486 in the panel certificates modulo 83. -/
noncomputable def e83x2486 : Entry := ⟨((980,755,-140),(-715,980,280),(-280,140,-1205)),2,0,79⟩
/-- Rotation entry 2487 in the panel certificates modulo 83. -/
noncomputable def e83x2487 : Entry := ⟨((-280,1205,-140),(-715,-280,-980),(980,140,-755)),2,0,80⟩
/-- Rotation entry 2488 in the panel certificates modulo 83. -/
noncomputable def e83x2488 : Entry := ⟨((225,630,-1050),(126,1050,657),(1218,-225,126)),0,3,8⟩
/-- Rotation entry 2489 in the panel certificates modulo 83. -/
noncomputable def e83x2489 : Entry := ⟨((-450,630,-975),(-543,810,774),(1026,705,-18)),0,3,20⟩
/-- Rotation entry 2490 in the panel certificates modulo 83. -/
noncomputable def e83x2490 : Entry := ⟨((975,630,-450),(18,705,1026),(774,-810,543)),0,3,27⟩
/-- Rotation entry 2491 in the panel certificates modulo 83. -/
noncomputable def e83x2491 : Entry := ⟨((1134,-495,138),(-30,270,1215),(513,1110,-234)),0,3,35⟩
/-- Rotation entry 2492 in the panel certificates modulo 83. -/
noncomputable def e83x2492 : Entry := ⟨((159,990,738),(630,-705,810),(1062,270,-591)),0,3,50⟩
/-- Rotation entry 2493 in the panel certificates modulo 83. -/
noncomputable def e83x2493 : Entry := ⟨((186,1215,-198),(-927,270,786),(810,30,945)),0,3,59⟩
/-- Rotation entry 2494 in the panel certificates modulo 83. -/
noncomputable def e83x2494 : Entry := ⟨((18,975,-774),(-1026,450,543),(-705,-630,-810)),0,3,60⟩
/-- Rotation entry 2495 in the panel certificates modulo 83. -/
noncomputable def e83x2495 : Entry := ⟨((990,-495,-570),(402,-450,1089),(-639,-1050,-198)),0,3,76⟩
/-- Rotation entry 2496 in the panel certificates modulo 83. -/
noncomputable def e83x2496 : Entry := ⟨((705,-270,-990),(954,-270,753),(378,1185,-54)),0,3,77⟩
/-- Rotation entry 2497 in the panel certificates modulo 83. -/
noncomputable def e83x2497 : Entry := ⟨((270,1215,-30),(270,-30,1215),(-1185,270,270)),0,0,4⟩
/-- Rotation entry 2498 in the panel certificates modulo 83. -/
noncomputable def e83x2498 : Entry := ⟨((-630,-510,-945),(-810,945,30),(705,630,-810)),0,0,38⟩
/-- Rotation entry 2499 in the panel certificates modulo 83. -/
noncomputable def e83x2499 : Entry := ⟨((945,510,630),(810,-630,-705),(30,945,-810)),0,0,46⟩
/-- Rotation entry 2500 in the panel certificates modulo 83. -/
noncomputable def e83x2500 : Entry := ⟨((-810,630,-705),(-30,-945,-810),(945,510,-630)),0,0,52⟩
/-- Rotation entry 2501 in the panel certificates modulo 83. -/
noncomputable def e83x2501 : Entry := ⟨((-495,270,-1110),(-990,-705,270),(570,-990,-495)),0,0,65⟩
/-- Rotation entry 2502 in the panel certificates modulo 83. -/
noncomputable def e83x2502 : Entry := ⟨((705,270,-990),(990,-495,570),(-270,-1110,-495)),0,0,79⟩
/-- Rotation entry 2503 in the panel certificates modulo 83. -/
noncomputable def e83x2503 : Entry := ⟨((-380,220,-1165),(-1045,-640,220),(560,-1045,-380)),2,0,22⟩
/-- Rotation entry 2504 in the panel certificates modulo 83. -/
noncomputable def e83x2504 : Entry := ⟨((605,320,-1040),(320,1085,520),(-1040,520,-445)),2,0,76⟩
/-- Rotation entry 2505 in the panel certificates modulo 83. -/
noncomputable def e83x2505 : Entry := ⟨((-715,-280,-980),(-280,1205,-140),(980,140,-755)),2,0,80⟩
/-- Rotation entry 2506 in the panel certificates modulo 83. -/
noncomputable def e83x2506 : Entry := ⟨((-234,1215,-138),(1110,270,495),(513,-30,-1134)),0,3,66⟩
/-- Rotation entry 2507 in the panel certificates modulo 83. -/
noncomputable def e83x2507 : Entry := ⟨((0,0,-1245),(1245,0,0),(0,1245,0)),0,0,0⟩
/-- Rotation entry 2508 in the panel certificates modulo 83. -/
noncomputable def e83x2508 : Entry := ⟨((996,-747,0),(0,0,1245),(747,996,0)),0,1,0⟩
/-- Rotation entry 2509 in the panel certificates modulo 83. -/
noncomputable def e83x2509 : Entry := ⟨((0,1245,0),(-996,0,747),(747,0,996)),0,2,0⟩
/-- Rotation entry 2510 in the panel certificates modulo 83. -/
noncomputable def e83x2510 : Entry := ⟨((0,996,-747),(0,747,996),(-1245,0,0)),0,5,0⟩
/-- Rotation entry 2511 in the panel certificates modulo 83. -/
noncomputable def e83x2511 : Entry := ⟨((-495,-450,-1050),(1050,-630,-225),(450,975,-630)),0,0,18⟩
/-- Rotation entry 2512 in the panel certificates modulo 83. -/
noncomputable def e83x2512 : Entry := ⟨((-30,270,-1215),(270,-1185,-270),(-1215,-270,-30)),0,0,36⟩
/-- Rotation entry 2513 in the panel certificates modulo 83. -/
noncomputable def e83x2513 : Entry := ⟨((-810,945,-30),(705,630,810),(630,510,-945)),0,0,60⟩
/-- Rotation entry 2514 in the panel certificates modulo 83. -/
noncomputable def e83x2514 : Entry := ⟨((1195,-140,320),(-340,-205,1180),(80,1220,235)),2,0,7⟩
/-- Rotation entry 2515 in the panel certificates modulo 83. -/
noncomputable def e83x2515 : Entry := ⟨((235,-320,-1180),(-80,1195,-340),(1220,140,205)),2,0,41⟩
/-- Rotation entry 2516 in the panel certificates modulo 83. -/
noncomputable def e83x2516 : Entry := ⟨((1050,450,-495),(-225,-630,-1050),(-630,975,-450)),0,0,7⟩
/-- Rotation entry 2517 in the panel certificates modulo 83. -/
noncomputable def e83x2517 : Entry := ⟨((495,1050,450),(450,-630,975),(-1050,225,630)),0,0,20⟩
/-- Rotation entry 2518 in the panel certificates modulo 83. -/
noncomputable def e83x2518 : Entry := ⟨((945,-810,-30),(-510,-630,945),(630,705,810)),0,0,41⟩
/-- Rotation entry 2519 in the panel certificates modulo 83. -/
noncomputable def e83x2519 : Entry := ⟨((495,990,570),(-1110,270,495),(270,-705,990)),0,0,63⟩
/-- Rotation entry 2520 in the panel certificates modulo 83. -/
noncomputable def e83x2520 : Entry := ⟨((270,495,1110),(705,-990,270),(990,570,-495)),0,0,73⟩
/-- Rotation entry 2521 in the panel certificates modulo 83. -/
noncomputable def e83x2521 : Entry := ⟨((605,1040,-320),(1040,-445,520),(-320,520,1085)),2,0,75⟩
/-- Rotation entry 2522 in the panel certificates modulo 83. -/
noncomputable def e83x2522 : Entry := ⟨((320,1085,520),(-605,-320,1040),(1040,-520,445)),2,0,76⟩
/-- Rotation entry 2523 in the panel certificates modulo 83. -/
noncomputable def e83x2523 : Entry := ⟨((159,-630,-1062),(738,-810,591),(990,705,-270)),0,3,65⟩
/-- Rotation entry 2524 in the panel certificates modulo 83. -/
noncomputable def e83x2524 : Entry := ⟨((738,810,591),(-159,-630,1062),(-990,705,270)),0,3,70⟩
/-- Rotation entry 2525 in the panel certificates modulo 83. -/
noncomputable def e83x2525 : Entry := ⟨((830,830,415),(-830,913,-166),(415,166,-1162)),2,5,0⟩
/-- Rotation entry 2526 in the panel certificates modulo 83. -/
noncomputable def e83x2526 : Entry := ⟨((830,913,-166),(-830,830,415),(-415,166,-1162)),3,5,0⟩
/-- Rotation entry 2527 in the panel certificates modulo 83. -/
noncomputable def e83x2527 : Entry := ⟨((830,415,-830),(-830,-166,-913),(-415,1162,166)),4,5,0⟩
/-- Rotation entry 2528 in the panel certificates modulo 83. -/
noncomputable def e83x2528 : Entry := ⟨((-1245,0,0),(0,-1245,0),(0,0,1245)),0,0,0⟩
/-- Rotation entry 2529 in the panel certificates modulo 83. -/
noncomputable def e83x2529 : Entry := ⟨((415,-830,-830),(830,830,-415),(-830,415,-830)),1,0,0⟩
/-- Rotation entry 2530 in the panel certificates modulo 83. -/
noncomputable def e83x2530 : Entry := ⟨((-830,415,830),(415,-830,830),(-830,-830,-415)),2,0,0⟩
/-- Rotation entry 2531 in the panel certificates modulo 83. -/
noncomputable def e83x2531 : Entry := ⟨((-830,830,-415),(-830,-415,830),(-415,-830,-830)),4,0,0⟩
/-- Rotation entry 2532 in the panel certificates modulo 83. -/
noncomputable def e83x2532 : Entry := ⟨((-996,0,747),(0,1245,0),(-747,0,-996)),0,2,0⟩
/-- Rotation entry 2533 in the panel certificates modulo 83. -/
noncomputable def e83x2533 : Entry := ⟨((-747,996,0),(0,0,-1245),(-996,-747,0)),0,4,0⟩
/-- Rotation entry 2534 in the panel certificates modulo 83. -/
noncomputable def e83x2534 : Entry := ⟨((-1245,0,0),(0,747,-996),(0,996,747)),0,6,0⟩
/-- Rotation entry 2535 in the panel certificates modulo 83. -/
noncomputable def e83x2535 : Entry := ⟨((-166,415,-1162),(830,-830,-415),(-913,-830,-166)),3,3,0⟩
/-- Rotation entry 2536 in the panel certificates modulo 83. -/
noncomputable def e83x2536 : Entry := ⟨((-1185,-270,-270),(-270,1215,-30),(270,30,-1215)),0,0,1⟩
/-- Rotation entry 2537 in the panel certificates modulo 83. -/
noncomputable def e83x2537 : Entry := ⟨((-1185,270,-270),(270,-30,-1215),(-270,-1215,-30)),0,0,3⟩
/-- Rotation entry 2538 in the panel certificates modulo 83. -/
noncomputable def e83x2538 : Entry := ⟨((-1185,270,270),(270,-30,1215),(270,1215,-30)),0,0,4⟩
/-- Rotation entry 2539 in the panel certificates modulo 83. -/
noncomputable def e83x2539 : Entry := ⟨((-1050,495,-450),(630,450,-975),(225,1050,630)),0,0,5⟩
/-- Rotation entry 2540 in the panel certificates modulo 83. -/
noncomputable def e83x2540 : Entry := ⟨((-1050,495,450),(225,1050,-630),(630,450,975)),0,0,6⟩
/-- Rotation entry 2541 in the panel certificates modulo 83. -/
noncomputable def e83x2541 : Entry := ⟨((-225,-630,-1050),(1050,450,-495),(630,-975,450)),0,0,7⟩
/-- Rotation entry 2542 in the panel certificates modulo 83. -/
noncomputable def e83x2542 : Entry := ⟨((-225,-630,1050),(-630,975,450),(-1050,-450,-495)),0,0,8⟩
/-- Rotation entry 2543 in the panel certificates modulo 83. -/
noncomputable def e83x2543 : Entry := ⟨((-225,630,-1050),(630,975,450),(-1050,450,495)),0,0,9⟩
/-- Rotation entry 2544 in the panel certificates modulo 83. -/
noncomputable def e83x2544 : Entry := ⟨((-1050,450,-495),(225,-630,-1050),(-630,-975,450)),0,0,10⟩
/-- Rotation entry 2545 in the panel certificates modulo 83. -/
noncomputable def e83x2545 : Entry := ⟨((-630,450,975),(-225,1050,-630),(-1050,-495,-450)),0,0,11⟩
/-- Rotation entry 2546 in the panel certificates modulo 83. -/
noncomputable def e83x2546 : Entry := ⟨((-630,450,-975),(225,-1050,-630),(-1050,-495,450)),0,0,12⟩
/-- Rotation entry 2547 in the panel certificates modulo 83. -/
noncomputable def e83x2547 : Entry := ⟨((-495,1050,450),(450,630,-975),(-1050,-225,-630)),0,0,13⟩
/-- Rotation entry 2548 in the panel certificates modulo 83. -/
noncomputable def e83x2548 : Entry := ⟨((-1050,-225,630),(495,-1050,450),(450,630,975)),0,0,14⟩
/-- Rotation entry 2549 in the panel certificates modulo 83. -/
noncomputable def e83x2549 : Entry := ⟨((-1050,-630,-225),(-450,975,-630),(-495,450,1050)),0,0,15⟩
/-- Rotation entry 2550 in the panel certificates modulo 83. -/
noncomputable def e83x2550 : Entry := ⟨((-450,-975,-630),(1050,-630,225),(495,450,-1050)),0,0,17⟩
/-- Rotation entry 2551 in the panel certificates modulo 83. -/
noncomputable def e83x2551 : Entry := ⟨((-1050,225,630),(450,-630,975),(495,1050,450)),0,0,20⟩
/-- Rotation entry 2552 in the panel certificates modulo 83. -/
noncomputable def e83x2552 : Entry := ⟨((-630,-225,-1050),(975,-630,-450),(-450,-1050,495)),0,0,21⟩
/-- Rotation entry 2553 in the panel certificates modulo 83. -/
noncomputable def e83x2553 : Entry := ⟨((-630,-225,1050),(450,1050,495),(-975,630,-450)),0,0,22⟩
/-- Rotation entry 2554 in the panel certificates modulo 83. -/
noncomputable def e83x2554 : Entry := ⟨((-975,450,-630),(630,1050,-225),(-450,495,1050)),0,0,24⟩
/-- Rotation entry 2555 in the panel certificates modulo 83. -/
noncomputable def e83x2555 : Entry := ⟨((-975,-450,630),(-630,1050,-225),(-450,-495,-1050)),0,0,25⟩
/-- Rotation entry 2556 in the panel certificates modulo 83. -/
noncomputable def e83x2556 : Entry := ⟨((-450,-495,1050),(630,-1050,-225),(-975,-450,-630)),0,0,26⟩
/-- Rotation entry 2557 in the panel certificates modulo 83. -/
noncomputable def e83x2557 : Entry := ⟨((-975,-630,450),(-450,1050,495),(-630,225,-1050)),0,0,27⟩
/-- Rotation entry 2558 in the panel certificates modulo 83. -/
noncomputable def e83x2558 : Entry := ⟨((450,-1050,495),(-630,225,1050),(-975,-630,-450)),0,0,28⟩
/-- Rotation entry 2559 in the panel certificates modulo 83. -/
noncomputable def e83x2559 : Entry := ⟨((-270,-1185,270),(1215,-270,30),(30,270,1215)),0,0,30⟩
/-- Rotation entry 2560 in the panel certificates modulo 83. -/
noncomputable def e83x2560 : Entry := ⟨((30,-1215,270),(-270,-270,-1185),(-1215,30,270)),0,0,31⟩
/-- Rotation entry 2561 in the panel certificates modulo 83. -/
noncomputable def e83x2561 : Entry := ⟨((-270,270,-1185),(30,1215,270),(-1215,-30,270)),0,0,33⟩
/-- Rotation entry 2562 in the panel certificates modulo 83. -/
noncomputable def e83x2562 : Entry := ⟨((-1215,-30,-270),(270,-270,-1185),(30,1215,-270)),0,0,34⟩
/-- Rotation entry 2563 in the panel certificates modulo 83. -/
noncomputable def e83x2563 : Entry := ⟨((270,-1185,270),(-30,270,1215),(-1215,-270,30)),0,0,35⟩
/-- Rotation entry 2564 in the panel certificates modulo 83. -/
noncomputable def e83x2564 : Entry := ⟨((-705,-810,-630),(630,-945,510),(-810,-30,945)),0,0,37⟩
/-- Rotation entry 2565 in the panel certificates modulo 83. -/
noncomputable def e83x2565 : Entry := ⟨((-630,-510,-945),(705,630,-810),(-810,945,30)),0,0,38⟩
/-- Rotation entry 2566 in the panel certificates modulo 83. -/
noncomputable def e83x2566 : Entry := ⟨((-810,30,-945),(-705,810,630),(630,945,-510)),0,0,40⟩
/-- Rotation entry 2567 in the panel certificates modulo 83. -/
noncomputable def e83x2567 : Entry := ⟨((-510,-630,945),(945,-810,-30),(-630,-705,-810)),0,0,41⟩
/-- Rotation entry 2568 in the panel certificates modulo 83. -/
noncomputable def e83x2568 : Entry := ⟨((-945,510,630),(-30,945,-810),(-810,-630,-705)),0,0,43⟩
/-- Rotation entry 2569 in the panel certificates modulo 83. -/
noncomputable def e83x2569 : Entry := ⟨((-945,30,-810),(510,-945,-630),(630,810,-705)),0,0,44⟩
/-- Rotation entry 2570 in the panel certificates modulo 83. -/
noncomputable def e83x2570 : Entry := ⟨((-945,-30,810),(510,945,630),(-630,810,-705)),0,0,45⟩
/-- Rotation entry 2571 in the panel certificates modulo 83. -/
noncomputable def e83x2571 : Entry := ⟨((-810,705,-630),(945,630,-510),(30,-810,-945)),0,0,47⟩
/-- Rotation entry 2572 in the panel certificates modulo 83. -/
noncomputable def e83x2572 : Entry := ⟨((-945,-810,-30),(630,-705,-810),(510,-630,945)),0,0,48⟩
/-- Rotation entry 2573 in the panel certificates modulo 83. -/
noncomputable def e83x2573 : Entry := ⟨((-945,-630,-510),(810,-705,-630),(-30,810,-945)),0,0,49⟩
/-- Rotation entry 2574 in the panel certificates modulo 83. -/
noncomputable def e83x2574 : Entry := ⟨((-510,630,945),(630,-705,810),(-945,-810,30)),0,0,50⟩
/-- Rotation entry 2575 in the panel certificates modulo 83. -/
noncomputable def e83x2575 : Entry := ⟨((-945,-30,-810),(-630,810,705),(-510,-945,630)),0,0,51⟩
/-- Rotation entry 2576 in the panel certificates modulo 83. -/
noncomputable def e83x2576 : Entry := ⟨((-30,-945,-810),(945,510,-630),(810,-630,705)),0,0,52⟩
/-- Rotation entry 2577 in the panel certificates modulo 83. -/
noncomputable def e83x2577 : Entry := ⟨((-810,-630,705),(945,-510,630),(-30,945,810)),0,0,53⟩
/-- Rotation entry 2578 in the panel certificates modulo 83. -/
noncomputable def e83x2578 : Entry := ⟨((-510,945,-630),(-945,30,810),(-630,-810,-705)),0,0,54⟩
/-- Rotation entry 2579 in the panel certificates modulo 83. -/
noncomputable def e83x2579 : Entry := ⟨((-810,-705,-630),(30,810,-945),(945,-630,-510)),0,0,56⟩
/-- Rotation entry 2580 in the panel certificates modulo 83. -/
noncomputable def e83x2580 : Entry := ⟨((-810,-945,30),(-705,630,810),(-630,510,-945)),0,0,57⟩
/-- Rotation entry 2581 in the panel certificates modulo 83. -/
noncomputable def e83x2581 : Entry := ⟨((-705,-810,630),(810,30,945),(-630,945,510)),0,0,59⟩
/-- Rotation entry 2582 in the panel certificates modulo 83. -/
noncomputable def e83x2582 : Entry := ⟨((-990,270,705),(495,1110,270),(570,-495,990)),0,0,61⟩
/-- Rotation entry 2583 in the panel certificates modulo 83. -/
noncomputable def e83x2583 : Entry := ⟨((-495,-570,990),(1110,-495,270),(-270,-990,-705)),0,0,62⟩
/-- Rotation entry 2584 in the panel certificates modulo 83. -/
noncomputable def e83x2584 : Entry := ⟨((-1110,270,495),(495,990,570),(-270,705,-990)),0,0,63⟩
/-- Rotation entry 2585 in the panel certificates modulo 83. -/
noncomputable def e83x2585 : Entry := ⟨((-990,705,-270),(495,270,-1110),(-570,-990,-495)),0,0,64⟩
/-- Rotation entry 2586 in the panel certificates modulo 83. -/
noncomputable def e83x2586 : Entry := ⟨((-495,270,-1110),(990,705,-270),(570,-990,-495)),0,0,65⟩
/-- Rotation entry 2587 in the panel certificates modulo 83. -/
noncomputable def e83x2587 : Entry := ⟨((495,-990,-570),(270,705,-990),(-1110,-270,-495)),0,0,66⟩
/-- Rotation entry 2588 in the panel certificates modulo 83. -/
noncomputable def e83x2588 : Entry := ⟨((-495,570,-990),(-270,990,705),(-1110,-495,270)),0,0,67⟩
/-- Rotation entry 2589 in the panel certificates modulo 83. -/
noncomputable def e83x2589 : Entry := ⟨((-990,-705,-270),(570,-990,495),(495,-270,-1110)),0,0,71⟩
/-- Rotation entry 2590 in the panel certificates modulo 83. -/
noncomputable def e83x2590 : Entry := ⟨((-270,-495,-1110),(990,570,-495),(-705,990,-270)),0,0,73⟩
/-- Rotation entry 2591 in the panel certificates modulo 83. -/
noncomputable def e83x2591 : Entry := ⟨((270,-1110,-495),(990,495,-570),(-705,270,-990)),0,0,74⟩
/-- Rotation entry 2592 in the panel certificates modulo 83. -/
noncomputable def e83x2592 : Entry := ⟨((-990,-570,-495),(-270,-495,1110),(-705,990,270)),0,0,75⟩
/-- Rotation entry 2593 in the panel certificates modulo 83. -/
noncomputable def e83x2593 : Entry := ⟨((-990,495,570),(705,270,990),(270,1110,-495)),0,0,76⟩
/-- Rotation entry 2594 in the panel certificates modulo 83. -/
noncomputable def e83x2594 : Entry := ⟨((-990,-495,-570),(270,-1110,495),(705,-270,-990)),0,0,77⟩
/-- Rotation entry 2595 in the panel certificates modulo 83. -/
noncomputable def e83x2595 : Entry := ⟨((-270,495,-1110),(-990,570,495),(-705,-990,-270)),0,0,78⟩
/-- Rotation entry 2596 in the panel certificates modulo 83. -/
noncomputable def e83x2596 : Entry := ⟨((-705,-270,990),(-270,-1110,-495),(-990,495,-570)),0,0,79⟩
/-- Rotation entry 2597 in the panel certificates modulo 83. -/
noncomputable def e83x2597 : Entry := ⟨((-705,-990,270),(990,-570,495),(270,-495,-1110)),0,0,80⟩
/-- Rotation entry 2598 in the panel certificates modulo 83. -/
noncomputable def e83x2598 : Entry := ⟨((-1110,495,270),(270,990,-705),(-495,-570,-990)),0,0,81⟩
/-- Rotation entry 2599 in the panel certificates modulo 83. -/
noncomputable def e83x2599 : Entry := ⟨((-495,990,-570),(270,705,990),(-1110,-270,495)),0,0,83⟩
/-- Rotation entry 2600 in the panel certificates modulo 83. -/
noncomputable def e83x2600 : Entry := ⟨((-270,990,-705),(495,-570,-990),(-1110,-495,-270)),0,0,84⟩
/-- Rotation entry 2601 in the panel certificates modulo 83. -/
noncomputable def e83x2601 : Entry := ⟨((-880,-605,-640),(35,880,-880),(-880,640,605)),3,0,2⟩
/-- Rotation entry 2602 in the panel certificates modulo 83. -/
noncomputable def e83x2602 : Entry := ⟨((-1180,205,-340),(235,1220,-80),(320,-140,-1195)),3,0,16⟩
/-- Rotation entry 2603 in the panel certificates modulo 83. -/
noncomputable def e83x2603 : Entry := ⟨((-1165,220,380),(380,1045,560),(-220,640,-1045)),3,0,19⟩
/-- Rotation entry 2604 in the panel certificates modulo 83. -/
noncomputable def e83x2604 : Entry := ⟨((-880,-35,-880),(-640,880,605),(605,880,-640)),3,0,29⟩
/-- Rotation entry 2605 in the panel certificates modulo 83. -/
noncomputable def e83x2605 : Entry := ⟨((-1075,-620,-100),(380,-800,875),(500,-725,-880)),3,0,55⟩
/-- Rotation entry 2606 in the panel certificates modulo 83. -/
noncomputable def e83x2606 : Entry := ⟨((-1220,245,40),(220,1160,-395),(115,380,1180)),3,0,58⟩
/-- Rotation entry 2607 in the panel certificates modulo 83. -/
noncomputable def e83x2607 : Entry := ⟨((-725,500,880),(620,1075,-100),(-800,380,-875)),3,0,60⟩
/-- Rotation entry 2608 in the panel certificates modulo 83. -/
noncomputable def e83x2608 : Entry := ⟨((-975,450,630),(738,234,975),(234,1137,-450)),0,1,23⟩
/-- Rotation entry 2609 in the panel certificates modulo 83. -/
noncomputable def e83x2609 : Entry := ⟨((-1215,30,-270),(-234,513,1110),(138,1134,-495)),0,1,32⟩
/-- Rotation entry 2610 in the panel certificates modulo 83. -/
noncomputable def e83x2610 : Entry := ⟨((630,-510,-945),(-78,1071,-630),(-1071,-378,-510)),0,1,39⟩
/-- Rotation entry 2611 in the panel certificates modulo 83. -/
noncomputable def e83x2611 : Entry := ⟨((-810,-705,630),(543,-1026,-450),(-774,18,-975)),0,1,42⟩
/-- Rotation entry 2612 in the panel certificates modulo 83. -/
noncomputable def e83x2612 : Entry := ⟨((-945,-510,-630),(666,63,-1050),(-462,1134,-225)),0,1,46⟩
/-- Rotation entry 2613 in the panel certificates modulo 83. -/
noncomputable def e83x2613 : Entry := ⟨((-159,-1062,630),(-738,591,810),(-990,-270,-705)),0,1,68⟩
/-- Rotation entry 2614 in the panel certificates modulo 83. -/
noncomputable def e83x2614 : Entry := ⟨((-738,591,-810),(159,1062,630),(990,270,-705)),0,1,69⟩
/-- Rotation entry 2615 in the panel certificates modulo 83. -/
noncomputable def e83x2615 : Entry := ⟨((-990,705,270),(753,954,270),(54,-378,1185)),0,1,70⟩
/-- Rotation entry 2616 in the panel certificates modulo 83. -/
noncomputable def e83x2616 : Entry := ⟨((-495,-1110,270),(-138,-234,-1215),(-1134,513,30)),0,1,72⟩
/-- Rotation entry 2617 in the panel certificates modulo 83. -/
noncomputable def e83x2617 : Entry := ⟨((-630,-1050,-225),(-510,63,1134),(-945,666,-462)),0,5,23⟩
/-- Rotation entry 2618 in the panel certificates modulo 83. -/
noncomputable def e83x2618 : Entry := ⟨((-810,186,-927),(-30,1215,270),(-945,-198,786)),0,5,32⟩
/-- Rotation entry 2619 in the panel certificates modulo 83. -/
noncomputable def e83x2619 : Entry := ⟨((-705,630,-810),(990,159,-738),(-270,-1062,-591)),0,5,39⟩
/-- Rotation entry 2620 in the panel certificates modulo 83. -/
noncomputable def e83x2620 : Entry := ⟨((-510,-1071,-378),(-630,-78,1071),(945,-630,510)),0,5,42⟩
/-- Rotation entry 2621 in the panel certificates modulo 83. -/
noncomputable def e83x2621 : Entry := ⟨((-945,-510,-630),(630,-1071,-78),(-510,-378,1071)),0,5,46⟩
/-- Rotation entry 2622 in the panel certificates modulo 83. -/
noncomputable def e83x2622 : Entry := ⟨((-495,-882,-726),(570,495,-990),(990,-726,207)),0,5,68⟩
/-- Rotation entry 2623 in the panel certificates modulo 83. -/
noncomputable def e83x2623 : Entry := ⟨((450,-81,-1158),(495,-1110,270),(-1050,-558,-369)),0,5,69⟩
/-- Rotation entry 2624 in the panel certificates modulo 83. -/
noncomputable def e83x2624 : Entry := ⟨((-495,-270,-1110),(-450,1158,-81),(-1050,-369,558)),0,5,70⟩
/-- Rotation entry 2625 in the panel certificates modulo 83. -/
noncomputable def e83x2625 : Entry := ⟨((-450,-81,-1158),(-1050,558,369),(-495,-1110,270)),0,5,72⟩
/-- Rotation entry 2626 in the panel certificates modulo 83. -/
noncomputable def e83x2626 : Entry := ⟨((-747,0,996),(996,0,747),(0,1245,0)),0,3,0⟩
/-- Rotation entry 2627 in the panel certificates modulo 83. -/
noncomputable def e83x2627 : Entry := ⟨((-415,-1162,-166),(830,-415,830),(830,-166,-913)),1,5,0⟩
/-- Rotation entry 2628 in the panel certificates modulo 83. -/
noncomputable def e83x2628 : Entry := ⟨((-630,-975,-450),(1050,-450,-495),(225,-630,1050)),0,0,9⟩
/-- Rotation entry 2629 in the panel certificates modulo 83. -/
noncomputable def e83x2629 : Entry := ⟨((-450,975,630),(-495,450,-1050),(-1050,-630,225)),0,0,16⟩
/-- Rotation entry 2630 in the panel certificates modulo 83. -/
noncomputable def e83x2630 : Entry := ⟨((-450,-495,1050),(975,450,630),(-630,1050,225)),0,0,26⟩
/-- Rotation entry 2631 in the panel certificates modulo 83. -/
noncomputable def e83x2631 : Entry := ⟨((-450,1050,-495),(-630,225,1050),(-975,-630,-450)),0,0,28⟩
/-- Rotation entry 2632 in the panel certificates modulo 83. -/
noncomputable def e83x2632 : Entry := ⟨((-30,-945,-810),(-810,630,-705),(-945,-510,630)),0,0,52⟩
/-- Rotation entry 2633 in the panel certificates modulo 83. -/
noncomputable def e83x2633 : Entry := ⟨((-630,-810,-705),(-510,945,-630),(945,-30,-810)),0,0,54⟩
/-- Rotation entry 2634 in the panel certificates modulo 83. -/
noncomputable def e83x2634 : Entry := ⟨((-810,-945,30),(705,-630,-810),(-630,510,-945)),0,0,57⟩
/-- Rotation entry 2635 in the panel certificates modulo 83. -/
noncomputable def e83x2635 : Entry := ⟨((-1060,620,-205),(520,565,-980),(-395,-920,-740)),1,0,2⟩
/-- Rotation entry 2636 in the panel certificates modulo 83. -/
noncomputable def e83x2636 : Entry := ⟨((-220,380,-1165),(1045,-560,-380),(-640,-1045,-220)),1,0,7⟩
/-- Rotation entry 2637 in the panel certificates modulo 83. -/
noncomputable def e83x2637 : Entry := ⟨((-380,-560,1045),(1165,-380,220),(-220,-1045,-640)),1,0,15⟩
/-- Rotation entry 2638 in the panel certificates modulo 83. -/
noncomputable def e83x2638 : Entry := ⟨((-835,920,80),(880,760,445),(-280,-355,1160)),1,0,19⟩
/-- Rotation entry 2639 in the panel certificates modulo 83. -/
noncomputable def e83x2639 : Entry := ⟨((-700,755,-700),(245,-700,-1000),(-1000,-700,245)),1,0,29⟩
/-- Rotation entry 2640 in the panel certificates modulo 83. -/
noncomputable def e83x2640 : Entry := ⟨((-640,605,-880),(605,-640,-880),(-880,-880,35)),1,0,32⟩
/-- Rotation entry 2641 in the panel certificates modulo 83. -/
noncomputable def e83x2641 : Entry := ⟨((-800,-380,-875),(-620,1075,100),(-725,-500,880)),1,0,39⟩
/-- Rotation entry 2642 in the panel certificates modulo 83. -/
noncomputable def e83x2642 : Entry := ⟨((-1160,-80,445),(-355,920,-760),(-280,-835,-880)),1,0,40⟩
/-- Rotation entry 2643 in the panel certificates modulo 83. -/
noncomputable def e83x2643 : Entry := ⟨((-1180,-235,320),(-205,1220,140),(-340,80,-1195)),1,0,46⟩
/-- Rotation entry 2644 in the panel certificates modulo 83. -/
noncomputable def e83x2644 : Entry := ⟨((-1220,-140,205),(235,-320,1180),(-80,1195,340)),1,0,55⟩
/-- Rotation entry 2645 in the panel certificates modulo 83. -/
noncomputable def e83x2645 : Entry := ⟨((-320,-605,-1040),(1085,320,-520),(520,-1040,445)),1,0,66⟩
/-- Rotation entry 2646 in the panel certificates modulo 83. -/
noncomputable def e83x2646 : Entry := ⟨((-380,-1160,-245),(1180,-395,40),(115,220,-1220)),1,0,69⟩
/-- Rotation entry 2647 in the panel certificates modulo 83. -/
noncomputable def e83x2647 : Entry := ⟨((-380,-500,1075),(800,725,620),(-875,880,100)),1,0,72⟩
/-- Rotation entry 2648 in the panel certificates modulo 83. -/
noncomputable def e83x2648 : Entry := ⟨((-1075,500,380),(620,725,800),(-100,-880,875)),1,0,74⟩
/-- Rotation entry 2649 in the panel certificates modulo 83. -/
noncomputable def e83x2649 : Entry := ⟨((-40,-1180,395),(1220,-115,-220),(-245,-380,-1160)),1,0,75⟩
/-- Rotation entry 2650 in the panel certificates modulo 83. -/
noncomputable def e83x2650 : Entry := ⟨((-725,-620,-800),(880,100,-875),(-500,1075,-380)),1,0,82⟩
/-- Rotation entry 2651 in the panel certificates modulo 83. -/
noncomputable def e83x2651 : Entry := ⟨((-520,-395,-1060),(980,-740,-205),(-565,-920,620)),3,0,15⟩
/-- Rotation entry 2652 in the panel certificates modulo 83. -/
noncomputable def e83x2652 : Entry := ⟨((-880,100,875),(725,-620,800),(500,1075,380)),3,0,66⟩
/-- Rotation entry 2653 in the panel certificates modulo 83. -/
noncomputable def e83x2653 : Entry := ⟨((-620,800,-725),(1075,380,-500),(-100,-875,-880)),3,0,75⟩
/-- Rotation entry 2654 in the panel certificates modulo 83. -/
noncomputable def e83x2654 : Entry := ⟨((369,-1158,-270),(558,-81,1110),(-1050,-450,495)),0,1,7⟩
/-- Rotation entry 2655 in the panel certificates modulo 83. -/
noncomputable def e83x2655 : Entry := ⟨((-705,810,630),(-18,-774,975),(-1026,-543,-450)),0,1,40⟩
/-- Rotation entry 2656 in the panel certificates modulo 83. -/
noncomputable def e83x2656 : Entry := ⟨((-990,-270,705),(738,-591,810),(-159,-1062,-630)),0,1,69⟩
/-- Rotation entry 2657 in the panel certificates modulo 83. -/
noncomputable def e83x2657 : Entry := ⟨((-558,-369,1050),(-81,-1158,-450),(-1110,270,-495)),0,1,82⟩
/-- Rotation entry 2658 in the panel certificates modulo 83. -/
noncomputable def e83x2658 : Entry := ⟨((-630,975,-450),(-450,234,1137),(-975,-738,-234)),0,5,7⟩
/-- Rotation entry 2659 in the panel certificates modulo 83. -/
noncomputable def e83x2659 : Entry := ⟨((-270,591,-1062),(705,-810,-630),(-990,-738,-159)),0,5,40⟩
/-- Rotation entry 2660 in the panel certificates modulo 83. -/
noncomputable def e83x2660 : Entry := ⟨((-510,-1071,-378),(630,78,-1071),(945,-630,510)),0,5,42⟩
/-- Rotation entry 2661 in the panel certificates modulo 83. -/
noncomputable def e83x2661 : Entry := ⟨((-630,-1062,159),(705,-270,990),(810,-591,-738)),0,5,74⟩
/-- Rotation entry 2662 in the panel certificates modulo 83. -/
noncomputable def e83x2662 : Entry := ⟨((-270,954,-753),(270,-705,-990),(-1185,-378,-54)),0,5,82⟩
/-- Rotation entry 2663 in the panel certificates modulo 83. -/
noncomputable def e83x2663 : Entry := ⟨((-140,205,-1220),(461,1148,140),(-1148,436,205)),1,1,58⟩
/-- Rotation entry 2664 in the panel certificates modulo 83. -/
noncomputable def e83x2664 : Entry := ⟨((-1108,-269,500),(-115,1180,380),(-556,292,-1075)),3,1,39⟩
/-- Rotation entry 2665 in the panel certificates modulo 83. -/
noncomputable def e83x2665 : Entry := ⟨((-830,-415,830),(-830,830,-415),(415,830,830)),4,0,0⟩
/-- Rotation entry 2666 in the panel certificates modulo 83. -/
noncomputable def e83x2666 : Entry := ⟨((0,0,1245),(996,-747,0),(-747,-996,0)),0,1,0⟩
/-- Rotation entry 2667 in the panel certificates modulo 83. -/
noncomputable def e83x2667 : Entry := ⟨((-1050,495,-450),(-225,-1050,-630),(-630,-450,975)),0,0,5⟩
/-- Rotation entry 2668 in the panel certificates modulo 83. -/
noncomputable def e83x2668 : Entry := ⟨((-1050,-225,-630),(450,630,-975),(-495,1050,450)),0,0,13⟩
/-- Rotation entry 2669 in the panel certificates modulo 83. -/
noncomputable def e83x2669 : Entry := ⟨((-450,975,630),(495,-450,1050),(-1050,-630,225)),0,0,16⟩
/-- Rotation entry 2670 in the panel certificates modulo 83. -/
noncomputable def e83x2670 : Entry := ⟨((-705,810,630),(-810,30,-945),(-630,-945,510)),0,0,40⟩
/-- Rotation entry 2671 in the panel certificates modulo 83. -/
noncomputable def e83x2671 : Entry := ⟨((-945,-630,510),(-810,705,-630),(-30,810,945)),0,0,47⟩
/-- Rotation entry 2672 in the panel certificates modulo 83. -/
noncomputable def e83x2672 : Entry := ⟨((-945,30,810),(-510,945,-630),(630,810,705)),0,0,54⟩
/-- Rotation entry 2673 in the panel certificates modulo 83. -/
noncomputable def e83x2673 : Entry := ⟨((205,-1180,340),(1220,235,80),(140,-320,-1195)),3,0,23⟩
/-- Rotation entry 2674 in the panel certificates modulo 83. -/
noncomputable def e83x2674 : Entry := ⟨((-445,-1040,-520),(-520,-320,1085),(-1040,605,-320)),3,0,65⟩
/-- Rotation entry 2675 in the panel certificates modulo 83. -/
noncomputable def e83x2675 : Entry := ⟨((140,-755,980),(280,980,715),(-1205,140,280)),3,0,72⟩
/-- Rotation entry 2676 in the panel certificates modulo 83. -/
noncomputable def e83x2676 : Entry := ⟨((-1075,-380,500),(-620,800,-725),(100,875,880)),3,0,75⟩
/-- Rotation entry 2677 in the panel certificates modulo 83. -/
noncomputable def e83x2677 : Entry := ⟨((-1220,-220,115),(40,395,1180),(-245,1160,-380)),3,0,79⟩
/-- Rotation entry 2678 in the panel certificates modulo 83. -/
noncomputable def e83x2678 : Entry := ⟨((-755,140,-980),(980,280,-715),(140,-1205,-280)),3,0,84⟩
/-- Rotation entry 2679 in the panel certificates modulo 83. -/
noncomputable def e83x2679 : Entry := ⟨((166,-1162,415),(830,415,830),(-913,166,830)),3,1,0⟩
/-- Rotation entry 2680 in the panel certificates modulo 83. -/
noncomputable def e83x2680 : Entry := ⟨((-166,-913,830),(1162,166,415),(-415,830,830)),1,1,0⟩
/-- Rotation entry 2681 in the panel certificates modulo 83. -/
noncomputable def e83x2681 : Entry := ⟨((450,-630,-975),(1050,-225,630),(-495,-1050,450)),0,0,19⟩
/-- Rotation entry 2682 in the panel certificates modulo 83. -/
noncomputable def e83x2682 : Entry := ⟨((495,-1110,-270),(990,270,705),(-570,-495,990)),0,0,68⟩
/-- Rotation entry 2683 in the panel certificates modulo 83. -/
noncomputable def e83x2683 : Entry := ⟨((-990,-570,-495),(-705,990,270),(-270,-495,1110)),0,0,75⟩
/-- Rotation entry 2684 in the panel certificates modulo 83. -/
noncomputable def e83x2684 : Entry := ⟨((205,-1180,340),(1220,235,80),(-140,320,1195)),3,0,23⟩
/-- Rotation entry 2685 in the panel certificates modulo 83. -/
noncomputable def e83x2685 : Entry := ⟨((340,-1195,-80),(1180,320,235),(-205,-140,1220)),3,0,42⟩
/-- Rotation entry 2686 in the panel certificates modulo 83. -/
noncomputable def e83x2686 : Entry := ⟨((-445,-1040,-520),(-1040,605,-320),(-520,-320,1085)),3,0,65⟩
/-- Rotation entry 2687 in the panel certificates modulo 83. -/
noncomputable def e83x2687 : Entry := ⟨((-220,-1220,-115),(395,40,-1180),(1160,-245,380)),3,0,83⟩
/-- Rotation entry 2688 in the panel certificates modulo 83. -/
noncomputable def e83x2688 : Entry := ⟨((-810,-705,630),(-945,630,-510),(-30,-810,-945)),0,0,42⟩
/-- Rotation entry 2689 in the panel certificates modulo 83. -/
noncomputable def e83x2689 : Entry := ⟨((-395,-220,-1160),(1180,-115,-380),(40,1220,-245)),3,0,50⟩
/-- Rotation entry 2690 in the panel certificates modulo 83. -/
noncomputable def e83x2690 : Entry := ⟨((-620,725,-800),(100,-880,-875),(-1075,-500,380)),3,0,76⟩
/-- Rotation entry 2691 in the panel certificates modulo 83. -/
noncomputable def e83x2691 : Entry := ⟨((-270,-30,-1215),(-270,1215,30),(1185,270,-270)),0,0,2⟩
/-- Rotation entry 2692 in the panel certificates modulo 83. -/
noncomputable def e83x2692 : Entry := ⟨((-495,-1110,-270),(-990,270,705),(-570,495,-990)),0,0,61⟩
/-- Rotation entry 2693 in the panel certificates modulo 83. -/
noncomputable def e83x2693 : Entry := ⟨((570,-495,-990),(495,1110,-270),(-990,270,-705)),0,0,72⟩
/-- Rotation entry 2694 in the panel certificates modulo 83. -/
noncomputable def e83x2694 : Entry := ⟨((-980,-205,-740),(520,-1060,-395),(565,620,-920)),3,0,20⟩
/-- Rotation entry 2695 in the panel certificates modulo 83. -/
noncomputable def e83x2695 : Entry := ⟨((-380,-1075,-500),(-875,-100,880),(800,-620,725)),3,0,70⟩
/-- Rotation entry 2696 in the panel certificates modulo 83. -/
noncomputable def e83x2696 : Entry := ⟨((126,-657,-1050),(225,1050,-630),(1218,-126,225)),0,1,6⟩
/-- Rotation entry 2697 in the panel certificates modulo 83. -/
noncomputable def e83x2697 : Entry := ⟨((-81,-1158,-450),(558,369,-1050),(1110,-270,495)),0,1,82⟩
/-- Rotation entry 2698 in the panel certificates modulo 83. -/
noncomputable def e83x2698 : Entry := ⟨((-913,830,-166),(-166,-415,-1162),(-830,-830,415)),1,3,0⟩
/-- Rotation entry 2699 in the panel certificates modulo 83. -/
noncomputable def e83x2699 : Entry := ⟨((166,-1162,415),(830,415,830),(913,-166,-830)),3,1,0⟩
/-- Rotation entry 2700 in the panel certificates modulo 83. -/
noncomputable def e83x2700 : Entry := ⟨((-913,166,-830),(830,415,-830),(-166,1162,415)),4,1,0⟩
/-- Rotation entry 2701 in the panel certificates modulo 83. -/
noncomputable def e83x2701 : Entry := ⟨((-166,-830,913),(415,830,830),(-1162,415,166)),4,3,0⟩
/-- Rotation entry 2702 in the panel certificates modulo 83. -/
noncomputable def e83x2702 : Entry := ⟨((415,-166,1162),(-830,830,415),(-830,-913,166)),3,5,0⟩
/-- Rotation entry 2703 in the panel certificates modulo 83. -/
noncomputable def e83x2703 : Entry := ⟨((-205,-740,980),(1060,395,520),(620,-920,-565)),3,0,7⟩
/-- Rotation entry 2704 in the panel certificates modulo 83. -/
noncomputable def e83x2704 : Entry := ⟨((-880,445,-760),(835,80,-920),(-280,-1160,-355)),3,0,18⟩
/-- Rotation entry 2705 in the panel certificates modulo 83. -/
noncomputable def e83x2705 : Entry := ⟨((-245,-1000,700),(1000,245,700),(700,-700,-755)),3,0,33⟩
/-- Rotation entry 2706 in the panel certificates modulo 83. -/
noncomputable def e83x2706 : Entry := ⟨((-205,-140,1220),(1180,320,235),(340,-1195,-80)),3,0,42⟩
/-- Rotation entry 2707 in the panel certificates modulo 83. -/
noncomputable def e83x2707 : Entry := ⟨((-715,280,980),(980,-140,755),(-280,-1205,140)),3,0,73⟩
/-- Rotation entry 2708 in the panel certificates modulo 83. -/
noncomputable def e83x2708 : Entry := ⟨((-1040,-520,445),(320,-1085,-520),(605,-320,1040)),3,0,77⟩
/-- Rotation entry 2709 in the panel certificates modulo 83. -/
noncomputable def e83x2709 : Entry := ⟨((-30,-270,1215),(810,-927,-186),(-945,-786,-198)),0,5,29⟩
/-- Rotation entry 2710 in the panel certificates modulo 83. -/
noncomputable def e83x2710 : Entry := ⟨((-945,786,198),(30,-270,1215),(-810,-927,-186)),0,5,36⟩
/-- Rotation entry 2711 in the panel certificates modulo 83. -/
noncomputable def e83x2711 : Entry := ⟨((-705,630,-810),(270,1062,591),(-990,-159,738)),0,5,39⟩
/-- Rotation entry 2712 in the panel certificates modulo 83. -/
noncomputable def e83x2712 : Entry := ⟨((-945,30,-810),(30,-1242,-81),(-810,-81,942)),0,5,44⟩
/-- Rotation entry 2713 in the panel certificates modulo 83. -/
noncomputable def e83x2713 : Entry := ⟨((-630,159,1062),(-810,738,-591),(-705,-990,-270)),0,5,78⟩
/-- Rotation entry 2714 in the panel certificates modulo 83. -/
noncomputable def e83x2714 : Entry := ⟨((-395,-292,1144),(1060,-619,208),(520,1040,445)),3,5,82⟩
/-- Rotation entry 2715 in the panel certificates modulo 83. -/
noncomputable def e83x2715 : Entry := ⟨((-415,830,830),(830,830,-415),(-830,415,-830)),1,0,0⟩
/-- Rotation entry 2716 in the panel certificates modulo 83. -/
noncomputable def e83x2716 : Entry := ⟨((-830,-415,-830),(-415,-830,830),(-830,830,415)),3,0,0⟩
/-- Rotation entry 2717 in the panel certificates modulo 83. -/
noncomputable def e83x2717 : Entry := ⟨((-830,-415,830),(-415,-830,-830),(830,-830,415)),4,0,0⟩
/-- Rotation entry 2718 in the panel certificates modulo 83. -/
noncomputable def e83x2718 : Entry := ⟨((-830,830,415),(830,913,-166),(415,-166,1162)),3,5,0⟩
/-- Rotation entry 2719 in the panel certificates modulo 83. -/
noncomputable def e83x2719 : Entry := ⟨((-830,-166,-913),(830,415,-830),(415,-1162,-166)),4,5,0⟩
/-- Rotation entry 2720 in the panel certificates modulo 83. -/
noncomputable def e83x2720 : Entry := ⟨((-830,415,-830),(830,-166,-913),(-415,-1162,-166)),1,5,0⟩
/-- Rotation entry 2721 in the panel certificates modulo 83. -/
noncomputable def e83x2721 : Entry := ⟨((-996,-747,0),(747,-996,0),(0,0,-1245)),0,4,0⟩
/-- Rotation entry 2722 in the panel certificates modulo 83. -/
noncomputable def e83x2722 : Entry := ⟨((270,30,1215),(1185,270,-270),(270,-1215,-30)),0,0,2⟩
/-- Rotation entry 2723 in the panel certificates modulo 83. -/
noncomputable def e83x2723 : Entry := ⟨((630,-450,975),(225,-1050,-630),(-1050,-495,450)),0,0,12⟩
/-- Rotation entry 2724 in the panel certificates modulo 83. -/
noncomputable def e83x2724 : Entry := ⟨((-450,-975,-630),(1050,-630,225),(-495,-450,1050)),0,0,17⟩
/-- Rotation entry 2725 in the panel certificates modulo 83. -/
noncomputable def e83x2725 : Entry := ⟨((450,-495,1050),(975,-450,-630),(-630,-1050,-225)),0,0,23⟩
/-- Rotation entry 2726 in the panel certificates modulo 83. -/
noncomputable def e83x2726 : Entry := ⟨((-630,225,1050),(-450,1050,-495),(975,630,450)),0,0,28⟩
/-- Rotation entry 2727 in the panel certificates modulo 83. -/
noncomputable def e83x2727 : Entry := ⟨((-30,-270,1215),(1215,-270,-30),(270,1185,270)),0,0,29⟩
/-- Rotation entry 2728 in the panel certificates modulo 83. -/
noncomputable def e83x2728 : Entry := ⟨((30,-1215,-270),(-1215,30,-270),(-270,-270,1185)),0,0,32⟩
/-- Rotation entry 2729 in the panel certificates modulo 83. -/
noncomputable def e83x2729 : Entry := ⟨((-1215,-270,-30),(270,-1185,-270),(-30,270,-1215)),0,0,36⟩
/-- Rotation entry 2730 in the panel certificates modulo 83. -/
noncomputable def e83x2730 : Entry := ⟨((-810,945,30),(-630,-510,-945),(-705,-630,810)),0,0,38⟩
/-- Rotation entry 2731 in the panel certificates modulo 83. -/
noncomputable def e83x2731 : Entry := ⟨((-630,510,945),(810,945,30),(-705,630,-810)),0,0,39⟩
/-- Rotation entry 2732 in the panel certificates modulo 83. -/
noncomputable def e83x2732 : Entry := ⟨((705,-810,630),(630,945,510),(-810,30,945)),0,0,58⟩
/-- Rotation entry 2733 in the panel certificates modulo 83. -/
noncomputable def e83x2733 : Entry := ⟨((-705,-810,630),(810,30,945),(630,-945,-510)),0,0,59⟩
/-- Rotation entry 2734 in the panel certificates modulo 83. -/
noncomputable def e83x2734 : Entry := ⟨((-990,-705,270),(-495,270,-1110),(-570,990,495)),0,0,65⟩
/-- Rotation entry 2735 in the panel certificates modulo 83. -/
noncomputable def e83x2735 : Entry := ⟨((-570,-990,495),(-495,-270,-1110),(990,-705,-270)),0,0,70⟩
/-- Rotation entry 2736 in the panel certificates modulo 83. -/
noncomputable def e83x2736 : Entry := ⟨((-270,-1110,495),(-705,-270,-990),(-990,495,570)),0,0,76⟩
/-- Rotation entry 2737 in the panel certificates modulo 83. -/
noncomputable def e83x2737 : Entry := ⟨((-990,-495,-570),(270,-1110,495),(-705,270,990)),0,0,77⟩
/-- Rotation entry 2738 in the panel certificates modulo 83. -/
noncomputable def e83x2738 : Entry := ⟨((270,-495,1110),(705,990,270),(-990,570,495)),0,0,78⟩
/-- Rotation entry 2739 in the panel certificates modulo 83. -/
noncomputable def e83x2739 : Entry := ⟨((-270,705,990),(1110,-270,495),(-495,-990,570)),0,0,82⟩
/-- Rotation entry 2740 in the panel certificates modulo 83. -/
noncomputable def e83x2740 : Entry := ⟨((-880,-640,605),(-35,880,880),(-880,605,-640)),1,0,4⟩
/-- Rotation entry 2741 in the panel certificates modulo 83. -/
noncomputable def e83x2741 : Entry := ⟨((235,-1220,-80),(320,140,-1195),(-1180,-205,-340)),1,0,18⟩
/-- Rotation entry 2742 in the panel certificates modulo 83. -/
noncomputable def e83x2742 : Entry := ⟨((-235,80,1220),(1180,340,205),(320,-1195,140)),1,0,20⟩
/-- Rotation entry 2743 in the panel certificates modulo 83. -/
noncomputable def e83x2743 : Entry := ⟨((-380,220,1165),(1045,640,220),(-560,1045,-380)),1,0,21⟩
/-- Rotation entry 2744 in the panel certificates modulo 83. -/
noncomputable def e83x2744 : Entry := ⟨((80,-835,920),(1160,-280,-355),(-445,-880,-760)),1,0,24⟩
/-- Rotation entry 2745 in the panel certificates modulo 83. -/
noncomputable def e83x2745 : Entry := ⟨((-880,-835,-280),(445,-80,-1160),(-760,920,-355)),1,0,44⟩
/-- Rotation entry 2746 in the panel certificates modulo 83. -/
noncomputable def e83x2746 : Entry := ⟨((-1160,220,-395),(245,1220,-40),(-380,115,1180)),1,0,56⟩
/-- Rotation entry 2747 in the panel certificates modulo 83. -/
noncomputable def e83x2747 : Entry := ⟨((-220,395,1160),(115,1180,-380),(-1220,40,-245)),1,0,60⟩
/-- Rotation entry 2748 in the panel certificates modulo 83. -/
noncomputable def e83x2748 : Entry := ⟨((-1180,-40,395),(-115,1220,-220),(380,245,1160)),1,0,64⟩
/-- Rotation entry 2749 in the panel certificates modulo 83. -/
noncomputable def e83x2749 : Entry := ⟨((-1180,395,-40),(-380,-1160,-245),(-115,-220,1220)),1,0,69⟩
/-- Rotation entry 2750 in the panel certificates modulo 83. -/
noncomputable def e83x2750 : Entry := ⟨((-280,-715,980),(1205,-280,140),(140,980,755)),1,0,71⟩
/-- Rotation entry 2751 in the panel certificates modulo 83. -/
noncomputable def e83x2751 : Entry := ⟨((-1040,520,445),(-605,-320,-1040),(-320,-1085,520)),1,0,79⟩
/-- Rotation entry 2752 in the panel certificates modulo 83. -/
noncomputable def e83x2752 : Entry := ⟨((-980,715,280),(755,980,140),(140,-280,1205)),1,0,83⟩
/-- Rotation entry 2753 in the panel certificates modulo 83. -/
noncomputable def e83x2753 : Entry := ⟨((-520,-445,1040),(1085,-520,320),(320,1040,605)),1,0,84⟩
/-- Rotation entry 2754 in the panel certificates modulo 83. -/
noncomputable def e83x2754 : Entry := ⟨((-975,-738,-234),(-630,975,-450),(450,-234,-1137)),0,5,7⟩
/-- Rotation entry 2755 in the panel certificates modulo 83. -/
noncomputable def e83x2755 : Entry := ⟨((-990,-639,-402),(570,-198,-1089),(-495,1050,-450)),0,5,14⟩
/-- Rotation entry 2756 in the panel certificates modulo 83. -/
noncomputable def e83x2756 : Entry := ⟨((-30,-1215,-270),(-945,198,-786),(-810,-186,927)),0,5,33⟩
/-- Rotation entry 2757 in the panel certificates modulo 83. -/
noncomputable def e83x2757 : Entry := ⟨((-630,-705,810),(975,18,774),(450,-1026,-543)),0,5,55⟩
/-- Rotation entry 2758 in the panel certificates modulo 83. -/
noncomputable def e83x2758 : Entry := ⟨((-495,990,570),(-450,402,-1089),(-1050,-639,198)),0,5,66⟩
/-- Rotation entry 2759 in the panel certificates modulo 83. -/
noncomputable def e83x2759 : Entry := ⟨((-1205,-56,-308),(280,355,-1160),(-140,1192,331)),1,5,19⟩
/-- Rotation entry 2760 in the panel certificates modulo 83. -/
noncomputable def e83x2760 : Entry := ⟨((415,830,-830),(830,-830,-415),(830,415,830)),3,0,0⟩
/-- Rotation entry 2761 in the panel certificates modulo 83. -/
noncomputable def e83x2761 : Entry := ⟨((0,996,-747),(0,-747,-996),(-1245,0,0)),0,5,0⟩
/-- Rotation entry 2762 in the panel certificates modulo 83. -/
noncomputable def e83x2762 : Entry := ⟨((-166,830,913),(415,-830,830),(1162,415,-166)),2,3,0⟩
/-- Rotation entry 2763 in the panel certificates modulo 83. -/
noncomputable def e83x2763 : Entry := ⟨((166,1162,-415),(-913,-166,-830),(-830,415,830)),2,4,0⟩
/-- Rotation entry 2764 in the panel certificates modulo 83. -/
noncomputable def e83x2764 : Entry := ⟨((-270,1215,-30),(-1185,-270,-270),(-270,-30,1215)),0,0,1⟩
/-- Rotation entry 2765 in the panel certificates modulo 83. -/
noncomputable def e83x2765 : Entry := ⟨((270,-30,-1215),(-1185,270,-270),(270,1215,30)),0,0,3⟩
/-- Rotation entry 2766 in the panel certificates modulo 83. -/
noncomputable def e83x2766 : Entry := ⟨((225,630,1050),(630,-975,450),(-1050,-450,495)),0,0,7⟩
/-- Rotation entry 2767 in the panel certificates modulo 83. -/
noncomputable def e83x2767 : Entry := ⟨((-630,975,450),(-225,-630,1050),(1050,450,495)),0,0,8⟩
/-- Rotation entry 2768 in the panel certificates modulo 83. -/
noncomputable def e83x2768 : Entry := ⟨((1050,-225,630),(450,-630,-975),(495,1050,-450)),0,0,19⟩
/-- Rotation entry 2769 in the panel certificates modulo 83. -/
noncomputable def e83x2769 : Entry := ⟨((975,-450,-630),(450,-495,1050),(630,1050,225)),0,0,23⟩
/-- Rotation entry 2770 in the panel certificates modulo 83. -/
noncomputable def e83x2770 : Entry := ⟨((-630,1050,-225),(-975,-450,630),(450,495,1050)),0,0,25⟩
/-- Rotation entry 2771 in the panel certificates modulo 83. -/
noncomputable def e83x2771 : Entry := ⟨((-450,1050,495),(-975,-630,450),(630,-225,1050)),0,0,27⟩
/-- Rotation entry 2772 in the panel certificates modulo 83. -/
noncomputable def e83x2772 : Entry := ⟨((30,270,-1215),(1215,-270,-30),(270,1185,270)),0,0,29⟩
/-- Rotation entry 2773 in the panel certificates modulo 83. -/
noncomputable def e83x2773 : Entry := ⟨((-30,1215,-270),(-270,-270,-1185),(-1215,30,270)),0,0,31⟩
/-- Rotation entry 2774 in the panel certificates modulo 83. -/
noncomputable def e83x2774 : Entry := ⟨((1215,270,-30),(30,-270,-1215),(270,-1185,270)),0,0,35⟩
/-- Rotation entry 2775 in the panel certificates modulo 83. -/
noncomputable def e83x2775 : Entry := ⟨((510,945,630),(-945,-30,810),(630,-810,705)),0,0,45⟩
/-- Rotation entry 2776 in the panel certificates modulo 83. -/
noncomputable def e83x2776 : Entry := ⟨((945,810,-30),(510,-630,-945),(-630,705,-810)),0,0,50⟩
/-- Rotation entry 2777 in the panel certificates modulo 83. -/
noncomputable def e83x2777 : Entry := ⟨((-630,810,705),(-945,-30,-810),(510,945,-630)),0,0,51⟩
/-- Rotation entry 2778 in the panel certificates modulo 83. -/
noncomputable def e83x2778 : Entry := ⟨((630,705,-810),(945,-810,30),(-510,-630,-945)),0,0,55⟩
/-- Rotation entry 2779 in the panel certificates modulo 83. -/
noncomputable def e83x2779 : Entry := ⟨((30,810,-945),(-810,-705,-630),(-945,630,510)),0,0,56⟩
/-- Rotation entry 2780 in the panel certificates modulo 83. -/
noncomputable def e83x2780 : Entry := ⟨((705,630,810),(-810,945,-30),(-630,-510,945)),0,0,60⟩
/-- Rotation entry 2781 in the panel certificates modulo 83. -/
noncomputable def e83x2781 : Entry := ⟨((-270,990,705),(-495,570,-990),(1110,495,-270)),0,0,67⟩
/-- Rotation entry 2782 in the panel certificates modulo 83. -/
noncomputable def e83x2782 : Entry := ⟨((990,270,705),(495,-1110,-270),(570,495,-990)),0,0,68⟩
/-- Rotation entry 2783 in the panel certificates modulo 83. -/
noncomputable def e83x2783 : Entry := ⟨((570,990,-495),(990,-705,-270),(495,270,1110)),0,0,70⟩
/-- Rotation entry 2784 in the panel certificates modulo 83. -/
noncomputable def e83x2784 : Entry := ⟨((-705,990,270),(-990,-570,-495),(270,495,-1110)),0,0,75⟩
/-- Rotation entry 2785 in the panel certificates modulo 83. -/
noncomputable def e83x2785 : Entry := ⟨((990,-495,570),(705,270,-990),(270,1110,495)),0,0,79⟩
/-- Rotation entry 2786 in the panel certificates modulo 83. -/
noncomputable def e83x2786 : Entry := ⟨((-270,495,1110),(990,-570,495),(705,990,-270)),0,0,80⟩
/-- Rotation entry 2787 in the panel certificates modulo 83. -/
noncomputable def e83x2787 : Entry := ⟨((495,570,990),(-270,-990,705),(-1110,495,270)),0,0,81⟩
/-- Rotation entry 2788 in the panel certificates modulo 83. -/
noncomputable def e83x2788 : Entry := ⟨((1110,495,270),(495,-570,-990),(270,-990,705)),0,0,84⟩
/-- Rotation entry 2789 in the panel certificates modulo 83. -/
noncomputable def e83x2789 : Entry := ⟨((1045,560,380),(220,380,-1165),(640,-1045,-220)),4,0,10⟩
/-- Rotation entry 2790 in the panel certificates modulo 83. -/
noncomputable def e83x2790 : Entry := ⟨((-220,1165,-380),(-640,220,1045),(-1045,-380,-560)),4,0,12⟩
/-- Rotation entry 2791 in the panel certificates modulo 83. -/
noncomputable def e83x2791 : Entry := ⟨((565,920,620),(-520,-395,1060),(-980,740,-205)),4,0,16⟩
/-- Rotation entry 2792 in the panel certificates modulo 83. -/
noncomputable def e83x2792 : Entry := ⟨((380,220,1165),(-560,-1045,380),(1045,-640,-220)),4,0,28⟩
/-- Rotation entry 2793 in the panel certificates modulo 83. -/
noncomputable def e83x2793 : Entry := ⟨((-640,880,-605),(-880,-35,880),(605,880,640)),4,0,30⟩
/-- Rotation entry 2794 in the panel certificates modulo 83. -/
noncomputable def e83x2794 : Entry := ⟨((355,920,-760),(-1160,80,-445),(280,-835,-880)),4,0,37⟩
/-- Rotation entry 2795 in the panel certificates modulo 83. -/
noncomputable def e83x2795 : Entry := ⟨((1075,620,-100),(-500,725,-880),(380,-800,-875)),4,0,41⟩
/-- Rotation entry 2796 in the panel certificates modulo 83. -/
noncomputable def e83x2796 : Entry := ⟨((1180,-115,380),(-395,-220,1160),(40,1220,245)),4,0,48⟩
/-- Rotation entry 2797 in the panel certificates modulo 83. -/
noncomputable def e83x2797 : Entry := ⟨((-245,1220,-40),(-380,-115,-1180),(-1160,-220,395)),4,0,49⟩
/-- Rotation entry 2798 in the panel certificates modulo 83. -/
noncomputable def e83x2798 : Entry := ⟨((-380,875,800),(-1075,100,-620),(500,880,-725)),4,0,54⟩
/-- Rotation entry 2799 in the panel certificates modulo 83. -/
noncomputable def e83x2799 : Entry := ⟨((1220,40,-245),(-220,-395,-1160),(-115,1180,-380)),4,0,57⟩
/-- Rotation entry 2800 in the panel certificates modulo 83. -/
noncomputable def e83x2800 : Entry := ⟨((875,880,100),(380,-500,1075),(800,-725,-620)),4,0,69⟩
/-- Rotation entry 2801 in the panel certificates modulo 83. -/
noncomputable def e83x2801 : Entry := ⟨((445,1040,-520),(-520,-320,-1085),(-1040,605,320)),4,0,71⟩
/-- Rotation entry 2802 in the panel certificates modulo 83. -/
noncomputable def e83x2802 : Entry := ⟨((-245,1160,380),(-40,-395,1180),(1220,220,115)),4,0,76⟩
/-- Rotation entry 2803 in the panel certificates modulo 83. -/
noncomputable def e83x2803 : Entry := ⟨((558,81,1110),(-1050,450,495),(369,1158,-270)),0,4,9⟩
/-- Rotation entry 2804 in the panel certificates modulo 83. -/
noncomputable def e83x2804 : Entry := ⟨((1050,225,-630),(126,-1218,-225),(-657,126,-1050)),0,4,14⟩
/-- Rotation entry 2805 in the panel certificates modulo 83. -/
noncomputable def e83x2805 : Entry := ⟨((450,975,630),(543,-774,810),(-1026,18,705)),0,4,17⟩
/-- Rotation entry 2806 in the panel certificates modulo 83. -/
noncomputable def e83x2806 : Entry := ⟨((450,1050,-495),(-1158,369,-270),(-81,558,1110)),0,4,21⟩
/-- Rotation entry 2807 in the panel certificates modulo 83. -/
noncomputable def e83x2807 : Entry := ⟨((1215,30,270),(138,-1134,-495),(234,513,-1110)),0,4,34⟩
/-- Rotation entry 2808 in the panel certificates modulo 83. -/
noncomputable def e83x2808 : Entry := ⟨((-270,1185,270),(-753,54,-990),(-954,-378,705)),0,4,36⟩
/-- Rotation entry 2809 in the panel certificates modulo 83. -/
noncomputable def e83x2809 : Entry := ⟨((81,1242,-30),(-810,30,-945),(942,-81,-810)),0,4,40⟩
/-- Rotation entry 2810 in the panel certificates modulo 83. -/
noncomputable def e83x2810 : Entry := ⟨((81,942,-810),(-30,-810,-945),(-1242,81,-30)),0,4,42⟩
/-- Rotation entry 2811 in the panel certificates modulo 83. -/
noncomputable def e83x2811 : Entry := ⟨((369,558,1050),(-1158,-81,450),(270,-1110,495)),0,4,77⟩
/-- Rotation entry 2812 in the panel certificates modulo 83. -/
noncomputable def e83x2812 : Entry := ⟨((523,836,-760),(760,-880,-445),(-836,-277,-880)),4,4,5⟩
/-- Rotation entry 2813 in the panel certificates modulo 83. -/
noncomputable def e83x2813 : Entry := ⟨((565,980,-520),(56,-608,-1085),(1108,-469,320)),4,4,32⟩
/-- Rotation entry 2814 in the panel certificates modulo 83. -/
noncomputable def e83x2814 : Entry := ⟨((830,830,415),(830,-415,-830),(-415,830,-830)),2,0,0⟩
/-- Rotation entry 2815 in the panel certificates modulo 83. -/
noncomputable def e83x2815 : Entry := ⟨((0,0,1245),(996,-747,0),(747,996,0)),0,1,0⟩
/-- Rotation entry 2816 in the panel certificates modulo 83. -/
noncomputable def e83x2816 : Entry := ⟨((630,225,1050),(975,-630,-450),(-450,-1050,495)),0,0,21⟩
/-- Rotation entry 2817 in the panel certificates modulo 83. -/
noncomputable def e83x2817 : Entry := ⟨((-630,225,1050),(450,-1050,495),(975,630,450)),0,0,28⟩
/-- Rotation entry 2818 in the panel certificates modulo 83. -/
noncomputable def e83x2818 : Entry := ⟨((30,810,945),(945,-630,510),(-810,-705,630)),0,0,42⟩
/-- Rotation entry 2819 in the panel certificates modulo 83. -/
noncomputable def e83x2819 : Entry := ⟨((-945,630,510),(30,810,-945),(810,705,630)),0,0,56⟩
/-- Rotation entry 2820 in the panel certificates modulo 83. -/
noncomputable def e83x2820 : Entry := ⟨((-705,630,810),(-810,-945,30),(630,-510,945)),0,0,57⟩
/-- Rotation entry 2821 in the panel certificates modulo 83. -/
noncomputable def e83x2821 : Entry := ⟨((705,270,990),(-990,495,570),(-270,-1110,495)),0,0,76⟩
/-- Rotation entry 2822 in the panel certificates modulo 83. -/
noncomputable def e83x2822 : Entry := ⟨((245,700,1000),(-1000,700,-245),(-700,-755,700)),4,0,36⟩
/-- Rotation entry 2823 in the panel certificates modulo 83. -/
noncomputable def e83x2823 : Entry := ⟨((715,980,-280),(-980,755,140),(280,140,1205)),4,0,77⟩
/-- Rotation entry 2824 in the panel certificates modulo 83. -/
noncomputable def e83x2824 : Entry := ⟨((927,-186,810),(-270,-1215,30),(-786,198,945)),0,4,4⟩
/-- Rotation entry 2825 in the panel certificates modulo 83. -/
noncomputable def e83x2825 : Entry := ⟨((-225,1050,630),(-126,-657,1050),(-1218,-126,-225)),0,4,12⟩
/-- Rotation entry 2826 in the panel certificates modulo 83. -/
noncomputable def e83x2826 : Entry := ⟨((-945,510,-630),(-666,63,1050),(462,1134,225)),0,4,53⟩
/-- Rotation entry 2827 in the panel certificates modulo 83. -/
noncomputable def e83x2827 : Entry := ⟨((-270,-270,1185),(1215,-30,270),(-30,1215,270)),0,0,32⟩
/-- Rotation entry 2828 in the panel certificates modulo 83. -/
noncomputable def e83x2828 : Entry := ⟨((-945,630,-510),(-810,-705,630),(30,810,945)),0,0,42⟩
/-- Rotation entry 2829 in the panel certificates modulo 83. -/
noncomputable def e83x2829 : Entry := ⟨((-510,945,-630),(-630,-810,-705),(-945,30,810)),0,0,54⟩
/-- Rotation entry 2830 in the panel certificates modulo 83. -/
noncomputable def e83x2830 : Entry := ⟨((1060,620,-205),(520,-565,980),(395,-920,-740)),4,0,3⟩
/-- Rotation entry 2831 in the panel certificates modulo 83. -/
noncomputable def e83x2831 : Entry := ⟨((-100,1075,-620),(875,-380,-800),(-880,-500,-725)),4,0,53⟩
/-- Rotation entry 2832 in the panel certificates modulo 83. -/
noncomputable def e83x2832 : Entry := ⟨((1071,-378,510),(630,510,-945),(78,1071,630)),0,4,60⟩
/-- Rotation entry 2833 in the panel certificates modulo 83. -/
noncomputable def e83x2833 : Entry := ⟨((558,-369,1050),(1110,270,-495),(-81,1158,450)),0,4,83⟩
/-- Rotation entry 2834 in the panel certificates modulo 83. -/
noncomputable def e83x2834 : Entry := ⟨((450,630,-975),(-1050,-225,-630),(495,-1050,-450)),0,0,13⟩
/-- Rotation entry 2835 in the panel certificates modulo 83. -/
noncomputable def e83x2835 : Entry := ⟨((-30,270,1215),(270,-1185,270),(1215,270,-30)),0,0,35⟩
/-- Rotation entry 2836 in the panel certificates modulo 83. -/
noncomputable def e83x2836 : Entry := ⟨((220,380,-1165),(-1045,-560,-380),(-640,1045,220)),4,0,10⟩
/-- Rotation entry 2837 in the panel certificates modulo 83. -/
noncomputable def e83x2837 : Entry := ⟨((-740,980,-205),(-395,-520,-1060),(-920,-565,620)),4,0,23⟩
/-- Rotation entry 2838 in the panel certificates modulo 83. -/
noncomputable def e83x2838 : Entry := ⟨((-880,880,-35),(640,605,-880),(605,640,880)),4,0,33⟩
/-- Rotation entry 2839 in the panel certificates modulo 83. -/
noncomputable def e83x2839 : Entry := ⟨((220,1160,395),(1220,-245,40),(-115,-380,1180)),4,0,40⟩
/-- Rotation entry 2840 in the panel certificates modulo 83. -/
noncomputable def e83x2840 : Entry := ⟨((-500,725,-880),(-380,800,875),(1075,620,-100)),4,0,41⟩
/-- Rotation entry 2841 in the panel certificates modulo 83. -/
noncomputable def e83x2841 : Entry := ⟨((880,875,-100),(-500,380,-1075),(-725,800,620)),4,0,62⟩
/-- Rotation entry 2842 in the panel certificates modulo 83. -/
noncomputable def e83x2842 : Entry := ⟨((1075,500,380),(620,-725,-800),(-100,880,-875)),4,0,79⟩
/-- Rotation entry 2843 in the panel certificates modulo 83. -/
noncomputable def e83x2843 : Entry := ⟨((980,715,280),(755,-980,-140),(140,280,-1205)),4,0,82⟩
/-- Rotation entry 2844 in the panel certificates modulo 83. -/
noncomputable def e83x2844 : Entry := ⟨((-126,1218,225),(657,-126,1050),(-1050,-225,630)),0,4,14⟩
/-- Rotation entry 2845 in the panel certificates modulo 83. -/
noncomputable def e83x2845 : Entry := ⟨((1089,198,-570),(402,639,990),(-450,1050,-495)),0,4,28⟩
/-- Rotation entry 2846 in the panel certificates modulo 83. -/
noncomputable def e83x2846 : Entry := ⟨((630,510,-945),(-78,-1071,-630),(1071,-378,510)),0,4,60⟩
/-- Rotation entry 2847 in the panel certificates modulo 83. -/
noncomputable def e83x2847 : Entry := ⟨((630,450,975),(1050,-495,-450),(225,1050,-630)),0,0,6⟩
/-- Rotation entry 2848 in the panel certificates modulo 83. -/
noncomputable def e83x2848 : Entry := ⟨((225,630,-1050),(1050,450,495),(-630,975,450)),0,0,8⟩
/-- Rotation entry 2849 in the panel certificates modulo 83. -/
noncomputable def e83x2849 : Entry := ⟨((-495,450,1050),(1050,630,225),(-450,975,-630)),0,0,15⟩
/-- Rotation entry 2850 in the panel certificates modulo 83. -/
noncomputable def e83x2850 : Entry := ⟨((-570,990,-495),(495,-270,-1110),(-990,-705,-270)),0,0,71⟩
/-- Rotation entry 2851 in the panel certificates modulo 83. -/
noncomputable def e83x2851 : Entry := ⟨((-700,700,-755),(-245,-1000,-700),(1000,245,-700)),4,0,34⟩
/-- Rotation entry 2852 in the panel certificates modulo 83. -/
noncomputable def e83x2852 : Entry := ⟨((-500,725,-880),(1075,620,-100),(-380,800,875)),4,0,41⟩
/-- Rotation entry 2853 in the panel certificates modulo 83. -/
noncomputable def e83x2853 : Entry := ⟨((980,280,715),(140,-1205,280),(-755,140,980)),4,0,67⟩
/-- Rotation entry 2854 in the panel certificates modulo 83. -/
noncomputable def e83x2854 : Entry := ⟨((715,980,-280),(280,140,1205),(-980,755,140)),4,0,77⟩
/-- Rotation entry 2855 in the panel certificates modulo 83. -/
noncomputable def e83x2855 : Entry := ⟨((990,639,-402),(495,-1050,-450),(-570,198,-1089)),0,6,13⟩
/-- Rotation entry 2856 in the panel certificates modulo 83. -/
noncomputable def e83x2856 : Entry := ⟨((-495,1050,-450),(-1110,-558,-81),(270,-369,-1158)),0,6,14⟩
/-- Rotation entry 2857 in the panel certificates modulo 83. -/
noncomputable def e83x2857 : Entry := ⟨((495,450,-1050),(990,402,639),(-570,1089,198)),0,6,17⟩
/-- Rotation entry 2858 in the panel certificates modulo 83. -/
noncomputable def e83x2858 : Entry := ⟨((270,369,1158),(-495,-1050,450),(-1110,558,81)),0,6,19⟩
/-- Rotation entry 2859 in the panel certificates modulo 83. -/
noncomputable def e83x2859 : Entry := ⟨((270,270,-1185),(990,-753,54),(705,954,378)),0,6,32⟩
/-- Rotation entry 2860 in the panel certificates modulo 83. -/
noncomputable def e83x2860 : Entry := ⟨((-270,1185,270),(-990,-54,-753),(705,378,-954)),0,6,36⟩
/-- Rotation entry 2861 in the panel certificates modulo 83. -/
noncomputable def e83x2861 : Entry := ⟨((-975,774,18),(-630,-810,705),(-450,-543,-1026)),0,6,44⟩
/-- Rotation entry 2862 in the panel certificates modulo 83. -/
noncomputable def e83x2862 : Entry := ⟨((705,630,810),(-990,159,738),(-270,1062,-591)),0,6,60⟩
/-- Rotation entry 2863 in the panel certificates modulo 83. -/
noncomputable def e83x2863 : Entry := ⟨((1050,639,198),(450,-402,-1089),(495,-990,570)),0,6,83⟩
/-- Rotation entry 2864 in the panel certificates modulo 83. -/
noncomputable def e83x2864 : Entry := ⟨((-80,1220,-235),(-445,-248,-1136),(-1160,11,452)),4,6,9⟩
/-- Rotation entry 2865 in the panel certificates modulo 83. -/
noncomputable def e83x2865 : Entry := ⟨((640,704,803),(1045,-220,-640),(220,-1003,704)),4,6,26⟩
/-- Rotation entry 2866 in the panel certificates modulo 83. -/
noncomputable def e83x2866 : Entry := ⟨((-830,830,-415),(-166,415,1162),(913,830,-166)),4,2,0⟩
/-- Rotation entry 2867 in the panel certificates modulo 83. -/
noncomputable def e83x2867 : Entry := ⟨((-270,705,-990),(1110,-270,-495),(495,990,570)),0,0,63⟩
/-- Rotation entry 2868 in the panel certificates modulo 83. -/
noncomputable def e83x2868 : Entry := ⟨((380,1075,-500),(-875,-100,-880),(-800,620,725)),4,0,64⟩
/-- Rotation entry 2869 in the panel certificates modulo 83. -/
noncomputable def e83x2869 : Entry := ⟨((-605,320,1040),(-1040,-520,-445),(-320,1085,-520)),4,0,74⟩
/-- Rotation entry 2870 in the panel certificates modulo 83. -/
noncomputable def e83x2870 : Entry := ⟨((495,-138,1134),(-1110,234,513),(270,1215,30)),0,6,3⟩
/-- Rotation entry 2871 in the panel certificates modulo 83. -/
noncomputable def e83x2871 : Entry := ⟨((630,975,-450),(-705,-18,-1026),(810,-774,-543)),0,6,10⟩
/-- Rotation entry 2872 in the panel certificates modulo 83. -/
noncomputable def e83x2872 : Entry := ⟨((450,1137,234),(975,-234,-738),(630,-450,975)),0,6,12⟩
/-- Rotation entry 2873 in the panel certificates modulo 83. -/
noncomputable def e83x2873 : Entry := ⟨((-945,198,786),(810,186,927),(30,1215,-270)),0,6,34⟩
/-- Rotation entry 2874 in the panel certificates modulo 83. -/
noncomputable def e83x2874 : Entry := ⟨((-630,945,-510),(-1050,-666,63),(-225,462,1134)),0,6,37⟩
/-- Rotation entry 2875 in the panel certificates modulo 83. -/
noncomputable def e83x2875 : Entry := ⟨((945,510,-630),(630,-1071,78),(510,378,1071)),0,6,52⟩
/-- Rotation entry 2876 in the panel certificates modulo 83. -/
noncomputable def e83x2876 : Entry := ⟨((-705,270,990),(-810,591,-738),(630,1062,159)),0,6,77⟩
/-- Rotation entry 2877 in the panel certificates modulo 83. -/
noncomputable def e83x2877 : Entry := ⟨((280,1160,-355),(1205,-308,-56),(140,331,1192)),4,6,17⟩
/-- Rotation entry 2878 in the panel certificates modulo 83. -/
noncomputable def e83x2878 : Entry := ⟨((450,-495,1050),(975,-450,-630),(630,1050,225)),0,0,23⟩
/-- Rotation entry 2879 in the panel certificates modulo 83. -/
noncomputable def e83x2879 : Entry := ⟨((-640,220,1045),(-220,1165,-380),(1045,380,560)),4,0,12⟩
/-- Rotation entry 2880 in the panel certificates modulo 83. -/
noncomputable def e83x2880 : Entry := ⟨((280,-355,1160),(-835,-920,-80),(-880,760,445)),4,0,14⟩
/-- Rotation entry 2881 in the panel certificates modulo 83. -/
noncomputable def e83x2881 : Entry := ⟨((-380,800,875),(-500,725,-880),(-1075,-620,100)),4,0,41⟩
/-- Rotation entry 2882 in the panel certificates modulo 83. -/
noncomputable def e83x2882 : Entry := ⟨((-495,1134,138),(-270,30,-1215),(1110,513,-234)),0,6,4⟩
/-- Rotation entry 2883 in the panel certificates modulo 83. -/
noncomputable def e83x2883 : Entry := ⟨((1110,-81,558),(495,-450,-1050),(270,1158,-369)),0,6,15⟩
/-- Rotation entry 2884 in the panel certificates modulo 83. -/
noncomputable def e83x2884 : Entry := ⟨((990,402,639),(495,450,-1050),(570,-1089,-198)),0,6,17⟩
/-- Rotation entry 2885 in the panel certificates modulo 83. -/
noncomputable def e83x2885 : Entry := ⟨((-270,1062,-591),(-705,-630,-810),(-990,159,738)),0,6,60⟩
/-- Rotation entry 2886 in the panel certificates modulo 83. -/
noncomputable def e83x2886 : Entry := ⟨((245,1000,700),(-380,-616,1013),(1160,-413,184)),4,6,34⟩
/-- Rotation entry 2887 in the panel certificates modulo 83. -/
noncomputable def e83x2887 : Entry := ⟨((-880,280,835),(-100,1141,-488),(875,412,784)),4,6,55⟩
/-- Rotation entry 2888 in the panel certificates modulo 83. -/
noncomputable def e83x2888 : Entry := ⟨((395,40,1180),(1060,536,-373),(-520,1123,136)),4,6,66⟩
/-- Rotation entry 2889 in the panel certificates modulo 83. -/
noncomputable def e83x2889 : Entry := ⟨((0,1245,0),(747,0,996),(-996,0,747)),0,2,0⟩
/-- Rotation entry 2890 in the panel certificates modulo 83. -/
noncomputable def e83x2890 : Entry := ⟨((0,747,996),(0,996,-747),(1245,0,0)),0,5,0⟩
/-- Rotation entry 2891 in the panel certificates modulo 83. -/
noncomputable def e83x2891 : Entry := ⟨((-270,1215,30),(-270,-30,-1215),(-1185,-270,270)),0,0,2⟩
/-- Rotation entry 2892 in the panel certificates modulo 83. -/
noncomputable def e83x2892 : Entry := ⟨((-225,1050,-630),(1050,495,450),(-630,450,975)),0,0,11⟩
/-- Rotation entry 2893 in the panel certificates modulo 83. -/
noncomputable def e83x2893 : Entry := ⟨((630,1050,-225),(450,-495,-1050),(-975,450,-630)),0,0,24⟩
/-- Rotation entry 2894 in the panel certificates modulo 83. -/
noncomputable def e83x2894 : Entry := ⟨((-810,-30,945),(630,-945,510),(-705,-810,-630)),0,0,37⟩
/-- Rotation entry 2895 in the panel certificates modulo 83. -/
noncomputable def e83x2895 : Entry := ⟨((-510,-630,945),(945,-810,-30),(630,705,810)),0,0,41⟩
/-- Rotation entry 2896 in the panel certificates modulo 83. -/
noncomputable def e83x2896 : Entry := ⟨((-630,810,-705),(945,30,-810),(510,945,630)),0,0,45⟩
/-- Rotation entry 2897 in the panel certificates modulo 83. -/
noncomputable def e83x2897 : Entry := ⟨((-30,945,810),(810,630,-705),(945,-510,630)),0,0,53⟩
/-- Rotation entry 2898 in the panel certificates modulo 83. -/
noncomputable def e83x2898 : Entry := ⟨((-630,-510,945),(-705,-630,-810),(-810,945,-30)),0,0,60⟩
/-- Rotation entry 2899 in the panel certificates modulo 83. -/
noncomputable def e83x2899 : Entry := ⟨((-990,270,705),(-495,-1110,-270),(570,-495,990)),0,0,61⟩
/-- Rotation entry 2900 in the panel certificates modulo 83. -/
noncomputable def e83x2900 : Entry := ⟨((-990,570,495),(-270,495,-1110),(705,990,270)),0,0,78⟩
/-- Rotation entry 2901 in the panel certificates modulo 83. -/
noncomputable def e83x2901 : Entry := ⟨((-520,980,-565),(-395,-740,-920),(-1060,-205,620)),1,0,3⟩
/-- Rotation entry 2902 in the panel certificates modulo 83. -/
noncomputable def e83x2902 : Entry := ⟨((-920,-80,835),(760,445,880),(-355,1160,-280)),1,0,10⟩
/-- Rotation entry 2903 in the panel certificates modulo 83. -/
noncomputable def e83x2903 : Entry := ⟨((-920,835,-80),(355,280,-1160),(760,880,445)),1,0,12⟩
/-- Rotation entry 2904 in the panel certificates modulo 83. -/
noncomputable def e83x2904 : Entry := ⟨((-565,920,620),(-520,395,-1060),(980,740,-205)),1,0,17⟩
/-- Rotation entry 2905 in the panel certificates modulo 83. -/
noncomputable def e83x2905 : Entry := ⟨((-835,920,80),(-880,-760,-445),(-280,-355,1160)),1,0,19⟩
/-- Rotation entry 2906 in the panel certificates modulo 83. -/
noncomputable def e83x2906 : Entry := ⟨((-620,1060,205),(565,520,-980),(-920,-395,-740)),1,0,30⟩
/-- Rotation entry 2907 in the panel certificates modulo 83. -/
noncomputable def e83x2907 : Entry := ⟨((740,920,395),(980,-565,-520),(-205,620,-1060)),1,0,34⟩
/-- Rotation entry 2908 in the panel certificates modulo 83. -/
noncomputable def e83x2908 : Entry := ⟨((-760,920,-355),(-880,-835,-280),(-445,80,1160)),1,0,44⟩
/-- Rotation entry 2909 in the panel certificates modulo 83. -/
noncomputable def e83x2909 : Entry := ⟨((-1075,620,-100),(-380,-800,-875),(500,725,-880)),1,0,48⟩
/-- Rotation entry 2910 in the panel certificates modulo 83. -/
noncomputable def e83x2910 : Entry := ⟨((875,380,800),(-100,-1075,620),(-880,500,725)),1,0,52⟩
/-- Rotation entry 2911 in the panel certificates modulo 83. -/
noncomputable def e83x2911 : Entry := ⟨((755,140,980),(-140,-1205,280),(-980,280,715)),1,0,62⟩
/-- Rotation entry 2912 in the panel certificates modulo 83. -/
noncomputable def e83x2912 : Entry := ⟨((-395,40,1180),(220,-1220,115),(-1160,-245,-380)),1,0,63⟩
/-- Rotation entry 2913 in the panel certificates modulo 83. -/
noncomputable def e83x2913 : Entry := ⟨((-115,1220,-220),(-380,-245,-1160),(-1180,-40,395)),1,0,64⟩
/-- Rotation entry 2914 in the panel certificates modulo 83. -/
noncomputable def e83x2914 : Entry := ⟨((-1075,500,380),(-100,-880,875),(620,725,800)),1,0,74⟩
/-- Rotation entry 2915 in the panel certificates modulo 83. -/
noncomputable def e83x2915 : Entry := ⟨((245,1160,380),(-40,395,-1180),(1220,-220,-115)),1,0,77⟩
/-- Rotation entry 2916 in the panel certificates modulo 83. -/
noncomputable def e83x2916 : Entry := ⟨((-700,1000,245),(-700,-245,-1000),(755,700,-700)),3,0,3⟩
/-- Rotation entry 2917 in the panel certificates modulo 83. -/
noncomputable def e83x2917 : Entry := ⟨((340,-205,1180),(1195,140,-320),(-80,1220,235)),3,0,10⟩
/-- Rotation entry 2918 in the panel certificates modulo 83. -/
noncomputable def e83x2918 : Entry := ⟨((-980,740,205),(-520,-395,-1060),(565,920,-620)),3,0,15⟩
/-- Rotation entry 2919 in the panel certificates modulo 83. -/
noncomputable def e83x2919 : Entry := ⟨((395,1060,-520),(740,205,980),(-920,620,565)),3,0,22⟩
/-- Rotation entry 2920 in the panel certificates modulo 83. -/
noncomputable def e83x2920 : Entry := ⟨((640,605,880),(880,-880,-35),(-605,-640,880)),3,0,34⟩
/-- Rotation entry 2921 in the panel certificates modulo 83. -/
noncomputable def e83x2921 : Entry := ⟨((-565,520,980),(920,-395,740),(620,1060,-205)),3,0,36⟩
/-- Rotation entry 2922 in the panel certificates modulo 83. -/
noncomputable def e83x2922 : Entry := ⟨((-100,1075,620),(-875,380,-800),(-880,-500,725)),3,0,43⟩
/-- Rotation entry 2923 in the panel certificates modulo 83. -/
noncomputable def e83x2923 : Entry := ⟨((500,880,725),(380,-875,800),(-1075,100,620)),3,0,44⟩
/-- Rotation entry 2924 in the panel certificates modulo 83. -/
noncomputable def e83x2924 : Entry := ⟨((-1220,140,205),(-235,-320,-1180),(80,1195,-340)),3,0,48⟩
/-- Rotation entry 2925 in the panel certificates modulo 83. -/
noncomputable def e83x2925 : Entry := ⟨((115,1220,220),(-380,245,-1160),(1180,-40,-395)),3,0,71⟩
/-- Rotation entry 2926 in the panel certificates modulo 83. -/
noncomputable def e83x2926 : Entry := ⟨((-980,-280,715),(-755,140,-980),(-140,1205,280)),3,0,84⟩
/-- Rotation entry 2927 in the panel certificates modulo 83. -/
noncomputable def e83x2927 : Entry := ⟨((-1050,-495,450),(639,-990,402),(198,570,1089)),0,2,12⟩
/-- Rotation entry 2928 in the panel certificates modulo 83. -/
noncomputable def e83x2928 : Entry := ⟨((-666,945,462),(-1050,-630,-225),(63,-510,1134)),0,2,15⟩
/-- Rotation entry 2929 in the panel certificates modulo 83. -/
noncomputable def e83x2929 : Entry := ⟨((63,510,1134),(-666,-945,462),(1050,-630,225)),0,2,17⟩
/-- Rotation entry 2930 in the panel certificates modulo 83. -/
noncomputable def e83x2930 : Entry := ⟨((1026,705,18),(-543,810,-774),(-450,630,975)),0,2,19⟩
/-- Rotation entry 2931 in the panel certificates modulo 83. -/
noncomputable def e83x2931 : Entry := ⟨((-18,705,1026),(-774,-810,543),(-975,630,-450)),0,2,22⟩
/-- Rotation entry 2932 in the panel certificates modulo 83. -/
noncomputable def e83x2932 : Entry := ⟨((-513,1110,-234),(-30,-270,-1215),(1134,495,-138)),0,2,30⟩
/-- Rotation entry 2933 in the panel certificates modulo 83. -/
noncomputable def e83x2933 : Entry := ⟨((513,1110,234),(1134,-495,-138),(-30,270,-1215)),0,2,36⟩
/-- Rotation entry 2934 in the panel certificates modulo 83. -/
noncomputable def e83x2934 : Entry := ⟨((945,630,510),(462,225,-1134),(-666,1050,-63)),0,2,49⟩
/-- Rotation entry 2935 in the panel certificates modulo 83. -/
noncomputable def e83x2935 : Entry := ⟨((-543,450,1026),(-774,-975,18),(-810,630,-705)),0,2,52⟩
/-- Rotation entry 2936 in the panel certificates modulo 83. -/
noncomputable def e83x2936 : Entry := ⟨((513,30,1134),(-234,-1215,138),(1110,-270,-495)),0,2,63⟩
/-- Rotation entry 2937 in the panel certificates modulo 83. -/
noncomputable def e83x2937 : Entry := ⟨((-990,705,-270),(738,810,-591),(159,630,1062)),0,2,64⟩
/-- Rotation entry 2938 in the panel certificates modulo 83. -/
noncomputable def e83x2938 : Entry := ⟨((-270,-705,990),(1062,-630,-159),(591,810,738)),0,2,66⟩
/-- Rotation entry 2939 in the panel certificates modulo 83. -/
noncomputable def e83x2939 : Entry := ⟨((705,-270,990),(378,1185,54),(-954,270,753)),0,2,74⟩
/-- Rotation entry 2940 in the panel certificates modulo 83. -/
noncomputable def e83x2940 : Entry := ⟨((-378,1185,-54),(954,270,-753),(-705,-270,-990)),0,2,76⟩
/-- Rotation entry 2941 in the panel certificates modulo 83. -/
noncomputable def e83x2941 : Entry := ⟨((-639,1050,198),(-402,-450,1089),(-990,-495,-570)),0,2,77⟩
/-- Rotation entry 2942 in the panel certificates modulo 83. -/
noncomputable def e83x2942 : Entry := ⟨((630,-450,975),(810,-543,-774),(705,1026,18)),0,5,12⟩
/-- Rotation entry 2943 in the panel certificates modulo 83. -/
noncomputable def e83x2943 : Entry := ⟨((-495,-450,1050),(-1110,-81,-558),(-270,1158,369)),0,5,17⟩
/-- Rotation entry 2944 in the panel certificates modulo 83. -/
noncomputable def e83x2944 : Entry := ⟨((495,1050,-450),(-570,-198,-1089),(-990,639,402)),0,5,19⟩
/-- Rotation entry 2945 in the panel certificates modulo 83. -/
noncomputable def e83x2945 : Entry := ⟨((945,462,666),(630,225,-1050),(-510,1134,-63)),0,5,22⟩
/-- Rotation entry 2946 in the panel certificates modulo 83. -/
noncomputable def e83x2946 : Entry := ⟨((30,-270,1215),(-945,786,198),(810,927,186)),0,5,36⟩
/-- Rotation entry 2947 in the panel certificates modulo 83. -/
noncomputable def e83x2947 : Entry := ⟨((630,1071,78),(945,-510,-630),(510,-378,1071)),0,5,43⟩
/-- Rotation entry 2948 in the panel certificates modulo 83. -/
noncomputable def e83x2948 : Entry := ⟨((30,-810,945),(-1215,186,198),(270,927,786)),0,5,49⟩
/-- Rotation entry 2949 in the panel certificates modulo 83. -/
noncomputable def e83x2949 : Entry := ⟨((30,945,810),(270,786,-927),(-1215,198,-186)),0,5,52⟩
/-- Rotation entry 2950 in the panel certificates modulo 83. -/
noncomputable def e83x2950 : Entry := ⟨((-450,1089,402),(-1050,-198,-639),(-495,-570,990)),0,5,62⟩
/-- Rotation entry 2951 in the panel certificates modulo 83. -/
noncomputable def e83x2951 : Entry := ⟨((-1050,639,-198),(-495,-990,-570),(-450,-402,1089)),0,5,63⟩
/-- Rotation entry 2952 in the panel certificates modulo 83. -/
noncomputable def e83x2952 : Entry := ⟨((1050,558,369),(495,-1110,270),(-450,81,1158)),0,5,69⟩
/-- Rotation entry 2953 in the panel certificates modulo 83. -/
noncomputable def e83x2953 : Entry := ⟨((705,-270,990),(-630,-1062,159),(-810,591,738)),0,5,74⟩
/-- Rotation entry 2954 in the panel certificates modulo 83. -/
noncomputable def e83x2954 : Entry := ⟨((270,1110,-495),(30,-513,-1134),(1215,-234,138)),0,5,76⟩
/-- Rotation entry 2955 in the panel certificates modulo 83. -/
noncomputable def e83x2955 : Entry := ⟨((-270,1110,-495),(-1215,-234,138),(30,513,1134)),0,5,77⟩
/-- Rotation entry 2956 in the panel certificates modulo 83. -/
noncomputable def e83x2956 : Entry := ⟨((-157,920,824),(424,-740,907),(1160,395,-220)),1,2,43⟩
/-- Rotation entry 2957 in the panel certificates modulo 83. -/
noncomputable def e83x2957 : Entry := ⟨((-380,-560,1045),(800,-931,-208),(875,608,644)),1,5,15⟩
/-- Rotation entry 2958 in the panel certificates modulo 83. -/
noncomputable def e83x2958 : Entry := ⟨((-208,1060,-619),(445,-520,-1040),(1144,395,292)),3,2,69⟩
/-- Rotation entry 2959 in the panel certificates modulo 83. -/
noncomputable def e83x2959 : Entry := ⟨((1160,-245,380),(413,1000,-616),(-184,700,1013)),3,2,83⟩
/-- Rotation entry 2960 in the panel certificates modulo 83. -/
noncomputable def e83x2960 : Entry := ⟨((280,611,1048),(-980,-520,565),(715,-952,364)),3,5,30⟩
/-- Rotation entry 2961 in the panel certificates modulo 83. -/
noncomputable def e83x2961 : Entry := ⟨((-395,-40,1180),(520,-1123,136),(1060,536,373)),3,5,83⟩
/-- Rotation entry 2962 in the panel certificates modulo 83. -/
noncomputable def e83x2962 : Entry := ⟨((913,830,-166),(-166,415,1162),(-830,830,-415)),4,2,0⟩
/-- Rotation entry 2963 in the panel certificates modulo 83. -/
noncomputable def e83x2963 : Entry := ⟨((-415,-830,830),(-830,-415,-830),(830,-830,-415)),3,0,0⟩
/-- Rotation entry 2964 in the panel certificates modulo 83. -/
noncomputable def e83x2964 : Entry := ⟨((-415,-830,-830),(-830,-415,830),(-830,830,-415)),4,0,0⟩
/-- Rotation entry 2965 in the panel certificates modulo 83. -/
noncomputable def e83x2965 : Entry := ⟨((0,-996,-747),(1245,0,0),(0,-747,996)),0,6,0⟩
/-- Rotation entry 2966 in the panel certificates modulo 83. -/
noncomputable def e83x2966 : Entry := ⟨((495,-1050,450),(-1050,-225,630),(-450,-630,-975)),0,0,14⟩
/-- Rotation entry 2967 in the panel certificates modulo 83. -/
noncomputable def e83x2967 : Entry := ⟨((450,-630,975),(-1050,225,630),(-495,-1050,-450)),0,0,20⟩
/-- Rotation entry 2968 in the panel certificates modulo 83. -/
noncomputable def e83x2968 : Entry := ⟨((-450,-1050,-495),(-975,630,-450),(-630,-225,1050)),0,0,22⟩
/-- Rotation entry 2969 in the panel certificates modulo 83. -/
noncomputable def e83x2969 : Entry := ⟨((270,-1185,-270),(-30,270,-1215),(1215,270,30)),0,0,36⟩
/-- Rotation entry 2970 in the panel certificates modulo 83. -/
noncomputable def e83x2970 : Entry := ⟨((510,-945,-630),(945,-30,810),(-630,-810,705)),0,0,44⟩
/-- Rotation entry 2971 in the panel certificates modulo 83. -/
noncomputable def e83x2971 : Entry := ⟨((-945,-810,-30),(-510,630,-945),(-630,705,810)),0,0,48⟩
/-- Rotation entry 2972 in the panel certificates modulo 83. -/
noncomputable def e83x2972 : Entry := ⟨((810,-705,-630),(30,-810,945),(-945,-630,-510)),0,0,49⟩
/-- Rotation entry 2973 in the panel certificates modulo 83. -/
noncomputable def e83x2973 : Entry := ⟨((510,-630,-945),(945,810,-30),(630,-705,810)),0,0,50⟩
/-- Rotation entry 2974 in the panel certificates modulo 83. -/
noncomputable def e83x2974 : Entry := ⟨((-705,-630,-810),(-630,-510,945),(810,-945,30)),0,0,60⟩
/-- Rotation entry 2975 in the panel certificates modulo 83. -/
noncomputable def e83x2975 : Entry := ⟨((990,-705,270),(495,270,-1110),(-570,-990,-495)),0,0,64⟩
/-- Rotation entry 2976 in the panel certificates modulo 83. -/
noncomputable def e83x2976 : Entry := ⟨((-570,-495,-990),(-990,-270,705),(-495,1110,-270)),0,0,69⟩
/-- Rotation entry 2977 in the panel certificates modulo 83. -/
noncomputable def e83x2977 : Entry := ⟨((990,-705,-270),(570,990,-495),(-495,-270,-1110)),0,0,70⟩
/-- Rotation entry 2978 in the panel certificates modulo 83. -/
noncomputable def e83x2978 : Entry := ⟨((270,-1110,-495),(990,495,-570),(705,-270,990)),0,0,74⟩
/-- Rotation entry 2979 in the panel certificates modulo 83. -/
noncomputable def e83x2979 : Entry := ⟨((-270,-990,705),(495,570,990),(1110,-495,-270)),0,0,81⟩
/-- Rotation entry 2980 in the panel certificates modulo 83. -/
noncomputable def e83x2980 : Entry := ⟨((-495,-990,570),(-1110,270,-495),(270,-705,-990)),0,0,82⟩
/-- Rotation entry 2981 in the panel certificates modulo 83. -/
noncomputable def e83x2981 : Entry := ⟨((495,-570,-990),(1110,495,270),(-270,990,-705)),0,0,84⟩
/-- Rotation entry 2982 in the panel certificates modulo 83. -/
noncomputable def e83x2982 : Entry := ⟨((-1060,205,-620),(520,980,-565),(395,-740,-920)),4,0,2⟩
/-- Rotation entry 2983 in the panel certificates modulo 83. -/
noncomputable def e83x2983 : Entry := ⟨((700,-1000,245),(700,245,-1000),(755,700,700)),4,0,4⟩
/-- Rotation entry 2984 in the panel certificates modulo 83. -/
noncomputable def e83x2984 : Entry := ⟨((80,-1220,235),(340,-205,-1180),(1195,140,320)),4,0,9⟩
/-- Rotation entry 2985 in the panel certificates modulo 83. -/
noncomputable def e83x2985 : Entry := ⟨((-520,-395,1060),(565,920,620),(980,-740,205)),4,0,16⟩
/-- Rotation entry 2986 in the panel certificates modulo 83. -/
noncomputable def e83x2986 : Entry := ⟨((-620,-205,-1060),(-920,740,395),(565,980,-520)),4,0,32⟩
/-- Rotation entry 2987 in the panel certificates modulo 83. -/
noncomputable def e83x2987 : Entry := ⟨((-445,-1160,-80),(-760,355,-920),(-880,280,835)),4,0,55⟩
/-- Rotation entry 2988 in the panel certificates modulo 83. -/
noncomputable def e83x2988 : Entry := ⟨((140,-1205,280),(980,280,715),(755,-140,-980)),4,0,67⟩
/-- Rotation entry 2989 in the panel certificates modulo 83. -/
noncomputable def e83x2989 : Entry := ⟨((-520,-320,-1085),(445,1040,-520),(1040,-605,-320)),4,0,71⟩
/-- Rotation entry 2990 in the panel certificates modulo 83. -/
noncomputable def e83x2990 : Entry := ⟨((-1050,-495,-450),(369,270,-1158),(558,-1110,-81)),0,2,11⟩
/-- Rotation entry 2991 in the panel certificates modulo 83. -/
noncomputable def e83x2991 : Entry := ⟨((954,-705,-378),(270,-270,1185),(-753,-990,-54)),0,2,33⟩
/-- Rotation entry 2992 in the panel certificates modulo 83. -/
noncomputable def e83x2992 : Entry := ⟨((-543,-450,1026),(774,-975,-18),(-810,-630,-705)),0,2,43⟩
/-- Rotation entry 2993 in the panel certificates modulo 83. -/
noncomputable def e83x2993 : Entry := ⟨((639,-1050,-198),(990,495,570),(-402,-450,1089)),0,2,77⟩
/-- Rotation entry 2994 in the panel certificates modulo 83. -/
noncomputable def e83x2994 : Entry := ⟨((-1110,-270,495),(-513,30,-1134),(234,-1215,-138)),0,2,83⟩
/-- Rotation entry 2995 in the panel certificates modulo 83. -/
noncomputable def e83x2995 : Entry := ⟨((225,-1050,630),(1218,126,-225),(-126,-657,-1050)),0,4,11⟩
/-- Rotation entry 2996 in the panel certificates modulo 83. -/
noncomputable def e83x2996 : Entry := ⟨((-1215,-30,270),(234,513,1110),(138,-1134,495)),0,4,33⟩
/-- Rotation entry 2997 in the panel certificates modulo 83. -/
noncomputable def e83x2997 : Entry := ⟨((927,-786,-270),(-186,198,-1215),(-810,-945,-30)),0,4,39⟩
/-- Rotation entry 2998 in the panel certificates modulo 83. -/
noncomputable def e83x2998 : Entry := ⟨((-666,63,-1050),(462,1134,-225),(-945,510,630)),0,4,43⟩
/-- Rotation entry 2999 in the panel certificates modulo 83. -/
noncomputable def e83x2999 : Entry := ⟨((-726,-882,-495),(207,-726,990),(-990,495,570)),0,4,76⟩
/-- Rotation entry 3000 in the panel certificates modulo 83. -/
noncomputable def e83x3000 : Entry := ⟨((-369,-558,-1050),(-270,1110,-495),(-1158,-81,450)),0,4,77⟩
/-- Rotation entry 3001 in the panel certificates modulo 83. -/
noncomputable def e83x3001 : Entry := ⟨((1123,-520,-136),(40,395,-1180),(-536,-1060,-373)),4,2,76⟩
/-- Rotation entry 3002 in the panel certificates modulo 83. -/
noncomputable def e83x3002 : Entry := ⟨((1215,-270,-30),(30,270,-1215),(-270,-1185,-270)),0,0,29⟩
/-- Rotation entry 3003 in the panel certificates modulo 83. -/
noncomputable def e83x3003 : Entry := ⟨((705,-810,630),(810,-30,-945),(-630,-945,-510)),0,0,58⟩
/-- Rotation entry 3004 in the panel certificates modulo 83. -/
noncomputable def e83x3004 : Entry := ⟨((980,-740,205),(-520,-395,1060),(-565,-920,-620)),4,0,16⟩
/-- Rotation entry 3005 in the panel certificates modulo 83. -/
noncomputable def e83x3005 : Entry := ⟨((-1180,235,-320),(205,1220,140),(340,80,-1195)),4,0,43⟩
/-- Rotation entry 3006 in the panel certificates modulo 83. -/
noncomputable def e83x3006 : Entry := ⟨((-880,-725,-500),(-875,800,380),(-100,-620,1075)),4,0,47⟩
/-- Rotation entry 3007 in the panel certificates modulo 83. -/
noncomputable def e83x3007 : Entry := ⟨((280,-880,-835),(355,-760,920),(-1160,-445,80)),4,0,60⟩
/-- Rotation entry 3008 in the panel certificates modulo 83. -/
noncomputable def e83x3008 : Entry := ⟨((-1185,270,270),(-54,-990,753),(-378,-705,-954)),0,2,4⟩
/-- Rotation entry 3009 in the panel certificates modulo 83. -/
noncomputable def e83x3009 : Entry := ⟨((30,-945,-810),(81,810,-942),(-1242,30,-81)),0,2,53⟩
/-- Rotation entry 3010 in the panel certificates modulo 83. -/
noncomputable def e83x3010 : Entry := ⟨((159,-990,-738),(1062,-270,591),(630,705,-810)),0,2,55⟩
/-- Rotation entry 3011 in the panel certificates modulo 83. -/
noncomputable def e83x3011 : Entry := ⟨((-513,30,-1134),(1110,270,-495),(-234,1215,138)),0,2,83⟩
/-- Rotation entry 3012 in the panel certificates modulo 83. -/
noncomputable def e83x3012 : Entry := ⟨((-270,-1215,30),(927,-186,810),(786,-198,-945)),0,4,4⟩
/-- Rotation entry 3013 in the panel certificates modulo 83. -/
noncomputable def e83x3013 : Entry := ⟨((-945,510,-630),(-666,63,1050),(-462,-1134,-225)),0,4,53⟩
/-- Rotation entry 3014 in the panel certificates modulo 83. -/
noncomputable def e83x3014 : Entry := ⟨((-1110,-270,495),(558,-369,1050),(81,-1158,-450)),0,4,83⟩
/-- Rotation entry 3015 in the panel certificates modulo 83. -/
noncomputable def e83x3015 : Entry := ⟨((-172,-920,-821),(304,-835,872),(1195,80,-340)),4,2,39⟩
/-- Rotation entry 3016 in the panel certificates modulo 83. -/
noncomputable def e83x3016 : Entry := ⟨((415,-830,830),(-166,830,913),(-1162,-415,166)),2,3,0⟩
/-- Rotation entry 3017 in the panel certificates modulo 83. -/
noncomputable def e83x3017 : Entry := ⟨((-913,-166,-830),(166,1162,-415),(830,-415,-830)),2,4,0⟩
/-- Rotation entry 3018 in the panel certificates modulo 83. -/
noncomputable def e83x3018 : Entry := ⟨((-630,-975,450),(-1050,450,-495),(-225,630,1050)),0,0,10⟩
/-- Rotation entry 3019 in the panel certificates modulo 83. -/
noncomputable def e83x3019 : Entry := ⟨((810,-630,-705),(945,510,630),(-30,-945,810)),0,0,46⟩
/-- Rotation entry 3020 in the panel certificates modulo 83. -/
noncomputable def e83x3020 : Entry := ⟨((-270,-1110,-495),(-705,-270,990),(990,-495,570)),0,0,79⟩
/-- Rotation entry 3021 in the panel certificates modulo 83. -/
noncomputable def e83x3021 : Entry := ⟨((755,-700,700),(-700,245,1000),(-700,-1000,-245)),2,0,2⟩
/-- Rotation entry 3022 in the panel certificates modulo 83. -/
noncomputable def e83x3022 : Entry := ⟨((-395,-740,920),(-520,980,565),(-1060,-205,-620)),2,0,4⟩
/-- Rotation entry 3023 in the panel certificates modulo 83. -/
noncomputable def e83x3023 : Entry := ⟨((-760,-880,445),(920,-835,-80),(355,280,1160)),2,0,11⟩
/-- Rotation entry 3024 in the panel certificates modulo 83. -/
noncomputable def e83x3024 : Entry := ⟨((-1165,380,220),(220,1045,-640),(-380,-560,-1045)),2,0,16⟩
/-- Rotation entry 3025 in the panel certificates modulo 83. -/
noncomputable def e83x3025 : Entry := ⟨((245,-1000,700),(700,700,755),(-1000,245,700)),2,0,32⟩
/-- Rotation entry 3026 in the panel certificates modulo 83. -/
noncomputable def e83x3026 : Entry := ⟨((-355,-760,-920),(1160,-445,-80),(-280,-880,835)),2,0,39⟩
/-- Rotation entry 3027 in the panel certificates modulo 83. -/
noncomputable def e83x3027 : Entry := ⟨((-835,-880,280),(920,-760,355),(-80,445,1160)),2,0,43⟩
/-- Rotation entry 3028 in the panel certificates modulo 83. -/
noncomputable def e83x3028 : Entry := ⟨((-1075,-100,-620),(500,-880,-725),(-380,-875,800)),2,0,45⟩
/-- Rotation entry 3029 in the panel certificates modulo 83. -/
noncomputable def e83x3029 : Entry := ⟨((380,-1180,115),(-245,40,1220),(-1160,-395,-220)),2,0,53⟩
/-- Rotation entry 3030 in the panel certificates modulo 83. -/
noncomputable def e83x3030 : Entry := ⟨((395,-220,-1160),(1180,115,380),(40,-1220,245)),2,0,55⟩
/-- Rotation entry 3031 in the panel certificates modulo 83. -/
noncomputable def e83x3031 : Entry := ⟨((-140,-1220,-205),(-1195,80,340),(320,-235,1180)),2,0,60⟩
/-- Rotation entry 3032 in the panel certificates modulo 83. -/
noncomputable def e83x3032 : Entry := ⟨((-875,100,-880),(800,620,-725),(380,-1075,-500)),2,0,71⟩
/-- Rotation entry 3033 in the panel certificates modulo 83. -/
noncomputable def e83x3033 : Entry := ⟨((520,-1040,-445),(-320,-605,1040),(-1085,-320,-520)),2,0,83⟩
/-- Rotation entry 3034 in the panel certificates modulo 83. -/
noncomputable def e83x3034 : Entry := ⟨((-445,-80,-1160),(760,920,-355),(-880,835,280)),4,0,45⟩
/-- Rotation entry 3035 in the panel certificates modulo 83. -/
noncomputable def e83x3035 : Entry := ⟨((-81,-450,-1158),(1110,495,-270),(-558,1050,-369)),0,2,67⟩
/-- Rotation entry 3036 in the panel certificates modulo 83. -/
noncomputable def e83x3036 : Entry := ⟨((270,-30,1215),(-1185,270,270),(-270,-1215,30)),0,0,4⟩
/-- Rotation entry 3037 in the panel certificates modulo 83. -/
noncomputable def e83x3037 : Entry := ⟨((945,-810,30),(630,705,-810),(510,630,945)),0,0,55⟩
/-- Rotation entry 3038 in the panel certificates modulo 83. -/
noncomputable def e83x3038 : Entry := ⟨((-990,-270,705),(-570,-495,-990),(495,-1110,270)),0,0,69⟩
/-- Rotation entry 3039 in the panel certificates modulo 83. -/
noncomputable def e83x3039 : Entry := ⟨((990,-270,705),(-570,495,990),(-495,-1110,270)),0,0,72⟩
/-- Rotation entry 3040 in the panel certificates modulo 83. -/
noncomputable def e83x3040 : Entry := ⟨((-270,-495,1110),(-990,-570,-495),(705,-990,-270)),0,0,75⟩
/-- Rotation entry 3041 in the panel certificates modulo 83. -/
noncomputable def e83x3041 : Entry := ⟨((990,-570,495),(-270,495,1110),(-705,-990,270)),0,0,80⟩
/-- Rotation entry 3042 in the panel certificates modulo 83. -/
noncomputable def e83x3042 : Entry := ⟨((605,-640,880),(-640,605,880),(-880,-880,-35)),2,0,31⟩
/-- Rotation entry 3043 in the panel certificates modulo 83. -/
noncomputable def e83x3043 : Entry := ⟨((-1195,-340,-80),(-320,1180,-235),(140,-205,-1220)),2,0,40⟩
/-- Rotation entry 3044 in the panel certificates modulo 83. -/
noncomputable def e83x3044 : Entry := ⟨((-725,-620,800),(-500,1075,380),(880,100,875)),2,0,63⟩
/-- Rotation entry 3045 in the panel certificates modulo 83. -/
noncomputable def e83x3045 : Entry := ⟨((100,-875,-880),(1075,-380,500),(620,800,-725)),2,0,78⟩
/-- Rotation entry 3046 in the panel certificates modulo 83. -/
noncomputable def e83x3046 : Entry := ⟨((715,-980,-280),(980,755,-140),(280,-140,1205)),2,0,79⟩
/-- Rotation entry 3047 in the panel certificates modulo 83. -/
noncomputable def e83x3047 : Entry := ⟨((880,-875,-100),(725,800,-620),(-500,-380,-1075)),2,0,84⟩
/-- Rotation entry 3048 in the panel certificates modulo 83. -/
noncomputable def e83x3048 : Entry := ⟨((-954,-270,753),(-378,1185,-54),(705,270,990)),0,2,76⟩
/-- Rotation entry 3049 in the panel certificates modulo 83. -/
noncomputable def e83x3049 : Entry := ⟨((1220,-245,40),(-115,-380,1180),(-220,-1160,-395)),4,0,40⟩
/-- Rotation entry 3050 in the panel certificates modulo 83. -/
noncomputable def e83x3050 : Entry := ⟨((-1075,-500,-380),(100,-880,875),(620,-725,-800)),4,0,79⟩
/-- Rotation entry 3051 in the panel certificates modulo 83. -/
noncomputable def e83x3051 : Entry := ⟨((340,80,-1195),(-544,1117,-80),(-1067,-544,-340)),4,4,43⟩
/-- Rotation entry 3052 in the panel certificates modulo 83. -/
noncomputable def e83x3052 : Entry := ⟨((320,-605,-1040),(1085,-320,520),(-520,-1040,445)),4,0,63⟩
/-- Rotation entry 3053 in the panel certificates modulo 83. -/
noncomputable def e83x3053 : Entry := ⟨((-40,-395,1180),(-245,1160,380),(-1220,-220,-115)),4,0,76⟩
/-- Rotation entry 3054 in the panel certificates modulo 83. -/
noncomputable def e83x3054 : Entry := ⟨((620,-725,-800),(1075,500,380),(100,-880,875)),4,0,79⟩
/-- Rotation entry 3055 in the panel certificates modulo 83. -/
noncomputable def e83x3055 : Entry := ⟨((220,-115,1220),(-1160,380,245),(-395,-1180,-40)),4,0,84⟩
/-- Rotation entry 3056 in the panel certificates modulo 83. -/
noncomputable def e83x3056 : Entry := ⟨((-810,30,-945),(81,1242,-30),(-942,81,810)),0,4,40⟩
/-- Rotation entry 3057 in the panel certificates modulo 83. -/
noncomputable def e83x3057 : Entry := ⟨((-510,-945,-630),(-1134,462,225),(-63,-666,1050)),0,4,45⟩
/-- Rotation entry 3058 in the panel certificates modulo 83. -/
noncomputable def e83x3058 : Entry := ⟨((-1195,-320,-140),(-340,1180,205),(80,235,-1220)),4,0,6⟩
/-- Rotation entry 3059 in the panel certificates modulo 83. -/
noncomputable def e83x3059 : Entry := ⟨((205,-1060,620),(-740,395,920),(980,520,565)),4,0,29⟩
/-- Rotation entry 3060 in the panel certificates modulo 83. -/
noncomputable def e83x3060 : Entry := ⟨((-880,280,835),(-760,355,-920),(-445,-1160,-80)),4,0,55⟩
/-- Rotation entry 3061 in the panel certificates modulo 83. -/
noncomputable def e83x3061 : Entry := ⟨((-1205,-280,140),(-140,980,755),(280,-715,980)),4,0,70⟩
/-- Rotation entry 3062 in the panel certificates modulo 83. -/
noncomputable def e83x3062 : Entry := ⟨((56,-608,-1085),(565,980,-520),(-1108,469,-320)),4,4,32⟩
/-- Rotation entry 3063 in the panel certificates modulo 83. -/
noncomputable def e83x3063 : Entry := ⟨((-755,-700,-700),(700,-1000,245),(700,245,-1000)),4,0,4⟩
/-- Rotation entry 3064 in the panel certificates modulo 83. -/
noncomputable def e83x3064 : Entry := ⟨((205,-1060,620),(980,520,565),(-740,395,920)),4,0,29⟩
/-- Rotation entry 3065 in the panel certificates modulo 83. -/
noncomputable def e83x3065 : Entry := ⟨((-280,-980,715),(-1205,140,-280),(140,-755,-980)),4,0,61⟩
/-- Rotation entry 3066 in the panel certificates modulo 83. -/
noncomputable def e83x3066 : Entry := ⟨((380,-1160,-245),(-115,220,-1220),(1180,395,-40)),4,0,72⟩
/-- Rotation entry 3067 in the panel certificates modulo 83. -/
noncomputable def e83x3067 : Entry := ⟨((755,-980,-140),(980,715,280),(-140,-280,1205)),4,0,82⟩
/-- Rotation entry 3068 in the panel certificates modulo 83. -/
noncomputable def e83x3068 : Entry := ⟨((-1160,380,245),(220,-115,1220),(-395,-1180,-40)),4,0,84⟩
/-- Rotation entry 3069 in the panel certificates modulo 83. -/
noncomputable def e83x3069 : Entry := ⟨((800,-725,-620),(472,1004,-565),(-829,-128,-920)),4,4,69⟩
/-- Rotation entry 3070 in the panel certificates modulo 83. -/
noncomputable def e83x3070 : Entry := ⟨((80,-920,835),(1160,355,280),(445,-760,-880)),4,0,22⟩
/-- Rotation entry 3071 in the panel certificates modulo 83. -/
noncomputable def e83x3071 : Entry := ⟨((-140,320,-1195),(1220,235,-80),(205,-1180,-340)),4,0,24⟩
/-- Rotation entry 3072 in the panel certificates modulo 83. -/
noncomputable def e83x3072 : Entry := ⟨((-945,810,-30),(198,186,-1215),(-786,-927,-270)),0,4,55⟩
/-- Rotation entry 3073 in the panel certificates modulo 83. -/
noncomputable def e83x3073 : Entry := ⟨((-415,-830,-830),(166,-913,830),(1162,-166,-415)),4,4,0⟩
/-- Rotation entry 3074 in the panel certificates modulo 83. -/
noncomputable def e83x3074 : Entry := ⟨((-1160,395,-220),(-245,-40,1220),(-380,-1180,-115)),4,0,46⟩
/-- Rotation entry 3075 in the panel certificates modulo 83. -/
noncomputable def e83x3075 : Entry := ⟨((-1220,140,-205),(235,320,-1180),(80,1195,340)),4,0,50⟩
/-- Rotation entry 3076 in the panel certificates modulo 83. -/
noncomputable def e83x3076 : Entry := ⟨((-280,-980,715),(140,-755,-980),(-1205,140,-280)),4,0,61⟩
/-- Rotation entry 3077 in the panel certificates modulo 83. -/
noncomputable def e83x3077 : Entry := ⟨((-990,270,-705),(-159,1062,630),(-738,-591,810)),0,4,72⟩
/-- Rotation entry 3078 in the panel certificates modulo 83. -/
noncomputable def e83x3078 : Entry := ⟨((-495,-990,570),(882,-726,-495),(-726,-207,-990)),0,4,82⟩
/-- Rotation entry 3079 in the panel certificates modulo 83. -/
noncomputable def e83x3079 : Entry := ⟨((-980,205,740),(565,-620,920),(-520,-1060,-395)),2,0,13⟩
/-- Rotation entry 3080 in the panel certificates modulo 83. -/
noncomputable def e83x3080 : Entry := ⟨((-835,-880,280),(80,-445,-1160),(-920,760,-355)),2,0,43⟩
/-- Rotation entry 3081 in the panel certificates modulo 83. -/
noncomputable def e83x3081 : Entry := ⟨((-605,-320,1040),(320,1085,520),(-1040,520,-445)),2,0,76⟩
/-- Rotation entry 3082 in the panel certificates modulo 83. -/
noncomputable def e83x3082 : Entry := ⟨((520,-1040,-445),(-1085,-320,-520),(-320,-605,1040)),2,0,83⟩
/-- Rotation entry 3083 in the panel certificates modulo 83. -/
noncomputable def e83x3083 : Entry := ⟨((-81,-450,-1158),(1110,495,-270),(558,-1050,369)),0,2,67⟩
/-- Rotation entry 3084 in the panel certificates modulo 83. -/
noncomputable def e83x3084 : Entry := ⟨((-1003,-220,-704),(704,-640,-803),(-220,-1045,640)),2,2,16⟩
/-- Rotation entry 3085 in the panel certificates modulo 83. -/
noncomputable def e83x3085 : Entry := ⟨((225,-1050,-630),(-630,450,-975),(1050,495,-450)),0,0,12⟩
/-- Rotation entry 3086 in the panel certificates modulo 83. -/
noncomputable def e83x3086 : Entry := ⟨((-920,-395,740),(-620,1060,-205),(565,520,980)),2,0,29⟩
/-- Rotation entry 3087 in the panel certificates modulo 83. -/
noncomputable def e83x3087 : Entry := ⟨((-380,-800,875),(500,725,880),(1075,-620,-100)),2,0,50⟩
/-- Rotation entry 3088 in the panel certificates modulo 83. -/
noncomputable def e83x3088 : Entry := ⟨((-140,-1220,-205),(-320,235,-1180),(1195,-80,-340)),2,0,60⟩
/-- Rotation entry 3089 in the panel certificates modulo 83. -/
noncomputable def e83x3089 : Entry := ⟨((126,-1218,-225),(1050,225,-630),(657,-126,1050)),0,4,14⟩
/-- Rotation entry 3090 in the panel certificates modulo 83. -/
noncomputable def e83x3090 : Entry := ⟨((450,-975,-630),(234,738,-975),(1137,234,450)),0,4,16⟩
/-- Rotation entry 3091 in the panel certificates modulo 83. -/
noncomputable def e83x3091 : Entry := ⟨((975,-450,630),(774,543,-810),(-18,-1026,-705)),0,4,24⟩
/-- Rotation entry 3092 in the panel certificates modulo 83. -/
noncomputable def e83x3092 : Entry := ⟨((-1110,-495,270),(234,138,1215),(513,-1134,30)),0,4,67⟩
/-- Rotation entry 3093 in the panel certificates modulo 83. -/
noncomputable def e83x3093 : Entry := ⟨((198,-639,-1050),(-1089,402,-450),(-570,-990,495)),0,4,70⟩
/-- Rotation entry 3094 in the panel certificates modulo 83. -/
noncomputable def e83x3094 : Entry := ⟨((-54,-378,1185),(-753,954,270),(990,705,270)),0,4,71⟩
/-- Rotation entry 3095 in the panel certificates modulo 83. -/
noncomputable def e83x3095 : Entry := ⟨((-61,-952,-800),(-448,764,-875),(1160,245,-380)),2,4,82⟩
/-- Rotation entry 3096 in the panel certificates modulo 83. -/
noncomputable def e83x3096 : Entry := ⟨((0,-1245,0),(-996,0,-747),(-747,0,996)),0,3,0⟩
/-- Rotation entry 3097 in the panel certificates modulo 83. -/
noncomputable def e83x3097 : Entry := ⟨((830,-415,830),(-913,-166,830),(-166,-1162,-415)),1,4,0⟩
/-- Rotation entry 3098 in the panel certificates modulo 83. -/
noncomputable def e83x3098 : Entry := ⟨((830,-913,166),(-415,-166,1162),(-830,-830,-415)),2,5,0⟩
/-- Rotation entry 3099 in the panel certificates modulo 83. -/
noncomputable def e83x3099 : Entry := ⟨((-945,510,630),(810,630,705),(30,-945,810)),0,0,43⟩
/-- Rotation entry 3100 in the panel certificates modulo 83. -/
noncomputable def e83x3100 : Entry := ⟨((30,-810,945),(810,-705,-630),(945,630,510)),0,0,49⟩
/-- Rotation entry 3101 in the panel certificates modulo 83. -/
noncomputable def e83x3101 : Entry := ⟨((-1220,40,245),(220,-395,1160),(-115,-1180,-380)),2,0,38⟩
/-- Rotation entry 3102 in the panel certificates modulo 83. -/
noncomputable def e83x3102 : Entry := ⟨((138,-1134,-495),(1215,30,270),(-234,-513,1110)),0,4,34⟩
/-- Rotation entry 3103 in the panel certificates modulo 83. -/
noncomputable def e83x3103 : Entry := ⟨((-990,-705,-270),(753,-954,-270),(-54,-378,1185)),0,4,71⟩
/-- Rotation entry 3104 in the panel certificates modulo 83. -/
noncomputable def e83x3104 : Entry := ⟨((-1110,-495,270),(270,-990,-705),(495,-570,990)),0,0,67⟩
/-- Rotation entry 3105 in the panel certificates modulo 83. -/
noncomputable def e83x3105 : Entry := ⟨((-395,-520,1060),(-740,980,205),(-920,-565,-620)),3,0,24⟩
/-- Rotation entry 3106 in the panel certificates modulo 83. -/
noncomputable def e83x3106 : Entry := ⟨((355,-760,-920),(-280,880,-835),(-1160,-445,-80)),3,0,38⟩
/-- Rotation entry 3107 in the panel certificates modulo 83. -/
noncomputable def e83x3107 : Entry := ⟨((500,-725,-880),(1075,620,100),(380,-800,875)),3,0,55⟩
/-- Rotation entry 3108 in the panel certificates modulo 83. -/
noncomputable def e83x3108 : Entry := ⟨((140,280,1205),(-755,980,-140),(-980,-715,280)),3,0,63⟩
/-- Rotation entry 3109 in the panel certificates modulo 83. -/
noncomputable def e83x3109 : Entry := ⟨((380,-245,1160),(-1180,40,395),(-115,-1220,-220)),3,0,71⟩
/-- Rotation entry 3110 in the panel certificates modulo 83. -/
noncomputable def e83x3110 : Entry := ⟨((1071,-78,630),(510,-630,-945),(-378,-1071,510)),0,4,50⟩
/-- Rotation entry 3111 in the panel certificates modulo 83. -/
noncomputable def e83x3111 : Entry := ⟨((-78,-1071,-630),(630,510,-945),(-1071,378,-510)),0,4,60⟩
/-- Rotation entry 3112 in the panel certificates modulo 83. -/
noncomputable def e83x3112 : Entry := ⟨((-207,726,990),(990,-495,570),(-726,-882,495)),0,4,79⟩
/-- Rotation entry 3113 in the panel certificates modulo 83. -/
noncomputable def e83x3113 : Entry := ⟨((-913,-166,830),(830,-415,830),(166,1162,415)),1,4,0⟩
/-- Rotation entry 3114 in the panel certificates modulo 83. -/
noncomputable def e83x3114 : Entry := ⟨((760,-880,445),(355,-280,-1160),(-920,-835,-80)),3,0,6⟩
/-- Rotation entry 3115 in the panel certificates modulo 83. -/
noncomputable def e83x3115 : Entry := ⟨((835,-880,280),(920,760,-355),(-80,-445,-1160)),3,0,46⟩
/-- Rotation entry 3116 in the panel certificates modulo 83. -/
noncomputable def e83x3116 : Entry := ⟨((-657,126,1050),(1050,225,630),(-126,1218,-225)),0,4,13⟩
/-- Rotation entry 3117 in the panel certificates modulo 83. -/
noncomputable def e83x3117 : Entry := ⟨((-198,-186,1215),(-945,810,-30),(786,927,270)),0,4,55⟩
/-- Rotation entry 3118 in the panel certificates modulo 83. -/
noncomputable def e83x3118 : Entry := ⟨((-1162,166,-415),(415,830,-830),(166,-913,-830)),3,4,0⟩
/-- Rotation entry 3119 in the panel certificates modulo 83. -/
noncomputable def e83x3119 : Entry := ⟨((-830,-830,415),(-166,-415,-1162),(-913,830,-166)),1,3,0⟩
/-- Rotation entry 3120 in the panel certificates modulo 83. -/
noncomputable def e83x3120 : Entry := ⟨((-835,80,920),(880,445,760),(280,-1160,355)),1,0,16⟩
/-- Rotation entry 3121 in the panel certificates modulo 83. -/
noncomputable def e83x3121 : Entry := ⟨((-740,-920,-395),(-205,620,-1060),(-980,565,520)),1,0,34⟩
/-- Rotation entry 3122 in the panel certificates modulo 83. -/
noncomputable def e83x3122 : Entry := ⟨((-760,-355,920),(-445,1160,80),(-880,-280,-835)),1,0,50⟩
/-- Rotation entry 3123 in the panel certificates modulo 83. -/
noncomputable def e83x3123 : Entry := ⟨((235,-320,1180),(-1220,-140,205),(80,-1195,-340)),1,0,55⟩
/-- Rotation entry 3124 in the panel certificates modulo 83. -/
noncomputable def e83x3124 : Entry := ⟨((-395,40,1180),(-220,1220,-115),(-1160,-245,-380)),1,0,63⟩
/-- Rotation entry 3125 in the panel certificates modulo 83. -/
noncomputable def e83x3125 : Entry := ⟨((-725,-800,-620),(880,-875,100),(500,380,-1075)),1,0,67⟩
/-- Rotation entry 3126 in the panel certificates modulo 83. -/
noncomputable def e83x3126 : Entry := ⟨((378,-954,705),(-54,-753,-990),(-1185,-270,270)),0,4,2⟩
/-- Rotation entry 3127 in the panel certificates modulo 83. -/
noncomputable def e83x3127 : Entry := ⟨((-225,-1050,630),(-462,666,945),(-1134,-63,-510)),0,4,6⟩
/-- Rotation entry 3128 in the panel certificates modulo 83. -/
noncomputable def e83x3128 : Entry := ⟨((-1213,-16,-280),(16,1237,-140),(-280,140,1205)),1,4,76⟩
/-- Rotation entry 3129 in the panel certificates modulo 83. -/
noncomputable def e83x3129 : Entry := ⟨((1050,-630,225),(-450,-975,-630),(-495,-450,1050)),0,0,17⟩
/-- Rotation entry 3130 in the panel certificates modulo 83. -/
noncomputable def e83x3130 : Entry := ⟨((630,-945,510),(-810,-30,945),(705,810,630)),0,0,37⟩
/-- Rotation entry 3131 in the panel certificates modulo 83. -/
noncomputable def e83x3131 : Entry := ⟨((-495,-570,990),(-270,-990,-705),(1110,-495,270)),0,0,62⟩
/-- Rotation entry 3132 in the panel certificates modulo 83. -/
noncomputable def e83x3132 : Entry := ⟨((570,-990,495),(-990,-705,-270),(-495,270,1110)),0,0,71⟩
/-- Rotation entry 3133 in the panel certificates modulo 83. -/
noncomputable def e83x3133 : Entry := ⟨((-340,1180,-205),(-80,-235,-1220),(1195,320,-140)),3,0,5⟩
/-- Rotation entry 3134 in the panel certificates modulo 83. -/
noncomputable def e83x3134 : Entry := ⟨((340,-205,1180),(1195,140,-320),(80,-1220,-235)),3,0,10⟩
/-- Rotation entry 3135 in the panel certificates modulo 83. -/
noncomputable def e83x3135 : Entry := ⟨((740,205,980),(395,1060,-520),(920,-620,-565)),3,0,22⟩
/-- Rotation entry 3136 in the panel certificates modulo 83. -/
noncomputable def e83x3136 : Entry := ⟨((740,-395,920),(205,-1060,-620),(980,520,-565)),3,0,30⟩
/-- Rotation entry 3137 in the panel certificates modulo 83. -/
noncomputable def e83x3137 : Entry := ⟨((620,1060,-205),(920,-395,740),(-565,520,980)),3,0,36⟩
/-- Rotation entry 3138 in the panel certificates modulo 83. -/
noncomputable def e83x3138 : Entry := ⟨((1180,320,235),(340,-1195,-80),(205,140,-1220)),3,0,42⟩
/-- Rotation entry 3139 in the panel certificates modulo 83. -/
noncomputable def e83x3139 : Entry := ⟨((-395,1160,220),(-40,-245,1220),(1180,380,115)),3,0,45⟩
/-- Rotation entry 3140 in the panel certificates modulo 83. -/
noncomputable def e83x3140 : Entry := ⟨((620,1075,-100),(-725,500,880),(800,-380,875)),3,0,60⟩
/-- Rotation entry 3141 in the panel certificates modulo 83. -/
noncomputable def e83x3141 : Entry := ⟨((1205,280,140),(280,-715,-980),(140,-980,755)),3,0,64⟩
/-- Rotation entry 3142 in the panel certificates modulo 83. -/
noncomputable def e83x3142 : Entry := ⟨((500,1075,380),(-880,100,875),(-725,620,-800)),3,0,66⟩
/-- Rotation entry 3143 in the panel certificates modulo 83. -/
noncomputable def e83x3143 : Entry := ⟨((-1085,320,520),(-520,-1040,-445),(320,-605,1040)),3,0,82⟩
/-- Rotation entry 3144 in the panel certificates modulo 83. -/
noncomputable def e83x3144 : Entry := ⟨((666,945,462),(63,510,-1134),(1050,-630,-225)),0,3,18⟩
/-- Rotation entry 3145 in the panel certificates modulo 83. -/
noncomputable def e83x3145 : Entry := ⟨((198,945,786),(1215,-30,-270),(-186,810,-927)),0,3,31⟩
/-- Rotation entry 3146 in the panel certificates modulo 83. -/
noncomputable def e83x3146 : Entry := ⟨((510,-630,945),(1134,225,-462),(63,1050,666)),0,3,48⟩
/-- Rotation entry 3147 in the panel certificates modulo 83. -/
noncomputable def e83x3147 : Entry := ⟨((30,945,810),(-81,810,-942),(1242,30,-81)),0,3,52⟩
/-- Rotation entry 3148 in the panel certificates modulo 83. -/
noncomputable def e83x3148 : Entry := ⟨((402,-450,1089),(990,-495,-570),(-639,-1050,-198)),0,3,76⟩
/-- Rotation entry 3149 in the panel certificates modulo 83. -/
noncomputable def e83x3149 : Entry := ⟨((954,-270,753),(705,-270,-990),(-378,-1185,54)),0,3,77⟩
/-- Rotation entry 3150 in the panel certificates modulo 83. -/
noncomputable def e83x3150 : Entry := ⟨((-1137,-234,450),(450,-975,630),(234,738,975)),0,4,15⟩
/-- Rotation entry 3151 in the panel certificates modulo 83. -/
noncomputable def e83x3151 : Entry := ⟨((1026,-18,705),(543,-774,-810),(450,975,-630)),0,4,18⟩
/-- Rotation entry 3152 in the panel certificates modulo 83. -/
noncomputable def e83x3152 : Entry := ⟨((-738,234,975),(-975,-450,-630),(234,-1137,450)),0,4,26⟩
/-- Rotation entry 3153 in the panel certificates modulo 83. -/
noncomputable def e83x3153 : Entry := ⟨((-30,1215,-270),(513,-234,-1110),(1134,138,495)),0,4,31⟩
/-- Rotation entry 3154 in the panel certificates modulo 83. -/
noncomputable def e83x3154 : Entry := ⟨((1071,-378,-510),(-78,-1071,630),(630,510,945)),0,4,38⟩
/-- Rotation entry 3155 in the panel certificates modulo 83. -/
noncomputable def e83x3155 : Entry := ⟨((378,1071,510),(-1071,78,630),(-510,630,-945)),0,4,48⟩
/-- Rotation entry 3156 in the panel certificates modulo 83. -/
noncomputable def e83x3156 : Entry := ⟨((810,-630,705),(-591,-1062,-270),(-738,159,990)),0,4,52⟩
/-- Rotation entry 3157 in the panel certificates modulo 83. -/
noncomputable def e83x3157 : Entry := ⟨((207,-726,990),(-726,-882,-495),(990,-495,-570)),0,4,76⟩
/-- Rotation entry 3158 in the panel certificates modulo 83. -/
noncomputable def e83x3158 : Entry := ⟨((495,450,1050),(-270,1158,-369),(-1110,-81,558)),0,6,18⟩
/-- Rotation entry 3159 in the panel certificates modulo 83. -/
noncomputable def e83x3159 : Entry := ⟨((945,198,786),(810,-186,-927),(-30,1215,-270)),0,6,31⟩
/-- Rotation entry 3160 in the panel certificates modulo 83. -/
noncomputable def e83x3160 : Entry := ⟨((-1050,63,666),(225,-1134,462),(630,510,945)),0,6,38⟩
/-- Rotation entry 3161 in the panel certificates modulo 83. -/
noncomputable def e83x3161 : Entry := ⟨((-630,705,810),(-450,-1026,543),(975,-18,774)),0,6,48⟩
/-- Rotation entry 3162 in the panel certificates modulo 83. -/
noncomputable def e83x3162 : Entry := ⟨((-630,1062,159),(-705,-270,-990),(-810,-591,738)),0,6,76⟩
/-- Rotation entry 3163 in the panel certificates modulo 83. -/
noncomputable def e83x3163 : Entry := ⟨((565,920,-620),(-1096,355,-472),(-172,760,971)),3,3,15⟩
/-- Rotation entry 3164 in the panel certificates modulo 83. -/
noncomputable def e83x3164 : Entry := ⟨((-308,1205,-56),(-1160,-280,355),(331,140,1192)),3,3,26⟩
/-- Rotation entry 3165 in the panel certificates modulo 83. -/
noncomputable def e83x3165 : Entry := ⟨((-40,-245,1220),(395,-1160,-220),(-1180,-380,-115)),3,0,45⟩
/-- Rotation entry 3166 in the panel certificates modulo 83. -/
noncomputable def e83x3166 : Entry := ⟨((591,1062,270),(810,-630,705),(738,-159,-990)),0,4,52⟩
/-- Rotation entry 3167 in the panel certificates modulo 83. -/
noncomputable def e83x3167 : Entry := ⟨((1158,81,450),(-369,-558,1050),(-270,1110,495)),0,4,74⟩
/-- Rotation entry 3168 in the panel certificates modulo 83. -/
noncomputable def e83x3168 : Entry := ⟨((-990,495,570),(-207,726,-990),(726,882,495)),0,4,76⟩
/-- Rotation entry 3169 in the panel certificates modulo 83. -/
noncomputable def e83x3169 : Entry := ⟨((-270,1110,495),(1215,234,138),(-30,-513,1134)),0,6,74⟩
/-- Rotation entry 3170 in the panel certificates modulo 83. -/
noncomputable def e83x3170 : Entry := ⟨((705,270,990),(-810,-591,738),(-630,1062,159)),0,6,76⟩
/-- Rotation entry 3171 in the panel certificates modulo 83. -/
noncomputable def e83x3171 : Entry := ⟨((-172,-179,1220),(-1165,-380,-220),(404,-1172,-115)),3,4,17⟩
/-- Rotation entry 3172 in the panel certificates modulo 83. -/
noncomputable def e83x3172 : Entry := ⟨((-740,980,205),(395,520,-1060),(920,565,620)),3,0,24⟩
/-- Rotation entry 3173 in the panel certificates modulo 83. -/
noncomputable def e83x3173 : Entry := ⟨((657,1050,-126),(126,-225,-1218),(1050,-630,225)),0,3,17⟩
/-- Rotation entry 3174 in the panel certificates modulo 83. -/
noncomputable def e83x3174 : Entry := ⟨((-1215,30,270),(-186,810,-927),(198,945,786)),0,3,31⟩
/-- Rotation entry 3175 in the panel certificates modulo 83. -/
noncomputable def e83x3175 : Entry := ⟨((-990,-495,570),(639,-1050,198),(402,450,1089)),0,3,74⟩
/-- Rotation entry 3176 in the panel certificates modulo 83. -/
noncomputable def e83x3176 : Entry := ⟨((810,-630,705),(591,1062,270),(-738,159,990)),0,4,52⟩
/-- Rotation entry 3177 in the panel certificates modulo 83. -/
noncomputable def e83x3177 : Entry := ⟨((270,-1158,369),(-1110,-81,558),(495,450,1050)),0,6,18⟩
/-- Rotation entry 3178 in the panel certificates modulo 83. -/
noncomputable def e83x3178 : Entry := ⟨((-415,1162,-166),(-830,-415,-830),(830,166,-913)),3,6,0⟩
/-- Rotation entry 3179 in the panel certificates modulo 83. -/
noncomputable def e83x3179 : Entry := ⟨((140,205,1220),(-320,-1180,235),(-1195,340,80)),3,0,37⟩
/-- Rotation entry 3180 in the panel certificates modulo 83. -/
noncomputable def e83x3180 : Entry := ⟨((-495,-450,1050),(990,402,639),(-570,1089,198)),0,6,17⟩
/-- Rotation entry 3181 in the panel certificates modulo 83. -/
noncomputable def e83x3181 : Entry := ⟨((-657,1050,126),(126,225,-1218),(-1050,-630,-225)),0,3,15⟩
/-- Rotation entry 3182 in the panel certificates modulo 83. -/
noncomputable def e83x3182 : Entry := ⟨((510,378,1071),(630,-1071,78),(945,510,-630)),0,6,52⟩
/-- Rotation entry 3183 in the panel certificates modulo 83. -/
noncomputable def e83x3183 : Entry := ⟨((-1215,-30,270),(-30,-1215,-270),(270,-270,1185)),0,0,33⟩
/-- Rotation entry 3184 in the panel certificates modulo 83. -/
noncomputable def e83x3184 : Entry := ⟨((140,-980,755),(1205,280,140),(-280,715,980)),3,0,64⟩
/-- Rotation entry 3185 in the panel certificates modulo 83. -/
noncomputable def e83x3185 : Entry := ⟨((-500,380,1075),(725,-800,620),(-880,-875,-100)),3,0,81⟩
/-- Rotation entry 3186 in the panel certificates modulo 83. -/
noncomputable def e83x3186 : Entry := ⟨((-1071,78,630),(-510,630,-945),(-378,-1071,-510)),0,4,48⟩
/-- Rotation entry 3187 in the panel certificates modulo 83. -/
noncomputable def e83x3187 : Entry := ⟨((495,990,570),(882,-726,495),(-726,-207,990)),0,4,63⟩
/-- Rotation entry 3188 in the panel certificates modulo 83. -/
noncomputable def e83x3188 : Entry := ⟨((1050,-495,450),(198,-570,-1089),(639,990,-402)),0,3,5⟩
/-- Rotation entry 3189 in the panel certificates modulo 83. -/
noncomputable def e83x3189 : Entry := ⟨((80,235,1220),(-752,-964,235),(989,-752,80)),3,4,5⟩
/-- Rotation entry 3190 in the panel certificates modulo 83. -/
noncomputable def e83x3190 : Entry := ⟨((270,-1110,495),(-990,-495,-570),(-705,270,990)),0,0,77⟩
/-- Rotation entry 3191 in the panel certificates modulo 83. -/
noncomputable def e83x3191 : Entry := ⟨((-605,-640,880),(-640,-605,-880),(880,-880,-35)),3,0,34⟩
/-- Rotation entry 3192 in the panel certificates modulo 83. -/
noncomputable def e83x3192 : Entry := ⟨((-1180,115,380),(-40,-1220,245),(395,220,1160)),3,0,50⟩
/-- Rotation entry 3193 in the panel certificates modulo 83. -/
noncomputable def e83x3193 : Entry := ⟨((980,-755,140),(280,140,-1205),(715,980,280)),3,0,74⟩
/-- Rotation entry 3194 in the panel certificates modulo 83. -/
noncomputable def e83x3194 : Entry := ⟨((225,630,1050),(462,945,-666),(-1134,510,-63)),0,3,7⟩
/-- Rotation entry 3195 in the panel certificates modulo 83. -/
noncomputable def e83x3195 : Entry := ⟨((-270,-270,1185),(-753,990,54),(954,705,378)),0,3,32⟩
/-- Rotation entry 3196 in the panel certificates modulo 83. -/
noncomputable def e83x3196 : Entry := ⟨((810,-945,-30),(-942,-810,81),(81,30,1242)),0,3,38⟩
/-- Rotation entry 3197 in the panel certificates modulo 83. -/
noncomputable def e83x3197 : Entry := ⟨((-1134,-138,495),(30,-1215,-270),(513,-234,1110)),0,4,32⟩
/-- Rotation entry 3198 in the panel certificates modulo 83. -/
noncomputable def e83x3198 : Entry := ⟨((975,234,738),(-450,1137,234),(630,450,-975)),0,6,5⟩
/-- Rotation entry 3199 in the panel certificates modulo 83. -/
noncomputable def e83x3199 : Entry := ⟨((-705,18,1026),(-810,-774,-543),(-630,975,-450)),0,6,7⟩
/-- Rotation entry 3200 in the panel certificates modulo 83. -/
noncomputable def e83x3200 : Entry := ⟨((208,-1144,445),(-1060,-395,-520),(-619,292,1040)),3,4,7⟩
/-- Rotation entry 3201 in the panel certificates modulo 83. -/
noncomputable def e83x3201 : Entry := ⟨((56,-608,1085),(-565,-980,-520),(-1108,469,320)),3,4,31⟩
/-- Rotation entry 3202 in the panel certificates modulo 83. -/
noncomputable def e83x3202 : Entry := ⟨((620,-725,800),(725,-404,-928),(800,928,221)),3,6,76⟩
/-- Rotation entry 3203 in the panel certificates modulo 83. -/
noncomputable def e83x3203 : Entry := ⟨((-830,913,166),(-830,-830,415),(415,166,1162)),1,6,0⟩
/-- Rotation entry 3204 in the panel certificates modulo 83. -/
noncomputable def e83x3204 : Entry := ⟨((630,-1050,225),(-450,-495,-1050),(-975,-450,630)),0,0,25⟩
/-- Rotation entry 3205 in the panel certificates modulo 83. -/
noncomputable def e83x3205 : Entry := ⟨((810,30,945),(-705,-810,630),(630,-945,-510)),0,0,59⟩
/-- Rotation entry 3206 in the panel certificates modulo 83. -/
noncomputable def e83x3206 : Entry := ⟨((-755,700,700),(-700,245,-1000),(-700,-1000,245)),1,0,1⟩
/-- Rotation entry 3207 in the panel certificates modulo 83. -/
noncomputable def e83x3207 : Entry := ⟨((640,220,1045),(1045,-380,-560),(220,1165,-380)),1,0,5⟩
/-- Rotation entry 3208 in the panel certificates modulo 83. -/
noncomputable def e83x3208 : Entry := ⟨((1165,-380,220),(-380,-560,1045),(220,1045,640)),1,0,15⟩
/-- Rotation entry 3209 in the panel certificates modulo 83. -/
noncomputable def e83x3209 : Entry := ⟨((-320,-140,1195),(235,-1220,-80),(1180,205,340)),1,0,18⟩
/-- Rotation entry 3210 in the panel certificates modulo 83. -/
noncomputable def e83x3210 : Entry := ⟨((-245,1000,700),(700,700,-755),(1000,-245,700)),1,0,31⟩
/-- Rotation entry 3211 in the panel certificates modulo 83. -/
noncomputable def e83x3211 : Entry := ⟨((640,-605,880),(880,880,-35),(605,-640,-880)),1,0,32⟩
/-- Rotation entry 3212 in the panel certificates modulo 83. -/
noncomputable def e83x3212 : Entry := ⟨((-205,-1060,620),(-740,-395,-920),(-980,520,565)),1,0,36⟩
/-- Rotation entry 3213 in the panel certificates modulo 83. -/
noncomputable def e83x3213 : Entry := ⟨((-880,725,500),(-875,-800,-380),(100,-620,1075)),1,0,42⟩
/-- Rotation entry 3214 in the panel certificates modulo 83. -/
noncomputable def e83x3214 : Entry := ⟨((380,800,875),(500,725,-880),(-1075,620,-100)),1,0,48⟩
/-- Rotation entry 3215 in the panel certificates modulo 83. -/
noncomputable def e83x3215 : Entry := ⟨((-880,500,725),(-100,-1075,620),(875,380,800)),1,0,52⟩
/-- Rotation entry 3216 in the panel certificates modulo 83. -/
noncomputable def e83x3216 : Entry := ⟨((800,620,725),(875,-100,-880),(380,-1075,500)),1,0,65⟩
/-- Rotation entry 3217 in the panel certificates modulo 83. -/
noncomputable def e83x3217 : Entry := ⟨((1040,605,320),(-445,1040,-520),(-520,320,1085)),1,0,70⟩
/-- Rotation entry 3218 in the panel certificates modulo 83. -/
noncomputable def e83x3218 : Entry := ⟨((-380,-500,1075),(-800,-725,-620),(-875,880,100)),1,0,72⟩
/-- Rotation entry 3219 in the panel certificates modulo 83. -/
noncomputable def e83x3219 : Entry := ⟨((620,725,800),(-1075,500,380),(100,880,-875)),1,0,74⟩
/-- Rotation entry 3220 in the panel certificates modulo 83. -/
noncomputable def e83x3220 : Entry := ⟨((715,-980,280),(280,-140,-1205),(980,755,140)),1,0,76⟩
/-- Rotation entry 3221 in the panel certificates modulo 83. -/
noncomputable def e83x3221 : Entry := ⟨((-880,-100,875),(-725,-620,-800),(500,-1075,380)),1,0,82⟩
/-- Rotation entry 3222 in the panel certificates modulo 83. -/
noncomputable def e83x3222 : Entry := ⟨((-450,-630,975),(-1137,450,-234),(234,975,738)),0,3,13⟩
/-- Rotation entry 3223 in the panel certificates modulo 83. -/
noncomputable def e83x3223 : Entry := ⟨((975,-630,450),(-738,-975,234),(-234,450,1137)),0,3,22⟩
/-- Rotation entry 3224 in the panel certificates modulo 83. -/
noncomputable def e83x3224 : Entry := ⟨((-270,270,1185),(-954,705,-378),(753,990,-54)),0,3,34⟩
/-- Rotation entry 3225 in the panel certificates modulo 83. -/
noncomputable def e83x3225 : Entry := ⟨((1110,270,495),(-234,1215,-138),(-513,30,1134)),0,3,66⟩
/-- Rotation entry 3226 in the panel certificates modulo 83. -/
noncomputable def e83x3226 : Entry := ⟨((-207,990,726),(-726,495,-882),(990,570,-495)),0,3,73⟩
/-- Rotation entry 3227 in the panel certificates modulo 83. -/
noncomputable def e83x3227 : Entry := ⟨((-207,-990,726),(-726,-495,-882),(-990,570,495)),0,3,78⟩
/-- Rotation entry 3228 in the panel certificates modulo 83. -/
noncomputable def e83x3228 : Entry := ⟨((404,980,653),(947,140,-796),(-700,755,-700)),1,3,29⟩
/-- Rotation entry 3229 in the panel certificates modulo 83. -/
noncomputable def e83x3229 : Entry := ⟨((-341,-980,688),(-880,-280,-835),(-812,715,616)),1,3,50⟩
/-- Rotation entry 3230 in the panel certificates modulo 83. -/
noncomputable def e83x3230 : Entry := ⟨((-738,990,159),(810,705,-630),(591,270,1062)),0,3,42⟩
/-- Rotation entry 3231 in the panel certificates modulo 83. -/
noncomputable def e83x3231 : Entry := ⟨((-1134,-63,510),(462,-666,945),(225,1050,630)),0,4,5⟩
/-- Rotation entry 3232 in the panel certificates modulo 83. -/
noncomputable def e83x3232 : Entry := ⟨((-1071,78,630),(378,1071,510),(510,-630,945)),0,4,48⟩
/-- Rotation entry 3233 in the panel certificates modulo 83. -/
noncomputable def e83x3233 : Entry := ⟨((-450,1137,234),(630,450,-975),(-975,-234,-738)),0,6,5⟩
/-- Rotation entry 3234 in the panel certificates modulo 83. -/
noncomputable def e83x3234 : Entry := ⟨((-172,760,971),(-565,-920,620),(-1096,355,-472)),3,3,15⟩
/-- Rotation entry 3235 in the panel certificates modulo 83. -/
noncomputable def e83x3235 : Entry := ⟨((-452,1136,235),(-1160,-445,-80),(-11,248,-1220)),3,4,38⟩
/-- Rotation entry 3236 in the panel certificates modulo 83. -/
noncomputable def e83x3236 : Entry := ⟨((-320,1085,520),(-469,-608,980),(1108,56,565)),3,4,77⟩
/-- Rotation entry 3237 in the panel certificates modulo 83. -/
noncomputable def e83x3237 : Entry := ⟨((1060,395,520),(-205,-740,980),(-620,920,565)),3,0,7⟩
/-- Rotation entry 3238 in the panel certificates modulo 83. -/
noncomputable def e83x3238 : Entry := ⟨((-1162,-166,415),(-415,830,-830),(166,913,830)),2,1,0⟩
/-- Rotation entry 3239 in the panel certificates modulo 83. -/
noncomputable def e83x3239 : Entry := ⟨((830,-166,913),(830,-415,-830),(-415,-1162,166)),2,6,0⟩
/-- Rotation entry 3240 in the panel certificates modulo 83. -/
noncomputable def e83x3240 : Entry := ⟨((-205,740,980),(620,920,-565),(-1060,395,-520)),1,0,9⟩
/-- Rotation entry 3241 in the panel certificates modulo 83. -/
noncomputable def e83x3241 : Entry := ⟨((280,-1160,355),(835,-80,-920),(880,445,760)),1,0,16⟩
/-- Rotation entry 3242 in the panel certificates modulo 83. -/
noncomputable def e83x3242 : Entry := ⟨((-1075,-100,620),(-500,880,-725),(380,875,800)),1,0,51⟩
/-- Rotation entry 3243 in the panel certificates modulo 83. -/
noncomputable def e83x3243 : Entry := ⟨((-100,-880,875),(-1075,500,380),(-620,-725,-800)),1,0,74⟩
/-- Rotation entry 3244 in the panel certificates modulo 83. -/
noncomputable def e83x3244 : Entry := ⟨((395,-1180,-40),(1160,380,245),(-220,-115,1220)),1,0,81⟩
/-- Rotation entry 3245 in the panel certificates modulo 83. -/
noncomputable def e83x3245 : Entry := ⟨((-369,1158,270),(1050,450,-495),(558,-81,1110)),0,1,7⟩
/-- Rotation entry 3246 in the panel certificates modulo 83. -/
noncomputable def e83x3246 : Entry := ⟨((-63,-1134,510),(666,-462,-945),(-1050,-225,-630)),0,1,13⟩
/-- Rotation entry 3247 in the panel certificates modulo 83. -/
noncomputable def e83x3247 : Entry := ⟨((-186,927,810),(-198,786,-945),(1215,270,-30)),0,1,35⟩
/-- Rotation entry 3248 in the panel certificates modulo 83. -/
noncomputable def e83x3248 : Entry := ⟨((810,705,630),(-543,1026,-450),(-774,18,975)),0,1,56⟩
/-- Rotation entry 3249 in the panel certificates modulo 83. -/
noncomputable def e83x3249 : Entry := ⟨((-942,-81,810),(-810,-30,-945),(81,-1242,-30)),0,1,59⟩
/-- Rotation entry 3250 in the panel certificates modulo 83. -/
noncomputable def e83x3250 : Entry := ⟨((-495,990,570),(882,726,-495),(726,-207,990)),0,1,66⟩
/-- Rotation entry 3251 in the panel certificates modulo 83. -/
noncomputable def e83x3251 : Entry := ⟨((-402,1089,450),(-990,-570,495),(639,-198,1050)),0,1,73⟩
/-- Rotation entry 3252 in the panel certificates modulo 83. -/
noncomputable def e83x3252 : Entry := ⟨((-378,-54,1185),(-705,-990,-270),(954,-753,270)),0,1,78⟩
/-- Rotation entry 3253 in the panel certificates modulo 83. -/
noncomputable def e83x3253 : Entry := ⟨((705,-378,954),(270,1185,270),(990,-54,-753)),0,6,29⟩
/-- Rotation entry 3254 in the panel certificates modulo 83. -/
noncomputable def e83x3254 : Entry := ⟨((-30,-1215,270),(-945,198,786),(810,186,927)),0,6,34⟩
/-- Rotation entry 3255 in the panel certificates modulo 83. -/
noncomputable def e83x3255 : Entry := ⟨((-945,630,510),(-510,-1071,378),(630,78,1071)),0,6,56⟩
/-- Rotation entry 3256 in the panel certificates modulo 83. -/
noncomputable def e83x3256 : Entry := ⟨((270,591,1062),(705,810,-630),(990,-738,159)),0,6,59⟩
/-- Rotation entry 3257 in the panel certificates modulo 83. -/
noncomputable def e83x3257 : Entry := ⟨((1185,-378,54),(270,954,753),(-270,-705,990)),0,6,66⟩
/-- Rotation entry 3258 in the panel certificates modulo 83. -/
noncomputable def e83x3258 : Entry := ⟨((810,738,591),(-705,990,-270),(630,159,-1062)),0,6,73⟩
/-- Rotation entry 3259 in the panel certificates modulo 83. -/
noncomputable def e83x3259 : Entry := ⟨((-30,1134,513),(1215,138,-234),(270,-495,1110)),0,6,78⟩
/-- Rotation entry 3260 in the panel certificates modulo 83. -/
noncomputable def e83x3260 : Entry := ⟨((-1000,-700,245),(707,-1024,-40),(224,107,1220)),1,1,29⟩
/-- Rotation entry 3261 in the panel certificates modulo 83. -/
noncomputable def e83x3261 : Entry := ⟨((740,920,395),(424,157,-1160),(907,-824,220)),1,1,34⟩
/-- Rotation entry 3262 in the panel certificates modulo 83. -/
noncomputable def e83x3262 : Entry := ⟨((-30,-1215,270),(-1215,-30,-270),(270,-270,-1185)),0,0,34⟩
/-- Rotation entry 3263 in the panel certificates modulo 83. -/
noncomputable def e83x3263 : Entry := ⟨((945,510,630),(810,-630,-705),(-30,-945,810)),0,0,46⟩
/-- Rotation entry 3264 in the panel certificates modulo 83. -/
noncomputable def e83x3264 : Entry := ⟨((380,-1045,560),(-1165,-220,380),(-220,-640,-1045)),1,0,13⟩
/-- Rotation entry 3265 in the panel certificates modulo 83. -/
noncomputable def e83x3265 : Entry := ⟨((-100,-1075,620),(-880,500,725),(-875,-380,-800)),1,0,52⟩
/-- Rotation entry 3266 in the panel certificates modulo 83. -/
noncomputable def e83x3266 : Entry := ⟨((558,-81,1110),(369,-1158,-270),(1050,450,-495)),0,1,7⟩
/-- Rotation entry 3267 in the panel certificates modulo 83. -/
noncomputable def e83x3267 : Entry := ⟨((-320,235,1180),(1195,-80,340),(-140,-1220,205)),1,0,38⟩
/-- Rotation entry 3268 in the panel certificates modulo 83. -/
noncomputable def e83x3268 : Entry := ⟨((395,-220,1160),(40,-1220,-245),(1180,115,-380)),1,0,41⟩
/-- Rotation entry 3269 in the panel certificates modulo 83. -/
noncomputable def e83x3269 : Entry := ⟨((520,565,980),(395,920,-740),(1060,-620,-205)),2,0,1⟩
/-- Rotation entry 3270 in the panel certificates modulo 83. -/
noncomputable def e83x3270 : Entry := ⟨((1060,520,395),(-620,565,920),(205,-980,740)),2,0,5⟩
/-- Rotation entry 3271 in the panel certificates modulo 83. -/
noncomputable def e83x3271 : Entry := ⟨((-340,-205,1180),(80,1220,235),(-1195,140,-320)),2,0,7⟩
/-- Rotation entry 3272 in the panel certificates modulo 83. -/
noncomputable def e83x3272 : Entry := ⟨((-1045,-220,640),(380,-1165,220),(560,380,1045)),2,0,24⟩
/-- Rotation entry 3273 in the panel certificates modulo 83. -/
noncomputable def e83x3273 : Entry := ⟨((-740,-395,920),(-980,520,-565),(205,1060,620)),2,0,35⟩
/-- Rotation entry 3274 in the panel certificates modulo 83. -/
noncomputable def e83x3274 : Entry := ⟨((220,-395,1160),(-1220,40,245),(115,1180,380)),2,0,38⟩
/-- Rotation entry 3275 in the panel certificates modulo 83. -/
noncomputable def e83x3275 : Entry := ⟨((1075,-620,-100),(380,800,-875),(500,725,880)),2,0,50⟩
/-- Rotation entry 3276 in the panel certificates modulo 83. -/
noncomputable def e83x3276 : Entry := ⟨((-235,-1180,-320),(1220,-205,-140),(80,-340,1195)),2,0,51⟩
/-- Rotation entry 3277 in the panel certificates modulo 83. -/
noncomputable def e83x3277 : Entry := ⟨((-340,80,1195),(-205,1220,-140),(-1180,-235,-320)),2,0,52⟩
/-- Rotation entry 3278 in the panel certificates modulo 83. -/
noncomputable def e83x3278 : Entry := ⟨((880,-725,500),(100,-620,-1075),(-875,-800,380)),2,0,56⟩
/-- Rotation entry 3279 in the panel certificates modulo 83. -/
noncomputable def e83x3279 : Entry := ⟨((-140,280,1205),(-755,-980,140),(-980,715,-280)),2,0,66⟩
/-- Rotation entry 3280 in the panel certificates modulo 83. -/
noncomputable def e83x3280 : Entry := ⟨((-1040,-320,605),(445,520,1040),(520,-1085,320)),2,0,72⟩
/-- Rotation entry 3281 in the panel certificates modulo 83. -/
noncomputable def e83x3281 : Entry := ⟨((-245,-380,1160),(-1220,115,-220),(40,1180,395)),2,0,73⟩
/-- Rotation entry 3282 in the panel certificates modulo 83. -/
noncomputable def e83x3282 : Entry := ⟨((270,-1215,30),(-786,-198,-945),(927,186,-810)),0,1,1⟩
/-- Rotation entry 3283 in the panel certificates modulo 83. -/
noncomputable def e83x3283 : Entry := ⟨((81,-1242,-30),(942,81,-810),(-810,-30,-945)),0,1,59⟩
/-- Rotation entry 3284 in the panel certificates modulo 83. -/
noncomputable def e83x3284 : Entry := ⟨((-198,-639,1050),(570,-990,-495),(-1089,-402,-450)),0,1,65⟩
/-- Rotation entry 3285 in the panel certificates modulo 83. -/
noncomputable def e83x3285 : Entry := ⟨((-990,-570,495),(-639,198,-1050),(-402,1089,450)),0,1,73⟩
/-- Rotation entry 3286 in the panel certificates modulo 83. -/
noncomputable def e83x3286 : Entry := ⟨((1110,-495,-270),(513,1134,30),(234,-138,1215)),0,1,81⟩
/-- Rotation entry 3287 in the panel certificates modulo 83. -/
noncomputable def e83x3287 : Entry := ⟨((-270,-30,1215),(-495,-1134,-138),(1110,-513,234)),0,6,1⟩
/-- Rotation entry 3288 in the panel certificates modulo 83. -/
noncomputable def e83x3288 : Entry := ⟨((-510,-1071,378),(-630,-78,-1071),(-945,630,510)),0,6,56⟩
/-- Rotation entry 3289 in the panel certificates modulo 83. -/
noncomputable def e83x3289 : Entry := ⟨((-830,-830,415),(-830,913,166),(-415,-166,-1162)),1,6,0⟩
/-- Rotation entry 3290 in the panel certificates modulo 83. -/
noncomputable def e83x3290 : Entry := ⟨((-830,415,830),(415,1162,-166),(-830,166,-913)),2,6,0⟩
/-- Rotation entry 3291 in the panel certificates modulo 83. -/
noncomputable def e83x3291 : Entry := ⟨((-166,-913,830),(1162,166,415),(415,-830,-830)),1,1,0⟩
/-- Rotation entry 3292 in the panel certificates modulo 83. -/
noncomputable def e83x3292 : Entry := ⟨((-450,630,975),(495,1050,-450),(1050,-225,630)),0,0,19⟩
/-- Rotation entry 3293 in the panel certificates modulo 83. -/
noncomputable def e83x3293 : Entry := ⟨((270,705,990),(-495,990,-570),(-1110,-270,495)),0,0,83⟩
/-- Rotation entry 3294 in the panel certificates modulo 83. -/
noncomputable def e83x3294 : Entry := ⟨((620,-565,920),(1060,520,-395),(-205,980,740)),1,0,6⟩
/-- Rotation entry 3295 in the panel certificates modulo 83. -/
noncomputable def e83x3295 : Entry := ⟨((-100,-1075,620),(875,380,800),(880,-500,-725)),1,0,52⟩
/-- Rotation entry 3296 in the panel certificates modulo 83. -/
noncomputable def e83x3296 : Entry := ⟨((755,140,980),(140,1205,-280),(-980,280,715)),1,0,62⟩
/-- Rotation entry 3297 in the panel certificates modulo 83. -/
noncomputable def e83x3297 : Entry := ⟨((1085,-520,320),(520,445,-1040),(-320,-1040,-605)),1,0,84⟩
/-- Rotation entry 3298 in the panel certificates modulo 83. -/
noncomputable def e83x3298 : Entry := ⟨((1060,-620,-205),(520,565,980),(-395,-920,740)),2,0,1⟩
/-- Rotation entry 3299 in the panel certificates modulo 83. -/
noncomputable def e83x3299 : Entry := ⟨((-340,-205,1180),(1195,-140,320),(-80,-1220,-235)),2,0,7⟩
/-- Rotation entry 3300 in the panel certificates modulo 83. -/
noncomputable def e83x3300 : Entry := ⟨((-380,-875,800),(-500,880,725),(1075,100,620)),2,0,45⟩
/-- Rotation entry 3301 in the panel certificates modulo 83. -/
noncomputable def e83x3301 : Entry := ⟨((-1160,-380,245),(395,-1180,40),(220,115,1220)),2,0,62⟩
/-- Rotation entry 3302 in the panel certificates modulo 83. -/
noncomputable def e83x3302 : Entry := ⟨((-140,280,1205),(-980,715,-280),(-755,-980,140)),2,0,66⟩
/-- Rotation entry 3303 in the panel certificates modulo 83. -/
noncomputable def e83x3303 : Entry := ⟨((-630,-450,975),(-705,1026,18),(810,543,774)),0,5,5⟩
/-- Rotation entry 3304 in the panel certificates modulo 83. -/
noncomputable def e83x3304 : Entry := ⟨((630,450,975),(975,234,-738),(450,-1137,234)),0,5,6⟩
/-- Rotation entry 3305 in the panel certificates modulo 83. -/
noncomputable def e83x3305 : Entry := ⟨((-450,234,1137),(-630,975,-450),(975,738,234)),0,5,7⟩
/-- Rotation entry 3306 in the panel certificates modulo 83. -/
noncomputable def e83x3306 : Entry := ⟨((270,-369,1158),(1110,558,-81),(-495,1050,450)),0,5,13⟩
/-- Rotation entry 3307 in the panel certificates modulo 83. -/
noncomputable def e83x3307 : Entry := ⟨((-570,198,1089),(-495,1050,-450),(-990,-639,-402)),0,5,14⟩
/-- Rotation entry 3308 in the panel certificates modulo 83. -/
noncomputable def e83x3308 : Entry := ⟨((-630,-1050,225),(-1050,657,126),(225,126,1218)),0,5,24⟩
/-- Rotation entry 3309 in the panel certificates modulo 83. -/
noncomputable def e83x3309 : Entry := ⟨((705,378,954),(-270,1185,-270),(-990,-54,753)),0,5,35⟩
/-- Rotation entry 3310 in the panel certificates modulo 83. -/
noncomputable def e83x3310 : Entry := ⟨((-30,-81,1242),(-945,810,30),(-810,-942,-81)),0,5,41⟩
/-- Rotation entry 3311 in the panel certificates modulo 83. -/
noncomputable def e83x3311 : Entry := ⟨((810,-81,942),(30,1242,81),(945,30,-810)),0,5,45⟩
/-- Rotation entry 3312 in the panel certificates modulo 83. -/
noncomputable def e83x3312 : Entry := ⟨((270,-927,-786),(1215,186,198),(-30,-810,945)),0,5,56⟩
/-- Rotation entry 3313 in the panel certificates modulo 83. -/
noncomputable def e83x3313 : Entry := ⟨((450,-402,1089),(1050,639,-198),(495,-990,-570)),0,5,66⟩
/-- Rotation entry 3314 in the panel certificates modulo 83. -/
noncomputable def e83x3314 : Entry := ⟨((-270,-990,705),(-1185,54,-378),(270,-753,-954)),0,5,81⟩
/-- Rotation entry 3315 in the panel certificates modulo 83. -/
noncomputable def e83x3315 : Entry := ⟨((565,172,1096),(620,971,-472),(-920,760,355)),1,5,53⟩
/-- Rotation entry 3316 in the panel certificates modulo 83. -/
noncomputable def e83x3316 : Entry := ⟨((-700,-1024,-107),(-1000,707,-224),(245,-40,-1220)),2,5,53⟩
/-- Rotation entry 3317 in the panel certificates modulo 83. -/
noncomputable def e83x3317 : Entry := ⟨((640,451,968),(-220,1160,-395),(-1045,32,676)),2,5,59⟩
/-- Rotation entry 3318 in the panel certificates modulo 83. -/
noncomputable def e83x3318 : Entry := ⟨((-975,630,-450),(-450,-1050,-495),(630,225,-1050)),0,0,22⟩
/-- Rotation entry 3319 in the panel certificates modulo 83. -/
noncomputable def e83x3319 : Entry := ⟨((270,705,-990),(495,-990,-570),(-1110,-270,-495)),0,0,66⟩
/-- Rotation entry 3320 in the panel certificates modulo 83. -/
noncomputable def e83x3320 : Entry := ⟨((205,1180,-340),(-1220,235,80),(-140,-320,-1195)),2,0,26⟩
/-- Rotation entry 3321 in the panel certificates modulo 83. -/
noncomputable def e83x3321 : Entry := ⟨((740,-205,-980),(920,620,565),(395,-1060,520)),2,0,27⟩
/-- Rotation entry 3322 in the panel certificates modulo 83. -/
noncomputable def e83x3322 : Entry := ⟨((-80,1195,-340),(-1220,-140,-205),(235,-320,-1180)),2,0,41⟩
/-- Rotation entry 3323 in the panel certificates modulo 83. -/
noncomputable def e83x3323 : Entry := ⟨((500,-880,-725),(-1075,-100,-620),(380,875,-800)),2,0,45⟩
/-- Rotation entry 3324 in the panel certificates modulo 83. -/
noncomputable def e83x3324 : Entry := ⟨((1089,-450,-402),(-198,-1050,639),(-570,-495,-990)),0,3,69⟩
/-- Rotation entry 3325 in the panel certificates modulo 83. -/
noncomputable def e83x3325 : Entry := ⟨((-716,115,-1012),(115,-1220,-220),(1012,220,-691)),2,3,70⟩
/-- Rotation entry 3326 in the panel certificates modulo 83. -/
noncomputable def e83x3326 : Entry := ⟨((-913,166,-830),(-166,1162,415),(830,415,-830)),4,1,0⟩
/-- Rotation entry 3327 in the panel certificates modulo 83. -/
noncomputable def e83x3327 : Entry := ⟨((-810,705,-630),(-945,-630,510),(30,-810,-945)),0,0,47⟩
/-- Rotation entry 3328 in the panel certificates modulo 83. -/
noncomputable def e83x3328 : Entry := ⟨((495,270,-1110),(990,-705,270),(570,990,495)),0,0,64⟩
/-- Rotation entry 3329 in the panel certificates modulo 83. -/
noncomputable def e83x3329 : Entry := ⟨((-495,-270,-1110),(-570,-990,495),(-990,705,270)),0,0,70⟩
/-- Rotation entry 3330 in the panel certificates modulo 83. -/
noncomputable def e83x3330 : Entry := ⟨((-705,-270,-990),(-270,-1110,495),(990,-495,-570)),0,0,76⟩
/-- Rotation entry 3331 in the panel certificates modulo 83. -/
noncomputable def e83x3331 : Entry := ⟨((205,740,-980),(620,-920,-565),(-1060,-395,-520)),3,0,7⟩
/-- Rotation entry 3332 in the panel certificates modulo 83. -/
noncomputable def e83x3332 : Entry := ⟨((565,620,-920),(520,-1060,-395),(-980,-205,-740)),3,0,20⟩
/-- Rotation entry 3333 in the panel certificates modulo 83. -/
noncomputable def e83x3333 : Entry := ⟨((560,1045,380),(-1045,640,-220),(380,220,-1165)),3,0,27⟩
/-- Rotation entry 3334 in the panel certificates modulo 83. -/
noncomputable def e83x3334 : Entry := ⟨((-205,-620,-1060),(-980,-565,520),(740,-920,395)),3,0,32⟩
/-- Rotation entry 3335 in the panel certificates modulo 83. -/
noncomputable def e83x3335 : Entry := ⟨((245,700,-1000),(-700,-755,-700),(-1000,700,245)),3,0,35⟩
/-- Rotation entry 3336 in the panel certificates modulo 83. -/
noncomputable def e83x3336 : Entry := ⟨((320,1180,-235),(-1195,340,80),(140,205,1220)),3,0,37⟩
/-- Rotation entry 3337 in the panel certificates modulo 83. -/
noncomputable def e83x3337 : Entry := ⟨((1180,320,235),(-205,-140,1220),(-340,1195,80)),3,0,42⟩
/-- Rotation entry 3338 in the panel certificates modulo 83. -/
noncomputable def e83x3338 : Entry := ⟨((-280,835,-880),(-355,-920,-760),(1160,-80,-445)),3,0,59⟩
/-- Rotation entry 3339 in the panel certificates modulo 83. -/
noncomputable def e83x3339 : Entry := ⟨((-320,1040,-605),(-1085,-520,-320),(520,-445,-1040)),3,0,62⟩
/-- Rotation entry 3340 in the panel certificates modulo 83. -/
noncomputable def e83x3340 : Entry := ⟨((-755,980,-140),(140,280,1205),(980,715,-280)),3,0,63⟩
/-- Rotation entry 3341 in the panel certificates modulo 83. -/
noncomputable def e83x3341 : Entry := ⟨((-980,140,-755),(280,1205,-140),(715,-280,-980)),3,0,73⟩
/-- Rotation entry 3342 in the panel certificates modulo 83. -/
noncomputable def e83x3342 : Entry := ⟨((-245,380,-1160),(40,-1180,-395),(-1220,-115,220)),3,0,80⟩
/-- Rotation entry 3343 in the panel certificates modulo 83. -/
noncomputable def e83x3343 : Entry := ⟨((1050,225,-630),(666,-462,945),(63,1134,510)),0,1,14⟩
/-- Rotation entry 3344 in the panel certificates modulo 83. -/
noncomputable def e83x3344 : Entry := ⟨((975,450,630),(-774,543,810),(-18,1026,-705)),0,1,26⟩
/-- Rotation entry 3345 in the panel certificates modulo 83. -/
noncomputable def e83x3345 : Entry := ⟨((1071,78,630),(-378,1071,510),(510,630,-945)),0,1,41⟩
/-- Rotation entry 3346 in the panel certificates modulo 83. -/
noncomputable def e83x3346 : Entry := ⟨((159,-738,-990),(-1062,-591,270),(630,-810,705)),0,1,45⟩
/-- Rotation entry 3347 in the panel certificates modulo 83. -/
noncomputable def e83x3347 : Entry := ⟨((-138,-234,-1215),(-495,-1110,270),(1134,-513,-30)),0,1,72⟩
/-- Rotation entry 3348 in the panel certificates modulo 83. -/
noncomputable def e83x3348 : Entry := ⟨((913,-830,-166),(-830,-830,-415),(166,415,-1162)),2,2,0⟩
/-- Rotation entry 3349 in the panel certificates modulo 83. -/
noncomputable def e83x3349 : Entry := ⟨((920,-80,-835),(-355,-1160,-280),(-760,445,-880)),3,0,8⟩
/-- Rotation entry 3350 in the panel certificates modulo 83. -/
noncomputable def e83x3350 : Entry := ⟨((1075,-100,-620),(380,-875,800),(-500,-880,-725)),3,0,44⟩
/-- Rotation entry 3351 in the panel certificates modulo 83. -/
noncomputable def e83x3351 : Entry := ⟨((80,340,-1195),(-1220,-205,-140),(-235,1180,320)),3,0,54⟩
/-- Rotation entry 3352 in the panel certificates modulo 83. -/
noncomputable def e83x3352 : Entry := ⟨((520,1085,-320),(-445,520,1040),(-1040,320,-605)),3,0,69⟩
/-- Rotation entry 3353 in the panel certificates modulo 83. -/
noncomputable def e83x3353 : Entry := ⟨((-620,800,-725),(-1075,-380,500),(-100,-875,-880)),3,0,75⟩
/-- Rotation entry 3354 in the panel certificates modulo 83. -/
noncomputable def e83x3354 : Entry := ⟨((320,-1085,-520),(-1040,-520,445),(-605,320,-1040)),3,0,77⟩
/-- Rotation entry 3355 in the panel certificates modulo 83. -/
noncomputable def e83x3355 : Entry := ⟨((126,1050,-657),(-1218,225,126),(225,630,1050)),0,2,7⟩
/-- Rotation entry 3356 in the panel certificates modulo 83. -/
noncomputable def e83x3356 : Entry := ⟨((1137,-450,-234),(450,630,975),(-234,-975,738)),0,2,14⟩
/-- Rotation entry 3357 in the panel certificates modulo 83. -/
noncomputable def e83x3357 : Entry := ⟨((1137,450,-234),(-234,975,738),(450,-630,975)),0,2,20⟩
/-- Rotation entry 3358 in the panel certificates modulo 83. -/
noncomputable def e83x3358 : Entry := ⟨((1158,-270,369),(81,1110,558),(450,495,-1050)),0,2,26⟩
/-- Rotation entry 3359 in the panel certificates modulo 83. -/
noncomputable def e83x3359 : Entry := ⟨((753,990,54),(270,-270,1185),(-954,705,378)),0,2,33⟩
/-- Rotation entry 3360 in the panel certificates modulo 83. -/
noncomputable def e83x3360 : Entry := ⟨((63,-1050,-666),(-1134,225,-462),(510,630,-945)),0,2,41⟩
/-- Rotation entry 3361 in the panel certificates modulo 83. -/
noncomputable def e83x3361 : Entry := ⟨((1071,-630,78),(510,945,630),(378,510,-1071)),0,2,45⟩
/-- Rotation entry 3362 in the panel certificates modulo 83. -/
noncomputable def e83x3362 : Entry := ⟨((63,1050,-666),(-1134,-225,-462),(-510,630,945)),0,2,50⟩
/-- Rotation entry 3363 in the panel certificates modulo 83. -/
noncomputable def e83x3363 : Entry := ⟨((1062,-630,-159),(-270,-705,990),(-591,-810,-738)),0,2,66⟩
/-- Rotation entry 3364 in the panel certificates modulo 83. -/
noncomputable def e83x3364 : Entry := ⟨((1089,450,402),(198,-1050,639),(-570,495,990)),0,2,72⟩
/-- Rotation entry 3365 in the panel certificates modulo 83. -/
noncomputable def e83x3365 : Entry := ⟨((1158,-450,-81),(-369,-1050,558),(270,495,1110)),0,2,73⟩
/-- Rotation entry 3366 in the panel certificates modulo 83. -/
noncomputable def e83x3366 : Entry := ⟨((-990,570,-495),(207,990,726),(726,495,-882)),0,2,80⟩
/-- Rotation entry 3367 in the panel certificates modulo 83. -/
noncomputable def e83x3367 : Entry := ⟨((630,-1050,-225),(-450,-495,1050),(975,450,630)),0,0,26⟩
/-- Rotation entry 3368 in the panel certificates modulo 83. -/
noncomputable def e83x3368 : Entry := ⟨((520,-565,-980),(-395,920,-740),(1060,620,205)),3,0,4⟩
/-- Rotation entry 3369 in the panel certificates modulo 83. -/
noncomputable def e83x3369 : Entry := ⟨((395,-1160,-220),(-40,-245,1220),(1180,380,115)),3,0,45⟩
/-- Rotation entry 3370 in the panel certificates modulo 83. -/
noncomputable def e83x3370 : Entry := ⟨((-755,140,-980),(-980,-280,715),(140,-1205,-280)),3,0,84⟩
/-- Rotation entry 3371 in the panel certificates modulo 83. -/
noncomputable def e83x3371 : Entry := ⟨((234,1215,-138),(513,30,1134),(-1110,270,495)),0,2,63⟩
/-- Rotation entry 3372 in the panel certificates modulo 83. -/
noncomputable def e83x3372 : Entry := ⟨((-166,-830,-913),(-1162,415,-166),(-415,-830,830)),3,2,0⟩
/-- Rotation entry 3373 in the panel certificates modulo 83. -/
noncomputable def e83x3373 : Entry := ⟨((1060,620,205),(-520,565,980),(-395,920,-740)),3,0,4⟩
/-- Rotation entry 3374 in the panel certificates modulo 83. -/
noncomputable def e83x3374 : Entry := ⟨((-450,-630,-975),(1137,-450,-234),(234,975,-738)),0,2,14⟩
/-- Rotation entry 3375 in the panel certificates modulo 83. -/
noncomputable def e83x3375 : Entry := ⟨((-1012,220,-691),(-115,-1220,-220),(716,115,-1012)),3,2,71⟩
/-- Rotation entry 3376 in the panel certificates modulo 83. -/
noncomputable def e83x3376 : Entry := ⟨((1160,280,-355),(-445,880,-760),(-80,-835,-920)),3,0,26⟩
/-- Rotation entry 3377 in the panel certificates modulo 83. -/
noncomputable def e83x3377 : Entry := ⟨((115,-1180,-380),(-1220,-40,-245),(220,395,-1160)),3,0,39⟩
/-- Rotation entry 3378 in the panel certificates modulo 83. -/
noncomputable def e83x3378 : Entry := ⟨((875,880,-100),(-380,500,1075),(-800,725,-620)),3,0,68⟩
/-- Rotation entry 3379 in the panel certificates modulo 83. -/
noncomputable def e83x3379 : Entry := ⟨((-380,245,-1160),(115,1220,220),(-1180,40,395)),3,0,71⟩
/-- Rotation entry 3380 in the panel certificates modulo 83. -/
noncomputable def e83x3380 : Entry := ⟨((40,-1180,-395),(245,-380,1160),(1220,115,-220)),3,0,80⟩
/-- Rotation entry 3381 in the panel certificates modulo 83. -/
noncomputable def e83x3381 : Entry := ⟨((810,30,-945),(927,-270,786),(186,1215,198)),0,2,37⟩
/-- Rotation entry 3382 in the panel certificates modulo 83. -/
noncomputable def e83x3382 : Entry := ⟨((81,30,-1242),(-810,945,-30),(-942,-810,-81)),0,2,60⟩
/-- Rotation entry 3383 in the panel certificates modulo 83. -/
noncomputable def e83x3383 : Entry := ⟨((-753,-270,-954),(54,1185,-378),(990,-270,-705)),0,2,61⟩
/-- Rotation entry 3384 in the panel certificates modulo 83. -/
noncomputable def e83x3384 : Entry := ⟨((378,1185,54),(705,-270,990),(954,-270,-753)),0,2,74⟩
/-- Rotation entry 3385 in the panel certificates modulo 83. -/
noncomputable def e83x3385 : Entry := ⟨((1062,630,-159),(-591,810,-738),(270,-705,-990)),0,2,82⟩
/-- Rotation entry 3386 in the panel certificates modulo 83. -/
noncomputable def e83x3386 : Entry := ⟨((-395,-220,-1160),(-676,1045,32),(968,640,-451)),3,2,50⟩
/-- Rotation entry 3387 in the panel certificates modulo 83. -/
noncomputable def e83x3387 : Entry := ⟨((-868,-740,-499),(755,-980,140),(476,205,-1132)),3,2,63⟩
/-- Rotation entry 3388 in the panel certificates modulo 83. -/
noncomputable def e83x3388 : Entry := ⟨((-415,830,-830),(-1162,-166,415),(-166,-913,-830)),2,1,0⟩
/-- Rotation entry 3389 in the panel certificates modulo 83. -/
noncomputable def e83x3389 : Entry := ⟨((-270,-270,-1185),(30,-1215,270),(1215,-30,-270)),0,0,31⟩
/-- Rotation entry 3390 in the panel certificates modulo 83. -/
noncomputable def e83x3390 : Entry := ⟨((1050,450,-495),(-369,1158,270),(-558,81,-1110)),0,1,7⟩
/-- Rotation entry 3391 in the panel certificates modulo 83. -/
noncomputable def e83x3391 : Entry := ⟨((-18,1026,-705),(-774,543,810),(975,450,630)),0,1,26⟩
/-- Rotation entry 3392 in the panel certificates modulo 83. -/
noncomputable def e83x3392 : Entry := ⟨((786,-927,-270),(-945,-810,30),(-198,186,-1215)),0,1,50⟩
/-- Rotation entry 3393 in the panel certificates modulo 83. -/
noncomputable def e83x3393 : Entry := ⟨((81,1158,-450),(-1110,270,495),(-558,-369,-1050)),0,1,63⟩
/-- Rotation entry 3394 in the panel certificates modulo 83. -/
noncomputable def e83x3394 : Entry := ⟨((-726,207,-990),(-882,-726,495),(-495,990,570)),0,1,66⟩
/-- Rotation entry 3395 in the panel certificates modulo 83. -/
noncomputable def e83x3395 : Entry := ⟨((558,369,-1050),(-81,-1158,-450),(-1110,270,-495)),0,1,82⟩
/-- Rotation entry 3396 in the panel certificates modulo 83. -/
noncomputable def e83x3396 : Entry := ⟨((450,495,-1050),(1158,-270,369),(-81,-1110,-558)),0,2,26⟩
/-- Rotation entry 3397 in the panel certificates modulo 83. -/
noncomputable def e83x3397 : Entry := ⟨((63,1050,-666),(1134,225,462),(-510,630,945)),0,2,50⟩
/-- Rotation entry 3398 in the panel certificates modulo 83. -/
noncomputable def e83x3398 : Entry := ⟨((445,1160,-80),(248,-11,1220),(-1136,452,235)),3,1,41⟩
/-- Rotation entry 3399 in the panel certificates modulo 83. -/
noncomputable def e83x3399 : Entry := ⟨((-725,620,-800),(-404,725,928),(928,800,-221)),3,2,66⟩
/-- Rotation entry 3400 in the panel certificates modulo 83. -/
noncomputable def e83x3400 : Entry := ⟨((-1215,30,-270),(30,-1215,-270),(270,270,-1185)),0,0,32⟩
/-- Rotation entry 3401 in the panel certificates modulo 83. -/
noncomputable def e83x3401 : Entry := ⟨((-30,-1215,-270),(-1215,-30,270),(-270,270,-1185)),0,0,33⟩
/-- Rotation entry 3402 in the panel certificates modulo 83. -/
noncomputable def e83x3402 : Entry := ⟨((1218,-225,-126),(126,1050,-657),(-225,-630,-1050)),0,2,7⟩
/-- Rotation entry 3403 in the panel certificates modulo 83. -/
noncomputable def e83x3403 : Entry := ⟨((-270,-990,-705),(-495,-570,990),(-1110,495,-270)),0,0,62⟩
/-- Rotation entry 3404 in the panel certificates modulo 83. -/
noncomputable def e83x3404 : Entry := ⟨((-520,-1040,-445),(-1085,320,520),(-320,605,-1040)),3,0,82⟩
/-- Rotation entry 3405 in the panel certificates modulo 83. -/
noncomputable def e83x3405 : Entry := ⟨((-63,-1134,-510),(-666,462,-945),(1050,225,-630)),0,1,14⟩
/-- Rotation entry 3406 in the panel certificates modulo 83. -/
noncomputable def e83x3406 : Entry := ⟨((166,1162,-415),(913,166,830),(-830,415,830)),2,4,0⟩
/-- Rotation entry 3407 in the panel certificates modulo 83. -/
noncomputable def e83x3407 : Entry := ⟨((-830,-166,-913),(415,-1162,-166),(830,415,-830)),4,5,0⟩
/-- Rotation entry 3408 in the panel certificates modulo 83. -/
noncomputable def e83x3408 : Entry := ⟨((-630,810,705),(510,945,-630),(-945,-30,-810)),0,0,51⟩
/-- Rotation entry 3409 in the panel certificates modulo 83. -/
noncomputable def e83x3409 : Entry := ⟨((-1060,205,620),(-395,740,-920),(-520,-980,-565)),3,0,1⟩
/-- Rotation entry 3410 in the panel certificates modulo 83. -/
noncomputable def e83x3410 : Entry := ⟨((-755,-700,700),(700,245,1000),(-700,1000,245)),3,0,3⟩
/-- Rotation entry 3411 in the panel certificates modulo 83. -/
noncomputable def e83x3411 : Entry := ⟨((-380,-1165,220),(560,-380,-1045),(-1045,220,-640)),3,0,25⟩
/-- Rotation entry 3412 in the panel certificates modulo 83. -/
noncomputable def e83x3412 : Entry := ⟨((-920,740,-395),(620,205,-1060),(-565,-980,-520)),3,0,31⟩
/-- Rotation entry 3413 in the panel certificates modulo 83. -/
noncomputable def e83x3413 : Entry := ⟨((-700,-755,-700),(245,700,-1000),(1000,-700,-245)),3,0,35⟩
/-- Rotation entry 3414 in the panel certificates modulo 83. -/
noncomputable def e83x3414 : Entry := ⟨((-245,-40,-1220),(1160,-395,-220),(-380,-1180,115)),3,0,52⟩
/-- Rotation entry 3415 in the panel certificates modulo 83. -/
noncomputable def e83x3415 : Entry := ⟨((-1220,-205,-140),(-235,1180,320),(-80,-340,1195)),3,0,54⟩
/-- Rotation entry 3416 in the panel certificates modulo 83. -/
noncomputable def e83x3416 : Entry := ⟨((-1134,138,495),(30,1215,-270),(-513,-234,-1110)),0,1,34⟩
/-- Rotation entry 3417 in the panel certificates modulo 83. -/
noncomputable def e83x3417 : Entry := ⟨((-705,-990,-270),(-378,-54,1185),(-954,753,-270)),0,1,78⟩
/-- Rotation entry 3418 in the panel certificates modulo 83. -/
noncomputable def e83x3418 : Entry := ⟨((-1110,513,234),(495,1134,-138),(270,30,1215)),0,5,2⟩
/-- Rotation entry 3419 in the panel certificates modulo 83. -/
noncomputable def e83x3419 : Entry := ⟨((-450,-234,-1137),(975,-738,-234),(630,975,-450)),0,5,10⟩
/-- Rotation entry 3420 in the panel certificates modulo 83. -/
noncomputable def e83x3420 : Entry := ⟨((30,270,-1215),(810,-927,-186),(-945,-786,-198)),0,5,29⟩
/-- Rotation entry 3421 in the panel certificates modulo 83. -/
noncomputable def e83x3421 : Entry := ⟨((-990,54,-753),(705,-378,-954),(-270,-1185,270)),0,5,30⟩
/-- Rotation entry 3422 in the panel certificates modulo 83. -/
noncomputable def e83x3422 : Entry := ⟨((-920,-835,-80),(395,-536,1052),(-740,752,661)),3,5,6⟩
/-- Rotation entry 3423 in the panel certificates modulo 83. -/
noncomputable def e83x3423 : Entry := ⟨((-355,-1160,-280),(280,203,-1196),(-1160,404,-203)),3,5,8⟩
/-- Rotation entry 3424 in the panel certificates modulo 83. -/
noncomputable def e83x3424 : Entry := ⟨((-1050,-225,630),(495,-1050,450),(-450,-630,-975)),0,0,14⟩
/-- Rotation entry 3425 in the panel certificates modulo 83. -/
noncomputable def e83x3425 : Entry := ⟨((-80,-235,-1220),(-340,1180,-205),(-1195,-320,140)),3,0,5⟩
/-- Rotation entry 3426 in the panel certificates modulo 83. -/
noncomputable def e83x3426 : Entry := ⟨((-1195,-80,-340),(-320,-235,1180),(-140,1220,205)),3,0,57⟩
/-- Rotation entry 3427 in the panel certificates modulo 83. -/
noncomputable def e83x3427 : Entry := ⟨((-220,-1220,-115),(1160,-245,380),(395,40,-1180)),3,0,83⟩
/-- Rotation entry 3428 in the panel certificates modulo 83. -/
noncomputable def e83x3428 : Entry := ⟨((-1242,-81,30),(-30,810,945),(-81,942,-810)),0,1,47⟩
/-- Rotation entry 3429 in the panel certificates modulo 83. -/
noncomputable def e83x3429 : Entry := ⟨((-1089,-402,-450),(-570,990,495),(198,639,-1050)),0,1,65⟩
/-- Rotation entry 3430 in the panel certificates modulo 83. -/
noncomputable def e83x3430 : Entry := ⟨((-705,-990,-270),(-378,-54,1185),(954,-753,270)),0,1,78⟩
/-- Rotation entry 3431 in the panel certificates modulo 83. -/
noncomputable def e83x3431 : Entry := ⟨((705,-810,-630),(-270,591,-1062),(-990,-738,-159)),0,5,40⟩
/-- Rotation entry 3432 in the panel certificates modulo 83. -/
noncomputable def e83x3432 : Entry := ⟨((30,-1242,-81),(945,-30,810),(810,81,-942)),0,5,44⟩
/-- Rotation entry 3433 in the panel certificates modulo 83. -/
noncomputable def e83x3433 : Entry := ⟨((495,-882,-726),(570,-495,990),(-990,-726,207)),0,5,61⟩
/-- Rotation entry 3434 in the panel certificates modulo 83. -/
noncomputable def e83x3434 : Entry := ⟨((-810,-738,591),(630,159,1062),(705,-990,-270)),0,5,75⟩
/-- Rotation entry 3435 in the panel certificates modulo 83. -/
noncomputable def e83x3435 : Entry := ⟨((-1215,-234,138),(-270,1110,-495),(-30,-513,-1134)),0,5,77⟩
/-- Rotation entry 3436 in the panel certificates modulo 83. -/
noncomputable def e83x3436 : Entry := ⟨((980,520,565),(205,-1060,620),(740,-395,-920)),4,0,29⟩
/-- Rotation entry 3437 in the panel certificates modulo 83. -/
noncomputable def e83x3437 : Entry := ⟨((-320,1085,-520),(-605,320,1040),(1040,520,445)),4,0,74⟩
/-- Rotation entry 3438 in the panel certificates modulo 83. -/
noncomputable def e83x3438 : Entry := ⟨((402,639,990),(1089,198,-570),(-450,1050,-495)),0,4,28⟩
/-- Rotation entry 3439 in the panel certificates modulo 83. -/
noncomputable def e83x3439 : Entry := ⟨((159,738,990),(-630,-810,705),(1062,-591,270)),0,4,44⟩
/-- Rotation entry 3440 in the panel certificates modulo 83. -/
noncomputable def e83x3440 : Entry := ⟨((-159,1062,-630),(-738,-591,-810),(990,-270,-705)),0,4,61⟩
/-- Rotation entry 3441 in the panel certificates modulo 83. -/
noncomputable def e83x3441 : Entry := ⟨((-270,1110,-495),(-369,-558,-1050),(1158,81,-450)),0,4,77⟩
/-- Rotation entry 3442 in the panel certificates modulo 83. -/
noncomputable def e83x3442 : Entry := ⟨((630,705,810),(975,18,-774),(-450,1026,-543)),0,6,41⟩
/-- Rotation entry 3443 in the panel certificates modulo 83. -/
noncomputable def e83x3443 : Entry := ⟨((270,1062,-591),(-990,-159,-738),(-705,630,810)),0,6,57⟩
/-- Rotation entry 3444 in the panel certificates modulo 83. -/
noncomputable def e83x3444 : Entry := ⟨((-140,1220,-205),(-764,77,980),(-973,-236,-740)),4,4,39⟩
/-- Rotation entry 3445 in the panel certificates modulo 83. -/
noncomputable def e83x3445 : Entry := ⟨((-172,1096,565),(-971,-472,620),(-760,355,-920)),4,4,55⟩
/-- Rotation entry 3446 in the panel certificates modulo 83. -/
noncomputable def e83x3446 : Entry := ⟨((205,980,740),(-1060,520,-395),(-620,-565,920)),4,0,11⟩
/-- Rotation entry 3447 in the panel certificates modulo 83. -/
noncomputable def e83x3447 : Entry := ⟨((1160,355,280),(80,-920,835),(-445,760,880)),4,0,22⟩
/-- Rotation entry 3448 in the panel certificates modulo 83. -/
noncomputable def e83x3448 : Entry := ⟨((205,1220,140),(-1180,235,-320),(-340,-80,1195)),4,0,43⟩
/-- Rotation entry 3449 in the panel certificates modulo 83. -/
noncomputable def e83x3449 : Entry := ⟨((520,1040,-445),(320,-605,-1040),(1085,-320,520)),4,0,63⟩
/-- Rotation entry 3450 in the panel certificates modulo 83. -/
noncomputable def e83x3450 : Entry := ⟨((-270,30,1215),(-1110,-513,-234),(-495,1134,-138)),0,5,3⟩
/-- Rotation entry 3451 in the panel certificates modulo 83. -/
noncomputable def e83x3451 : Entry := ⟨((-630,1050,225),(-945,-666,462),(-510,-63,-1134)),0,5,26⟩
/-- Rotation entry 3452 in the panel certificates modulo 83. -/
noncomputable def e83x3452 : Entry := ⟨((705,810,630),(990,-738,-159),(270,591,-1062)),0,5,37⟩
/-- Rotation entry 3453 in the panel certificates modulo 83. -/
noncomputable def e83x3453 : Entry := ⟨((270,786,-927),(1215,-198,186),(30,945,810)),0,5,52⟩
/-- Rotation entry 3454 in the panel certificates modulo 83. -/
noncomputable def e83x3454 : Entry := ⟨((975,18,774),(-630,-705,810),(-450,1026,543)),0,5,55⟩
/-- Rotation entry 3455 in the panel certificates modulo 83. -/
noncomputable def e83x3455 : Entry := ⟨((-560,323,1064),(-380,1064,-523),(1045,560,380)),4,5,10⟩
/-- Rotation entry 3456 in the panel certificates modulo 83. -/
noncomputable def e83x3456 : Entry := ⟨((725,976,268),(500,-632,949),(880,-445,-760)),4,5,17⟩
/-- Rotation entry 3457 in the panel certificates modulo 83. -/
noncomputable def e83x3457 : Entry := ⟨((-40,-707,1024),(1220,-224,-107),(245,1000,700)),4,5,34⟩
/-- Rotation entry 3458 in the panel certificates modulo 83. -/
noncomputable def e83x3458 : Entry := ⟨((-605,1088,-16),(-880,-500,-725),(640,341,-1012)),4,5,53⟩
/-- Rotation entry 3459 in the panel certificates modulo 83. -/
noncomputable def e83x3459 : Entry := ⟨((280,980,-715),(835,-688,-616),(880,341,812)),4,6,61⟩
/-- Rotation entry 3460 in the panel certificates modulo 83. -/
noncomputable def e83x3460 : Entry := ⟨((830,415,-830),(-913,166,-830),(166,-1162,-415)),4,1,0⟩
/-- Rotation entry 3461 in the panel certificates modulo 83. -/
noncomputable def e83x3461 : Entry := ⟨((80,1220,-235),(1195,-140,-320),(340,205,1180)),1,0,8⟩
/-- Rotation entry 3462 in the panel certificates modulo 83. -/
noncomputable def e83x3462 : Entry := ⟨((1045,640,220),(560,-1045,380),(-380,220,1165)),1,0,21⟩
/-- Rotation entry 3463 in the panel certificates modulo 83. -/
noncomputable def e83x3463 : Entry := ⟨((-395,520,1060),(920,-565,620),(740,980,-205)),1,0,26⟩
/-- Rotation entry 3464 in the panel certificates modulo 83. -/
noncomputable def e83x3464 : Entry := ⟨((-220,1160,395),(1220,245,-40),(-115,380,-1180)),1,0,37⟩
/-- Rotation entry 3465 in the panel certificates modulo 83. -/
noncomputable def e83x3465 : Entry := ⟨((-920,355,760),(-835,-280,-880),(80,1160,-445)),1,0,47⟩
/-- Rotation entry 3466 in the panel certificates modulo 83. -/
noncomputable def e83x3466 : Entry := ⟨((-80,1195,340),(1220,140,-205),(235,-320,1180)),1,0,55⟩
/-- Rotation entry 3467 in the panel certificates modulo 83. -/
noncomputable def e83x3467 : Entry := ⟨((320,1085,-520),(1040,-520,-445),(605,320,1040)),1,0,79⟩
/-- Rotation entry 3468 in the panel certificates modulo 83. -/
noncomputable def e83x3468 : Entry := ⟨((355,1160,280),(920,-80,-835),(760,-445,880)),3,0,8⟩
/-- Rotation entry 3469 in the panel certificates modulo 83. -/
noncomputable def e83x3469 : Entry := ⟨((-640,1045,-220),(1045,560,-380),(220,380,1165)),3,0,9⟩
/-- Rotation entry 3470 in the panel certificates modulo 83. -/
noncomputable def e83x3470 : Entry := ⟨((-445,880,-760),(1160,280,-355),(80,835,920)),3,0,26⟩
/-- Rotation entry 3471 in the panel certificates modulo 83. -/
noncomputable def e83x3471 : Entry := ⟨((-1045,640,-220),(-380,-220,1165),(560,1045,380)),3,0,27⟩
/-- Rotation entry 3472 in the panel certificates modulo 83. -/
noncomputable def e83x3472 : Entry := ⟨((-245,1220,40),(380,115,-1180),(-1160,-220,-395)),3,0,47⟩
/-- Rotation entry 3473 in the panel certificates modulo 83. -/
noncomputable def e83x3473 : Entry := ⟨((620,1075,-100),(725,-500,-880),(800,-380,875)),3,0,60⟩
/-- Rotation entry 3474 in the panel certificates modulo 83. -/
noncomputable def e83x3474 : Entry := ⟨((-800,725,-620),(-875,-880,100),(-380,500,1075)),3,0,68⟩
/-- Rotation entry 3475 in the panel certificates modulo 83. -/
noncomputable def e83x3475 : Entry := ⟨((198,570,1089),(1050,495,-450),(639,-990,402)),0,2,12⟩
/-- Rotation entry 3476 in the panel certificates modulo 83. -/
noncomputable def e83x3476 : Entry := ⟨((774,810,-543),(-975,630,-450),(-18,705,1026)),0,2,22⟩
/-- Rotation entry 3477 in the panel certificates modulo 83. -/
noncomputable def e83x3477 : Entry := ⟨((234,450,1137),(738,-975,234),(975,630,-450)),0,2,27⟩
/-- Rotation entry 3478 in the panel certificates modulo 83. -/
noncomputable def e83x3478 : Entry := ⟨((-630,-705,810),(1062,-270,591),(-159,990,738)),0,2,55⟩
/-- Rotation entry 3479 in the panel certificates modulo 83. -/
noncomputable def e83x3479 : Entry := ⟨((-810,945,-30),(81,30,-1242),(942,810,81)),0,2,60⟩
/-- Rotation entry 3480 in the panel certificates modulo 83. -/
noncomputable def e83x3480 : Entry := ⟨((-1062,630,159),(-591,-810,-738),(270,705,-990)),0,2,66⟩
/-- Rotation entry 3481 in the panel certificates modulo 83. -/
noncomputable def e83x3481 : Entry := ⟨((-1089,450,-402),(570,495,-990),(198,1050,639)),0,2,68⟩
/-- Rotation entry 3482 in the panel certificates modulo 83. -/
noncomputable def e83x3482 : Entry := ⟨((378,1185,54),(-705,270,-990),(954,-270,-753)),0,2,74⟩
/-- Rotation entry 3483 in the panel certificates modulo 83. -/
noncomputable def e83x3483 : Entry := ⟨((630,975,450),(705,18,-1026),(-810,774,-543)),0,5,9⟩
/-- Rotation entry 3484 in the panel certificates modulo 83. -/
noncomputable def e83x3484 : Entry := ⟨((630,225,1050),(1050,126,-657),(-225,1218,-126)),0,5,21⟩
/-- Rotation entry 3485 in the panel certificates modulo 83. -/
noncomputable def e83x3485 : Entry := ⟨((-510,63,1134),(-630,-1050,-225),(945,-666,462)),0,5,23⟩
/-- Rotation entry 3486 in the panel certificates modulo 83. -/
noncomputable def e83x3486 : Entry := ⟨((810,591,738),(630,-1062,159),(-705,-270,990)),0,5,79⟩
/-- Rotation entry 3487 in the panel certificates modulo 83. -/
noncomputable def e83x3487 : Entry := ⟨((676,1045,-32),(968,-640,-451),(395,-220,1160)),1,2,41⟩
/-- Rotation entry 3488 in the panel certificates modulo 83. -/
noncomputable def e83x3488 : Entry := ⟨((884,760,437),(760,-355,-920),(437,-920,716)),3,2,41⟩
/-- Rotation entry 3489 in the panel certificates modulo 83. -/
noncomputable def e83x3489 : Entry := ⟨((-520,-980,565),(-1060,205,-620),(-395,740,920)),4,0,2⟩
/-- Rotation entry 3490 in the panel certificates modulo 83. -/
noncomputable def e83x3490 : Entry := ⟨((740,-920,-395),(-205,-620,1060),(-980,-565,-520)),4,0,31⟩
/-- Rotation entry 3491 in the panel certificates modulo 83. -/
noncomputable def e83x3491 : Entry := ⟨((-1218,-225,126),(-225,630,-1050),(126,-1050,-657)),0,2,9⟩
/-- Rotation entry 3492 in the panel certificates modulo 83. -/
noncomputable def e83x3492 : Entry := ⟨((-450,-630,975),(-1026,705,-18),(-543,-810,-774)),0,2,13⟩
/-- Rotation entry 3493 in the panel certificates modulo 83. -/
noncomputable def e83x3493 : Entry := ⟨((-63,-510,-1134),(-1050,630,-225),(-666,-945,462)),0,2,17⟩
/-- Rotation entry 3494 in the panel certificates modulo 83. -/
noncomputable def e83x3494 : Entry := ⟨((-198,-945,786),(-186,810,927),(1215,-30,270)),0,2,32⟩
/-- Rotation entry 3495 in the panel certificates modulo 83. -/
noncomputable def e83x3495 : Entry := ⟨((-927,270,-786),(810,30,-945),(-186,-1215,-198)),0,2,37⟩
/-- Rotation entry 3496 in the panel certificates modulo 83. -/
noncomputable def e83x3496 : Entry := ⟨((-1134,30,513),(495,-270,1110),(-138,-1215,-234)),0,2,65⟩
/-- Rotation entry 3497 in the panel certificates modulo 83. -/
noncomputable def e83x3497 : Entry := ⟨((-1185,-270,-270),(-378,954,705),(-54,-753,990)),0,4,1⟩
/-- Rotation entry 3498 in the panel certificates modulo 83. -/
noncomputable def e83x3498 : Entry := ⟨((738,-234,-975),(-975,-450,-630),(234,-1137,450)),0,4,26⟩
/-- Rotation entry 3499 in the panel certificates modulo 83. -/
noncomputable def e83x3499 : Entry := ⟨((990,-570,-495),(-639,-198,-1050),(-402,-1089,450)),0,4,78⟩
/-- Rotation entry 3500 in the panel certificates modulo 83. -/
noncomputable def e83x3500 : Entry := ⟨((-205,-1220,-140),(436,-205,1148),(1148,-140,-461)),4,2,43⟩
/-- Rotation entry 3501 in the panel certificates modulo 83. -/
noncomputable def e83x3501 : Entry := ⟨((-380,-1165,-220),(560,-380,1045),(1045,-220,-640)),4,0,26⟩
/-- Rotation entry 3502 in the panel certificates modulo 83. -/
noncomputable def e83x3502 : Entry := ⟨((-630,-945,510),(1071,-510,378),(78,-630,-1071)),0,2,40⟩
/-- Rotation entry 3503 in the panel certificates modulo 83. -/
noncomputable def e83x3503 : Entry := ⟨((-1220,-115,-220),(-40,1180,-395),(-245,380,1160)),4,0,78⟩
/-- Rotation entry 3504 in the panel certificates modulo 83. -/
noncomputable def e83x3504 : Entry := ⟨((-166,-913,-830),(-415,830,-830),(1162,166,-415)),2,1,0⟩
/-- Rotation entry 3505 in the panel certificates modulo 83. -/
noncomputable def e83x3505 : Entry := ⟨((-1045,380,-560),(220,1165,380),(-640,-220,1045)),2,0,6⟩
/-- Rotation entry 3506 in the panel certificates modulo 83. -/
noncomputable def e83x3506 : Entry := ⟨((220,-380,-1165),(640,1045,-220),(1045,-560,380)),2,0,8⟩
/-- Rotation entry 3507 in the panel certificates modulo 83. -/
noncomputable def e83x3507 : Entry := ⟨((-620,-920,-565),(-1060,395,520),(205,-740,980)),2,0,10⟩
/-- Rotation entry 3508 in the panel certificates modulo 83. -/
noncomputable def e83x3508 : Entry := ⟨((-760,-880,445),(920,-835,-80),(-355,-280,-1160)),2,0,11⟩
/-- Rotation entry 3509 in the panel certificates modulo 83. -/
noncomputable def e83x3509 : Entry := ⟨((-280,-355,-1160),(-835,920,-80),(-880,-760,445)),2,0,20⟩
/-- Rotation entry 3510 in the panel certificates modulo 83. -/
noncomputable def e83x3510 : Entry := ⟨((-1045,-220,640),(380,-1165,220),(-560,-380,-1045)),2,0,24⟩
/-- Rotation entry 3511 in the panel certificates modulo 83. -/
noncomputable def e83x3511 : Entry := ⟨((-640,-880,-605),(880,-35,-880),(605,-880,640)),2,0,36⟩
/-- Rotation entry 3512 in the panel certificates modulo 83. -/
noncomputable def e83x3512 : Entry := ⟨((100,-620,-1075),(880,-725,500),(875,800,-380)),2,0,56⟩
/-- Rotation entry 3513 in the panel certificates modulo 83. -/
noncomputable def e83x3513 : Entry := ⟨((700,245,-1000),(700,-1000,245),(-755,-700,-700)),4,0,4⟩
/-- Rotation entry 3514 in the panel certificates modulo 83. -/
noncomputable def e83x3514 : Entry := ⟨((-1060,-395,520),(620,-920,565),(-205,-740,-980)),4,0,8⟩
/-- Rotation entry 3515 in the panel certificates modulo 83. -/
noncomputable def e83x3515 : Entry := ⟨((-380,-1045,560),(-220,640,1045),(-1165,220,-380)),4,0,20⟩
/-- Rotation entry 3516 in the panel certificates modulo 83. -/
noncomputable def e83x3516 : Entry := ⟨((-140,320,-1195),(-205,1180,340),(-1220,-235,80)),4,0,24⟩
/-- Rotation entry 3517 in the panel certificates modulo 83. -/
noncomputable def e83x3517 : Entry := ⟨((340,-1195,80),(205,140,1220),(-1180,-320,235)),4,0,56⟩
/-- Rotation entry 3518 in the panel certificates modulo 83. -/
noncomputable def e83x3518 : Entry := ⟨((-1050,-495,-450),(-558,1110,81),(-369,-270,1158)),0,2,11⟩
/-- Rotation entry 3519 in the panel certificates modulo 83. -/
noncomputable def e83x3519 : Entry := ⟨((-975,630,-450),(774,810,-543),(18,-705,-1026)),0,2,22⟩
/-- Rotation entry 3520 in the panel certificates modulo 83. -/
noncomputable def e83x3520 : Entry := ⟨((198,-945,-786),(1215,30,270),(186,810,-927)),0,2,34⟩
/-- Rotation entry 3521 in the panel certificates modulo 83. -/
noncomputable def e83x3521 : Entry := ⟨((-810,-945,-30),(942,-810,81),(81,-30,-1242)),0,2,39⟩
/-- Rotation entry 3522 in the panel certificates modulo 83. -/
noncomputable def e83x3522 : Entry := ⟨((-1071,630,-78),(378,510,-1071),(-510,-945,-630)),0,2,45⟩
/-- Rotation entry 3523 in the panel certificates modulo 83. -/
noncomputable def e83x3523 : Entry := ⟨((-234,-1215,138),(513,30,1134),(-1110,270,495)),0,2,63⟩
/-- Rotation entry 3524 in the panel certificates modulo 83. -/
noncomputable def e83x3524 : Entry := ⟨((-753,270,-954),(990,270,-705),(54,-1185,-378)),0,2,69⟩
/-- Rotation entry 3525 in the panel certificates modulo 83. -/
noncomputable def e83x3525 : Entry := ⟨((138,-1215,234),(495,270,1110),(1134,30,-513)),0,2,70⟩
/-- Rotation entry 3526 in the panel certificates modulo 83. -/
noncomputable def e83x3526 : Entry := ⟨((198,-570,-1089),(1050,-495,450),(-639,-990,402)),0,3,5⟩
/-- Rotation entry 3527 in the panel certificates modulo 83. -/
noncomputable def e83x3527 : Entry := ⟨((-1218,-225,-126),(-225,630,1050),(-126,1050,-657)),0,3,10⟩
/-- Rotation entry 3528 in the panel certificates modulo 83. -/
noncomputable def e83x3528 : Entry := ⟨((-402,-990,-639),(1089,-570,198),(-450,-495,1050)),0,3,26⟩
/-- Rotation entry 3529 in the panel certificates modulo 83. -/
noncomputable def e83x3529 : Entry := ⟨((234,-1110,513),(1215,270,30),(138,-495,-1134)),0,3,36⟩
/-- Rotation entry 3530 in the panel certificates modulo 83. -/
noncomputable def e83x3530 : Entry := ⟨((30,-945,810),(-1242,30,81),(-81,-810,-942)),0,3,43⟩
/-- Rotation entry 3531 in the panel certificates modulo 83. -/
noncomputable def e83x3531 : Entry := ⟨((-774,-975,-18),(543,-450,1026),(810,-630,-705)),0,3,46⟩
/-- Rotation entry 3532 in the panel certificates modulo 83. -/
noncomputable def e83x3532 : Entry := ⟨((-920,-395,740),(-157,1160,424),(-824,220,-907)),2,2,29⟩
/-- Rotation entry 3533 in the panel certificates modulo 83. -/
noncomputable def e83x3533 : Entry := ⟨((-80,-1160,-445),(920,-355,760),(-835,-280,880)),2,0,49⟩
/-- Rotation entry 3534 in the panel certificates modulo 83. -/
noncomputable def e83x3534 : Entry := ⟨((159,-630,1062),(990,705,270),(738,-810,-591)),0,2,71⟩
/-- Rotation entry 3535 in the panel certificates modulo 83. -/
noncomputable def e83x3535 : Entry := ⟨((591,-810,738),(-270,705,990),(-1062,-630,159)),0,2,82⟩
/-- Rotation entry 3536 in the panel certificates modulo 83. -/
noncomputable def e83x3536 : Entry := ⟨((35,-880,-880),(-880,605,-640),(-880,-640,605)),1,0,4⟩
/-- Rotation entry 3537 in the panel certificates modulo 83. -/
noncomputable def e83x3537 : Entry := ⟨((-760,-880,-445),(355,280,-1160),(920,-835,80)),1,0,12⟩
/-- Rotation entry 3538 in the panel certificates modulo 83. -/
noncomputable def e83x3538 : Entry := ⟨((-220,-640,-1045),(-380,1045,-560),(-1165,-220,380)),1,0,13⟩
/-- Rotation entry 3539 in the panel certificates modulo 83. -/
noncomputable def e83x3539 : Entry := ⟨((-875,-800,-380),(-880,725,500),(-100,620,-1075)),1,0,42⟩
/-- Rotation entry 3540 in the panel certificates modulo 83. -/
noncomputable def e83x3540 : Entry := ⟨((380,-1180,-115),(1160,395,-220),(245,-40,1220)),1,0,43⟩
/-- Rotation entry 3541 in the panel certificates modulo 83. -/
noncomputable def e83x3541 : Entry := ⟨((-340,-1195,80),(205,-140,-1220),(-1180,320,-235)),1,0,49⟩
/-- Rotation entry 3542 in the panel certificates modulo 83. -/
noncomputable def e83x3542 : Entry := ⟨((520,-1085,-320),(445,520,-1040),(-1040,-320,-605)),1,0,61⟩
/-- Rotation entry 3543 in the panel certificates modulo 83. -/
noncomputable def e83x3543 : Entry := ⟨((-980,-140,-755),(715,280,-980),(280,-1205,-140)),1,0,78⟩
/-- Rotation entry 3544 in the panel certificates modulo 83. -/
noncomputable def e83x3544 : Entry := ⟨((-1195,-320,140),(-80,-235,-1220),(340,-1180,205)),3,0,5⟩
/-- Rotation entry 3545 in the panel certificates modulo 83. -/
noncomputable def e83x3545 : Entry := ⟨((220,-1165,-380),(1045,380,-560),(640,-220,1045)),3,0,11⟩
/-- Rotation entry 3546 in the panel certificates modulo 83. -/
noncomputable def e83x3546 : Entry := ⟨((-205,-980,740),(1060,-520,-395),(-620,-565,-920)),3,0,12⟩
/-- Rotation entry 3547 in the panel certificates modulo 83. -/
noncomputable def e83x3547 : Entry := ⟨((-280,-1160,-355),(835,80,-920),(-880,445,-760)),3,0,18⟩
/-- Rotation entry 3548 in the panel certificates modulo 83. -/
noncomputable def e83x3548 : Entry := ⟨((740,-920,395),(205,620,1060),(-980,-565,520)),3,0,32⟩
/-- Rotation entry 3549 in the panel certificates modulo 83. -/
noncomputable def e83x3549 : Entry := ⟨((-725,-880,-500),(-800,875,-380),(-620,-100,1075)),3,0,40⟩
/-- Rotation entry 3550 in the panel certificates modulo 83. -/
noncomputable def e83x3550 : Entry := ⟨((100,-1075,-620),(880,500,-725),(-875,380,-800)),3,0,43⟩
/-- Rotation entry 3551 in the panel certificates modulo 83. -/
noncomputable def e83x3551 : Entry := ⟨((270,30,1215),(-927,810,186),(-786,-945,198)),0,3,2⟩
/-- Rotation entry 3552 in the panel certificates modulo 83. -/
noncomputable def e83x3552 : Entry := ⟨((-927,-810,186),(-786,945,198),(270,-30,1215)),0,3,4⟩
/-- Rotation entry 3553 in the panel certificates modulo 83. -/
noncomputable def e83x3553 : Entry := ⟨((-558,-1110,-81),(-369,270,-1158),(-1050,495,450)),0,3,6⟩
/-- Rotation entry 3554 in the panel certificates modulo 83. -/
noncomputable def e83x3554 : Entry := ⟨((-198,-570,1089),(1050,495,450),(-639,990,402)),0,3,11⟩
/-- Rotation entry 3555 in the panel certificates modulo 83. -/
noncomputable def e83x3555 : Entry := ⟨((-186,-810,-927),(1215,30,-270),(198,-945,786)),0,3,33⟩
/-- Rotation entry 3556 in the panel certificates modulo 83. -/
noncomputable def e83x3556 : Entry := ⟨((954,-705,378),(-270,270,1185),(-753,-990,54)),0,3,34⟩
/-- Rotation entry 3557 in the panel certificates modulo 83. -/
noncomputable def e83x3557 : Entry := ⟨((-1026,-450,543),(-18,975,774),(705,-630,810)),0,3,39⟩
/-- Rotation entry 3558 in the panel certificates modulo 83. -/
noncomputable def e83x3558 : Entry := ⟨((591,-270,1062),(-810,705,630),(-738,-990,159)),0,3,49⟩
/-- Rotation entry 3559 in the panel certificates modulo 83. -/
noncomputable def e83x3559 : Entry := ⟨((630,-705,810),(159,990,738),(-1062,-270,591)),0,3,50⟩
/-- Rotation entry 3560 in the panel certificates modulo 83. -/
noncomputable def e83x3560 : Entry := ⟨((-510,-630,-945),(-63,1050,-666),(-1134,225,462)),0,3,55⟩
/-- Rotation entry 3561 in the panel certificates modulo 83. -/
noncomputable def e83x3561 : Entry := ⟨((270,-705,990),(591,-810,-738),(-1062,-630,-159)),0,3,63⟩
/-- Rotation entry 3562 in the panel certificates modulo 83. -/
noncomputable def e83x3562 : Entry := ⟨((-882,495,726),(-495,570,-990),(-726,-990,-207)),0,3,67⟩
/-- Rotation entry 3563 in the panel certificates modulo 83. -/
noncomputable def e83x3563 : Entry := ⟨((-198,-1050,639),(1089,-450,-402),(570,495,990)),0,3,69⟩
/-- Rotation entry 3564 in the panel certificates modulo 83. -/
noncomputable def e83x3564 : Entry := ⟨((-159,-630,1062),(738,810,591),(990,-705,-270)),0,3,70⟩
/-- Rotation entry 3565 in the panel certificates modulo 83. -/
noncomputable def e83x3565 : Entry := ⟨((-705,-270,990),(954,270,753),(-378,1185,54)),0,3,79⟩
/-- Rotation entry 3566 in the panel certificates modulo 83. -/
noncomputable def e83x3566 : Entry := ⟨((-234,-1215,-138),(1110,-270,495),(-513,-30,1134)),0,3,82⟩
/-- Rotation entry 3567 in the panel certificates modulo 83. -/
noncomputable def e83x3567 : Entry := ⟨((-270,-705,-990),(-1062,630,-159),(-591,-810,738)),0,3,83⟩
/-- Rotation entry 3568 in the panel certificates modulo 83. -/
noncomputable def e83x3568 : Entry := ⟨((-810,630,705),(738,-159,990),(-591,-1062,270)),0,4,46⟩
/-- Rotation entry 3569 in the panel certificates modulo 83. -/
noncomputable def e83x3569 : Entry := ⟨((-738,-591,-810),(-159,1062,-630),(-990,270,705)),0,4,61⟩
/-- Rotation entry 3570 in the panel certificates modulo 83. -/
noncomputable def e83x3570 : Entry := ⟨((-402,-1089,450),(990,-570,-495),(639,198,1050)),0,4,78⟩
/-- Rotation entry 3571 in the panel certificates modulo 83. -/
noncomputable def e83x3571 : Entry := ⟨((-1110,-495,-270),(234,138,-1215),(-513,1134,30)),0,4,84⟩
/-- Rotation entry 3572 in the panel certificates modulo 83. -/
noncomputable def e83x3572 : Entry := ⟨((-1067,-320,556),(44,1040,683),(640,-605,880)),1,3,32⟩
/-- Rotation entry 3573 in the panel certificates modulo 83. -/
noncomputable def e83x3573 : Entry := ⟨((-835,-920,80),(-536,395,-1052),(752,-740,-661)),3,3,13⟩
/-- Rotation entry 3574 in the panel certificates modulo 83. -/
noncomputable def e83x3574 : Entry := ⟨((-235,-1220,80),(-752,80,-989),(964,-235,-752)),3,3,16⟩
/-- Rotation entry 3575 in the panel certificates modulo 83. -/
noncomputable def e83x3575 : Entry := ⟨((-880,-35,-880),(-149,1232,100),(-868,-176,875)),3,4,29⟩
/-- Rotation entry 3576 in the panel certificates modulo 83. -/
noncomputable def e83x3576 : Entry := ⟨((835,920,-80),(-880,760,-445),(-280,355,1160)),3,0,13⟩
/-- Rotation entry 3577 in the panel certificates modulo 83. -/
noncomputable def e83x3577 : Entry := ⟨((280,1205,-140),(-980,140,-755),(-715,280,980)),3,0,73⟩
/-- Rotation entry 3578 in the panel certificates modulo 83. -/
noncomputable def e83x3578 : Entry := ⟨((-543,810,774),(-1026,-705,18),(-450,630,-975)),0,3,20⟩
/-- Rotation entry 3579 in the panel certificates modulo 83. -/
noncomputable def e83x3579 : Entry := ⟨((1215,270,30),(234,-1110,513),(-138,495,1134)),0,3,36⟩
/-- Rotation entry 3580 in the panel certificates modulo 83. -/
noncomputable def e83x3580 : Entry := ⟨((810,705,-630),(-738,990,159),(591,270,1062)),0,3,42⟩
/-- Rotation entry 3581 in the panel certificates modulo 83. -/
noncomputable def e83x3581 : Entry := ⟨((78,-630,1071),(-630,-945,-510),(1071,-510,-378)),0,3,58⟩
/-- Rotation entry 3582 in the panel certificates modulo 83. -/
noncomputable def e83x3582 : Entry := ⟨((450,-975,630),(-1137,-234,450),(234,738,975)),0,4,15⟩
/-- Rotation entry 3583 in the panel certificates modulo 83. -/
noncomputable def e83x3583 : Entry := ⟨((63,-1134,510),(1050,-225,-630),(666,462,945)),0,4,20⟩
/-- Rotation entry 3584 in the panel certificates modulo 83. -/
noncomputable def e83x3584 : Entry := ⟨((1242,-81,30),(-30,-810,-945),(-81,-942,810)),0,4,42⟩
/-- Rotation entry 3585 in the panel certificates modulo 83. -/
noncomputable def e83x3585 : Entry := ⟨((-591,738,810),(-1062,-159,-630),(270,990,-705)),0,4,81⟩
/-- Rotation entry 3586 in the panel certificates modulo 83. -/
noncomputable def e83x3586 : Entry := ⟨((990,738,-159),(-705,810,-630),(-270,591,1062)),0,6,58⟩
/-- Rotation entry 3587 in the panel certificates modulo 83. -/
noncomputable def e83x3587 : Entry := ⟨((115,380,1180),(1220,-245,-40),(220,1160,-395)),3,0,58⟩
/-- Rotation entry 3588 in the panel certificates modulo 83. -/
noncomputable def e83x3588 : Entry := ⟨((-520,-320,1085),(-445,-1040,-520),(1040,-605,320)),3,0,65⟩
/-- Rotation entry 3589 in the panel certificates modulo 83. -/
noncomputable def e83x3589 : Entry := ⟨((-875,-100,880),(-380,-1075,-500),(-800,620,-725)),3,0,70⟩
/-- Rotation entry 3590 in the panel certificates modulo 83. -/
noncomputable def e83x3590 : Entry := ⟨((54,1185,378),(753,270,-954),(-990,270,-705)),0,3,72⟩
/-- Rotation entry 3591 in the panel certificates modulo 83. -/
noncomputable def e83x3591 : Entry := ⟨((-159,1062,630),(-990,270,-705),(-738,-591,810)),0,4,72⟩
/-- Rotation entry 3592 in the panel certificates modulo 83. -/
noncomputable def e83x3592 : Entry := ⟨((-1003,220,704),(-704,-640,-803),(220,-1045,640)),3,3,17⟩
/-- Rotation entry 3593 in the panel certificates modulo 83. -/
noncomputable def e83x3593 : Entry := ⟨((1108,-115,556),(500,-380,-1075),(-269,-1180,292)),3,3,81⟩
/-- Rotation entry 3594 in the panel certificates modulo 83. -/
noncomputable def e83x3594 : Entry := ⟨((280,-980,715),(1205,140,-280),(140,755,980)),1,0,68⟩
/-- Rotation entry 3595 in the panel certificates modulo 83. -/
noncomputable def e83x3595 : Entry := ⟨((-1026,-18,705),(543,774,810),(450,-975,630)),0,1,15⟩
/-- Rotation entry 3596 in the panel certificates modulo 83. -/
noncomputable def e83x3596 : Entry := ⟨((-450,-975,630),(-1137,234,-450),(-234,738,975)),0,1,18⟩
/-- Rotation entry 3597 in the panel certificates modulo 83. -/
noncomputable def e83x3597 : Entry := ⟨((-126,-1218,225),(-1050,225,630),(657,126,1050)),0,1,20⟩
/-- Rotation entry 3598 in the panel certificates modulo 83. -/
noncomputable def e83x3598 : Entry := ⟨((-1089,198,570),(-450,-1050,-495),(402,-639,990)),0,1,22⟩
/-- Rotation entry 3599 in the panel certificates modulo 83. -/
noncomputable def e83x3599 : Entry := ⟨((-543,810,774),(-450,630,-975),(-1026,-705,18)),0,3,20⟩
/-- Rotation entry 3600 in the panel certificates modulo 83. -/
noncomputable def e83x3600 : Entry := ⟨((513,-1110,-234),(-1134,-495,-138),(-30,-270,1215)),0,3,29⟩
/-- Rotation entry 3601 in the panel certificates modulo 83. -/
noncomputable def e83x3601 : Entry := ⟨((-186,-1215,198),(-810,-30,-945),(-927,270,786)),0,3,59⟩
/-- Rotation entry 3602 in the panel certificates modulo 83. -/
noncomputable def e83x3602 : Entry := ⟨((-80,-920,835),(-445,-760,-880),(-1160,355,280)),1,0,27⟩
/-- Rotation entry 3603 in the panel certificates modulo 83. -/
noncomputable def e83x3603 : Entry := ⟨((-945,-510,630),(-462,1134,225),(666,63,1050)),0,1,52⟩
/-- Rotation entry 3604 in the panel certificates modulo 83. -/
noncomputable def e83x3604 : Entry := ⟨((-340,-1180,-205),(-1195,320,140),(80,-235,1220)),1,0,11⟩
/-- Rotation entry 3605 in the panel certificates modulo 83. -/
noncomputable def e83x3605 : Entry := ⟨((565,-980,520),(-920,-740,-395),(-620,205,1060)),1,0,33⟩
/-- Rotation entry 3606 in the panel certificates modulo 83. -/
noncomputable def e83x3606 : Entry := ⟨((245,-40,1220),(-380,1180,115),(1160,395,-220)),1,0,43⟩
/-- Rotation entry 3607 in the panel certificates modulo 83. -/
noncomputable def e83x3607 : Entry := ⟨((80,-445,1160),(-835,-880,-280),(-920,760,355)),1,0,53⟩
/-- Rotation entry 3608 in the panel certificates modulo 83. -/
noncomputable def e83x3608 : Entry := ⟨((1180,-380,115),(40,-245,-1220),(-395,-1160,220)),1,0,54⟩
/-- Rotation entry 3609 in the panel certificates modulo 83. -/
noncomputable def e83x3609 : Entry := ⟨((-40,-1180,395),(-1220,115,220),(-245,-380,-1160)),1,0,75⟩
/-- Rotation entry 3610 in the panel certificates modulo 83. -/
noncomputable def e83x3610 : Entry := ⟨((920,-835,-80),(-760,-880,445),(355,280,1160)),2,0,11⟩
/-- Rotation entry 3611 in the panel certificates modulo 83. -/
noncomputable def e83x3611 : Entry := ⟨((835,-80,920),(880,445,-760),(280,-1160,-355)),2,0,15⟩
/-- Rotation entry 3612 in the panel certificates modulo 83. -/
noncomputable def e83x3612 : Entry := ⟨((380,-220,1165),(-560,1045,380),(-1045,-640,220)),2,0,22⟩
/-- Rotation entry 3613 in the panel certificates modulo 83. -/
noncomputable def e83x3613 : Entry := ⟨((395,-1060,520),(-920,-620,-565),(-740,205,980)),2,0,27⟩
/-- Rotation entry 3614 in the panel certificates modulo 83. -/
noncomputable def e83x3614 : Entry := ⟨((1040,-445,520),(605,1040,-320),(320,-520,-1085)),2,0,75⟩
/-- Rotation entry 3615 in the panel certificates modulo 83. -/
noncomputable def e83x3615 : Entry := ⟨((225,1050,630),(-1218,126,225),(126,-657,1050)),0,1,5⟩
/-- Rotation entry 3616 in the panel certificates modulo 83. -/
noncomputable def e83x3616 : Entry := ⟨((-126,657,1050),(1218,-126,225),(-225,-1050,630)),0,1,6⟩
/-- Rotation entry 3617 in the panel certificates modulo 83. -/
noncomputable def e83x3617 : Entry := ⟨((-462,-666,945),(-1134,63,-510),(-225,1050,630)),0,1,12⟩
/-- Rotation entry 3618 in the panel certificates modulo 83. -/
noncomputable def e83x3618 : Entry := ⟨((666,-462,945),(1050,225,-630),(-63,-1134,-510)),0,1,14⟩
/-- Rotation entry 3619 in the panel certificates modulo 83. -/
noncomputable def e83x3619 : Entry := ⟨((-774,543,810),(975,450,630),(18,-1026,705)),0,1,26⟩
/-- Rotation entry 3620 in the panel certificates modulo 83. -/
noncomputable def e83x3620 : Entry := ⟨((-270,-1185,-270),(-954,378,-705),(-753,-54,990)),0,1,29⟩
/-- Rotation entry 3621 in the panel certificates modulo 83. -/
noncomputable def e83x3621 : Entry := ⟨((-513,-234,1110),(-1134,138,-495),(30,1215,270)),0,1,33⟩
/-- Rotation entry 3622 in the panel certificates modulo 83. -/
noncomputable def e83x3622 : Entry := ⟨((1134,462,225),(-510,945,630),(63,-666,1050)),0,1,44⟩
/-- Rotation entry 3623 in the panel certificates modulo 83. -/
noncomputable def e83x3623 : Entry := ⟨((630,-810,-705),(-1062,-591,-270),(159,-738,990)),0,1,51⟩
/-- Rotation entry 3624 in the panel certificates modulo 83. -/
noncomputable def e83x3624 : Entry := ⟨((738,159,990),(591,-1062,-270),(-810,-630,705)),0,1,53⟩
/-- Rotation entry 3625 in the panel certificates modulo 83. -/
noncomputable def e83x3625 : Entry := ⟨((-63,666,1050),(1134,462,-225),(510,-945,630)),0,1,54⟩
/-- Rotation entry 3626 in the panel certificates modulo 83. -/
noncomputable def e83x3626 : Entry := ⟨((810,705,630),(774,-18,-975),(543,-1026,450)),0,1,56⟩
/-- Rotation entry 3627 in the panel certificates modulo 83. -/
noncomputable def e83x3627 : Entry := ⟨((-882,-726,495),(-726,207,-990),(495,-990,-570)),0,1,66⟩
/-- Rotation entry 3628 in the panel certificates modulo 83. -/
noncomputable def e83x3628 : Entry := ⟨((378,54,1185),(-954,753,270),(705,990,-270)),0,1,80⟩
/-- Rotation entry 3629 in the panel certificates modulo 83. -/
noncomputable def e83x3629 : Entry := ⟨((-495,450,1050),(570,1089,-198),(990,-402,639)),0,5,15⟩
/-- Rotation entry 3630 in the panel certificates modulo 83. -/
noncomputable def e83x3630 : Entry := ⟨((510,-1134,63),(630,225,-1050),(-945,-462,-666)),0,5,22⟩
/-- Rotation entry 3631 in the panel certificates modulo 83. -/
noncomputable def e83x3631 : Entry := ⟨((-945,-666,462),(-630,1050,225),(510,63,1134)),0,5,26⟩
/-- Rotation entry 3632 in the panel certificates modulo 83. -/
noncomputable def e83x3632 : Entry := ⟨((705,378,954),(-270,1185,-270),(990,54,-753)),0,5,35⟩
/-- Rotation entry 3633 in the panel certificates modulo 83. -/
noncomputable def e83x3633 : Entry := ⟨((510,-378,1071),(630,1071,78),(-945,510,630)),0,5,43⟩
/-- Rotation entry 3634 in the panel certificates modulo 83. -/
noncomputable def e83x3634 : Entry := ⟨((30,-1242,-81),(-945,30,-810),(810,81,-942)),0,5,44⟩
/-- Rotation entry 3635 in the panel certificates modulo 83. -/
noncomputable def e83x3635 : Entry := ⟨((270,495,1110),(1215,-138,-234),(-30,-1134,513)),0,5,73⟩
/-- Rotation entry 3636 in the panel certificates modulo 83. -/
noncomputable def e83x3636 : Entry := ⟨((30,-1134,513),(-1215,-138,-234),(270,-495,-1110)),0,5,80⟩
/-- Rotation entry 3637 in the panel certificates modulo 83. -/
noncomputable def e83x3637 : Entry := ⟨((630,-975,450),(810,774,543),(-705,18,1026)),0,6,7⟩
/-- Rotation entry 3638 in the panel certificates modulo 83. -/
noncomputable def e83x3638 : Entry := ⟨((510,-63,1134),(-945,666,462),(630,1050,-225)),0,6,24⟩
/-- Rotation entry 3639 in the panel certificates modulo 83. -/
noncomputable def e83x3639 : Entry := ⟨((630,-810,705),(450,-543,-1026),(-975,-774,-18)),0,6,45⟩
/-- Rotation entry 3640 in the panel certificates modulo 83. -/
noncomputable def e83x3640 : Entry := ⟨((-368,-149,1180),(-1024,668,-235),(-605,-1040,-320)),1,1,73⟩
/-- Rotation entry 3641 in the panel certificates modulo 83. -/
noncomputable def e83x3641 : Entry := ⟨((1045,-644,208),(560,608,-931),(380,875,800)),1,5,51⟩
/-- Rotation entry 3642 in the panel certificates modulo 83. -/
noncomputable def e83x3642 : Entry := ⟨((975,-630,-450),(630,225,1050),(450,1050,-495)),0,0,21⟩
/-- Rotation entry 3643 in the panel certificates modulo 83. -/
noncomputable def e83x3643 : Entry := ⟨((810,-30,-945),(705,-810,630),(630,945,510)),0,0,58⟩
/-- Rotation entry 3644 in the panel certificates modulo 83. -/
noncomputable def e83x3644 : Entry := ⟨((990,495,-570),(270,-1110,-495),(-705,270,-990)),0,0,74⟩
/-- Rotation entry 3645 in the panel certificates modulo 83. -/
noncomputable def e83x3645 : Entry := ⟨((1185,-270,-270),(54,-753,990),(-378,-954,-705)),0,1,4⟩
/-- Rotation entry 3646 in the panel certificates modulo 83. -/
noncomputable def e83x3646 : Entry := ⟨((1215,270,-30),(186,-927,-810),(-198,786,-945)),0,1,35⟩
/-- Rotation entry 3647 in the panel certificates modulo 83. -/
noncomputable def e83x3647 : Entry := ⟨((1245,0,0),(0,-1245,0),(0,0,-1245)),0,0,0⟩
/-- Rotation entry 3648 in the panel certificates modulo 83. -/
noncomputable def e83x3648 : Entry := ⟨((830,-415,830),(415,-830,-830),(830,830,-415)),1,0,0⟩
/-- Rotation entry 3649 in the panel certificates modulo 83. -/
noncomputable def e83x3649 : Entry := ⟨((415,830,-830),(-830,830,415),(830,415,830)),3,0,0⟩
/-- Rotation entry 3650 in the panel certificates modulo 83. -/
noncomputable def e83x3650 : Entry := ⟨((747,996,0),(0,0,1245),(996,-747,0)),0,1,0⟩
/-- Rotation entry 3651 in the panel certificates modulo 83. -/
noncomputable def e83x3651 : Entry := ⟨((747,0,-996),(-996,0,-747),(0,1245,0)),0,3,0⟩
/-- Rotation entry 3652 in the panel certificates modulo 83. -/
noncomputable def e83x3652 : Entry := ⟨((415,-1162,-166),(-830,-166,-913),(-830,-415,830)),4,5,0⟩
/-- Rotation entry 3653 in the panel certificates modulo 83. -/
noncomputable def e83x3653 : Entry := ⟨((415,-166,-1162),(-830,-913,-166),(-830,830,-415)),4,6,0⟩
/-- Rotation entry 3654 in the panel certificates modulo 83. -/
noncomputable def e83x3654 : Entry := ⟨((-415,-166,-1162),(830,830,-415),(830,-913,-166)),1,6,0⟩
/-- Rotation entry 3655 in the panel certificates modulo 83. -/
noncomputable def e83x3655 : Entry := ⟨((830,-415,-830),(415,-830,830),(-830,-830,-415)),2,0,0⟩
/-- Rotation entry 3656 in the panel certificates modulo 83. -/
noncomputable def e83x3656 : Entry := ⟨((830,415,-830),(-415,1162,166),(830,166,913)),4,5,0⟩
/-- Rotation entry 3657 in the panel certificates modulo 83. -/
noncomputable def e83x3657 : Entry := ⟨((1185,-270,270),(270,1215,30),(-270,30,1215)),0,0,3⟩
/-- Rotation entry 3658 in the panel certificates modulo 83. -/
noncomputable def e83x3658 : Entry := ⟨((630,450,-975),(225,1050,630),(1050,-495,450)),0,0,5⟩
/-- Rotation entry 3659 in the panel certificates modulo 83. -/
noncomputable def e83x3659 : Entry := ⟨((630,450,975),(-225,-1050,630),(1050,-495,-450)),0,0,6⟩
/-- Rotation entry 3660 in the panel certificates modulo 83. -/
noncomputable def e83x3660 : Entry := ⟨((1050,450,495),(-225,-630,1050),(630,-975,-450)),0,0,8⟩
/-- Rotation entry 3661 in the panel certificates modulo 83. -/
noncomputable def e83x3661 : Entry := ⟨((225,-630,-1050),(630,975,-450),(1050,-450,495)),0,0,10⟩
/-- Rotation entry 3662 in the panel certificates modulo 83. -/
noncomputable def e83x3662 : Entry := ⟨((450,-975,630),(-1050,-630,-225),(495,-450,-1050)),0,0,15⟩
/-- Rotation entry 3663 in the panel certificates modulo 83. -/
noncomputable def e83x3663 : Entry := ⟨((495,450,-1050),(-1050,630,-225),(450,975,630)),0,0,17⟩
/-- Rotation entry 3664 in the panel certificates modulo 83. -/
noncomputable def e83x3664 : Entry := ⟨((450,975,-630),(495,450,1050),(1050,-630,-225)),0,0,18⟩
/-- Rotation entry 3665 in the panel certificates modulo 83. -/
noncomputable def e83x3665 : Entry := ⟨((-450,-1050,-495),(630,225,-1050),(975,-630,450)),0,0,22⟩
/-- Rotation entry 3666 in the panel certificates modulo 83. -/
noncomputable def e83x3666 : Entry := ⟨((450,-495,-1050),(-975,450,-630),(630,1050,-225)),0,0,24⟩
/-- Rotation entry 3667 in the panel certificates modulo 83. -/
noncomputable def e83x3667 : Entry := ⟨((630,-225,1050),(-975,-630,450),(450,-1050,-495)),0,0,27⟩
/-- Rotation entry 3668 in the panel certificates modulo 83. -/
noncomputable def e83x3668 : Entry := ⟨((630,-225,-1050),(-450,1050,-495),(975,630,450)),0,0,28⟩
/-- Rotation entry 3669 in the panel certificates modulo 83. -/
noncomputable def e83x3669 : Entry := ⟨((-270,-1185,-270),(30,270,-1215),(1215,-270,-30)),0,0,29⟩
/-- Rotation entry 3670 in the panel certificates modulo 83. -/
noncomputable def e83x3670 : Entry := ⟨((270,-270,-1185),(-1215,-30,-270),(30,1215,-270)),0,0,34⟩
/-- Rotation entry 3671 in the panel certificates modulo 83. -/
noncomputable def e83x3671 : Entry := ⟨((30,-270,-1215),(-1215,-270,30),(-270,1185,-270)),0,0,35⟩
/-- Rotation entry 3672 in the panel certificates modulo 83. -/
noncomputable def e83x3672 : Entry := ⟨((-705,-810,-630),(-630,945,-510),(810,30,-945)),0,0,37⟩
/-- Rotation entry 3673 in the panel certificates modulo 83. -/
noncomputable def e83x3673 : Entry := ⟨((705,-810,-630),(-810,30,-945),(630,945,-510)),0,0,40⟩
/-- Rotation entry 3674 in the panel certificates modulo 83. -/
noncomputable def e83x3674 : Entry := ⟨((510,-945,-630),(-945,30,-810),(-630,-810,705)),0,0,44⟩
/-- Rotation entry 3675 in the panel certificates modulo 83. -/
noncomputable def e83x3675 : Entry := ⟨((810,-705,630),(-30,810,945),(-945,-630,510)),0,0,47⟩
/-- Rotation entry 3676 in the panel certificates modulo 83. -/
noncomputable def e83x3676 : Entry := ⟨((810,-705,-630),(945,630,510),(30,-810,945)),0,0,49⟩
/-- Rotation entry 3677 in the panel certificates modulo 83. -/
noncomputable def e83x3677 : Entry := ⟨((945,510,-630),(30,945,810),(810,-630,705)),0,0,52⟩
/-- Rotation entry 3678 in the panel certificates modulo 83. -/
noncomputable def e83x3678 : Entry := ⟨((945,-30,-810),(-510,945,-630),(630,810,705)),0,0,54⟩
/-- Rotation entry 3679 in the panel certificates modulo 83. -/
noncomputable def e83x3679 : Entry := ⟨((945,-810,30),(-630,-705,810),(-510,-630,-945)),0,0,55⟩
/-- Rotation entry 3680 in the panel certificates modulo 83. -/
noncomputable def e83x3680 : Entry := ⟨((705,-810,630),(-630,-945,-510),(810,-30,-945)),0,0,58⟩
/-- Rotation entry 3681 in the panel certificates modulo 83. -/
noncomputable def e83x3681 : Entry := ⟨((705,810,-630),(810,30,945),(630,-945,-510)),0,0,59⟩
/-- Rotation entry 3682 in the panel certificates modulo 83. -/
noncomputable def e83x3682 : Entry := ⟨((1110,495,-270),(-270,990,705),(495,-570,990)),0,0,67⟩
/-- Rotation entry 3683 in the panel certificates modulo 83. -/
noncomputable def e83x3683 : Entry := ⟨((990,705,270),(-495,270,1110),(570,-990,495)),0,0,71⟩
/-- Rotation entry 3684 in the panel certificates modulo 83. -/
noncomputable def e83x3684 : Entry := ⟨((-495,-1110,270),(-990,270,-705),(570,-495,-990)),0,0,72⟩
/-- Rotation entry 3685 in the panel certificates modulo 83. -/
noncomputable def e83x3685 : Entry := ⟨((-270,-495,-1110),(-705,990,-270),(990,570,-495)),0,0,73⟩
/-- Rotation entry 3686 in the panel certificates modulo 83. -/
noncomputable def e83x3686 : Entry := ⟨((990,495,-570),(-705,270,-990),(-270,1110,495)),0,0,74⟩
/-- Rotation entry 3687 in the panel certificates modulo 83. -/
noncomputable def e83x3687 : Entry := ⟨((-705,-990,-270),(-270,495,-1110),(990,-570,-495)),0,0,78⟩
/-- Rotation entry 3688 in the panel certificates modulo 83. -/
noncomputable def e83x3688 : Entry := ⟨((990,-495,570),(-270,-1110,-495),(705,270,-990)),0,0,79⟩
/-- Rotation entry 3689 in the panel certificates modulo 83. -/
noncomputable def e83x3689 : Entry := ⟨((1110,-495,-270),(-270,-990,705),(-495,-570,-990)),0,0,81⟩
/-- Rotation entry 3690 in the panel certificates modulo 83. -/
noncomputable def e83x3690 : Entry := ⟨((1110,270,-495),(-495,990,-570),(270,705,990)),0,0,83⟩
/-- Rotation entry 3691 in the panel certificates modulo 83. -/
noncomputable def e83x3691 : Entry := ⟨((-380,-560,-1045),(220,1045,-640),(1165,-380,-220)),2,0,16⟩
/-- Rotation entry 3692 in the panel certificates modulo 83. -/
noncomputable def e83x3692 : Entry := ⟨((320,-1195,-140),(-1180,-340,205),(-235,80,-1220)),2,0,19⟩
/-- Rotation entry 3693 in the panel certificates modulo 83. -/
noncomputable def e83x3693 : Entry := ⟨((-245,700,-1000),(1000,700,245),(700,-755,-700)),2,0,30⟩
/-- Rotation entry 3694 in the panel certificates modulo 83. -/
noncomputable def e83x3694 : Entry := ⟨((205,-620,-1060),(-740,-920,395),(-980,565,-520)),2,0,33⟩
/-- Rotation entry 3695 in the panel certificates modulo 83. -/
noncomputable def e83x3695 : Entry := ⟨((80,-445,-1160),(-835,-880,280),(920,-760,355)),2,0,43⟩
/-- Rotation entry 3696 in the panel certificates modulo 83. -/
noncomputable def e83x3696 : Entry := ⟨((880,280,-835),(760,355,920),(-445,1160,-80)),2,0,48⟩
/-- Rotation entry 3697 in the panel certificates modulo 83. -/
noncomputable def e83x3697 : Entry := ⟨((-235,-1180,-320),(-1220,205,140),(-80,340,-1195)),2,0,51⟩
/-- Rotation entry 3698 in the panel certificates modulo 83. -/
noncomputable def e83x3698 : Entry := ⟨((-380,-500,-1075),(-875,880,-100),(800,725,-620)),2,0,61⟩
/-- Rotation entry 3699 in the panel certificates modulo 83. -/
noncomputable def e83x3699 : Entry := ⟨((280,-980,-715),(-1205,-140,-280),(-140,-755,980)),2,0,69⟩
/-- Rotation entry 3700 in the panel certificates modulo 83. -/
noncomputable def e83x3700 : Entry := ⟨((1180,40,395),(380,245,-1160),(115,-1220,-220)),2,0,70⟩
/-- Rotation entry 3701 in the panel certificates modulo 83. -/
noncomputable def e83x3701 : Entry := ⟨((-100,-880,-875),(-620,-725,800),(1075,-500,380)),2,0,77⟩
/-- Rotation entry 3702 in the panel certificates modulo 83. -/
noncomputable def e83x3702 : Entry := ⟨((1060,620,205),(-520,565,980),(395,-920,740)),3,0,4⟩
/-- Rotation entry 3703 in the panel certificates modulo 83. -/
noncomputable def e83x3703 : Entry := ⟨((320,-140,-1195),(-1180,205,-340),(-235,-1220,80)),3,0,16⟩
/-- Rotation entry 3704 in the panel certificates modulo 83. -/
noncomputable def e83x3704 : Entry := ⟨((205,-1060,-620),(-740,395,-920),(-980,-520,565)),3,0,30⟩
/-- Rotation entry 3705 in the panel certificates modulo 83. -/
noncomputable def e83x3705 : Entry := ⟨((-235,-320,-1180),(-1220,140,205),(-80,-1195,340)),3,0,48⟩
/-- Rotation entry 3706 in the panel certificates modulo 83. -/
noncomputable def e83x3706 : Entry := ⟨((880,-835,280),(760,920,355),(-445,-80,1160)),3,0,51⟩
/-- Rotation entry 3707 in the panel certificates modulo 83. -/
noncomputable def e83x3707 : Entry := ⟨((80,-1160,-445),(-835,280,-880),(920,355,-760)),3,0,56⟩
/-- Rotation entry 3708 in the panel certificates modulo 83. -/
noncomputable def e83x3708 : Entry := ⟨((1180,395,40),(380,-1160,245),(115,-220,-1220)),3,0,61⟩
/-- Rotation entry 3709 in the panel certificates modulo 83. -/
noncomputable def e83x3709 : Entry := ⟨((280,-715,-980),(-1205,-280,-140),(-140,980,-755)),3,0,64⟩
/-- Rotation entry 3710 in the panel certificates modulo 83. -/
noncomputable def e83x3710 : Entry := ⟨((-100,-875,-880),(-620,800,-725),(1075,380,-500)),3,0,75⟩
/-- Rotation entry 3711 in the panel certificates modulo 83. -/
noncomputable def e83x3711 : Entry := ⟨((320,-1085,-520),(-1040,-520,445),(605,-320,1040)),3,0,77⟩
/-- Rotation entry 3712 in the panel certificates modulo 83. -/
noncomputable def e83x3712 : Entry := ⟨((945,-510,-630),(630,1071,78),(-510,378,-1071)),0,5,43⟩
/-- Rotation entry 3713 in the panel certificates modulo 83. -/
noncomputable def e83x3713 : Entry := ⟨((1050,639,-198),(-495,990,570),(450,-402,1089)),0,5,66⟩
/-- Rotation entry 3714 in the panel certificates modulo 83. -/
noncomputable def e83x3714 : Entry := ⟨((495,-1110,270),(1050,558,369),(450,-81,-1158)),0,5,69⟩
/-- Rotation entry 3715 in the panel certificates modulo 83. -/
noncomputable def e83x3715 : Entry := ⟨((-270,-753,-954),(-270,990,-705),(1185,54,-378)),0,5,84⟩
/-- Rotation entry 3716 in the panel certificates modulo 83. -/
noncomputable def e83x3716 : Entry := ⟨((945,-630,-510),(630,78,1071),(-510,-1071,378)),0,6,56⟩
/-- Rotation entry 3717 in the panel certificates modulo 83. -/
noncomputable def e83x3717 : Entry := ⟨((495,270,-1110),(1050,369,558),(450,-1158,-81)),0,6,64⟩
/-- Rotation entry 3718 in the panel certificates modulo 83. -/
noncomputable def e83x3718 : Entry := ⟨((-270,-954,-753),(-270,-705,990),(1185,-378,54)),0,6,66⟩
/-- Rotation entry 3719 in the panel certificates modulo 83. -/
noncomputable def e83x3719 : Entry := ⟨((1050,-198,639),(-495,570,990),(450,1089,-402)),0,6,84⟩
/-- Rotation entry 3720 in the panel certificates modulo 83. -/
noncomputable def e83x3720 : Entry := ⟨((605,-16,-1088),(-880,725,-500),(-640,-1012,-341)),2,5,56⟩
/-- Rotation entry 3721 in the panel certificates modulo 83. -/
noncomputable def e83x3721 : Entry := ⟨((605,-1088,-16),(-880,-500,725),(-640,-341,-1012)),3,6,43⟩
/-- Rotation entry 3722 in the panel certificates modulo 83. -/
noncomputable def e83x3722 : Entry := ⟨((-830,830,415),(415,830,-830),(-830,-415,-830)),3,0,0⟩
/-- Rotation entry 3723 in the panel certificates modulo 83. -/
noncomputable def e83x3723 : Entry := ⟨((0,0,1245),(747,996,0),(-996,747,0)),0,1,0⟩
/-- Rotation entry 3724 in the panel certificates modulo 83. -/
noncomputable def e83x3724 : Entry := ⟨((-1245,0,0),(0,-996,747),(0,747,996)),0,5,0⟩
/-- Rotation entry 3725 in the panel certificates modulo 83. -/
noncomputable def e83x3725 : Entry := ⟨((-830,-830,415),(166,415,1162),(-913,830,-166)),1,3,0⟩
/-- Rotation entry 3726 in the panel certificates modulo 83. -/
noncomputable def e83x3726 : Entry := ⟨((-830,415,-830),(166,1162,415),(-913,-166,830)),1,4,0⟩
/-- Rotation entry 3727 in the panel certificates modulo 83. -/
noncomputable def e83x3727 : Entry := ⟨((-270,1215,-30),(1185,270,270),(-270,-30,1215)),0,0,1⟩
/-- Rotation entry 3728 in the panel certificates modulo 83. -/
noncomputable def e83x3728 : Entry := ⟨((270,1215,30),(1185,-270,270),(270,-30,-1215)),0,0,3⟩
/-- Rotation entry 3729 in the panel certificates modulo 83. -/
noncomputable def e83x3729 : Entry := ⟨((225,1050,630),(630,450,-975),(-1050,495,-450)),0,0,5⟩
/-- Rotation entry 3730 in the panel certificates modulo 83. -/
noncomputable def e83x3730 : Entry := ⟨((-225,-1050,630),(630,450,975),(-1050,495,450)),0,0,6⟩
/-- Rotation entry 3731 in the panel certificates modulo 83. -/
noncomputable def e83x3731 : Entry := ⟨((-225,-630,1050),(1050,450,495),(-630,975,450)),0,0,8⟩
/-- Rotation entry 3732 in the panel certificates modulo 83. -/
noncomputable def e83x3732 : Entry := ⟨((-1050,-225,-630),(-450,-630,975),(-495,1050,450)),0,0,13⟩
/-- Rotation entry 3733 in the panel certificates modulo 83. -/
noncomputable def e83x3733 : Entry := ⟨((-450,975,630),(495,-450,1050),(1050,630,-225)),0,0,16⟩
/-- Rotation entry 3734 in the panel certificates modulo 83. -/
noncomputable def e83x3734 : Entry := ⟨((-1050,630,-225),(495,450,-1050),(-450,-975,-630)),0,0,17⟩
/-- Rotation entry 3735 in the panel certificates modulo 83. -/
noncomputable def e83x3735 : Entry := ⟨((495,450,1050),(450,975,-630),(-1050,630,225)),0,0,18⟩
/-- Rotation entry 3736 in the panel certificates modulo 83. -/
noncomputable def e83x3736 : Entry := ⟨((-975,450,-630),(450,-495,-1050),(-630,-1050,225)),0,0,24⟩
/-- Rotation entry 3737 in the panel certificates modulo 83. -/
noncomputable def e83x3737 : Entry := ⟨((-975,-450,630),(-450,-495,-1050),(630,-1050,225)),0,0,25⟩
/-- Rotation entry 3738 in the panel certificates modulo 83. -/
noncomputable def e83x3738 : Entry := ⟨((-975,-630,450),(630,-225,1050),(-450,1050,495)),0,0,27⟩
/-- Rotation entry 3739 in the panel certificates modulo 83. -/
noncomputable def e83x3739 : Entry := ⟨((-450,1050,-495),(630,-225,-1050),(-975,-630,-450)),0,0,28⟩
/-- Rotation entry 3740 in the panel certificates modulo 83. -/
noncomputable def e83x3740 : Entry := ⟨((270,1185,-270),(30,270,1215),(-1215,270,-30)),0,0,30⟩
/-- Rotation entry 3741 in the panel certificates modulo 83. -/
noncomputable def e83x3741 : Entry := ⟨((-1215,-270,30),(30,-270,-1215),(270,-1185,270)),0,0,35⟩
/-- Rotation entry 3742 in the panel certificates modulo 83. -/
noncomputable def e83x3742 : Entry := ⟨((-1215,-270,-30),(270,-1185,-270),(30,-270,1215)),0,0,36⟩
/-- Rotation entry 3743 in the panel certificates modulo 83. -/
noncomputable def e83x3743 : Entry := ⟨((-630,945,-510),(-705,-810,-630),(-810,-30,945)),0,0,37⟩
/-- Rotation entry 3744 in the panel certificates modulo 83. -/
noncomputable def e83x3744 : Entry := ⟨((810,945,30),(-705,630,-810),(-630,510,945)),0,0,39⟩
/-- Rotation entry 3745 in the panel certificates modulo 83. -/
noncomputable def e83x3745 : Entry := ⟨((-945,510,630),(30,-945,810),(810,630,705)),0,0,43⟩
/-- Rotation entry 3746 in the panel certificates modulo 83. -/
noncomputable def e83x3746 : Entry := ⟨((-510,945,630),(630,810,-705),(-945,30,-810)),0,0,44⟩
/-- Rotation entry 3747 in the panel certificates modulo 83. -/
noncomputable def e83x3747 : Entry := ⟨((-945,-30,-810),(-510,-945,630),(-630,810,705)),0,0,51⟩
/-- Rotation entry 3748 in the panel certificates modulo 83. -/
noncomputable def e83x3748 : Entry := ⟨((30,945,810),(945,510,-630),(-810,630,-705)),0,0,52⟩
/-- Rotation entry 3749 in the panel certificates modulo 83. -/
noncomputable def e83x3749 : Entry := ⟨((-945,510,-630),(-810,-630,705),(-30,945,810)),0,0,53⟩
/-- Rotation entry 3750 in the panel certificates modulo 83. -/
noncomputable def e83x3750 : Entry := ⟨((-630,-705,810),(945,-810,30),(510,630,945)),0,0,55⟩
/-- Rotation entry 3751 in the panel certificates modulo 83. -/
noncomputable def e83x3751 : Entry := ⟨((-945,630,510),(810,705,630),(30,810,-945)),0,0,56⟩
/-- Rotation entry 3752 in the panel certificates modulo 83. -/
noncomputable def e83x3752 : Entry := ⟨((630,-510,945),(810,945,-30),(-705,630,810)),0,0,57⟩
/-- Rotation entry 3753 in the panel certificates modulo 83. -/
noncomputable def e83x3753 : Entry := ⟨((-810,945,-30),(630,510,-945),(-705,-630,-810)),0,0,60⟩
/-- Rotation entry 3754 in the panel certificates modulo 83. -/
noncomputable def e83x3754 : Entry := ⟨((495,990,570),(-270,705,-990),(-1110,270,495)),0,0,63⟩
/-- Rotation entry 3755 in the panel certificates modulo 83. -/
noncomputable def e83x3755 : Entry := ⟨((-495,-270,1110),(570,990,495),(-990,705,-270)),0,0,64⟩
/-- Rotation entry 3756 in the panel certificates modulo 83. -/
noncomputable def e83x3756 : Entry := ⟨((-495,1110,270),(990,270,705),(-570,-495,990)),0,0,68⟩
/-- Rotation entry 3757 in the panel certificates modulo 83. -/
noncomputable def e83x3757 : Entry := ⟨((-495,1110,-270),(570,495,990),(-990,-270,705)),0,0,69⟩
/-- Rotation entry 3758 in the panel certificates modulo 83. -/
noncomputable def e83x3758 : Entry := ⟨((-495,270,1110),(990,705,270),(-570,990,-495)),0,0,71⟩
/-- Rotation entry 3759 in the panel certificates modulo 83. -/
noncomputable def e83x3759 : Entry := ⟨((-990,270,-705),(-495,-1110,270),(-570,495,990)),0,0,72⟩
/-- Rotation entry 3760 in the panel certificates modulo 83. -/
noncomputable def e83x3760 : Entry := ⟨((-705,990,-270),(-270,-495,-1110),(-990,-570,495)),0,0,73⟩
/-- Rotation entry 3761 in the panel certificates modulo 83. -/
noncomputable def e83x3761 : Entry := ⟨((-990,495,570),(-270,-1110,495),(705,270,990)),0,0,76⟩
/-- Rotation entry 3762 in the panel certificates modulo 83. -/
noncomputable def e83x3762 : Entry := ⟨((-705,270,990),(-990,-495,-570),(270,-1110,495)),0,0,77⟩
/-- Rotation entry 3763 in the panel certificates modulo 83. -/
noncomputable def e83x3763 : Entry := ⟨((-270,705,990),(-495,-990,570),(1110,-270,495)),0,0,82⟩
/-- Rotation entry 3764 in the panel certificates modulo 83. -/
noncomputable def e83x3764 : Entry := ⟨((-740,395,920),(205,-1060,620),(-980,-520,-565)),4,0,29⟩
/-- Rotation entry 3765 in the panel certificates modulo 83. -/
noncomputable def e83x3765 : Entry := ⟨((-740,920,395),(205,620,-1060),(-980,-565,-520)),4,0,31⟩
/-- Rotation entry 3766 in the panel certificates modulo 83. -/
noncomputable def e83x3766 : Entry := ⟨((-800,380,875),(-725,500,-880),(-620,-1075,-100)),4,0,38⟩
/-- Rotation entry 3767 in the panel certificates modulo 83. -/
noncomputable def e83x3767 : Entry := ⟨((-500,-880,725),(1075,-100,620),(-380,875,800)),4,0,54⟩
/-- Rotation entry 3768 in the panel certificates modulo 83. -/
noncomputable def e83x3768 : Entry := ⟨((-800,875,380),(-725,-880,500),(-620,-100,-1075)),4,0,58⟩
/-- Rotation entry 3769 in the panel certificates modulo 83. -/
noncomputable def e83x3769 : Entry := ⟨((-605,1040,320),(-1040,-445,-520),(-320,-520,1085)),4,0,80⟩
/-- Rotation entry 3770 in the panel certificates modulo 83. -/
noncomputable def e83x3770 : Entry := ⟨((-225,630,1050),(-126,1050,-657),(1218,225,126)),0,3,10⟩
/-- Rotation entry 3771 in the panel certificates modulo 83. -/
noncomputable def e83x3771 : Entry := ⟨((-1050,-495,450),(-369,-270,-1158),(-558,1110,-81)),0,3,12⟩
/-- Rotation entry 3772 in the panel certificates modulo 83. -/
noncomputable def e83x3772 : Entry := ⟨((-975,630,450),(-18,705,-1026),(-774,-810,-543)),0,3,21⟩
/-- Rotation entry 3773 in the panel certificates modulo 83. -/
noncomputable def e83x3773 : Entry := ⟨((543,-450,1026),(-774,-975,-18),(-810,630,705)),0,3,46⟩
/-- Rotation entry 3774 in the panel certificates modulo 83. -/
noncomputable def e83x3774 : Entry := ⟨((-591,270,-1062),(738,990,-159),(-810,705,630)),0,3,49⟩
/-- Rotation entry 3775 in the panel certificates modulo 83. -/
noncomputable def e83x3775 : Entry := ⟨((-1089,-450,402),(198,-1050,-639),(570,-495,990)),0,3,61⟩
/-- Rotation entry 3776 in the panel certificates modulo 83. -/
noncomputable def e83x3776 : Entry := ⟨((-1110,-270,-495),(234,-1215,138),(-513,30,1134)),0,3,66⟩
/-- Rotation entry 3777 in the panel certificates modulo 83. -/
noncomputable def e83x3777 : Entry := ⟨((-558,1050,369),(81,450,-1158),(1110,495,270)),0,3,84⟩
/-- Rotation entry 3778 in the panel certificates modulo 83. -/
noncomputable def e83x3778 : Entry := ⟨((-1050,450,-495),(-369,-1158,-270),(-558,-81,1110)),0,4,10⟩
/-- Rotation entry 3779 in the panel certificates modulo 83. -/
noncomputable def e83x3779 : Entry := ⟨((-225,1050,630),(-126,-657,1050),(1218,126,225)),0,4,12⟩
/-- Rotation entry 3780 in the panel certificates modulo 83. -/
noncomputable def e83x3780 : Entry := ⟨((-975,450,630),(-18,-1026,705),(-774,-543,-810)),0,4,23⟩
/-- Rotation entry 3781 in the panel certificates modulo 83. -/
noncomputable def e83x3781 : Entry := ⟨((-591,-1062,270),(738,-159,990),(-810,630,705)),0,4,46⟩
/-- Rotation entry 3782 in the panel certificates modulo 83. -/
noncomputable def e83x3782 : Entry := ⟨((543,1026,-450),(-774,-18,-975),(-810,705,630)),0,4,49⟩
/-- Rotation entry 3783 in the panel certificates modulo 83. -/
noncomputable def e83x3783 : Entry := ⟨((738,591,810),(-159,1062,-630),(-990,270,705)),0,4,61⟩
/-- Rotation entry 3784 in the panel certificates modulo 83. -/
noncomputable def e83x3784 : Entry := ⟨((-558,369,1050),(81,-1158,450),(1110,270,495)),0,4,66⟩
/-- Rotation entry 3785 in the panel certificates modulo 83. -/
noncomputable def e83x3785 : Entry := ⟨((-1089,402,-450),(198,-639,-1050),(570,990,-495)),0,4,70⟩
/-- Rotation entry 3786 in the panel certificates modulo 83. -/
noncomputable def e83x3786 : Entry := ⟨((-630,450,-975),(-1050,-495,450),(-225,1050,630)),0,0,12⟩
/-- Rotation entry 3787 in the panel certificates modulo 83. -/
noncomputable def e83x3787 : Entry := ⟨((-810,-705,630),(-30,-810,-945),(945,-630,510)),0,0,42⟩
/-- Rotation entry 3788 in the panel certificates modulo 83. -/
noncomputable def e83x3788 : Entry := ⟨((-510,945,-630),(945,-30,-810),(-630,-810,-705)),0,0,54⟩
/-- Rotation entry 3789 in the panel certificates modulo 83. -/
noncomputable def e83x3789 : Entry := ⟨((-270,495,-1110),(-705,-990,-270),(-990,570,495)),0,0,78⟩
/-- Rotation entry 3790 in the panel certificates modulo 83. -/
noncomputable def e83x3790 : Entry := ⟨((-520,565,-980),(-1060,-620,205),(-395,920,740)),4,0,3⟩
/-- Rotation entry 3791 in the panel certificates modulo 83. -/
noncomputable def e83x3791 : Entry := ⟨((220,395,1160),(1220,40,-245),(-115,1180,-380)),4,0,57⟩
/-- Rotation entry 3792 in the panel certificates modulo 83. -/
noncomputable def e83x3792 : Entry := ⟨((-738,-810,-591),(-159,-630,1062),(-990,705,270)),0,3,70⟩
/-- Rotation entry 3793 in the panel certificates modulo 83. -/
noncomputable def e83x3793 : Entry := ⟨((-499,-140,1132),(740,-980,205),(-868,-755,-476)),4,3,23⟩
/-- Rotation entry 3794 in the panel certificates modulo 83. -/
noncomputable def e83x3794 : Entry := ⟨((61,1160,-448),(952,245,764),(-800,380,875)),4,3,38⟩
/-- Rotation entry 3795 in the panel certificates modulo 83. -/
noncomputable def e83x3795 : Entry := ⟨((-499,1132,-140),(740,205,-980),(-868,-476,-755)),4,4,21⟩
/-- Rotation entry 3796 in the panel certificates modulo 83. -/
noncomputable def e83x3796 : Entry := ⟨((-976,-632,445),(268,-949,-760),(725,-500,880)),4,4,38⟩
/-- Rotation entry 3797 in the panel certificates modulo 83. -/
noncomputable def e83x3797 : Entry := ⟨((166,-913,830),(415,830,830),(-1162,166,415)),4,4,0⟩
/-- Rotation entry 3798 in the panel certificates modulo 83. -/
noncomputable def e83x3798 : Entry := ⟨((-996,0,-747),(747,0,-996),(0,-1245,0)),0,3,0⟩
/-- Rotation entry 3799 in the panel certificates modulo 83. -/
noncomputable def e83x3799 : Entry := ⟨((-990,705,270),(495,270,1110),(570,990,-495)),0,0,70⟩
/-- Rotation entry 3800 in the panel certificates modulo 83. -/
noncomputable def e83x3800 : Entry := ⟨((-725,500,-880),(800,-380,-875),(620,1075,100)),4,0,38⟩
/-- Rotation entry 3801 in the panel certificates modulo 83. -/
noncomputable def e83x3801 : Entry := ⟨((-725,-880,500),(800,-875,-380),(620,100,1075)),4,0,58⟩
/-- Rotation entry 3802 in the panel certificates modulo 83. -/
noncomputable def e83x3802 : Entry := ⟨((-1160,245,380),(220,1220,-115),(-395,-40,-1180)),4,0,66⟩
/-- Rotation entry 3803 in the panel certificates modulo 83. -/
noncomputable def e83x3803 : Entry := ⟨((-450,-1050,495),(81,-558,-1110),(-1158,369,-270)),0,4,21⟩
/-- Rotation entry 3804 in the panel certificates modulo 83. -/
noncomputable def e83x3804 : Entry := ⟨((-1050,-495,450),(-630,450,-975),(225,-1050,-630)),0,0,12⟩
/-- Rotation entry 3805 in the panel certificates modulo 83. -/
noncomputable def e83x3805 : Entry := ⟨((-450,495,-1050),(81,-1110,-558),(-1158,-270,369)),0,3,23⟩
/-- Rotation entry 3806 in the panel certificates modulo 83. -/
noncomputable def e83x3806 : Entry := ⟨((166,830,-913),(-415,-830,-830),(-1162,415,166)),4,3,0⟩
/-- Rotation entry 3807 in the panel certificates modulo 83. -/
noncomputable def e83x3807 : Entry := ⟨((-1050,450,-495),(-630,-975,450),(225,-630,-1050)),0,0,10⟩
/-- Rotation entry 3808 in the panel certificates modulo 83. -/
noncomputable def e83x3808 : Entry := ⟨((320,1180,235),(1195,-340,80),(140,205,-1220)),4,0,59⟩
/-- Rotation entry 3809 in the panel certificates modulo 83. -/
noncomputable def e83x3809 : Entry := ⟨((-320,-520,1085),(605,-1040,-320),(-1040,-445,-520)),4,0,80⟩
/-- Rotation entry 3810 in the panel certificates modulo 83. -/
noncomputable def e83x3810 : Entry := ⟨((-140,1220,-205),(973,236,740),(764,-77,-980)),4,4,39⟩
/-- Rotation entry 3811 in the panel certificates modulo 83. -/
noncomputable def e83x3811 : Entry := ⟨((166,-913,830),(-415,-830,-830),(-1162,166,415)),4,4,0⟩
/-- Rotation entry 3812 in the panel certificates modulo 83. -/
noncomputable def e83x3812 : Entry := ⟨((270,-270,1185),(30,1215,270),(-1215,-30,270)),0,0,33⟩
/-- Rotation entry 3813 in the panel certificates modulo 83. -/
noncomputable def e83x3813 : Entry := ⟨((320,235,1180),(1195,80,-340),(140,-1220,205)),4,0,39⟩
/-- Rotation entry 3814 in the panel certificates modulo 83. -/
noncomputable def e83x3814 : Entry := ⟨((-320,1085,-520),(605,-320,-1040),(-1040,-520,-445)),4,0,74⟩
/-- Rotation entry 3815 in the panel certificates modulo 83. -/
noncomputable def e83x3815 : Entry := ⟨((-495,-570,990),(270,990,705),(-1110,495,-270)),0,0,62⟩
/-- Rotation entry 3816 in the panel certificates modulo 83. -/
noncomputable def e83x3816 : Entry := ⟨((-80,-235,1220),(340,-1180,-205),(-1195,-320,-140)),4,0,6⟩
/-- Rotation entry 3817 in the panel certificates modulo 83. -/
noncomputable def e83x3817 : Entry := ⟨((270,30,1215),(786,945,-198),(-927,810,186)),0,3,2⟩
/-- Rotation entry 3818 in the panel certificates modulo 83. -/
noncomputable def e83x3818 : Entry := ⟨((-225,630,1050),(-126,1050,-657),(-1218,-225,-126)),0,3,10⟩
/-- Rotation entry 3819 in the panel certificates modulo 83. -/
noncomputable def e83x3819 : Entry := ⟨((-810,630,705),(-774,-975,-18),(543,-450,1026)),0,3,46⟩
/-- Rotation entry 3820 in the panel certificates modulo 83. -/
noncomputable def e83x3820 : Entry := ⟨((-1185,-270,270),(-54,-753,-990),(378,-954,705)),0,4,2⟩
/-- Rotation entry 3821 in the panel certificates modulo 83. -/
noncomputable def e83x3821 : Entry := ⟨((369,1158,270),(-558,-81,1110),(-1050,450,-495)),0,4,10⟩
/-- Rotation entry 3822 in the panel certificates modulo 83. -/
noncomputable def e83x3822 : Entry := ⟨((-639,-198,1050),(-402,-1089,-450),(990,-570,495)),0,4,80⟩
/-- Rotation entry 3823 in the panel certificates modulo 83. -/
noncomputable def e83x3823 : Entry := ⟨((30,270,1215),(-270,-1185,270),(1215,-270,30)),0,0,30⟩
/-- Rotation entry 3824 in the panel certificates modulo 83. -/
noncomputable def e83x3824 : Entry := ⟨((-80,1220,-235),(340,-205,-1180),(-1195,-140,-320)),4,0,9⟩
/-- Rotation entry 3825 in the panel certificates modulo 83. -/
noncomputable def e83x3825 : Entry := ⟨((-1185,270,-270),(-54,-990,-753),(378,705,-954)),0,3,3⟩
/-- Rotation entry 3826 in the panel certificates modulo 83. -/
noncomputable def e83x3826 : Entry := ⟨((369,270,1158),(-558,1110,-81),(-1050,-495,450)),0,3,12⟩
/-- Rotation entry 3827 in the panel certificates modulo 83. -/
noncomputable def e83x3827 : Entry := ⟨((-639,1050,-198),(-402,-450,-1089),(990,495,-570)),0,3,74⟩
/-- Rotation entry 3828 in the panel certificates modulo 83. -/
noncomputable def e83x3828 : Entry := ⟨((270,1215,30),(786,-198,945),(-927,186,810)),0,4,3⟩
/-- Rotation entry 3829 in the panel certificates modulo 83. -/
noncomputable def e83x3829 : Entry := ⟨((-810,705,630),(-774,-18,-975),(543,1026,-450)),0,4,49⟩
/-- Rotation entry 3830 in the panel certificates modulo 83. -/
noncomputable def e83x3830 : Entry := ⟨((-369,-558,1050),(1158,81,450),(270,-1110,-495)),0,4,74⟩
/-- Rotation entry 3831 in the panel certificates modulo 83. -/
noncomputable def e83x3831 : Entry := ⟨((-830,166,913),(-415,-1162,-166),(830,-415,830)),1,5,0⟩
/-- Rotation entry 3832 in the panel certificates modulo 83. -/
noncomputable def e83x3832 : Entry := ⟨((-830,913,166),(-415,-166,-1162),(830,830,-415)),1,6,0⟩
/-- Rotation entry 3833 in the panel certificates modulo 83. -/
noncomputable def e83x3833 : Entry := ⟨((-415,1162,166),(830,415,-830),(-830,-166,-913)),4,5,0⟩
/-- Rotation entry 3834 in the panel certificates modulo 83. -/
noncomputable def e83x3834 : Entry := ⟨((-415,166,1162),(830,-830,415),(-830,-913,-166)),4,6,0⟩
/-- Rotation entry 3835 in the panel certificates modulo 83. -/
noncomputable def e83x3835 : Entry := ⟨((30,1215,270),(270,-270,1185),(1215,30,-270)),0,0,33⟩
/-- Rotation entry 3836 in the panel certificates modulo 83. -/
noncomputable def e83x3836 : Entry := ⟨((-270,990,705),(1110,495,-270),(-495,570,-990)),0,0,67⟩
/-- Rotation entry 3837 in the panel certificates modulo 83. -/
noncomputable def e83x3837 : Entry := ⟨((-445,880,760),(80,835,-920),(1160,280,355)),4,0,25⟩
/-- Rotation entry 3838 in the panel certificates modulo 83. -/
noncomputable def e83x3838 : Entry := ⟨((-462,666,945),(-225,-1050,630),(-1134,-63,-510)),0,4,6⟩
/-- Rotation entry 3839 in the panel certificates modulo 83. -/
noncomputable def e83x3839 : Entry := ⟨((-975,-450,-630),(738,-234,-975),(-234,1137,-450)),0,4,26⟩
/-- Rotation entry 3840 in the panel certificates modulo 83. -/
noncomputable def e83x3840 : Entry := ⟨((-186,198,-1215),(-810,-945,-30),(-927,786,270)),0,4,39⟩
/-- Rotation entry 3841 in the panel certificates modulo 83. -/
noncomputable def e83x3841 : Entry := ⟨((-1205,140,-280),(308,331,-1160),(56,1192,355)),4,4,61⟩
/-- Rotation entry 3842 in the panel certificates modulo 83. -/
noncomputable def e83x3842 : Entry := ⟨((-630,1050,225),(-450,-495,1050),(975,450,630)),0,0,26⟩
/-- Rotation entry 3843 in the panel certificates modulo 83. -/
noncomputable def e83x3843 : Entry := ⟨((30,270,-1215),(-270,-1185,-270),(-1215,270,30)),0,0,29⟩
/-- Rotation entry 3844 in the panel certificates modulo 83. -/
noncomputable def e83x3844 : Entry := ⟨((-705,630,-810),(810,945,30),(630,-510,-945)),0,0,39⟩
/-- Rotation entry 3845 in the panel certificates modulo 83. -/
noncomputable def e83x3845 : Entry := ⟨((-945,810,30),(-510,-630,945),(630,705,810)),0,0,41⟩
/-- Rotation entry 3846 in the panel certificates modulo 83. -/
noncomputable def e83x3846 : Entry := ⟨((-30,810,945),(810,-705,630),(945,630,-510)),0,0,47⟩
/-- Rotation entry 3847 in the panel certificates modulo 83. -/
noncomputable def e83x3847 : Entry := ⟨((-705,270,-990),(990,495,-570),(270,-1110,-495)),0,0,74⟩
/-- Rotation entry 3848 in the panel certificates modulo 83. -/
noncomputable def e83x3848 : Entry := ⟨((-1060,205,-620),(-520,-980,565),(395,-740,-920)),4,0,2⟩
/-- Rotation entry 3849 in the panel certificates modulo 83. -/
noncomputable def e83x3849 : Entry := ⟨((-1195,-320,-140),(80,235,-1220),(340,-1180,-205)),4,0,6⟩
/-- Rotation entry 3850 in the panel certificates modulo 83. -/
noncomputable def e83x3850 : Entry := ⟨((-980,-565,-520),(740,-920,-395),(205,620,-1060)),4,0,31⟩
/-- Rotation entry 3851 in the panel certificates modulo 83. -/
noncomputable def e83x3851 : Entry := ⟨((-760,355,-920),(-445,-1160,-80),(880,-280,-835)),4,0,55⟩
/-- Rotation entry 3852 in the panel certificates modulo 83. -/
noncomputable def e83x3852 : Entry := ⟨((-942,81,-810),(-81,-1242,-30),(810,-30,-945)),0,4,58⟩
/-- Rotation entry 3853 in the panel certificates modulo 83. -/
noncomputable def e83x3853 : Entry := ⟨((-954,-753,270),(705,-990,-270),(-378,54,-1185)),0,4,75⟩
/-- Rotation entry 3854 in the panel certificates modulo 83. -/
noncomputable def e83x3854 : Entry := ⟨((-990,570,-495),(-402,-1089,-450),(639,198,-1050)),0,4,80⟩
/-- Rotation entry 3855 in the panel certificates modulo 83. -/
noncomputable def e83x3855 : Entry := ⟨((-830,415,-830),(-166,-1162,-415),(-913,-166,830)),1,4,0⟩
/-- Rotation entry 3856 in the panel certificates modulo 83. -/
noncomputable def e83x3856 : Entry := ⟨((-1162,166,-415),(166,-913,-830),(-415,-830,830)),3,4,0⟩
/-- Rotation entry 3857 in the panel certificates modulo 83. -/
noncomputable def e83x3857 : Entry := ⟨((630,975,-450),(225,-630,-1050),(-1050,450,-495)),0,0,10⟩
/-- Rotation entry 3858 in the panel certificates modulo 83. -/
noncomputable def e83x3858 : Entry := ⟨((-1050,-630,-225),(450,-975,630),(-495,450,1050)),0,0,15⟩
/-- Rotation entry 3859 in the panel certificates modulo 83. -/
noncomputable def e83x3859 : Entry := ⟨((-450,630,975),(495,1050,-450),(-1050,225,-630)),0,0,19⟩
/-- Rotation entry 3860 in the panel certificates modulo 83. -/
noncomputable def e83x3860 : Entry := ⟨((-630,705,810),(-945,-810,-30),(510,-630,945)),0,0,48⟩
/-- Rotation entry 3861 in the panel certificates modulo 83. -/
noncomputable def e83x3861 : Entry := ⟨((270,495,-1110),(-990,-570,-495),(-705,990,270)),0,0,75⟩
/-- Rotation entry 3862 in the panel certificates modulo 83. -/
noncomputable def e83x3862 : Entry := ⟨((-990,-495,-570),(-705,270,990),(-270,1110,-495)),0,0,77⟩
/-- Rotation entry 3863 in the panel certificates modulo 83. -/
noncomputable def e83x3863 : Entry := ⟨((30,270,1215),(270,1185,-270),(1215,-270,30)),0,0,30⟩
/-- Rotation entry 3864 in the panel certificates modulo 83. -/
noncomputable def e83x3864 : Entry := ⟨((-945,-810,30),(510,-630,-945),(630,-705,810)),0,0,50⟩
/-- Rotation entry 3865 in the panel certificates modulo 83. -/
noncomputable def e83x3865 : Entry := ⟨((-445,760,880),(80,-920,835),(1160,355,280)),4,0,22⟩
/-- Rotation entry 3866 in the panel certificates modulo 83. -/
noncomputable def e83x3866 : Entry := ⟨((-462,945,666),(-225,630,-1050),(-1134,-510,-63)),0,3,9⟩
/-- Rotation entry 3867 in the panel certificates modulo 83. -/
noncomputable def e83x3867 : Entry := ⟨((-975,-630,-450),(738,-975,-234),(-234,-450,1137)),0,3,28⟩
/-- Rotation entry 3868 in the panel certificates modulo 83. -/
noncomputable def e83x3868 : Entry := ⟨((-810,705,630),(738,990,-159),(-591,270,-1062)),0,3,49⟩
/-- Rotation entry 3869 in the panel certificates modulo 83. -/
noncomputable def e83x3869 : Entry := ⟨((-1205,-280,140),(308,-1160,331),(56,355,1192)),4,3,70⟩
/-- Rotation entry 3870 in the panel certificates modulo 83. -/
noncomputable def e83x3870 : Entry := ⟨((-270,-1185,270),(30,270,1215),(-1215,270,-30)),0,0,30⟩
/-- Rotation entry 3871 in the panel certificates modulo 83. -/
noncomputable def e83x3871 : Entry := ⟨((-945,-510,-630),(810,-630,-705),(-30,-945,810)),0,0,46⟩
/-- Rotation entry 3872 in the panel certificates modulo 83. -/
noncomputable def e83x3872 : Entry := ⟨((-630,-945,-510),(705,-810,630),(-810,30,945)),0,0,58⟩
/-- Rotation entry 3873 in the panel certificates modulo 83. -/
noncomputable def e83x3873 : Entry := ⟨((-495,-990,570),(-270,705,990),(-1110,270,-495)),0,0,82⟩
/-- Rotation entry 3874 in the panel certificates modulo 83. -/
noncomputable def e83x3874 : Entry := ⟨((-1060,-620,205),(-520,565,-980),(395,-920,-740)),4,0,3⟩
/-- Rotation entry 3875 in the panel certificates modulo 83. -/
noncomputable def e83x3875 : Entry := ⟨((-1195,-140,-320),(80,-1220,235),(340,-205,-1180)),4,0,9⟩
/-- Rotation entry 3876 in the panel certificates modulo 83. -/
noncomputable def e83x3876 : Entry := ⟨((-760,-920,355),(-445,-80,-1160),(880,-835,-280)),4,0,45⟩
/-- Rotation entry 3877 in the panel certificates modulo 83. -/
noncomputable def e83x3877 : Entry := ⟨((-1160,-220,395),(-245,1220,-40),(-380,-115,-1180)),4,0,49⟩
/-- Rotation entry 3878 in the panel certificates modulo 83. -/
noncomputable def e83x3878 : Entry := ⟨((-942,-810,81),(-81,-30,-1242),(810,-945,-30)),0,3,38⟩
/-- Rotation entry 3879 in the panel certificates modulo 83. -/
noncomputable def e83x3879 : Entry := ⟨((-990,-495,570),(-402,-450,-1089),(639,-1050,198)),0,3,74⟩
/-- Rotation entry 3880 in the panel certificates modulo 83. -/
noncomputable def e83x3880 : Entry := ⟨((-954,270,-753),(705,-270,-990),(-378,-1185,54)),0,3,77⟩
/-- Rotation entry 3881 in the panel certificates modulo 83. -/
noncomputable def e83x3881 : Entry := ⟨((-880,-35,880),(640,-880,605),(605,880,640)),4,0,30⟩
/-- Rotation entry 3882 in the panel certificates modulo 83. -/
noncomputable def e83x3882 : Entry := ⟨((-1050,450,495),(225,-630,1050),(630,975,450)),0,0,9⟩
/-- Rotation entry 3883 in the panel certificates modulo 83. -/
noncomputable def e83x3883 : Entry := ⟨((-1162,-415,166),(166,-830,-913),(-415,830,-830)),2,3,0⟩
/-- Rotation entry 3884 in the panel certificates modulo 83. -/
noncomputable def e83x3884 : Entry := ⟨((270,-30,1215),(270,1215,-30),(-1185,270,270)),0,0,4⟩
/-- Rotation entry 3885 in the panel certificates modulo 83. -/
noncomputable def e83x3885 : Entry := ⟨((225,-1050,630),(1050,495,450),(-630,450,975)),0,0,11⟩
/-- Rotation entry 3886 in the panel certificates modulo 83. -/
noncomputable def e83x3886 : Entry := ⟨((630,-810,705),(510,945,630),(-945,-30,810)),0,0,45⟩
/-- Rotation entry 3887 in the panel certificates modulo 83. -/
noncomputable def e83x3887 : Entry := ⟨((520,-565,980),(395,-920,-740),(-1060,-620,205)),4,0,3⟩
/-- Rotation entry 3888 in the panel certificates modulo 83. -/
noncomputable def e83x3888 : Entry := ⟨((-1134,-495,-138),(513,-1110,-234),(30,270,-1215)),0,3,29⟩
/-- Rotation entry 3889 in the panel certificates modulo 83. -/
noncomputable def e83x3889 : Entry := ⟨((-913,-830,166),(830,-830,415),(-166,415,1162)),4,2,0⟩
/-- Rotation entry 3890 in the panel certificates modulo 83. -/
noncomputable def e83x3890 : Entry := ⟨((-1050,-450,495),(630,-975,450),(225,630,1050)),0,0,7⟩
/-- Rotation entry 3891 in the panel certificates modulo 83. -/
noncomputable def e83x3891 : Entry := ⟨((-495,-1050,-450),(1050,-225,-630),(450,-630,975)),0,0,20⟩
/-- Rotation entry 3892 in the panel certificates modulo 83. -/
noncomputable def e83x3892 : Entry := ⟨((-810,30,-945),(705,-810,-630),(-630,-945,510)),0,0,40⟩
/-- Rotation entry 3893 in the panel certificates modulo 83. -/
noncomputable def e83x3893 : Entry := ⟨((-990,-270,-705),(570,495,-990),(495,-1110,-270)),0,0,68⟩
/-- Rotation entry 3894 in the panel certificates modulo 83. -/
noncomputable def e83x3894 : Entry := ⟨((-990,-570,-495),(270,495,-1110),(705,-990,-270)),0,0,75⟩
/-- Rotation entry 3895 in the panel certificates modulo 83. -/
noncomputable def e83x3895 : Entry := ⟨((-700,245,-1000),(755,-700,-700),(-700,-1000,245)),1,0,1⟩
/-- Rotation entry 3896 in the panel certificates modulo 83. -/
noncomputable def e83x3896 : Entry := ⟨((-520,-565,980),(395,920,740),(-1060,620,-205)),1,0,2⟩
/-- Rotation entry 3897 in the panel certificates modulo 83. -/
noncomputable def e83x3897 : Entry := ⟨((-520,980,-565),(395,740,920),(-1060,-205,620)),1,0,3⟩
/-- Rotation entry 3898 in the panel certificates modulo 83. -/
noncomputable def e83x3898 : Entry := ⟨((-920,-80,835),(355,-1160,280),(760,445,880)),1,0,10⟩
/-- Rotation entry 3899 in the panel certificates modulo 83. -/
noncomputable def e83x3899 : Entry := ⟨((-835,-280,-880),(80,1160,-445),(920,-355,-760)),1,0,47⟩
/-- Rotation entry 3900 in the panel certificates modulo 83. -/
noncomputable def e83x3900 : Entry := ⟨((-835,-880,-280),(80,-445,1160),(920,-760,-355)),1,0,53⟩
/-- Rotation entry 3901 in the panel certificates modulo 83. -/
noncomputable def e83x3901 : Entry := ⟨((-320,-605,-1040),(1085,320,-520),(-520,1040,-445)),1,0,66⟩
/-- Rotation entry 3902 in the panel certificates modulo 83. -/
noncomputable def e83x3902 : Entry := ⟨((-980,-755,-140),(-280,140,1205),(-715,980,-280)),1,0,76⟩
/-- Rotation entry 3903 in the panel certificates modulo 83. -/
noncomputable def e83x3903 : Entry := ⟨((-980,-140,-755),(-280,1205,140),(-715,-280,980)),1,0,78⟩
/-- Rotation entry 3904 in the panel certificates modulo 83. -/
noncomputable def e83x3904 : Entry := ⟨((-395,1180,40),(220,115,-1220),(-1160,-380,-245)),1,0,81⟩
/-- Rotation entry 3905 in the panel certificates modulo 83. -/
noncomputable def e83x3905 : Entry := ⟨((-320,-1040,-605),(1085,-520,320),(-520,-445,1040)),1,0,84⟩
/-- Rotation entry 3906 in the panel certificates modulo 83. -/
noncomputable def e83x3906 : Entry := ⟨((-1185,270,270),(-54,753,-990),(-378,-954,-705)),0,1,4⟩
/-- Rotation entry 3907 in the panel certificates modulo 83. -/
noncomputable def e83x3907 : Entry := ⟨((-369,1158,-270),(-558,81,1110),(-1050,-450,-495)),0,1,8⟩
/-- Rotation entry 3908 in the panel certificates modulo 83. -/
noncomputable def e83x3908 : Entry := ⟨((-462,-666,-945),(1134,-63,-510),(225,-1050,630)),0,1,11⟩
/-- Rotation entry 3909 in the panel certificates modulo 83. -/
noncomputable def e83x3909 : Entry := ⟨((-975,450,630),(234,1137,-450),(-738,-234,-975)),0,1,23⟩
/-- Rotation entry 3910 in the panel certificates modulo 83. -/
noncomputable def e83x3910 : Entry := ⟨((-186,927,810),(-198,786,-945),(-1215,-270,30)),0,1,35⟩
/-- Rotation entry 3911 in the panel certificates modulo 83. -/
noncomputable def e83x3911 : Entry := ⟨((-159,738,-990),(630,-810,-705),(-1062,-591,-270)),0,1,51⟩
/-- Rotation entry 3912 in the panel certificates modulo 83. -/
noncomputable def e83x3912 : Entry := ⟨((-945,-510,630),(-462,1134,225),(-666,-63,-1050)),0,1,52⟩
/-- Rotation entry 3913 in the panel certificates modulo 83. -/
noncomputable def e83x3913 : Entry := ⟨((-462,-945,-666),(1134,-510,-63),(225,630,-1050)),0,2,8⟩
/-- Rotation entry 3914 in the panel certificates modulo 83. -/
noncomputable def e83x3914 : Entry := ⟨((-369,-270,1158),(-558,1110,81),(-1050,-495,-450)),0,2,11⟩
/-- Rotation entry 3915 in the panel certificates modulo 83. -/
noncomputable def e83x3915 : Entry := ⟨((-975,630,450),(234,-450,1137),(-738,-975,-234)),0,2,21⟩
/-- Rotation entry 3916 in the panel certificates modulo 83. -/
noncomputable def e83x3916 : Entry := ⟨((-198,-945,786),(-186,810,927),(-1215,30,-270)),0,2,32⟩
/-- Rotation entry 3917 in the panel certificates modulo 83. -/
noncomputable def e83x3917 : Entry := ⟨((-945,630,-510),(-462,225,1134),(-666,-1050,-63)),0,2,42⟩
/-- Rotation entry 3918 in the panel certificates modulo 83. -/
noncomputable def e83x3918 : Entry := ⟨((-159,-990,738),(630,-705,-810),(-1062,-270,-591)),0,2,48⟩
/-- Rotation entry 3919 in the panel certificates modulo 83. -/
noncomputable def e83x3919 : Entry := ⟨((-810,630,-705),(543,-450,-1026),(-774,-975,18)),0,2,52⟩
/-- Rotation entry 3920 in the panel certificates modulo 83. -/
noncomputable def e83x3920 : Entry := ⟨((-495,270,-1110),(-138,-1215,-234),(-1134,30,513)),0,2,65⟩
/-- Rotation entry 3921 in the panel certificates modulo 83. -/
noncomputable def e83x3921 : Entry := ⟨((-198,1050,-639),(570,-495,-990),(-1089,-450,-402)),0,2,72⟩
/-- Rotation entry 3922 in the panel certificates modulo 83. -/
noncomputable def e83x3922 : Entry := ⟨((-560,1045,-380),(-608,-644,-875),(-931,-208,800)),1,1,21⟩
/-- Rotation entry 3923 in the panel certificates modulo 83. -/
noncomputable def e83x3923 : Entry := ⟨((-640,605,-880),(341,1088,500),(-1012,-16,725)),1,1,32⟩
/-- Rotation entry 3924 in the panel certificates modulo 83. -/
noncomputable def e83x3924 : Entry := ⟨((-560,-380,1045),(608,875,644),(-931,800,-208)),1,2,23⟩
/-- Rotation entry 3925 in the panel certificates modulo 83. -/
noncomputable def e83x3925 : Entry := ⟨((-640,-880,605),(341,500,1088),(-1012,725,-16)),1,2,35⟩
/-- Rotation entry 3926 in the panel certificates modulo 83. -/
noncomputable def e83x3926 : Entry := ⟨((415,-830,-830),(830,-415,830),(-830,-830,415)),1,0,0⟩
/-- Rotation entry 3927 in the panel certificates modulo 83. -/
noncomputable def e83x3927 : Entry := ⟨((-830,-415,830),(-830,830,-415),(-415,-830,-830)),4,0,0⟩
/-- Rotation entry 3928 in the panel certificates modulo 83. -/
noncomputable def e83x3928 : Entry := ⟨((-270,-30,-1215),(1185,270,-270),(270,-1215,-30)),0,0,2⟩
/-- Rotation entry 3929 in the panel certificates modulo 83. -/
noncomputable def e83x3929 : Entry := ⟨((30,-270,-1215),(1215,270,-30),(-270,1185,-270)),0,0,35⟩
/-- Rotation entry 3930 in the panel certificates modulo 83. -/
noncomputable def e83x3930 : Entry := ⟨((-30,-810,-945),(-810,-705,630),(-945,630,-510)),0,0,42⟩
/-- Rotation entry 3931 in the panel certificates modulo 83. -/
noncomputable def e83x3931 : Entry := ⟨((-945,-810,-30),(-630,705,810),(-510,630,-945)),0,0,48⟩
/-- Rotation entry 3932 in the panel certificates modulo 83. -/
noncomputable def e83x3932 : Entry := ⟨((-270,705,-990),(495,990,570),(1110,-270,-495)),0,0,63⟩
/-- Rotation entry 3933 in the panel certificates modulo 83. -/
noncomputable def e83x3933 : Entry := ⟨((35,-880,-880),(-880,-640,605),(-880,605,-640)),1,0,4⟩
/-- Rotation entry 3934 in the panel certificates modulo 83. -/
noncomputable def e83x3934 : Entry := ⟨((80,-1195,-340),(235,-320,1180),(-1220,-140,205)),1,0,55⟩
/-- Rotation entry 3935 in the panel certificates modulo 83. -/
noncomputable def e83x3935 : Entry := ⟨((-800,-725,-620),(-380,-500,1075),(875,-880,-100)),1,0,72⟩
/-- Rotation entry 3936 in the panel certificates modulo 83. -/
noncomputable def e83x3936 : Entry := ⟨((-270,-270,-1185),(-954,-705,378),(-753,990,-54)),0,2,31⟩
/-- Rotation entry 3937 in the panel certificates modulo 83. -/
noncomputable def e83x3937 : Entry := ⟨((-560,1045,-380),(608,644,875),(-931,-208,800)),1,1,21⟩
/-- Rotation entry 3938 in the panel certificates modulo 83. -/
noncomputable def e83x3938 : Entry := ⟨((-270,-1215,-30),(1185,-270,270),(270,-30,-1215)),0,0,3⟩
/-- Rotation entry 3939 in the panel certificates modulo 83. -/
noncomputable def e83x3939 : Entry := ⟨((495,-570,-990),(270,-990,705),(-1110,-495,-270)),0,0,84⟩
/-- Rotation entry 3940 in the panel certificates modulo 83. -/
noncomputable def e83x3940 : Entry := ⟨((-500,880,-725),(-1075,-100,620),(-380,-875,-800)),1,0,51⟩
/-- Rotation entry 3941 in the panel certificates modulo 83. -/
noncomputable def e83x3941 : Entry := ⟨((-800,-620,-725),(-380,1075,-500),(875,-100,-880)),1,0,65⟩
/-- Rotation entry 3942 in the panel certificates modulo 83. -/
noncomputable def e83x3942 : Entry := ⟨((-639,-402,990),(1050,-450,495),(-198,-1089,-570)),0,1,10⟩
/-- Rotation entry 3943 in the panel certificates modulo 83. -/
noncomputable def e83x3943 : Entry := ⟨((-1215,30,-270),(-138,-1134,495),(-234,513,1110)),0,1,32⟩
/-- Rotation entry 3944 in the panel certificates modulo 83. -/
noncomputable def e83x3944 : Entry := ⟨((-639,990,-402),(1050,495,-450),(-198,-570,-1089)),0,2,12⟩
/-- Rotation entry 3945 in the panel certificates modulo 83. -/
noncomputable def e83x3945 : Entry := ⟨((-608,-875,-644),(-560,-380,1045),(931,-800,208)),1,2,23⟩
/-- Rotation entry 3946 in the panel certificates modulo 83. -/
noncomputable def e83x3946 : Entry := ⟨((30,-1215,-270),(1215,-30,270),(-270,-270,1185)),0,0,32⟩
/-- Rotation entry 3947 in the panel certificates modulo 83. -/
noncomputable def e83x3947 : Entry := ⟨((80,-340,-1195),(235,1180,-320),(-1220,205,-140)),1,0,45⟩
/-- Rotation entry 3948 in the panel certificates modulo 83. -/
noncomputable def e83x3948 : Entry := ⟨((0,-1245,0),(1245,0,0),(0,0,1245)),0,0,0⟩
/-- Rotation entry 3949 in the panel certificates modulo 83. -/
noncomputable def e83x3949 : Entry := ⟨((-270,-1110,495),(-990,495,570),(-705,-270,-990)),0,0,76⟩
/-- Rotation entry 3950 in the panel certificates modulo 83. -/
noncomputable def e83x3950 : Entry := ⟨((-500,-725,880),(-1075,620,-100),(-380,-800,-875)),1,0,48⟩
/-- Rotation entry 3951 in the panel certificates modulo 83. -/
noncomputable def e83x3951 : Entry := ⟨((-198,786,-945),(-186,927,810),(-1215,-270,30)),0,1,35⟩
/-- Rotation entry 3952 in the panel certificates modulo 83. -/
noncomputable def e83x3952 : Entry := ⟨((-1215,-270,30),(-138,495,-1134),(-234,1110,513)),0,2,35⟩
/-- Rotation entry 3953 in the panel certificates modulo 83. -/
noncomputable def e83x3953 : Entry := ⟨((0,0,-1245),(-996,-747,0),(-747,996,0)),0,4,0⟩
/-- Rotation entry 3954 in the panel certificates modulo 83. -/
noncomputable def e83x3954 : Entry := ⟨((0,996,747),(0,-747,996),(1245,0,0)),0,6,0⟩
/-- Rotation entry 3955 in the panel certificates modulo 83. -/
noncomputable def e83x3955 : Entry := ⟨((-415,830,830),(1162,166,415),(166,913,-830)),1,1,0⟩
/-- Rotation entry 3956 in the panel certificates modulo 83. -/
noncomputable def e83x3956 : Entry := ⟨((-450,-495,-1050),(-975,-450,630),(-630,1050,-225)),0,0,25⟩
/-- Rotation entry 3957 in the panel certificates modulo 83. -/
noncomputable def e83x3957 : Entry := ⟨((-620,565,-920),(1060,520,-395),(205,-980,-740)),1,0,6⟩
/-- Rotation entry 3958 in the panel certificates modulo 83. -/
noncomputable def e83x3958 : Entry := ⟨((-235,1220,80),(1180,205,340),(320,140,-1195)),1,0,18⟩
/-- Rotation entry 3959 in the panel certificates modulo 83. -/
noncomputable def e83x3959 : Entry := ⟨((80,1160,-445),(-835,-280,-880),(-920,355,760)),1,0,47⟩
/-- Rotation entry 3960 in the panel certificates modulo 83. -/
noncomputable def e83x3960 : Entry := ⟨((-920,760,355),(-835,-880,-280),(80,-445,1160)),1,0,53⟩
/-- Rotation entry 3961 in the panel certificates modulo 83. -/
noncomputable def e83x3961 : Entry := ⟨((-320,1180,235),(1195,340,-80),(-140,205,-1220)),1,0,58⟩
/-- Rotation entry 3962 in the panel certificates modulo 83. -/
noncomputable def e83x3962 : Entry := ⟨((-800,-875,-380),(-620,100,1075),(-725,880,-500)),1,0,59⟩
/-- Rotation entry 3963 in the panel certificates modulo 83. -/
noncomputable def e83x3963 : Entry := ⟨((-1075,380,500),(620,800,725),(-100,875,-880)),1,0,80⟩
/-- Rotation entry 3964 in the panel certificates modulo 83. -/
noncomputable def e83x3964 : Entry := ⟨((-395,1180,40),(220,115,-1220),(1160,380,245)),1,0,81⟩
/-- Rotation entry 3965 in the panel certificates modulo 83. -/
noncomputable def e83x3965 : Entry := ⟨((-220,1045,640),(1165,380,-220),(-380,560,-1045)),4,0,18⟩
/-- Rotation entry 3966 in the panel certificates modulo 83. -/
noncomputable def e83x3966 : Entry := ⟨((-220,640,1045),(380,1045,-560),(-1165,220,-380)),4,0,20⟩
/-- Rotation entry 3967 in the panel certificates modulo 83. -/
noncomputable def e83x3967 : Entry := ⟨((-920,-355,-760),(835,-280,-880),(-80,1160,-445)),4,0,42⟩
/-- Rotation entry 3968 in the panel certificates modulo 83. -/
noncomputable def e83x3968 : Entry := ⟨((-100,1075,-620),(880,500,725),(-875,380,800)),4,0,53⟩
/-- Rotation entry 3969 in the panel certificates modulo 83. -/
noncomputable def e83x3969 : Entry := ⟨((140,205,-1220),(320,1180,235),(-1195,340,-80)),4,0,59⟩
/-- Rotation entry 3970 in the panel certificates modulo 83. -/
noncomputable def e83x3970 : Entry := ⟨((-395,-40,-1180),(1160,-245,-380),(220,1220,-115)),4,0,66⟩
/-- Rotation entry 3971 in the panel certificates modulo 83. -/
noncomputable def e83x3971 : Entry := ⟨((-520,445,-1040),(320,-1040,-605),(1085,520,-320)),4,0,81⟩
/-- Rotation entry 3972 in the panel certificates modulo 83. -/
noncomputable def e83x3972 : Entry := ⟨((-810,-543,774),(-630,-450,-975),(-705,1026,-18)),0,6,6⟩
/-- Rotation entry 3973 in the panel certificates modulo 83. -/
noncomputable def e83x3973 : Entry := ⟨((495,1050,450),(570,198,-1089),(-990,639,-402)),0,6,20⟩
/-- Rotation entry 3974 in the panel certificates modulo 83. -/
noncomputable def e83x3974 : Entry := ⟨((-510,1134,63),(945,462,-666),(630,225,1050)),0,6,21⟩
/-- Rotation entry 3975 in the panel certificates modulo 83. -/
noncomputable def e83x3975 : Entry := ⟨((-630,-1050,-225),(225,126,-1218),(-1050,657,-126)),0,6,23⟩
/-- Rotation entry 3976 in the panel certificates modulo 83. -/
noncomputable def e83x3976 : Entry := ⟨((-30,1215,-270),(810,-186,-927),(-945,-198,-786)),0,6,31⟩
/-- Rotation entry 3977 in the panel certificates modulo 83. -/
noncomputable def e83x3977 : Entry := ⟨((-270,927,-786),(1215,186,-198),(30,810,945)),0,6,42⟩
/-- Rotation entry 3978 in the panel certificates modulo 83. -/
noncomputable def e83x3978 : Entry := ⟨((-1215,186,-198),(-270,-927,786),(-30,810,945)),0,6,47⟩
/-- Rotation entry 3979 in the panel certificates modulo 83. -/
noncomputable def e83x3979 : Entry := ⟨((-1050,639,198),(495,990,-570),(450,402,1089)),0,6,82⟩
/-- Rotation entry 3980 in the panel certificates modulo 83. -/
noncomputable def e83x3980 : Entry := ⟨((-495,570,990),(1050,-198,639),(-450,-1089,402)),0,6,84⟩
/-- Rotation entry 3981 in the panel certificates modulo 83. -/
noncomputable def e83x3981 : Entry := ⟨((-630,-1071,78),(945,-510,630),(-510,378,1071)),0,6,53⟩
/-- Rotation entry 3982 in the panel certificates modulo 83. -/
noncomputable def e83x3982 : Entry := ⟨((-115,908,-844),(1180,340,205),(380,-781,-892)),1,6,20⟩
/-- Rotation entry 3983 in the panel certificates modulo 83. -/
noncomputable def e83x3983 : Entry := ⟨((0,-747,996),(0,996,747),(-1245,0,0)),0,6,0⟩
/-- Rotation entry 3984 in the panel certificates modulo 83. -/
noncomputable def e83x3984 : Entry := ⟨((-880,605,-640),(35,-880,-880),(880,640,-605)),1,0,4⟩
/-- Rotation entry 3985 in the panel certificates modulo 83. -/
noncomputable def e83x3985 : Entry := ⟨((-380,1075,-500),(-800,-620,-725),(-875,100,880)),1,0,65⟩
/-- Rotation entry 3986 in the panel certificates modulo 83. -/
noncomputable def e83x3986 : Entry := ⟨((-402,639,-990),(450,1050,495),(-1089,198,570)),0,1,22⟩
/-- Rotation entry 3987 in the panel certificates modulo 83. -/
noncomputable def e83x3987 : Entry := ⟨((-198,1215,186),(945,30,810),(-786,-270,927)),0,2,51⟩
/-- Rotation entry 3988 in the panel certificates modulo 83. -/
noncomputable def e83x3988 : Entry := ⟨((-1050,225,630),(-126,-1218,225),(657,126,1050)),0,1,20⟩
/-- Rotation entry 3989 in the panel certificates modulo 83. -/
noncomputable def e83x3989 : Entry := ⟨((-543,1026,450),(-774,18,-975),(-810,-705,630)),0,1,42⟩
/-- Rotation entry 3990 in the panel certificates modulo 83. -/
noncomputable def e83x3990 : Entry := ⟨((-198,186,1215),(945,810,30),(-786,927,-270)),0,1,48⟩
/-- Rotation entry 3991 in the panel certificates modulo 83. -/
noncomputable def e83x3991 : Entry := ⟨((-415,830,830),(1162,415,166),(166,-830,913)),1,2,0⟩
/-- Rotation entry 3992 in the panel certificates modulo 83. -/
noncomputable def e83x3992 : Entry := ⟨((-270,-30,1215),(1185,270,270),(-270,1215,-30)),0,0,1⟩
/-- Rotation entry 3993 in the panel certificates modulo 83. -/
noncomputable def e83x3993 : Entry := ⟨((495,-450,1050),(-450,975,630),(-1050,-630,225)),0,0,16⟩
/-- Rotation entry 3994 in the panel certificates modulo 83. -/
noncomputable def e83x3994 : Entry := ⟨((-270,-1110,-495),(990,-495,570),(-705,-270,990)),0,0,79⟩
/-- Rotation entry 3995 in the panel certificates modulo 83. -/
noncomputable def e83x3995 : Entry := ⟨((-270,-990,705),(1110,-495,-270),(495,570,990)),0,0,81⟩
/-- Rotation entry 3996 in the panel certificates modulo 83. -/
noncomputable def e83x3996 : Entry := ⟨((-620,-920,565),(1060,-395,520),(205,-740,-980)),1,0,9⟩
/-- Rotation entry 3997 in the panel certificates modulo 83. -/
noncomputable def e83x3997 : Entry := ⟨((-620,1075,100),(725,500,-880),(-800,-380,-875)),1,0,39⟩
/-- Rotation entry 3998 in the panel certificates modulo 83. -/
noncomputable def e83x3998 : Entry := ⟨((-395,40,1180),(220,-1220,115),(1160,245,380)),1,0,63⟩
/-- Rotation entry 3999 in the panel certificates modulo 83. -/
noncomputable def e83x3999 : Entry := ⟨((-725,-800,-620),(880,-875,100),(-500,-380,1075)),1,0,67⟩
/-- Rotation entry 4000 in the panel certificates modulo 83. -/
noncomputable def e83x4000 : Entry := ⟨((-220,-380,1165),(-640,1045,220),(-1045,-560,-380)),4,0,10⟩
/-- Rotation entry 4001 in the panel certificates modulo 83. -/
noncomputable def e83x4001 : Entry := ⟨((-220,1045,640),(380,-560,1045),(-1165,-380,220)),4,0,18⟩
/-- Rotation entry 4002 in the panel certificates modulo 83. -/
noncomputable def e83x4002 : Entry := ⟨((-220,640,1045),(1165,-220,380),(-380,-1045,560)),4,0,20⟩
/-- Rotation entry 4003 in the panel certificates modulo 83. -/
noncomputable def e83x4003 : Entry := ⟨((140,-1220,205),(320,235,1180),(-1195,-80,340)),4,0,39⟩
/-- Rotation entry 4004 in the panel certificates modulo 83. -/
noncomputable def e83x4004 : Entry := ⟨((-100,-620,1075),(880,725,500),(-875,800,380)),4,0,47⟩
/-- Rotation entry 4005 in the panel certificates modulo 83. -/
noncomputable def e83x4005 : Entry := ⟨((-920,-760,-355),(835,-880,-280),(-80,-445,1160)),4,0,52⟩
/-- Rotation entry 4006 in the panel certificates modulo 83. -/
noncomputable def e83x4006 : Entry := ⟨((-520,-1040,445),(320,-605,-1040),(1085,-320,520)),4,0,63⟩
/-- Rotation entry 4007 in the panel certificates modulo 83. -/
noncomputable def e83x4007 : Entry := ⟨((-395,-1180,-40),(1160,-380,-245),(220,-115,1220)),4,0,84⟩
/-- Rotation entry 4008 in the panel certificates modulo 83. -/
noncomputable def e83x4008 : Entry := ⟨((-630,-975,-450),(-810,774,-543),(-705,-18,1026)),0,5,9⟩
/-- Rotation entry 4009 in the panel certificates modulo 83. -/
noncomputable def e83x4009 : Entry := ⟨((495,450,1050),(570,-1089,198),(-990,-402,639)),0,5,18⟩
/-- Rotation entry 4010 in the panel certificates modulo 83. -/
noncomputable def e83x4010 : Entry := ⟨((-630,-225,-1050),(225,-1218,126),(-1050,-126,657)),0,5,21⟩
/-- Rotation entry 4011 in the panel certificates modulo 83. -/
noncomputable def e83x4011 : Entry := ⟨((-510,63,1134),(945,-666,462),(630,1050,225)),0,5,23⟩
/-- Rotation entry 4012 in the panel certificates modulo 83. -/
noncomputable def e83x4012 : Entry := ⟨((-270,-786,927),(1215,-198,186),(30,945,810)),0,5,52⟩
/-- Rotation entry 4013 in the panel certificates modulo 83. -/
noncomputable def e83x4013 : Entry := ⟨((-1215,-198,186),(-270,786,-927),(-30,945,810)),0,5,53⟩
/-- Rotation entry 4014 in the panel certificates modulo 83. -/
noncomputable def e83x4014 : Entry := ⟨((-495,990,570),(1050,639,-198),(-450,402,-1089)),0,5,66⟩
/-- Rotation entry 4015 in the panel certificates modulo 83. -/
noncomputable def e83x4015 : Entry := ⟨((-1050,198,639),(495,-570,990),(450,1089,402)),0,5,67⟩
/-- Rotation entry 4016 in the panel certificates modulo 83. -/
noncomputable def e83x4016 : Entry := ⟨((-630,78,-1071),(945,630,-510),(-510,1071,378)),0,5,47⟩
/-- Rotation entry 4017 in the panel certificates modulo 83. -/
noncomputable def e83x4017 : Entry := ⟨((-115,-844,908),(1180,205,340),(380,-892,-781)),1,5,18⟩
/-- Rotation entry 4018 in the panel certificates modulo 83. -/
noncomputable def e83x4018 : Entry := ⟨((-80,340,1195),(1220,-205,140),(235,1180,-320)),1,0,45⟩
/-- Rotation entry 4019 in the panel certificates modulo 83. -/
noncomputable def e83x4019 : Entry := ⟨((-880,-640,605),(35,-880,-880),(880,-605,640)),1,0,4⟩
/-- Rotation entry 4020 in the panel certificates modulo 83. -/
noncomputable def e83x4020 : Entry := ⟨((-402,-990,639),(450,495,1050),(-1089,570,198)),0,2,25⟩
/-- Rotation entry 4021 in the panel certificates modulo 83. -/
noncomputable def e83x4021 : Entry := ⟨((-1050,630,225),(-126,225,-1218),(657,1050,126)),0,2,18⟩
/-- Rotation entry 4022 in the panel certificates modulo 83. -/
noncomputable def e83x4022 : Entry := ⟨((-830,830,-415),(-830,-415,830),(415,830,830)),4,0,0⟩
/-- Rotation entry 4023 in the panel certificates modulo 83. -/
noncomputable def e83x4023 : Entry := ⟨((0,1245,0),(996,0,-747),(-747,0,-996)),0,2,0⟩
/-- Rotation entry 4024 in the panel certificates modulo 83. -/
noncomputable def e83x4024 : Entry := ⟨((1050,495,450),(225,-1050,630),(630,-450,-975)),0,0,11⟩
/-- Rotation entry 4025 in the panel certificates modulo 83. -/
noncomputable def e83x4025 : Entry := ⟨((1050,225,-630),(-450,-630,-975),(-495,1050,-450)),0,0,14⟩
/-- Rotation entry 4026 in the panel certificates modulo 83. -/
noncomputable def e83x4026 : Entry := ⟨((630,1050,225),(975,-450,-630),(-450,495,-1050)),0,0,23⟩
/-- Rotation entry 4027 in the panel certificates modulo 83. -/
noncomputable def e83x4027 : Entry := ⟨((1215,-30,270),(30,-1215,-270),(270,270,-1185)),0,0,32⟩
/-- Rotation entry 4028 in the panel certificates modulo 83. -/
noncomputable def e83x4028 : Entry := ⟨((705,630,-810),(810,-945,-30),(-630,-510,-945)),0,0,38⟩
/-- Rotation entry 4029 in the panel certificates modulo 83. -/
noncomputable def e83x4029 : Entry := ⟨((510,945,630),(630,-810,705),(945,30,-810)),0,0,45⟩
/-- Rotation entry 4030 in the panel certificates modulo 83. -/
noncomputable def e83x4030 : Entry := ⟨((945,630,510),(810,-705,-630),(-30,810,-945)),0,0,49⟩
/-- Rotation entry 4031 in the panel certificates modulo 83. -/
noncomputable def e83x4031 : Entry := ⟨((810,945,-30),(630,-510,945),(705,-630,-810)),0,0,57⟩
/-- Rotation entry 4032 in the panel certificates modulo 83. -/
noncomputable def e83x4032 : Entry := ⟨((630,510,-945),(-810,945,-30),(705,630,810)),0,0,60⟩
/-- Rotation entry 4033 in the panel certificates modulo 83. -/
noncomputable def e83x4033 : Entry := ⟨((495,-270,1110),(570,-990,-495),(990,705,-270)),0,0,65⟩
/-- Rotation entry 4034 in the panel certificates modulo 83. -/
noncomputable def e83x4034 : Entry := ⟨((570,495,-990),(-990,-270,-705),(-495,1110,270)),0,0,68⟩
/-- Rotation entry 4035 in the panel certificates modulo 83. -/
noncomputable def e83x4035 : Entry := ⟨((340,1180,-205),(1195,-320,140),(80,-235,-1220)),2,0,12⟩
/-- Rotation entry 4036 in the panel certificates modulo 83. -/
noncomputable def e83x4036 : Entry := ⟨((565,-620,920),(-980,205,740),(520,1060,395)),2,0,13⟩
/-- Rotation entry 4037 in the panel certificates modulo 83. -/
noncomputable def e83x4037 : Entry := ⟨((-520,395,1060),(-565,920,-620),(980,740,205)),2,0,18⟩
/-- Rotation entry 4038 in the panel certificates modulo 83. -/
noncomputable def e83x4038 : Entry := ⟨((740,980,205),(395,-520,1060),(920,-565,-620)),2,0,25⟩
/-- Rotation entry 4039 in the panel certificates modulo 83. -/
noncomputable def e83x4039 : Entry := ⟨((-740,205,980),(395,-1060,520),(920,620,565)),2,0,27⟩
/-- Rotation entry 4040 in the panel certificates modulo 83. -/
noncomputable def e83x4040 : Entry := ⟨((-565,980,520),(620,-205,1060),(-920,-740,395)),2,0,34⟩
/-- Rotation entry 4041 in the panel certificates modulo 83. -/
noncomputable def e83x4041 : Entry := ⟨((640,880,605),(880,-35,-880),(-605,880,-640)),2,0,36⟩
/-- Rotation entry 4042 in the panel certificates modulo 83. -/
noncomputable def e83x4042 : Entry := ⟨((-40,1220,-245),(395,-220,-1160),(-1180,-115,-380)),2,0,55⟩
/-- Rotation entry 4043 in the panel certificates modulo 83. -/
noncomputable def e83x4043 : Entry := ⟨((1205,140,280),(280,-980,-715),(140,755,-980)),2,0,69⟩
/-- Rotation entry 4044 in the panel certificates modulo 83. -/
noncomputable def e83x4044 : Entry := ⟨((-1075,500,-380),(-620,-725,800),(100,880,875)),2,0,77⟩
/-- Rotation entry 4045 in the panel certificates modulo 83. -/
noncomputable def e83x4045 : Entry := ⟨((927,810,-186),(-270,30,-1215),(-786,945,198)),0,3,4⟩
/-- Rotation entry 4046 in the panel certificates modulo 83. -/
noncomputable def e83x4046 : Entry := ⟨((1137,450,234),(234,-975,738),(450,-630,-975)),0,3,19⟩
/-- Rotation entry 4047 in the panel certificates modulo 83. -/
noncomputable def e83x4047 : Entry := ⟨((738,975,-234),(975,-630,450),(234,-450,-1137)),0,3,22⟩
/-- Rotation entry 4048 in the panel certificates modulo 83. -/
noncomputable def e83x4048 : Entry := ⟨((1071,630,-78),(510,-945,-630),(-378,510,-1071)),0,3,44⟩
/-- Rotation entry 4049 in the panel certificates modulo 83. -/
noncomputable def e83x4049 : Entry := ⟨((1242,30,-81),(-30,-945,-810),(-81,810,-942)),0,3,52⟩
/-- Rotation entry 4050 in the panel certificates modulo 83. -/
noncomputable def e83x4050 : Entry := ⟨((705,270,-990),(-954,-270,-753),(-378,1185,54)),0,3,79⟩
/-- Rotation entry 4051 in the panel certificates modulo 83. -/
noncomputable def e83x4051 : Entry := ⟨((-81,558,-1110),(1158,-369,-270),(450,1050,495)),0,4,22⟩
/-- Rotation entry 4052 in the panel certificates modulo 83. -/
noncomputable def e83x4052 : Entry := ⟨((630,810,-705),(1062,-591,270),(159,738,990)),0,4,44⟩
/-- Rotation entry 4053 in the panel certificates modulo 83. -/
noncomputable def e83x4053 : Entry := ⟨((-738,159,990),(810,-630,705),(591,1062,270)),0,4,52⟩
/-- Rotation entry 4054 in the panel certificates modulo 83. -/
noncomputable def e83x4054 : Entry := ⟨((-990,639,402),(-495,-1050,450),(570,198,1089)),0,5,19⟩
/-- Rotation entry 4055 in the panel certificates modulo 83. -/
noncomputable def e83x4055 : Entry := ⟨((945,462,666),(510,-1134,63),(630,225,-1050)),0,5,22⟩
/-- Rotation entry 4056 in the panel certificates modulo 83. -/
noncomputable def e83x4056 : Entry := ⟨((270,270,1185),(-705,-954,378),(-990,753,54)),0,5,31⟩
/-- Rotation entry 4057 in the panel certificates modulo 83. -/
noncomputable def e83x4057 : Entry := ⟨((945,-30,810),(30,-1242,-81),(-810,-81,942)),0,5,44⟩
/-- Rotation entry 4058 in the panel certificates modulo 83. -/
noncomputable def e83x4058 : Entry := ⟨((810,591,738),(-705,-270,990),(630,-1062,159)),0,5,79⟩
/-- Rotation entry 4059 in the panel certificates modulo 83. -/
noncomputable def e83x4059 : Entry := ⟨((-964,752,235),(-752,-989,80),(-235,80,-1220)),2,4,19⟩
/-- Rotation entry 4060 in the panel certificates modulo 83. -/
noncomputable def e83x4060 : Entry := ⟨((1160,80,445),(355,-920,-760),(-280,-835,880)),2,0,58⟩
/-- Rotation entry 4061 in the panel certificates modulo 83. -/
noncomputable def e83x4061 : Entry := ⟨((-54,753,-990),(-1185,270,270),(378,954,705)),0,1,4⟩
/-- Rotation entry 4062 in the panel certificates modulo 83. -/
noncomputable def e83x4062 : Entry := ⟨((657,126,-1050),(1050,-225,630),(126,1218,225)),0,1,19⟩
/-- Rotation entry 4063 in the panel certificates modulo 83. -/
noncomputable def e83x4063 : Entry := ⟨((-402,639,-990),(-1089,198,570),(450,1050,495)),0,1,22⟩
/-- Rotation entry 4064 in the panel certificates modulo 83. -/
noncomputable def e83x4064 : Entry := ⟨((1215,-30,-270),(234,-513,1110),(138,1134,495)),0,1,31⟩
/-- Rotation entry 4065 in the panel certificates modulo 83. -/
noncomputable def e83x4065 : Entry := ⟨((1134,462,225),(63,-666,1050),(510,-945,-630)),0,1,44⟩
/-- Rotation entry 4066 in the panel certificates modulo 83. -/
noncomputable def e83x4066 : Entry := ⟨((-462,1134,225),(-945,-510,630),(666,63,1050)),0,1,52⟩
/-- Rotation entry 4067 in the panel certificates modulo 83. -/
noncomputable def e83x4067 : Entry := ⟨((1158,-81,-450),(-369,558,-1050),(270,1110,495)),0,1,79⟩
/-- Rotation entry 4068 in the panel certificates modulo 83. -/
noncomputable def e83x4068 : Entry := ⟨((1134,-30,513),(495,-270,-1110),(138,1215,-234)),0,3,71⟩
/-- Rotation entry 4069 in the panel certificates modulo 83. -/
noncomputable def e83x4069 : Entry := ⟨((-753,954,270),(54,378,-1185),(-990,-705,-270)),0,4,71⟩
/-- Rotation entry 4070 in the panel certificates modulo 83. -/
noncomputable def e83x4070 : Entry := ⟨((-495,138,1134),(-270,-1215,30),(1110,-234,513)),0,5,4⟩
/-- Rotation entry 4071 in the panel certificates modulo 83. -/
noncomputable def e83x4071 : Entry := ⟨((-495,270,1110),(-1050,369,-558),(450,1158,-81)),0,5,71⟩
/-- Rotation entry 4072 in the panel certificates modulo 83. -/
noncomputable def e83x4072 : Entry := ⟨((450,1050,-495),(975,-630,-450),(-630,-225,-1050)),0,0,21⟩
/-- Rotation entry 4073 in the panel certificates modulo 83. -/
noncomputable def e83x4073 : Entry := ⟨((270,990,705),(-495,-570,990),(1110,-495,270)),0,0,62⟩
/-- Rotation entry 4074 in the panel certificates modulo 83. -/
noncomputable def e83x4074 : Entry := ⟨((-520,980,565),(1060,205,620),(395,740,-920)),2,0,4⟩
/-- Rotation entry 4075 in the panel certificates modulo 83. -/
noncomputable def e83x4075 : Entry := ⟨((500,725,880),(-380,-800,875),(-1075,620,100)),2,0,50⟩
/-- Rotation entry 4076 in the panel certificates modulo 83. -/
noncomputable def e83x4076 : Entry := ⟨((990,705,-270),(-54,-378,-1185),(753,-954,270)),0,4,65⟩
/-- Rotation entry 4077 in the panel certificates modulo 83. -/
noncomputable def e83x4077 : Entry := ⟨((-570,990,495),(990,207,726),(495,726,-882)),0,5,65⟩
/-- Rotation entry 4078 in the panel certificates modulo 83. -/
noncomputable def e83x4078 : Entry := ⟨((570,-495,990),(990,-270,-705),(495,1110,270)),0,0,61⟩
/-- Rotation entry 4079 in the panel certificates modulo 83. -/
noncomputable def e83x4079 : Entry := ⟨((880,835,-280),(-445,80,-1160),(-760,920,355)),2,0,54⟩
/-- Rotation entry 4080 in the panel certificates modulo 83. -/
noncomputable def e83x4080 : Entry := ⟨((-513,234,-1110),(1134,138,-495),(-30,1215,270)),0,4,32⟩
/-- Rotation entry 4081 in the panel certificates modulo 83. -/
noncomputable def e83x4081 : Entry := ⟨((945,198,-786),(-810,186,-927),(-30,1215,270)),0,5,32⟩
/-- Rotation entry 4082 in the panel certificates modulo 83. -/
noncomputable def e83x4082 : Entry := ⟨((-810,-81,942),(945,-30,810),(-30,1242,81)),0,5,44⟩
/-- Rotation entry 4083 in the panel certificates modulo 83. -/
noncomputable def e83x4083 : Entry := ⟨((220,640,-1045),(1165,220,380),(-380,1045,560)),2,0,14⟩
/-- Rotation entry 4084 in the panel certificates modulo 83. -/
noncomputable def e83x4084 : Entry := ⟨((-620,1060,-205),(-920,-395,740),(-565,-520,-980)),2,0,29⟩
/-- Rotation entry 4085 in the panel certificates modulo 83. -/
noncomputable def e83x4085 : Entry := ⟨((-1215,30,270),(186,-810,927),(198,945,786)),0,3,31⟩
/-- Rotation entry 4086 in the panel certificates modulo 83. -/
noncomputable def e83x4086 : Entry := ⟨((-666,-462,945),(1050,-225,630),(-63,1134,510)),0,4,19⟩
/-- Rotation entry 4087 in the panel certificates modulo 83. -/
noncomputable def e83x4087 : Entry := ⟨((-30,1215,270),(1134,138,-495),(-513,234,-1110)),0,4,32⟩
/-- Rotation entry 4088 in the panel certificates modulo 83. -/
noncomputable def e83x4088 : Entry := ⟨((-753,954,270),(-54,-378,1185),(-990,-705,-270)),0,4,71⟩
/-- Rotation entry 4089 in the panel certificates modulo 83. -/
noncomputable def e83x4089 : Entry := ⟨((821,920,172),(-872,835,-304),(340,-80,-1195)),2,3,52⟩
/-- Rotation entry 4090 in the panel certificates modulo 83. -/
noncomputable def e83x4090 : Entry := ⟨((-753,990,54),(-270,-270,1185),(-954,-705,-378)),0,3,32⟩
/-- Rotation entry 4091 in the panel certificates modulo 83. -/
noncomputable def e83x4091 : Entry := ⟨((-927,186,-810),(-786,198,945),(270,1215,-30)),0,4,4⟩
/-- Rotation entry 4092 in the panel certificates modulo 83. -/
noncomputable def e83x4092 : Entry := ⟨((415,-830,830),(830,-415,-830),(830,830,415)),2,0,0⟩
/-- Rotation entry 4093 in the panel certificates modulo 83. -/
noncomputable def e83x4093 : Entry := ⟨((630,810,-705),(-510,945,630),(945,-30,810)),0,0,44⟩
/-- Rotation entry 4094 in the panel certificates modulo 83. -/
noncomputable def e83x4094 : Entry := ⟨((495,270,1110),(-990,705,270),(-570,-990,495)),0,0,70⟩
/-- Rotation entry 4095 in the panel certificates modulo 83. -/
noncomputable def e83x4095 : Entry := ⟨((1195,-320,140),(-340,-1180,205),(-80,235,1220)),2,0,12⟩
/-- Rotation entry 4096 in the panel certificates modulo 83. -/
noncomputable def e83x4096 : Entry := ⟨((880,445,-760),(835,-80,920),(-280,1160,355)),2,0,15⟩
/-- Rotation entry 4097 in the panel certificates modulo 83. -/
noncomputable def e83x4097 : Entry := ⟨((605,-640,880),(640,-605,-880),(880,880,35)),2,0,31⟩
/-- Rotation entry 4098 in the panel certificates modulo 83. -/
noncomputable def e83x4098 : Entry := ⟨((640,880,605),(-605,880,-640),(880,-35,-880)),2,0,36⟩
/-- Rotation entry 4099 in the panel certificates modulo 83. -/
noncomputable def e83x4099 : Entry := ⟨((1160,395,220),(380,-1180,115),(245,-40,-1220)),2,0,53⟩
/-- Rotation entry 4100 in the panel certificates modulo 83. -/
noncomputable def e83x4100 : Entry := ⟨((1089,402,-450),(-198,-639,-1050),(570,-990,495)),0,1,71⟩
/-- Rotation entry 4101 in the panel certificates modulo 83. -/
noncomputable def e83x4101 : Entry := ⟨((1134,-30,513),(495,-270,-1110),(-138,-1215,234)),0,3,71⟩
/-- Rotation entry 4102 in the panel certificates modulo 83. -/
noncomputable def e83x4102 : Entry := ⟨((-30,-270,1215),(513,-1110,-234),(1134,495,138)),0,3,29⟩
/-- Rotation entry 4103 in the panel certificates modulo 83. -/
noncomputable def e83x4103 : Entry := ⟨((-1215,270,30),(186,927,-810),(198,786,945)),0,4,29⟩
/-- Rotation entry 4104 in the panel certificates modulo 83. -/
noncomputable def e83x4104 : Entry := ⟨((945,786,198),(810,-927,-186),(30,270,-1215)),0,5,29⟩
/-- Rotation entry 4105 in the panel certificates modulo 83. -/
noncomputable def e83x4105 : Entry := ⟨((990,-570,495),(270,-495,-1110),(705,990,-270)),0,0,80⟩
/-- Rotation entry 4106 in the panel certificates modulo 83. -/
noncomputable def e83x4106 : Entry := ⟨((1134,462,225),(-63,666,-1050),(510,-945,-630)),0,1,44⟩
/-- Rotation entry 4107 in the panel certificates modulo 83. -/
noncomputable def e83x4107 : Entry := ⟨((570,990,495),(-495,-270,1110),(990,-705,270)),0,0,64⟩
/-- Rotation entry 4108 in the panel certificates modulo 83. -/
noncomputable def e83x4108 : Entry := ⟨((1110,270,495),(495,-990,-570),(270,705,-990)),0,0,66⟩
/-- Rotation entry 4109 in the panel certificates modulo 83. -/
noncomputable def e83x4109 : Entry := ⟨((-835,920,-80),(-280,-355,-1160),(880,760,-445)),2,0,20⟩
/-- Rotation entry 4110 in the panel certificates modulo 83. -/
noncomputable def e83x4110 : Entry := ⟨((700,700,755),(-245,1000,-700),(1000,-245,-700)),2,0,32⟩
/-- Rotation entry 4111 in the panel certificates modulo 83. -/
noncomputable def e83x4111 : Entry := ⟨((620,-205,1060),(920,740,-395),(-565,980,520)),2,0,34⟩
/-- Rotation entry 4112 in the panel certificates modulo 83. -/
noncomputable def e83x4112 : Entry := ⟨((115,220,1220),(-380,-1160,245),(1180,-395,-40)),2,0,68⟩
/-- Rotation entry 4113 in the panel certificates modulo 83. -/
noncomputable def e83x4113 : Entry := ⟨((657,-126,1050),(126,-1218,-225),(1050,225,-630)),0,4,14⟩
/-- Rotation entry 4114 in the panel certificates modulo 83. -/
noncomputable def e83x4114 : Entry := ⟨((990,639,402),(495,-1050,450),(570,-198,-1089)),0,5,14⟩
/-- Rotation entry 4115 in the panel certificates modulo 83. -/
noncomputable def e83x4115 : Entry := ⟨((-404,115,1172),(-172,1220,-179),(1165,220,380)),2,3,14⟩
/-- Rotation entry 4116 in the panel certificates modulo 83. -/
noncomputable def e83x4116 : Entry := ⟨((913,166,830),(166,1162,-415),(-830,415,830)),2,4,0⟩
/-- Rotation entry 4117 in the panel certificates modulo 83. -/
noncomputable def e83x4117 : Entry := ⟨((140,1220,205),(-320,235,-1180),(-1195,80,340)),2,0,60⟩
/-- Rotation entry 4118 in the panel certificates modulo 83. -/
noncomputable def e83x4118 : Entry := ⟨((1165,220,380),(-172,1220,-179),(-404,115,1172)),2,3,14⟩
/-- Rotation entry 4119 in the panel certificates modulo 83. -/
noncomputable def e83x4119 : Entry := ⟨((-415,-166,1162),(-830,-830,-415),(830,-913,166)),2,5,0⟩
/-- Rotation entry 4120 in the panel certificates modulo 83. -/
noncomputable def e83x4120 : Entry := ⟨((1185,270,-270),(-270,-30,-1215),(-270,1215,30)),0,0,2⟩
/-- Rotation entry 4121 in the panel certificates modulo 83. -/
noncomputable def e83x4121 : Entry := ⟨((1040,605,-320),(445,-1040,-520),(520,-320,1085)),2,0,64⟩
/-- Rotation entry 4122 in the panel certificates modulo 83. -/
noncomputable def e83x4122 : Entry := ⟨((-715,980,280),(980,755,-140),(280,-140,1205)),2,0,79⟩
/-- Rotation entry 4123 in the panel certificates modulo 83. -/
noncomputable def e83x4123 : Entry := ⟨((1050,630,225),(657,-1050,-126),(126,225,-1218)),0,3,15⟩
/-- Rotation entry 4124 in the panel certificates modulo 83. -/
noncomputable def e83x4124 : Entry := ⟨((166,415,1162),(-830,-830,415),(913,-830,166)),1,3,0⟩
/-- Rotation entry 4125 in the panel certificates modulo 83. -/
noncomputable def e83x4125 : Entry := ⟨((166,1162,415),(-830,415,-830),(913,166,-830)),1,4,0⟩
/-- Rotation entry 4126 in the panel certificates modulo 83. -/
noncomputable def e83x4126 : Entry := ⟨((-495,990,-570),(1110,270,-495),(-270,-705,-990)),0,0,83⟩
/-- Rotation entry 4127 in the panel certificates modulo 83. -/
noncomputable def e83x4127 : Entry := ⟨((1060,520,-395),(-620,565,-920),(-205,980,740)),1,0,6⟩
/-- Rotation entry 4128 in the panel certificates modulo 83. -/
noncomputable def e83x4128 : Entry := ⟨((-565,620,920),(-520,-1060,395),(980,-205,740)),1,0,14⟩
/-- Rotation entry 4129 in the panel certificates modulo 83. -/
noncomputable def e83x4129 : Entry := ⟨((205,1180,340),(-140,-320,1195),(-1220,235,-80)),1,0,25⟩
/-- Rotation entry 4130 in the panel certificates modulo 83. -/
noncomputable def e83x4130 : Entry := ⟨((640,880,-605),(605,-880,-640),(880,-35,880)),1,0,35⟩
/-- Rotation entry 4131 in the panel certificates modulo 83. -/
noncomputable def e83x4131 : Entry := ⟨((-1180,-235,320),(-340,80,-1195),(-205,1220,140)),1,0,46⟩
/-- Rotation entry 4132 in the panel certificates modulo 83. -/
noncomputable def e83x4132 : Entry := ⟨((-1180,395,-40),(-115,-220,1220),(380,1160,245)),1,0,69⟩
/-- Rotation entry 4133 in the panel certificates modulo 83. -/
noncomputable def e83x4133 : Entry := ⟨((-234,975,-738),(450,-630,-975),(1137,450,234)),0,3,19⟩
/-- Rotation entry 4134 in the panel certificates modulo 83. -/
noncomputable def e83x4134 : Entry := ⟨((-234,1110,-513),(138,-495,-1134),(-1215,-270,-30)),0,3,36⟩
/-- Rotation entry 4135 in the panel certificates modulo 83. -/
noncomputable def e83x4135 : Entry := ⟨((1089,450,-402),(570,-495,990),(-198,1050,639)),0,3,61⟩
/-- Rotation entry 4136 in the panel certificates modulo 83. -/
noncomputable def e83x4136 : Entry := ⟨((-234,1215,-138),(-1110,-270,-495),(513,-30,-1134)),0,3,66⟩
/-- Rotation entry 4137 in the panel certificates modulo 83. -/
noncomputable def e83x4137 : Entry := ⟨((1110,495,270),(81,450,-1158),(-558,1050,369)),0,3,84⟩
/-- Rotation entry 4138 in the panel certificates modulo 83. -/
noncomputable def e83x4138 : Entry := ⟨((520,445,-1040),(1085,-520,320),(320,1040,605)),1,0,84⟩
/-- Rotation entry 4139 in the panel certificates modulo 83. -/
noncomputable def e83x4139 : Entry := ⟨((810,30,945),(705,810,-630),(-630,945,510)),0,0,59⟩
/-- Rotation entry 4140 in the panel certificates modulo 83. -/
noncomputable def e83x4140 : Entry := ⟨((395,920,740),(-520,-565,980),(1060,-620,205)),1,0,2⟩
/-- Rotation entry 4141 in the panel certificates modulo 83. -/
noncomputable def e83x4141 : Entry := ⟨((-1132,140,-499),(205,-980,-740),(476,755,-868)),1,3,6⟩
/-- Rotation entry 4142 in the panel certificates modulo 83. -/
noncomputable def e83x4142 : Entry := ⟨((-760,920,-355),(880,835,280),(445,-80,-1160)),1,0,44⟩
/-- Rotation entry 4143 in the panel certificates modulo 83. -/
noncomputable def e83x4143 : Entry := ⟨((-245,700,1000),(700,-755,700),(1000,700,-245)),1,0,29⟩
/-- Rotation entry 4144 in the panel certificates modulo 83. -/
noncomputable def e83x4144 : Entry := ⟨((880,880,-35),(640,-605,880),(-605,640,880)),1,0,32⟩
/-- Rotation entry 4145 in the panel certificates modulo 83. -/
noncomputable def e83x4145 : Entry := ⟨((880,-35,880),(640,880,-605),(-605,880,640)),1,0,35⟩
/-- Rotation entry 4146 in the panel certificates modulo 83. -/
noncomputable def e83x4146 : Entry := ⟨((280,880,835),(1160,-445,80),(355,760,-920)),1,0,57⟩
/-- Rotation entry 4147 in the panel certificates modulo 83. -/
noncomputable def e83x4147 : Entry := ⟨((-100,875,-880),(620,800,725),(-1075,380,500)),1,0,80⟩
/-- Rotation entry 4148 in the panel certificates modulo 83. -/
noncomputable def e83x4148 : Entry := ⟨((451,640,-968),(-1160,220,-395),(-32,1045,676)),1,3,56⟩
/-- Rotation entry 4149 in the panel certificates modulo 83. -/
noncomputable def e83x4149 : Entry := ⟨((-149,1180,-368),(-1040,-320,-605),(668,-235,-1024)),1,3,61⟩
/-- Rotation entry 4150 in the panel certificates modulo 83. -/
noncomputable def e83x4150 : Entry := ⟨((395,920,740),(1060,-620,205),(-520,-565,980)),1,0,2⟩
/-- Rotation entry 4151 in the panel certificates modulo 83. -/
noncomputable def e83x4151 : Entry := ⟨((1045,640,220),(380,-220,-1165),(-560,1045,-380)),1,0,21⟩
/-- Rotation entry 4152 in the panel certificates modulo 83. -/
noncomputable def e83x4152 : Entry := ⟨((740,980,-205),(395,-520,-1060),(-920,565,-620)),1,0,26⟩
/-- Rotation entry 4153 in the panel certificates modulo 83. -/
noncomputable def e83x4153 : Entry := ⟨((-1180,320,-235),(-340,-1195,80),(-205,140,1220)),1,0,49⟩
/-- Rotation entry 4154 in the panel certificates modulo 83. -/
noncomputable def e83x4154 : Entry := ⟨((-30,270,1215),(1134,-495,138),(-513,-1110,234)),0,3,35⟩
/-- Rotation entry 4155 in the panel certificates modulo 83. -/
noncomputable def e83x4155 : Entry := ⟨((-620,100,1075),(725,-880,500),(-800,-875,-380)),1,0,59⟩
/-- Rotation entry 4156 in the panel certificates modulo 83. -/
noncomputable def e83x4156 : Entry := ⟨((1088,500,341),(16,-725,1012),(-605,880,640)),1,3,35⟩
/-- Rotation entry 4157 in the panel certificates modulo 83. -/
noncomputable def e83x4157 : Entry := ⟨((-1012,-640,341),(16,-605,-1088),(-725,880,-500)),1,3,59⟩
/-- Rotation entry 4158 in the panel certificates modulo 83. -/
noncomputable def e83x4158 : Entry := ⟨((415,830,830),(166,-913,830),(1162,-166,-415)),4,4,0⟩
/-- Rotation entry 4159 in the panel certificates modulo 83. -/
noncomputable def e83x4159 : Entry := ⟨((-205,980,740),(-620,565,-920),(1060,520,-395)),1,0,6⟩
/-- Rotation entry 4160 in the panel certificates modulo 83. -/
noncomputable def e83x4160 : Entry := ⟨((-1205,-140,280),(-140,-755,-980),(-280,980,-715)),1,0,68⟩
/-- Rotation entry 4161 in the panel certificates modulo 83. -/
noncomputable def e83x4161 : Entry := ⟨((830,415,830),(-830,-166,913),(415,-1162,166)),3,6,0⟩
/-- Rotation entry 4162 in the panel certificates modulo 83. -/
noncomputable def e83x4162 : Entry := ⟨((810,-945,-30),(705,630,-810),(630,510,945)),0,0,38⟩
/-- Rotation entry 4163 in the panel certificates modulo 83. -/
noncomputable def e83x4163 : Entry := ⟨((495,-1110,270),(990,270,-705),(570,495,990)),0,0,69⟩
/-- Rotation entry 4164 in the panel certificates modulo 83. -/
noncomputable def e83x4164 : Entry := ⟨((1195,140,-320),(-340,205,-1180),(-80,1220,235)),3,0,10⟩
/-- Rotation entry 4165 in the panel certificates modulo 83. -/
noncomputable def e83x4165 : Entry := ⟨((880,-760,445),(835,920,-80),(-280,355,1160)),3,0,13⟩
/-- Rotation entry 4166 in the panel certificates modulo 83. -/
noncomputable def e83x4166 : Entry := ⟨((565,920,-620),(-980,740,205),(520,395,1060)),3,0,15⟩
/-- Rotation entry 4167 in the panel certificates modulo 83. -/
noncomputable def e83x4167 : Entry := ⟨((-520,1060,395),(-565,-620,920),(980,205,740)),3,0,20⟩
/-- Rotation entry 4168 in the panel certificates modulo 83. -/
noncomputable def e83x4168 : Entry := ⟨((605,880,-640),(640,-880,-605),(880,35,880)),3,0,29⟩
/-- Rotation entry 4169 in the panel certificates modulo 83. -/
noncomputable def e83x4169 : Entry := ⟨((640,605,880),(-605,-640,880),(880,-880,-35)),3,0,34⟩
/-- Rotation entry 4170 in the panel certificates modulo 83. -/
noncomputable def e83x4170 : Entry := ⟨((-565,520,980),(620,1060,-205),(-920,395,-740)),3,0,36⟩
/-- Rotation entry 4171 in the panel certificates modulo 83. -/
noncomputable def e83x4171 : Entry := ⟨((1160,220,395),(380,115,-1180),(245,-1220,-40)),3,0,47⟩
/-- Rotation entry 4172 in the panel certificates modulo 83. -/
noncomputable def e83x4172 : Entry := ⟨((-666,945,-462),(1050,630,-225),(-63,510,1134)),0,3,16⟩
/-- Rotation entry 4173 in the panel certificates modulo 83. -/
noncomputable def e83x4173 : Entry := ⟨((-81,-1110,558),(1158,-270,-369),(450,495,1050)),0,3,25⟩
/-- Rotation entry 4174 in the panel certificates modulo 83. -/
noncomputable def e83x4174 : Entry := ⟨((-753,270,954),(54,-1185,378),(-990,-270,-705)),0,3,68⟩
/-- Rotation entry 4175 in the panel certificates modulo 83. -/
noncomputable def e83x4175 : Entry := ⟨((1137,234,450),(234,738,-975),(450,-975,-630)),0,4,16⟩
/-- Rotation entry 4176 in the panel certificates modulo 83. -/
noncomputable def e83x4176 : Entry := ⟨((738,-234,975),(975,450,-630),(234,-1137,-450)),0,4,25⟩
/-- Rotation entry 4177 in the panel certificates modulo 83. -/
noncomputable def e83x4177 : Entry := ⟨((1134,513,-30),(495,-1110,-270),(-138,234,-1215)),0,4,68⟩
/-- Rotation entry 4178 in the panel certificates modulo 83. -/
noncomputable def e83x4178 : Entry := ⟨((-620,-205,1060),(-920,740,-395),(-565,-980,-520)),3,0,31⟩
/-- Rotation entry 4179 in the panel certificates modulo 83. -/
noncomputable def e83x4179 : Entry := ⟨((220,1160,-395),(-1220,245,40),(115,380,1180)),3,0,58⟩
/-- Rotation entry 4180 in the panel certificates modulo 83. -/
noncomputable def e83x4180 : Entry := ⟨((-54,-990,753),(1185,-270,-270),(378,705,954)),0,2,4⟩
/-- Rotation entry 4181 in the panel certificates modulo 83. -/
noncomputable def e83x4181 : Entry := ⟨((657,-1050,126),(1050,630,-225),(126,225,1218)),0,2,16⟩
/-- Rotation entry 4182 in the panel certificates modulo 83. -/
noncomputable def e83x4182 : Entry := ⟨((450,495,1050),(-402,-990,639),(1089,-570,-198)),0,2,25⟩
/-- Rotation entry 4183 in the panel certificates modulo 83. -/
noncomputable def e83x4183 : Entry := ⟨((-462,225,1134),(-945,630,-510),(666,1050,63)),0,2,42⟩
/-- Rotation entry 4184 in the panel certificates modulo 83. -/
noncomputable def e83x4184 : Entry := ⟨((1089,-450,402),(-198,-1050,-639),(570,495,-990)),0,2,68⟩
/-- Rotation entry 4185 in the panel certificates modulo 83. -/
noncomputable def e83x4185 : Entry := ⟨((570,1089,198),(990,-402,-639),(-495,450,-1050)),0,6,16⟩
/-- Rotation entry 4186 in the panel certificates modulo 83. -/
noncomputable def e83x4186 : Entry := ⟨((945,666,462),(510,63,-1134),(630,-1050,225)),0,6,25⟩
/-- Rotation entry 4187 in the panel certificates modulo 83. -/
noncomputable def e83x4187 : Entry := ⟨((270,-927,786),(1215,186,-198),(30,810,945)),0,6,42⟩
/-- Rotation entry 4188 in the panel certificates modulo 83. -/
noncomputable def e83x4188 : Entry := ⟨((-495,1110,270),(-1050,-558,369),(450,-81,1158)),0,6,68⟩
/-- Rotation entry 4189 in the panel certificates modulo 83. -/
noncomputable def e83x4189 : Entry := ⟨((-835,-80,920),(-280,-1160,-355),(880,-445,760)),3,0,18⟩
/-- Rotation entry 4190 in the panel certificates modulo 83. -/
noncomputable def e83x4190 : Entry := ⟨((700,755,700),(-245,-700,1000),(1000,-700,-245)),3,0,35⟩
/-- Rotation entry 4191 in the panel certificates modulo 83. -/
noncomputable def e83x4191 : Entry := ⟨((1160,445,80),(355,-760,-920),(-280,880,-835)),3,0,38⟩
/-- Rotation entry 4192 in the panel certificates modulo 83. -/
noncomputable def e83x4192 : Entry := ⟨((945,198,786),(810,-186,-927),(30,-1215,270)),0,6,31⟩
/-- Rotation entry 4193 in the panel certificates modulo 83. -/
noncomputable def e83x4193 : Entry := ⟨((-404,1172,115),(-172,-179,1220),(1165,380,220)),3,4,17⟩
/-- Rotation entry 4194 in the panel certificates modulo 83. -/
noncomputable def e83x4194 : Entry := ⟨((821,172,920),(-872,-304,835),(340,-1195,-80)),3,4,42⟩
/-- Rotation entry 4195 in the panel certificates modulo 83. -/
noncomputable def e83x4195 : Entry := ⟨((220,-1045,640),(1165,380,220),(-380,560,1045)),3,0,17⟩
/-- Rotation entry 4196 in the panel certificates modulo 83. -/
noncomputable def e83x4196 : Entry := ⟨((1134,225,462),(-63,-1050,666),(510,-630,-945)),0,2,50⟩
/-- Rotation entry 4197 in the panel certificates modulo 83. -/
noncomputable def e83x4197 : Entry := ⟨((630,-705,810),(1062,270,-591),(159,990,738)),0,3,50⟩
/-- Rotation entry 4198 in the panel certificates modulo 83. -/
noncomputable def e83x4198 : Entry := ⟨((945,810,-30),(30,-81,-1242),(-810,942,-81)),0,6,50⟩
/-- Rotation entry 4199 in the panel certificates modulo 83. -/
noncomputable def e83x4199 : Entry := ⟨((-280,-140,1205),(-715,-980,-280),(980,-755,140)),3,0,74⟩
/-- Rotation entry 4200 in the panel certificates modulo 83. -/
noncomputable def e83x4200 : Entry := ⟨((-270,1185,-270),(-753,54,990),(954,378,705)),0,4,35⟩
/-- Rotation entry 4201 in the panel certificates modulo 83. -/
noncomputable def e83x4201 : Entry := ⟨((-920,740,-395),(-620,-205,1060),(565,980,520)),3,0,31⟩
/-- Rotation entry 4202 in the panel certificates modulo 83. -/
noncomputable def e83x4202 : Entry := ⟨((-740,920,-395),(-980,-565,520),(205,620,1060)),3,0,32⟩
/-- Rotation entry 4203 in the panel certificates modulo 83. -/
noncomputable def e83x4203 : Entry := ⟨((1040,-320,605),(445,-520,-1040),(520,1085,-320)),3,0,69⟩
/-- Rotation entry 4204 in the panel certificates modulo 83. -/
noncomputable def e83x4204 : Entry := ⟨((-715,280,980),(980,-140,755),(280,1205,-140)),3,0,73⟩
/-- Rotation entry 4205 in the panel certificates modulo 83. -/
noncomputable def e83x4205 : Entry := ⟨((1050,225,630),(657,-126,-1050),(126,-1218,225)),0,4,13⟩
/-- Rotation entry 4206 in the panel certificates modulo 83. -/
noncomputable def e83x4206 : Entry := ⟨((1134,513,-30),(495,-1110,-270),(138,-234,1215)),0,4,68⟩
/-- Rotation entry 4207 in the panel certificates modulo 83. -/
noncomputable def e83x4207 : Entry := ⟨((1165,380,220),(-172,-179,1220),(-404,1172,115)),3,4,17⟩
/-- Rotation entry 4208 in the panel certificates modulo 83. -/
noncomputable def e83x4208 : Entry := ⟨((270,1185,270),(-705,378,-954),(-990,54,753)),0,6,29⟩
/-- Rotation entry 4209 in the panel certificates modulo 83. -/
noncomputable def e83x4209 : Entry := ⟨((-450,-630,975),(-1050,-225,-630),(495,-1050,-450)),0,0,13⟩
/-- Rotation entry 4210 in the panel certificates modulo 83. -/
noncomputable def e83x4210 : Entry := ⟨((30,-1215,270),(1215,-30,-270),(270,270,1185)),0,0,31⟩
/-- Rotation entry 4211 in the panel certificates modulo 83. -/
noncomputable def e83x4211 : Entry := ⟨((1215,-270,-30),(234,1110,-513),(138,495,1134)),0,2,29⟩
/-- Rotation entry 4212 in the panel certificates modulo 83. -/
noncomputable def e83x4212 : Entry := ⟨((1134,225,462),(63,1050,-666),(510,-630,-945)),0,2,50⟩
/-- Rotation entry 4213 in the panel certificates modulo 83. -/
noncomputable def e83x4213 : Entry := ⟨((270,495,1110),(-1158,450,81),(-369,-1050,558)),0,2,73⟩
/-- Rotation entry 4214 in the panel certificates modulo 83. -/
noncomputable def e83x4214 : Entry := ⟨((705,-990,270),(-954,-753,-270),(-378,54,1185)),0,4,73⟩
/-- Rotation entry 4215 in the panel certificates modulo 83. -/
noncomputable def e83x4215 : Entry := ⟨((-964,235,752),(-752,80,-989),(-235,-1220,80)),3,3,16⟩
/-- Rotation entry 4216 in the panel certificates modulo 83. -/
noncomputable def e83x4216 : Entry := ⟨((225,-630,1050),(-1050,450,495),(-630,-975,-450)),0,0,9⟩
/-- Rotation entry 4217 in the panel certificates modulo 83. -/
noncomputable def e83x4217 : Entry := ⟨((-520,565,980),(1060,620,205),(395,-920,740)),3,0,4⟩
/-- Rotation entry 4218 in the panel certificates modulo 83. -/
noncomputable def e83x4218 : Entry := ⟨((500,880,725),(-380,875,-800),(-1075,100,620)),3,0,44⟩
/-- Rotation entry 4219 in the panel certificates modulo 83. -/
noncomputable def e83x4219 : Entry := ⟨((990,-270,705),(-54,-1185,-378),(753,270,-954)),0,3,72⟩
/-- Rotation entry 4220 in the panel certificates modulo 83. -/
noncomputable def e83x4220 : Entry := ⟨((-990,402,639),(-495,450,-1050),(570,1089,198)),0,6,16⟩
/-- Rotation entry 4221 in the panel certificates modulo 83. -/
noncomputable def e83x4221 : Entry := ⟨((-570,495,990),(990,726,207),(495,-882,726)),0,6,72⟩
/-- Rotation entry 4222 in the panel certificates modulo 83. -/
noncomputable def e83x4222 : Entry := ⟨((-753,270,954),(-54,1185,-378),(-990,-270,-705)),0,3,68⟩
/-- Rotation entry 4223 in the panel certificates modulo 83. -/
noncomputable def e83x4223 : Entry := ⟨((-513,-1110,234),(1134,-495,138),(-30,270,1215)),0,3,35⟩
/-- Rotation entry 4224 in the panel certificates modulo 83. -/
noncomputable def e83x4224 : Entry := ⟨((-753,54,990),(-270,1185,-270),(-954,-378,-705)),0,4,35⟩
/-- Rotation entry 4225 in the panel certificates modulo 83. -/
noncomputable def e83x4225 : Entry := ⟨((880,-280,835),(-445,-1160,80),(-760,355,920)),3,0,41⟩
/-- Rotation entry 4226 in the panel certificates modulo 83. -/
noncomputable def e83x4226 : Entry := ⟨((-810,942,-81),(945,810,-30),(-30,81,1242)),0,6,50⟩
/-- Rotation entry 4227 in the panel certificates modulo 83. -/
noncomputable def e83x4227 : Entry := ⟨((395,740,920),(1060,205,-620),(-520,980,-565)),1,0,3⟩
/-- Rotation entry 4228 in the panel certificates modulo 83. -/
noncomputable def e83x4228 : Entry := ⟨((1060,-395,520),(-620,-920,565),(-205,740,980)),1,0,9⟩
/-- Rotation entry 4229 in the panel certificates modulo 83. -/
noncomputable def e83x4229 : Entry := ⟨((205,340,1180),(-140,1195,-320),(-1220,-80,235)),1,0,22⟩
/-- Rotation entry 4230 in the panel certificates modulo 83. -/
noncomputable def e83x4230 : Entry := ⟨((280,835,880),(1160,80,-445),(355,-920,760)),1,0,40⟩
/-- Rotation entry 4231 in the panel certificates modulo 83. -/
noncomputable def e83x4231 : Entry := ⟨((-100,-880,875),(620,725,800),(-1075,500,380)),1,0,74⟩
/-- Rotation entry 4232 in the panel certificates modulo 83. -/
noncomputable def e83x4232 : Entry := ⟨((-234,-738,975),(450,-975,-630),(1137,234,450)),0,4,16⟩
/-- Rotation entry 4233 in the panel certificates modulo 83. -/
noncomputable def e83x4233 : Entry := ⟨((-234,-513,1110),(138,-1134,-495),(-1215,-30,-270)),0,4,34⟩
/-- Rotation entry 4234 in the panel certificates modulo 83. -/
noncomputable def e83x4234 : Entry := ⟨((-234,-138,1215),(-1110,-495,-270),(513,-1134,-30)),0,4,84⟩
/-- Rotation entry 4235 in the panel certificates modulo 83. -/
noncomputable def e83x4235 : Entry := ⟨((451,-968,640),(-1160,-395,220),(-32,676,1045)),1,4,43⟩
/-- Rotation entry 4236 in the panel certificates modulo 83. -/
noncomputable def e83x4236 : Entry := ⟨((-149,-368,1180),(-1040,-605,-320),(668,-1024,-235)),1,4,70⟩
/-- Rotation entry 4237 in the panel certificates modulo 83. -/
noncomputable def e83x4237 : Entry := ⟨((-510,-945,630),(-945,-30,-810),(630,-810,-705)),0,0,51⟩
/-- Rotation entry 4238 in the panel certificates modulo 83. -/
noncomputable def e83x4238 : Entry := ⟨((640,-605,880),(605,-640,-880),(880,880,-35)),1,0,32⟩
/-- Rotation entry 4239 in the panel certificates modulo 83. -/
noncomputable def e83x4239 : Entry := ⟨((1089,-402,450),(570,990,-495),(-198,639,1050)),0,4,70⟩
/-- Rotation entry 4240 in the panel certificates modulo 83. -/
noncomputable def e83x4240 : Entry := ⟨((270,-990,705),(495,-570,-990),(1110,495,270)),0,0,84⟩
/-- Rotation entry 4241 in the panel certificates modulo 83. -/
noncomputable def e83x4241 : Entry := ⟨((520,-1040,445),(1085,320,-520),(320,605,1040)),1,0,66⟩
/-- Rotation entry 4242 in the panel certificates modulo 83. -/
noncomputable def e83x4242 : Entry := ⟨((245,380,1160),(-40,-1180,395),(1220,-115,-220)),1,0,75⟩
/-- Rotation entry 4243 in the panel certificates modulo 83. -/
noncomputable def e83x4243 : Entry := ⟨((-760,-355,920),(880,280,835),(445,-1160,-80)),1,0,50⟩
/-- Rotation entry 4244 in the panel certificates modulo 83. -/
noncomputable def e83x4244 : Entry := ⟨((-1132,-499,140),(205,-740,-980),(476,-868,755)),1,4,9⟩
/-- Rotation entry 4245 in the panel certificates modulo 83. -/
noncomputable def e83x4245 : Entry := ⟨((-205,740,980),(-620,-920,565),(1060,-395,520)),1,0,9⟩
/-- Rotation entry 4246 in the panel certificates modulo 83. -/
noncomputable def e83x4246 : Entry := ⟨((740,-205,980),(395,-1060,-520),(-920,-620,565)),1,0,28⟩
/-- Rotation entry 4247 in the panel certificates modulo 83. -/
noncomputable def e83x4247 : Entry := ⟨((-1160,-395,220),(245,-40,1220),(-380,1180,115)),1,0,43⟩
/-- Rotation entry 4248 in the panel certificates modulo 83. -/
noncomputable def e83x4248 : Entry := ⟨((-1205,280,-140),(-140,-980,-755),(-280,-715,980)),1,0,71⟩
/-- Rotation entry 4249 in the panel certificates modulo 83. -/
noncomputable def e83x4249 : Entry := ⟨((1045,220,640),(380,-1165,-220),(-560,-380,1045)),1,0,23⟩
/-- Rotation entry 4250 in the panel certificates modulo 83. -/
noncomputable def e83x4250 : Entry := ⟨((1088,341,500),(16,1012,-725),(-605,640,880)),1,4,32⟩
/-- Rotation entry 4251 in the panel certificates modulo 83. -/
noncomputable def e83x4251 : Entry := ⟨((-1215,-30,-270),(270,-270,-1185),(-30,-1215,270)),0,0,34⟩
/-- Rotation entry 4252 in the panel certificates modulo 83. -/
noncomputable def e83x4252 : Entry := ⟨((1110,270,495),(81,-1158,450),(-558,369,1050)),0,4,66⟩
/-- Rotation entry 4253 in the panel certificates modulo 83. -/
noncomputable def e83x4253 : Entry := ⟨((-1012,341,-640),(16,-1088,-605),(-725,-500,880)),1,4,39⟩
/-- Rotation entry 4254 in the panel certificates modulo 83. -/
noncomputable def e83x4254 : Entry := ⟨((-996,-747,0),(0,0,-1245),(747,-996,0)),0,4,0⟩
/-- Rotation entry 4255 in the panel certificates modulo 83. -/
noncomputable def e83x4255 : Entry := ⟨((415,830,830),(166,830,-913),(1162,-415,-166)),4,3,0⟩
/-- Rotation entry 4256 in the panel certificates modulo 83. -/
noncomputable def e83x4256 : Entry := ⟨((495,1050,-450),(-450,630,975),(1050,-225,630)),0,0,19⟩
/-- Rotation entry 4257 in the panel certificates modulo 83. -/
noncomputable def e83x4257 : Entry := ⟨((1050,-225,-630),(-495,-1050,-450),(-450,630,-975)),0,0,20⟩
/-- Rotation entry 4258 in the panel certificates modulo 83. -/
noncomputable def e83x4258 : Entry := ⟨((810,-630,-705),(-945,-510,-630),(30,945,-810)),0,0,46⟩
/-- Rotation entry 4259 in the panel certificates modulo 83. -/
noncomputable def e83x4259 : Entry := ⟨((570,-990,-495),(495,-270,1110),(-990,-705,270)),0,0,65⟩
/-- Rotation entry 4260 in the panel certificates modulo 83. -/
noncomputable def e83x4260 : Entry := ⟨((560,-1045,380),(1045,640,220),(380,-220,-1165)),1,0,21⟩
/-- Rotation entry 4261 in the panel certificates modulo 83. -/
noncomputable def e83x4261 : Entry := ⟨((560,380,-1045),(1045,220,640),(380,-1165,-220)),1,0,23⟩
/-- Rotation entry 4262 in the panel certificates modulo 83. -/
noncomputable def e83x4262 : Entry := ⟨((920,395,740),(-620,1060,205),(565,520,-980)),1,0,30⟩
/-- Rotation entry 4263 in the panel certificates modulo 83. -/
noncomputable def e83x4263 : Entry := ⟨((920,740,395),(-620,205,1060),(565,-980,520)),1,0,33⟩
/-- Rotation entry 4264 in the panel certificates modulo 83. -/
noncomputable def e83x4264 : Entry := ⟨((640,880,-605),(880,-35,880),(605,-880,-640)),1,0,35⟩
/-- Rotation entry 4265 in the panel certificates modulo 83. -/
noncomputable def e83x4265 : Entry := ⟨((1180,40,-395),(-380,-245,-1160),(-115,1220,-220)),1,0,64⟩
/-- Rotation entry 4266 in the panel certificates modulo 83. -/
noncomputable def e83x4266 : Entry := ⟨((1180,-395,40),(-380,-1160,-245),(-115,-220,1220)),1,0,69⟩
/-- Rotation entry 4267 in the panel certificates modulo 83. -/
noncomputable def e83x4267 : Entry := ⟨((980,755,140),(-280,140,1205),(-715,980,-280)),1,0,76⟩
/-- Rotation entry 4268 in the panel certificates modulo 83. -/
noncomputable def e83x4268 : Entry := ⟨((980,140,755),(-280,1205,140),(-715,-280,980)),1,0,78⟩
/-- Rotation entry 4269 in the panel certificates modulo 83. -/
noncomputable def e83x4269 : Entry := ⟨((225,-126,-1218),(-630,1050,-225),(-1050,-657,-126)),0,5,25⟩
/-- Rotation entry 4270 in the panel certificates modulo 83. -/
noncomputable def e83x4270 : Entry := ⟨((945,810,30),(-30,81,-1242),(810,-942,-81)),0,5,48⟩
/-- Rotation entry 4271 in the panel certificates modulo 83. -/
noncomputable def e83x4271 : Entry := ⟨((495,-882,-726),(-570,495,-990),(990,726,-207)),0,5,61⟩
/-- Rotation entry 4272 in the panel certificates modulo 83. -/
noncomputable def e83x4272 : Entry := ⟨((270,-1110,495),(-30,-513,-1134),(1215,234,-138)),0,5,77⟩
/-- Rotation entry 4273 in the panel certificates modulo 83. -/
noncomputable def e83x4273 : Entry := ⟨((945,30,810),(-30,-1242,81),(810,-81,-942)),0,6,51⟩
/-- Rotation entry 4274 in the panel certificates modulo 83. -/
noncomputable def e83x4274 : Entry := ⟨((495,-726,-882),(-570,-990,495),(990,-207,726)),0,6,70⟩
/-- Rotation entry 4275 in the panel certificates modulo 83. -/
noncomputable def e83x4275 : Entry := ⟨((996,0,-747),(0,1245,0),(747,0,996)),0,2,0⟩
/-- Rotation entry 4276 in the panel certificates modulo 83. -/
noncomputable def e83x4276 : Entry := ⟨((510,-630,-945),(-945,-810,30),(-630,705,-810)),0,0,50⟩
/-- Rotation entry 4277 in the panel certificates modulo 83. -/
noncomputable def e83x4277 : Entry := ⟨((1045,-380,560),(-640,-220,1045),(-220,-1165,-380)),2,0,6⟩
/-- Rotation entry 4278 in the panel certificates modulo 83. -/
noncomputable def e83x4278 : Entry := ⟨((760,445,-880),(-355,1160,280),(-920,-80,-835)),2,0,9⟩
/-- Rotation entry 4279 in the panel certificates modulo 83. -/
noncomputable def e83x4279 : Entry := ⟨((1165,220,380),(220,640,-1045),(380,-1045,-560)),2,0,14⟩
/-- Rotation entry 4280 in the panel certificates modulo 83. -/
noncomputable def e83x4280 : Entry := ⟨((-320,-140,-1195),(-235,1220,-80),(1180,205,-340)),2,0,17⟩
/-- Rotation entry 4281 in the panel certificates modulo 83. -/
noncomputable def e83x4281 : Entry := ⟨((-340,-1195,-80),(-205,140,-1220),(1180,-320,-235)),2,0,47⟩
/-- Rotation entry 4282 in the panel certificates modulo 83. -/
noncomputable def e83x4282 : Entry := ⟨((880,280,-835),(760,355,920),(445,-1160,80)),2,0,48⟩
/-- Rotation entry 4283 in the panel certificates modulo 83. -/
noncomputable def e83x4283 : Entry := ⟨((1160,395,220),(-380,1180,-115),(245,-40,-1220)),2,0,53⟩
/-- Rotation entry 4284 in the panel certificates modulo 83. -/
noncomputable def e83x4284 : Entry := ⟨((725,620,-800),(-500,1075,380),(880,100,875)),2,0,63⟩
/-- Rotation entry 4285 in the panel certificates modulo 83. -/
noncomputable def e83x4285 : Entry := ⟨((380,-1075,-500),(-800,-620,725),(875,-100,880)),2,0,71⟩
/-- Rotation entry 4286 in the panel certificates modulo 83. -/
noncomputable def e83x4286 : Entry := ⟨((40,-395,-1180),(245,1160,-380),(1220,-220,115)),2,0,74⟩
/-- Rotation entry 4287 in the panel certificates modulo 83. -/
noncomputable def e83x4287 : Entry := ⟨((980,-280,715),(-140,-1205,-280),(755,140,-980)),2,0,81⟩
/-- Rotation entry 4288 in the panel certificates modulo 83. -/
noncomputable def e83x4288 : Entry := ⟨((760,-880,445),(-355,280,1160),(-920,-835,-80)),3,0,6⟩
/-- Rotation entry 4289 in the panel certificates modulo 83. -/
noncomputable def e83x4289 : Entry := ⟨((1045,560,-380),(-640,1045,-220),(-220,-380,-1165)),3,0,9⟩
/-- Rotation entry 4290 in the panel certificates modulo 83. -/
noncomputable def e83x4290 : Entry := ⟨((-320,-1195,-140),(-235,-80,1220),(1180,-340,205)),3,0,14⟩
/-- Rotation entry 4291 in the panel certificates modulo 83. -/
noncomputable def e83x4291 : Entry := ⟨((1165,380,220),(220,-1045,640),(380,-560,-1045)),3,0,17⟩
/-- Rotation entry 4292 in the panel certificates modulo 83. -/
noncomputable def e83x4292 : Entry := ⟨((-380,-1165,220),(-1045,220,-640),(560,-380,-1045)),3,0,25⟩
/-- Rotation entry 4293 in the panel certificates modulo 83. -/
noncomputable def e83x4293 : Entry := ⟨((1160,220,395),(-380,-115,1180),(245,-1220,-40)),3,0,47⟩
/-- Rotation entry 4294 in the panel certificates modulo 83. -/
noncomputable def e83x4294 : Entry := ⟨((880,-835,280),(760,920,355),(445,80,-1160)),3,0,51⟩
/-- Rotation entry 4295 in the panel certificates modulo 83. -/
noncomputable def e83x4295 : Entry := ⟨((1180,-235,-320),(205,1220,-140),(340,80,1195)),3,0,53⟩
/-- Rotation entry 4296 in the panel certificates modulo 83. -/
noncomputable def e83x4296 : Entry := ⟨((980,715,-280),(-140,-280,-1205),(755,-980,140)),3,0,63⟩
/-- Rotation entry 4297 in the panel certificates modulo 83. -/
noncomputable def e83x4297 : Entry := ⟨((380,-500,-1075),(-800,725,-620),(875,880,-100)),3,0,68⟩
/-- Rotation entry 4298 in the panel certificates modulo 83. -/
noncomputable def e83x4298 : Entry := ⟨((725,-800,620),(-500,380,1075),(880,875,100)),3,0,81⟩
/-- Rotation entry 4299 in the panel certificates modulo 83. -/
noncomputable def e83x4299 : Entry := ⟨((990,-726,207),(-570,-495,990),(495,882,726)),0,5,68⟩
/-- Rotation entry 4300 in the panel certificates modulo 83. -/
noncomputable def e83x4300 : Entry := ⟨((1050,-369,558),(-450,-1158,81),(495,-270,-1110)),0,5,71⟩
/-- Rotation entry 4301 in the panel certificates modulo 83. -/
noncomputable def e83x4301 : Entry := ⟨((1215,138,234),(-270,495,1110),(30,-1134,513)),0,5,80⟩
/-- Rotation entry 4302 in the panel certificates modulo 83. -/
noncomputable def e83x4302 : Entry := ⟨((-653,-404,-980),(700,700,-755),(796,-947,-140)),1,1,31⟩
/-- Rotation entry 4303 in the panel certificates modulo 83. -/
noncomputable def e83x4303 : Entry := ⟨((-620,565,-920),(-205,980,740),(-1060,-520,395)),1,0,6⟩
/-- Rotation entry 4304 in the panel certificates modulo 83. -/
noncomputable def e83x4304 : Entry := ⟨((-835,80,920),(880,445,760),(-280,1160,-355)),1,0,16⟩
/-- Rotation entry 4305 in the panel certificates modulo 83. -/
noncomputable def e83x4305 : Entry := ⟨((-835,920,80),(880,760,445),(280,355,-1160)),1,0,19⟩
/-- Rotation entry 4306 in the panel certificates modulo 83. -/
noncomputable def e83x4306 : Entry := ⟨((-380,-245,-1160),(1180,40,-395),(115,-1220,220)),1,0,64⟩
/-- Rotation entry 4307 in the panel certificates modulo 83. -/
noncomputable def e83x4307 : Entry := ⟨((-1089,198,570),(-402,639,-990),(-450,-1050,-495)),0,1,22⟩
/-- Rotation entry 4308 in the panel certificates modulo 83. -/
noncomputable def e83x4308 : Entry := ⟨((-752,835,-536),(740,920,395),(661,-80,-1052)),1,2,34⟩
/-- Rotation entry 4309 in the panel certificates modulo 83. -/
noncomputable def e83x4309 : Entry := ⟨((-620,-920,565),(-205,740,980),(-1060,395,-520)),1,0,9⟩
/-- Rotation entry 4310 in the panel certificates modulo 83. -/
noncomputable def e83x4310 : Entry := ⟨((-1089,570,198),(-402,-990,639),(-450,-495,-1050)),0,2,25⟩
/-- Rotation entry 4311 in the panel certificates modulo 83. -/
noncomputable def e83x4311 : Entry := ⟨((-752,-536,835),(740,395,920),(661,-1052,-80)),1,1,36⟩
/-- Rotation entry 4312 in the panel certificates modulo 83. -/
noncomputable def e83x4312 : Entry := ⟨((-653,-980,-404),(700,-755,700),(796,-140,-947)),1,2,29⟩
/-- Rotation entry 4313 in the panel certificates modulo 83. -/
noncomputable def e83x4313 : Entry := ⟨((-830,-166,913),(830,415,830),(-415,1162,-166)),3,6,0⟩
/-- Rotation entry 4314 in the panel certificates modulo 83. -/
noncomputable def e83x4314 : Entry := ⟨((-591,1062,270),(738,159,990),(810,630,-705)),0,1,53⟩
/-- Rotation entry 4315 in the panel certificates modulo 83. -/
noncomputable def e83x4315 : Entry := ⟨((-450,630,-975),(-234,975,738),(-1137,-450,234)),0,2,20⟩
/-- Rotation entry 4316 in the panel certificates modulo 83. -/
noncomputable def e83x4316 : Entry := ⟨((-1062,-270,-591),(630,-705,-810),(-159,-990,738)),0,2,48⟩
/-- Rotation entry 4317 in the panel certificates modulo 83. -/
noncomputable def e83x4317 : Entry := ⟨((81,810,-942),(30,-945,-810),(-1242,30,-81)),0,2,53⟩
/-- Rotation entry 4318 in the panel certificates modulo 83. -/
noncomputable def e83x4318 : Entry := ⟨((-1062,270,-591),(159,-990,-738),(-630,-705,810)),0,2,55⟩
/-- Rotation entry 4319 in the panel certificates modulo 83. -/
noncomputable def e83x4319 : Entry := ⟨((-726,-990,207),(882,-495,726),(495,-570,-990)),0,2,84⟩
/-- Rotation entry 4320 in the panel certificates modulo 83. -/
noncomputable def e83x4320 : Entry := ⟨((-975,-738,234),(630,-975,-450),(450,-234,1137)),0,6,8⟩
/-- Rotation entry 4321 in the panel certificates modulo 83. -/
noncomputable def e83x4321 : Entry := ⟨((-225,1218,126),(-630,-225,1050),(-1050,-126,-657)),0,6,22⟩
/-- Rotation entry 4322 in the panel certificates modulo 83. -/
noncomputable def e83x4322 : Entry := ⟨((-975,18,-774),(450,1026,-543),(630,-705,-810)),0,6,48⟩
/-- Rotation entry 4323 in the panel certificates modulo 83. -/
noncomputable def e83x4323 : Entry := ⟨((-830,913,-166),(830,830,415),(-415,-166,1162)),2,5,0⟩
/-- Rotation entry 4324 in the panel certificates modulo 83. -/
noncomputable def e83x4324 : Entry := ⟨((-450,-975,630),(-234,738,975),(-1137,234,-450)),0,1,18⟩
/-- Rotation entry 4325 in the panel certificates modulo 83. -/
noncomputable def e83x4325 : Entry := ⟨((-1062,-591,270),(159,-738,-990),(-630,810,-705)),0,1,45⟩
/-- Rotation entry 4326 in the panel certificates modulo 83. -/
noncomputable def e83x4326 : Entry := ⟨((81,-942,810),(30,-810,-945),(-1242,-81,30)),0,1,47⟩
/-- Rotation entry 4327 in the panel certificates modulo 83. -/
noncomputable def e83x4327 : Entry := ⟨((-1062,-591,-270),(630,-810,-705),(-159,738,-990)),0,1,51⟩
/-- Rotation entry 4328 in the panel certificates modulo 83. -/
noncomputable def e83x4328 : Entry := ⟨((-726,207,-990),(882,726,-495),(495,-990,-570)),0,1,66⟩
/-- Rotation entry 4329 in the panel certificates modulo 83. -/
noncomputable def e83x4329 : Entry := ⟨((-591,270,1062),(738,990,159),(810,-705,630)),0,2,47⟩
/-- Rotation entry 4330 in the panel certificates modulo 83. -/
noncomputable def e83x4330 : Entry := ⟨((-975,234,-738),(630,-450,-975),(450,1137,-234)),0,5,11⟩
/-- Rotation entry 4331 in the panel certificates modulo 83. -/
noncomputable def e83x4331 : Entry := ⟨((-225,126,1218),(-630,1050,-225),(-1050,-657,-126)),0,5,25⟩
/-- Rotation entry 4332 in the panel certificates modulo 83. -/
noncomputable def e83x4332 : Entry := ⟨((-975,-774,18),(450,-543,1026),(630,-810,-705)),0,5,51⟩
/-- Rotation entry 4333 in the panel certificates modulo 83. -/
noncomputable def e83x4333 : Entry := ⟨((-1000,-700,245),(-224,-107,-1220),(-707,1024,40)),1,1,29⟩
/-- Rotation entry 4334 in the panel certificates modulo 83. -/
noncomputable def e83x4334 : Entry := ⟨((-270,1215,-30),(927,186,-810),(-786,-198,-945)),0,1,1⟩
/-- Rotation entry 4335 in the panel certificates modulo 83. -/
noncomputable def e83x4335 : Entry := ⟨((30,1215,-270),(1134,-138,-495),(513,234,1110)),0,1,34⟩
/-- Rotation entry 4336 in the panel certificates modulo 83. -/
noncomputable def e83x4336 : Entry := ⟨((1215,270,30),(198,-786,-945),(-186,927,-810)),0,1,36⟩
/-- Rotation entry 4337 in the panel certificates modulo 83. -/
noncomputable def e83x4337 : Entry := ⟨((990,495,570),(-207,-726,990),(-726,882,495)),0,1,77⟩
/-- Rotation entry 4338 in the panel certificates modulo 83. -/
noncomputable def e83x4338 : Entry := ⟨((-378,705,954),(-1185,-270,-270),(54,-990,753)),0,3,1⟩
/-- Rotation entry 4339 in the panel certificates modulo 83. -/
noncomputable def e83x4339 : Entry := ⟨((-378,954,705),(-1185,-270,-270),(54,753,-990)),0,4,1⟩
/-- Rotation entry 4340 in the panel certificates modulo 83. -/
noncomputable def e83x4340 : Entry := ⟨((1215,30,270),(234,513,-1110),(-138,1134,495)),0,4,34⟩
/-- Rotation entry 4341 in the panel certificates modulo 83. -/
noncomputable def e83x4341 : Entry := ⟨((-270,1185,270),(-954,-378,705),(753,-54,990)),0,4,36⟩
/-- Rotation entry 4342 in the panel certificates modulo 83. -/
noncomputable def e83x4342 : Entry := ⟨((80,920,835),(-1160,355,-280),(445,760,-880)),2,0,28⟩
/-- Rotation entry 4343 in the panel certificates modulo 83. -/
noncomputable def e83x4343 : Entry := ⟨((740,920,-395),(-980,565,-520),(205,-620,-1060)),2,0,33⟩
/-- Rotation entry 4344 in the panel certificates modulo 83. -/
noncomputable def e83x4344 : Entry := ⟨((920,740,-395),(620,-205,1060),(565,-980,-520)),2,0,34⟩
/-- Rotation entry 4345 in the panel certificates modulo 83. -/
noncomputable def e83x4345 : Entry := ⟨((760,355,920),(880,280,-835),(-445,1160,-80)),2,0,48⟩
/-- Rotation entry 4346 in the panel certificates modulo 83. -/
noncomputable def e83x4346 : Entry := ⟨((402,639,-990),(-1089,-198,-570),(450,-1050,-495)),0,4,27⟩
/-- Rotation entry 4347 in the panel certificates modulo 83. -/
noncomputable def e83x4347 : Entry := ⟨((-207,726,-990),(-726,-882,-495),(-990,495,570)),0,4,76⟩
/-- Rotation entry 4348 in the panel certificates modulo 83. -/
noncomputable def e83x4348 : Entry := ⟨((-207,726,990),(-726,-882,495),(990,-495,570)),0,4,79⟩
/-- Rotation entry 4349 in the panel certificates modulo 83. -/
noncomputable def e83x4349 : Entry := ⟨((-705,1026,18),(-810,-543,-774),(-630,-450,975)),0,5,5⟩
/-- Rotation entry 4350 in the panel certificates modulo 83. -/
noncomputable def e83x4350 : Entry := ⟨((990,-54,753),(705,-378,-954),(270,1185,-270)),0,5,30⟩
/-- Rotation entry 4351 in the panel certificates modulo 83. -/
noncomputable def e83x4351 : Entry := ⟨((-35,880,-880),(-1232,-149,-100),(-176,868,875)),2,4,3⟩
/-- Rotation entry 4352 in the panel certificates modulo 83. -/
noncomputable def e83x4352 : Entry := ⟨((1000,700,245),(-245,700,-1000),(-700,755,700)),2,0,30⟩
/-- Rotation entry 4353 in the panel certificates modulo 83. -/
noncomputable def e83x4353 : Entry := ⟨((-875,880,-100),(-380,-500,-1075),(-800,-725,620)),2,0,61⟩
/-- Rotation entry 4354 in the panel certificates modulo 83. -/
noncomputable def e83x4354 : Entry := ⟨((-380,1075,500),(875,-100,880),(800,620,-725)),2,0,71⟩
/-- Rotation entry 4355 in the panel certificates modulo 83. -/
noncomputable def e83x4355 : Entry := ⟨((810,-30,-945),(-942,81,-810),(81,1242,30)),0,4,58⟩
/-- Rotation entry 4356 in the panel certificates modulo 83. -/
noncomputable def e83x4356 : Entry := ⟨((-513,1134,-30),(-1110,-495,270),(234,138,1215)),0,4,67⟩
/-- Rotation entry 4357 in the panel certificates modulo 83. -/
noncomputable def e83x4357 : Entry := ⟨((-558,369,-1050),(-1110,-270,495),(-81,1158,450)),0,4,83⟩
/-- Rotation entry 4358 in the panel certificates modulo 83. -/
noncomputable def e83x4358 : Entry := ⟨((-395,1060,-520),(-292,-619,-1040),(1144,208,-445)),2,4,27⟩
/-- Rotation entry 4359 in the panel certificates modulo 83. -/
noncomputable def e83x4359 : Entry := ⟨((-220,380,1165),(1045,-560,380),(640,1045,-220)),2,0,8⟩
/-- Rotation entry 4360 in the panel certificates modulo 83. -/
noncomputable def e83x4360 : Entry := ⟨((-1085,520,320),(320,1040,-605),(520,445,1040)),2,0,67⟩
/-- Rotation entry 4361 in the panel certificates modulo 83. -/
noncomputable def e83x4361 : Entry := ⟨((-63,666,-1050),(1134,462,225),(-510,945,630)),0,1,44⟩
/-- Rotation entry 4362 in the panel certificates modulo 83. -/
noncomputable def e83x4362 : Entry := ⟨((-705,810,-630),(1026,543,-450),(18,774,975)),0,1,58⟩
/-- Rotation entry 4363 in the panel certificates modulo 83. -/
noncomputable def e83x4363 : Entry := ⟨((1089,402,450),(198,639,-1050),(-570,990,495)),0,1,65⟩
/-- Rotation entry 4364 in the panel certificates modulo 83. -/
noncomputable def e83x4364 : Entry := ⟨((882,726,495),(495,-990,570),(-726,207,990)),0,1,83⟩
/-- Rotation entry 4365 in the panel certificates modulo 83. -/
noncomputable def e83x4365 : Entry := ⟨((450,630,-975),(-1137,450,-234),(234,975,738)),0,3,13⟩
/-- Rotation entry 4366 in the panel certificates modulo 83. -/
noncomputable def e83x4366 : Entry := ⟨((-159,630,1062),(-990,-705,270),(738,-810,591)),0,3,65⟩
/-- Rotation entry 4367 in the panel certificates modulo 83. -/
noncomputable def e83x4367 : Entry := ⟨((-1062,630,-159),(-270,-705,-990),(591,810,-738)),0,3,83⟩
/-- Rotation entry 4368 in the panel certificates modulo 83. -/
noncomputable def e83x4368 : Entry := ⟨((558,-369,1050),(-1110,-270,495),(-81,1158,450)),0,4,83⟩
/-- Rotation entry 4369 in the panel certificates modulo 83. -/
noncomputable def e83x4369 : Entry := ⟨((630,945,510),(-225,-462,1134),(-1050,666,63)),0,5,58⟩
/-- Rotation entry 4370 in the panel certificates modulo 83. -/
noncomputable def e83x4370 : Entry := ⟨((-136,-373,1180),(1123,-536,-40),(520,1060,395)),2,1,13⟩
/-- Rotation entry 4371 in the panel certificates modulo 83. -/
noncomputable def e83x4371 : Entry := ⟨((-796,947,-140),(-700,-700,-755),(653,404,-980)),2,1,32⟩
/-- Rotation entry 4372 in the panel certificates modulo 83. -/
noncomputable def e83x4372 : Entry := ⟨((-397,1004,-620),(4,-653,-1060),(-1180,-340,205)),2,1,19⟩
/-- Rotation entry 4373 in the panel certificates modulo 83. -/
noncomputable def e83x4373 : Entry := ⟨((-666,-462,945),(-1050,225,-630),(-63,1134,510)),0,4,19⟩
/-- Rotation entry 4374 in the panel certificates modulo 83. -/
noncomputable def e83x4374 : Entry := ⟨((1215,-30,270),(-138,-1134,495),(-234,513,1110)),0,1,32⟩
/-- Rotation entry 4375 in the panel certificates modulo 83. -/
noncomputable def e83x4375 : Entry := ⟨((-1215,270,30),(-186,-927,810),(198,786,945)),0,4,29⟩
/-- Rotation entry 4376 in the panel certificates modulo 83. -/
noncomputable def e83x4376 : Entry := ⟨((-235,1220,-80),(-320,-140,-1195),(-1180,-205,340)),2,0,17⟩
/-- Rotation entry 4377 in the panel certificates modulo 83. -/
noncomputable def e83x4377 : Entry := ⟨((81,-30,1242),(-810,-945,30),(942,-810,-81)),0,3,57⟩
/-- Rotation entry 4378 in the panel certificates modulo 83. -/
noncomputable def e83x4378 : Entry := ⟨((450,1050,495),(-81,558,-1110),(-1158,369,270)),0,4,22⟩
/-- Rotation entry 4379 in the panel certificates modulo 83. -/
noncomputable def e83x4379 : Entry := ⟨((-927,786,-270),(-186,198,1215),(810,945,-30)),0,4,57⟩
/-- Rotation entry 4380 in the panel certificates modulo 83. -/
noncomputable def e83x4380 : Entry := ⟨((1134,513,30),(138,-234,-1215),(495,-1110,270)),0,4,69⟩
/-- Rotation entry 4381 in the panel certificates modulo 83. -/
noncomputable def e83x4381 : Entry := ⟨((630,945,510),(1050,-666,-63),(225,462,-1134)),0,5,58⟩
/-- Rotation entry 4382 in the panel certificates modulo 83. -/
noncomputable def e83x4382 : Entry := ⟨((-495,1110,-270),(450,-81,-1158),(-1050,-558,-369)),0,5,69⟩
/-- Rotation entry 4383 in the panel certificates modulo 83. -/
noncomputable def e83x4383 : Entry := ⟨((726,990,207),(882,-495,-726),(495,-570,990)),0,3,67⟩
/-- Rotation entry 4384 in the panel certificates modulo 83. -/
noncomputable def e83x4384 : Entry := ⟨((-1062,591,-270),(-159,-738,-990),(-630,-810,705)),0,4,44⟩
/-- Rotation entry 4385 in the panel certificates modulo 83. -/
noncomputable def e83x4385 : Entry := ⟨((81,942,810),(1242,-81,-30),(-30,-810,945)),0,4,56⟩
/-- Rotation entry 4386 in the panel certificates modulo 83. -/
noncomputable def e83x4386 : Entry := ⟨((570,990,495),(198,-639,1050),(-1089,402,450)),0,4,64⟩
/-- Rotation entry 4387 in the panel certificates modulo 83. -/
noncomputable def e83x4387 : Entry := ⟨((-380,1045,-560),(-220,-640,-1045),(1165,220,-380)),1,0,13⟩
/-- Rotation entry 4388 in the panel certificates modulo 83. -/
noncomputable def e83x4388 : Entry := ⟨((-1220,235,-80),(-205,-1180,-340),(-140,-320,1195)),1,0,25⟩
/-- Rotation entry 4389 in the panel certificates modulo 83. -/
noncomputable def e83x4389 : Entry := ⟨((395,1160,-220),(40,-245,-1220),(-1180,380,-115)),1,0,54⟩
/-- Rotation entry 4390 in the panel certificates modulo 83. -/
noncomputable def e83x4390 : Entry := ⟨((-280,1205,140),(980,140,755),(715,280,-980)),1,0,78⟩
/-- Rotation entry 4391 in the panel certificates modulo 83. -/
noncomputable def e83x4391 : Entry := ⟨((755,980,140),(-140,280,-1205),(-980,715,280)),1,0,83⟩
/-- Rotation entry 4392 in the panel certificates modulo 83. -/
noncomputable def e83x4392 : Entry := ⟨((402,990,639),(1089,-570,198),(450,495,-1050)),0,3,26⟩
/-- Rotation entry 4393 in the panel certificates modulo 83. -/
noncomputable def e83x4393 : Entry := ⟨((-159,990,-738),(-630,-705,-810),(-1062,270,591)),0,3,41⟩
/-- Rotation entry 4394 in the panel certificates modulo 83. -/
noncomputable def e83x4394 : Entry := ⟨((-450,975,-630),(-1137,-234,450),(234,738,975)),0,4,15⟩
/-- Rotation entry 4395 in the panel certificates modulo 83. -/
noncomputable def e83x4395 : Entry := ⟨((-666,945,-462),(-1050,-630,225),(-63,510,1134)),0,3,16⟩
/-- Rotation entry 4396 in the panel certificates modulo 83. -/
noncomputable def e83x4396 : Entry := ⟨((-397,-620,1004),(4,-1060,-653),(-1180,205,-340)),3,2,16⟩
/-- Rotation entry 4397 in the panel certificates modulo 83. -/
noncomputable def e83x4397 : Entry := ⟨((1215,270,-30),(-138,495,-1134),(-234,1110,513)),0,2,35⟩
/-- Rotation entry 4398 in the panel certificates modulo 83. -/
noncomputable def e83x4398 : Entry := ⟨((-220,1165,380),(1045,380,-560),(640,-220,1045)),3,0,11⟩
/-- Rotation entry 4399 in the panel certificates modulo 83. -/
noncomputable def e83x4399 : Entry := ⟨((-235,-80,1220),(-320,-1195,-140),(-1180,340,-205)),3,0,14⟩
/-- Rotation entry 4400 in the panel certificates modulo 83. -/
noncomputable def e83x4400 : Entry := ⟨((450,495,1050),(-81,-1110,558),(-1158,270,369)),0,3,25⟩
/-- Rotation entry 4401 in the panel certificates modulo 83. -/
noncomputable def e83x4401 : Entry := ⟨((-927,-270,786),(-186,1215,198),(810,-30,945)),0,3,40⟩
/-- Rotation entry 4402 in the panel certificates modulo 83. -/
noncomputable def e83x4402 : Entry := ⟨((1134,30,513),(138,-1215,-234),(495,270,-1110)),0,3,64⟩
/-- Rotation entry 4403 in the panel certificates modulo 83. -/
noncomputable def e83x4403 : Entry := ⟨((630,510,945),(1050,-63,-666),(225,-1134,462)),0,6,38⟩
/-- Rotation entry 4404 in the panel certificates modulo 83. -/
noncomputable def e83x4404 : Entry := ⟨((-495,-270,1110),(450,-1158,-81),(-1050,-369,-558)),0,6,64⟩
/-- Rotation entry 4405 in the panel certificates modulo 83. -/
noncomputable def e83x4405 : Entry := ⟨((-270,-30,1215),(927,-810,186),(-786,-945,-198)),0,2,1⟩
/-- Rotation entry 4406 in the panel certificates modulo 83. -/
noncomputable def e83x4406 : Entry := ⟨((1215,30,270),(198,-945,-786),(-186,-810,927)),0,2,34⟩
/-- Rotation entry 4407 in the panel certificates modulo 83. -/
noncomputable def e83x4407 : Entry := ⟨((30,-270,1215),(1134,-495,-138),(513,1110,234)),0,2,36⟩
/-- Rotation entry 4408 in the panel certificates modulo 83. -/
noncomputable def e83x4408 : Entry := ⟨((990,570,495),(-207,990,-726),(-726,495,882)),0,2,75⟩
/-- Rotation entry 4409 in the panel certificates modulo 83. -/
noncomputable def e83x4409 : Entry := ⟨((-270,-495,1110),(-369,-1050,-558),(1158,-450,81)),0,3,75⟩
/-- Rotation entry 4410 in the panel certificates modulo 83. -/
noncomputable def e83x4410 : Entry := ⟨((80,835,920),(-1160,-280,355),(445,-880,760)),3,0,26⟩
/-- Rotation entry 4411 in the panel certificates modulo 83. -/
noncomputable def e83x4411 : Entry := ⟨((740,-395,920),(-980,-520,565),(205,-1060,-620)),3,0,30⟩
/-- Rotation entry 4412 in the panel certificates modulo 83. -/
noncomputable def e83x4412 : Entry := ⟨((920,-395,740),(620,1060,-205),(565,-520,-980)),3,0,36⟩
/-- Rotation entry 4413 in the panel certificates modulo 83. -/
noncomputable def e83x4413 : Entry := ⟨((402,-990,639),(-1089,-570,-198),(450,-495,-1050)),0,3,24⟩
/-- Rotation entry 4414 in the panel certificates modulo 83. -/
noncomputable def e83x4414 : Entry := ⟨((-705,18,1026),(-630,975,-450),(-810,-774,-543)),0,6,7⟩
/-- Rotation entry 4415 in the panel certificates modulo 83. -/
noncomputable def e83x4415 : Entry := ⟨((990,753,-54),(705,-954,-378),(270,-270,1185)),0,6,33⟩
/-- Rotation entry 4416 in the panel certificates modulo 83. -/
noncomputable def e83x4416 : Entry := ⟨((-35,-880,880),(-1232,-100,-149),(-176,875,868)),3,3,2⟩
/-- Rotation entry 4417 in the panel certificates modulo 83. -/
noncomputable def e83x4417 : Entry := ⟨((-1085,320,520),(320,-605,1040),(520,1040,445)),3,0,82⟩
/-- Rotation entry 4418 in the panel certificates modulo 83. -/
noncomputable def e83x4418 : Entry := ⟨((-705,-630,810),(1026,-450,543),(18,975,774)),0,2,38⟩
/-- Rotation entry 4419 in the panel certificates modulo 83. -/
noncomputable def e83x4419 : Entry := ⟨((-63,-1050,666),(1134,225,462),(-510,630,945)),0,2,50⟩
/-- Rotation entry 4420 in the panel certificates modulo 83. -/
noncomputable def e83x4420 : Entry := ⟨((882,495,726),(495,570,-990),(-726,990,207)),0,2,62⟩
/-- Rotation entry 4421 in the panel certificates modulo 83. -/
noncomputable def e83x4421 : Entry := ⟨((558,1050,-369),(-1110,495,-270),(-81,450,1158)),0,3,62⟩
/-- Rotation entry 4422 in the panel certificates modulo 83. -/
noncomputable def e83x4422 : Entry := ⟨((-1062,-159,630),(-270,-990,-705),(591,-738,810)),0,4,62⟩
/-- Rotation entry 4423 in the panel certificates modulo 83. -/
noncomputable def e83x4423 : Entry := ⟨((-159,1062,630),(-990,270,-705),(738,591,-810)),0,4,72⟩
/-- Rotation entry 4424 in the panel certificates modulo 83. -/
noncomputable def e83x4424 : Entry := ⟨((630,510,945),(-225,1134,-462),(-1050,63,666)),0,6,38⟩
/-- Rotation entry 4425 in the panel certificates modulo 83. -/
noncomputable def e83x4425 : Entry := ⟨((-136,1180,-373),(1123,-40,-536),(520,395,1060)),3,2,15⟩
/-- Rotation entry 4426 in the panel certificates modulo 83. -/
noncomputable def e83x4426 : Entry := ⟨((-796,-140,947),(-700,-755,-700),(653,-980,404)),3,2,35⟩
/-- Rotation entry 4427 in the panel certificates modulo 83. -/
noncomputable def e83x4427 : Entry := ⟨((1000,245,700),(-245,-1000,700),(-700,700,755)),3,0,33⟩
/-- Rotation entry 4428 in the panel certificates modulo 83. -/
noncomputable def e83x4428 : Entry := ⟨((-380,500,1075),(875,880,-100),(800,-725,620)),3,0,68⟩
/-- Rotation entry 4429 in the panel certificates modulo 83. -/
noncomputable def e83x4429 : Entry := ⟨((-558,-1050,369),(-1110,495,-270),(-81,450,1158)),0,3,62⟩
/-- Rotation entry 4430 in the panel certificates modulo 83. -/
noncomputable def e83x4430 : Entry := ⟨((-513,-30,1134),(-1110,270,-495),(234,1215,138)),0,3,82⟩
/-- Rotation entry 4431 in the panel certificates modulo 83. -/
noncomputable def e83x4431 : Entry := ⟨((-395,-520,1060),(-292,-1040,-619),(1144,-445,208)),3,3,24⟩
/-- Rotation entry 4432 in the panel certificates modulo 83. -/
noncomputable def e83x4432 : Entry := ⟨((-753,-990,54),(954,-705,378),(-270,270,1185)),0,3,34⟩
/-- Rotation entry 4433 in the panel certificates modulo 83. -/
noncomputable def e83x4433 : Entry := ⟨((81,810,942),(1242,-30,-81),(-30,945,-810)),0,3,43⟩
/-- Rotation entry 4434 in the panel certificates modulo 83. -/
noncomputable def e83x4434 : Entry := ⟨((570,495,990),(198,1050,-639),(-1089,450,402)),0,3,69⟩
/-- Rotation entry 4435 in the panel certificates modulo 83. -/
noncomputable def e83x4435 : Entry := ⟨((-159,-630,1062),(-738,-810,-591),(990,-705,-270)),0,3,70⟩
/-- Rotation entry 4436 in the panel certificates modulo 83. -/
noncomputable def e83x4436 : Entry := ⟨((234,1215,138),(-1110,270,-495),(-513,-30,1134)),0,3,82⟩
/-- Rotation entry 4437 in the panel certificates modulo 83. -/
noncomputable def e83x4437 : Entry := ⟨((-380,-560,1045),(-220,-1045,-640),(1165,-380,220)),1,0,15⟩
/-- Rotation entry 4438 in the panel certificates modulo 83. -/
noncomputable def e83x4438 : Entry := ⟨((-1220,-80,235),(-205,-340,-1180),(-140,1195,-320)),1,0,22⟩
/-- Rotation entry 4439 in the panel certificates modulo 83. -/
noncomputable def e83x4439 : Entry := ⟨((395,-220,1160),(40,-1220,-245),(-1180,-115,380)),1,0,41⟩
/-- Rotation entry 4440 in the panel certificates modulo 83. -/
noncomputable def e83x4440 : Entry := ⟨((-280,140,1205),(-980,-755,-140),(715,-980,280)),1,0,76⟩
/-- Rotation entry 4441 in the panel certificates modulo 83. -/
noncomputable def e83x4441 : Entry := ⟨((-945,30,810),(-786,270,-927),(-198,-1215,-186)),0,3,54⟩
/-- Rotation entry 4442 in the panel certificates modulo 83. -/
noncomputable def e83x4442 : Entry := ⟨((402,639,990),(1089,198,-570),(450,-1050,495)),0,4,28⟩
/-- Rotation entry 4443 in the panel certificates modulo 83. -/
noncomputable def e83x4443 : Entry := ⟨((1245,0,0),(0,0,1245),(0,1245,0)),0,0,0⟩
/-- Rotation entry 4444 in the panel certificates modulo 83. -/
noncomputable def e83x4444 : Entry := ⟨((747,996,0),(-996,747,0),(0,0,-1245)),0,1,0⟩
/-- Rotation entry 4445 in the panel certificates modulo 83. -/
noncomputable def e83x4445 : Entry := ⟨((0,-747,996),(-1245,0,0),(0,996,747)),0,6,0⟩
/-- Rotation entry 4446 in the panel certificates modulo 83. -/
noncomputable def e83x4446 : Entry := ⟨((-166,415,1162),(-830,830,-415),(913,830,-166)),4,2,0⟩
/-- Rotation entry 4447 in the panel certificates modulo 83. -/
noncomputable def e83x4447 : Entry := ⟨((1185,270,-270),(-270,1215,30),(-270,-30,-1215)),0,0,2⟩
/-- Rotation entry 4448 in the panel certificates modulo 83. -/
noncomputable def e83x4448 : Entry := ⟨((1185,-270,270),(270,-30,-1215),(-270,-1215,-30)),0,0,3⟩
/-- Rotation entry 4449 in the panel certificates modulo 83. -/
noncomputable def e83x4449 : Entry := ⟨((1185,-270,-270),(-270,-1215,30),(270,-30,1215)),0,0,4⟩
/-- Rotation entry 4450 in the panel certificates modulo 83. -/
noncomputable def e83x4450 : Entry := ⟨((225,1050,630),(630,450,-975),(1050,-495,450)),0,0,5⟩
/-- Rotation entry 4451 in the panel certificates modulo 83. -/
noncomputable def e83x4451 : Entry := ⟨((1050,-495,-450),(-225,-1050,630),(630,450,975)),0,0,6⟩
/-- Rotation entry 4452 in the panel certificates modulo 83. -/
noncomputable def e83x4452 : Entry := ⟨((630,-975,-450),(-225,-630,1050),(1050,450,495)),0,0,8⟩
/-- Rotation entry 4453 in the panel certificates modulo 83. -/
noncomputable def e83x4453 : Entry := ⟨((630,975,-450),(225,-630,-1050),(1050,-450,495)),0,0,10⟩
/-- Rotation entry 4454 in the panel certificates modulo 83. -/
noncomputable def e83x4454 : Entry := ⟨((225,-1050,630),(-1050,-495,-450),(-630,450,975)),0,0,11⟩
/-- Rotation entry 4455 in the panel certificates modulo 83. -/
noncomputable def e83x4455 : Entry := ⟨((630,-450,975),(-1050,-495,450),(-225,1050,630)),0,0,12⟩
/-- Rotation entry 4456 in the panel certificates modulo 83. -/
noncomputable def e83x4456 : Entry := ⟨((495,-1050,450),(-450,-630,-975),(-1050,-225,630)),0,0,14⟩
/-- Rotation entry 4457 in the panel certificates modulo 83. -/
noncomputable def e83x4457 : Entry := ⟨((1050,630,-225),(-450,975,630),(-495,450,-1050)),0,0,16⟩
/-- Rotation entry 4458 in the panel certificates modulo 83. -/
noncomputable def e83x4458 : Entry := ⟨((450,-630,975),(-1050,225,630),(495,1050,450)),0,0,20⟩
/-- Rotation entry 4459 in the panel certificates modulo 83. -/
noncomputable def e83x4459 : Entry := ⟨((450,1050,495),(-975,630,-450),(630,225,-1050)),0,0,22⟩
/-- Rotation entry 4460 in the panel certificates modulo 83. -/
noncomputable def e83x4460 : Entry := ⟨((630,1050,225),(-450,495,-1050),(975,-450,-630)),0,0,23⟩
/-- Rotation entry 4461 in the panel certificates modulo 83. -/
noncomputable def e83x4461 : Entry := ⟨((-450,495,1050),(630,1050,-225),(975,-450,630)),0,0,24⟩
/-- Rotation entry 4462 in the panel certificates modulo 83. -/
noncomputable def e83x4462 : Entry := ⟨((630,-1050,225),(-975,-450,630),(450,495,1050)),0,0,25⟩
/-- Rotation entry 4463 in the panel certificates modulo 83. -/
noncomputable def e83x4463 : Entry := ⟨((975,450,630),(450,495,-1050),(630,-1050,-225)),0,0,26⟩
/-- Rotation entry 4464 in the panel certificates modulo 83. -/
noncomputable def e83x4464 : Entry := ⟨((975,630,450),(630,-225,-1050),(450,-1050,495)),0,0,28⟩
/-- Rotation entry 4465 in the panel certificates modulo 83. -/
noncomputable def e83x4465 : Entry := ⟨((270,270,1185),(-1215,30,270),(-30,1215,-270)),0,0,31⟩
/-- Rotation entry 4466 in the panel certificates modulo 83. -/
noncomputable def e83x4466 : Entry := ⟨((705,630,-810),(810,-945,-30),(630,510,945)),0,0,38⟩
/-- Rotation entry 4467 in the panel certificates modulo 83. -/
noncomputable def e83x4467 : Entry := ⟨((705,-630,810),(-630,510,945),(810,945,30)),0,0,39⟩
/-- Rotation entry 4468 in the panel certificates modulo 83. -/
noncomputable def e83x4468 : Entry := ⟨((-510,-630,945),(-945,810,30),(630,705,810)),0,0,41⟩
/-- Rotation entry 4469 in the panel certificates modulo 83. -/
noncomputable def e83x4469 : Entry := ⟨((945,-30,810),(-630,-810,705),(-510,945,630)),0,0,44⟩
/-- Rotation entry 4470 in the panel certificates modulo 83. -/
noncomputable def e83x4470 : Entry := ⟨((510,945,630),(-945,-30,810),(-630,810,-705)),0,0,45⟩
/-- Rotation entry 4471 in the panel certificates modulo 83. -/
noncomputable def e83x4471 : Entry := ⟨((945,630,-510),(30,-810,-945),(810,-705,630)),0,0,47⟩
/-- Rotation entry 4472 in the panel certificates modulo 83. -/
noncomputable def e83x4472 : Entry := ⟨((945,810,30),(-510,630,-945),(630,-705,-810)),0,0,48⟩
/-- Rotation entry 4473 in the panel certificates modulo 83. -/
noncomputable def e83x4473 : Entry := ⟨((810,-630,705),(-30,-945,-810),(-945,-510,630)),0,0,52⟩
/-- Rotation entry 4474 in the panel certificates modulo 83. -/
noncomputable def e83x4474 : Entry := ⟨((630,810,705),(-510,945,-630),(-945,30,810)),0,0,54⟩
/-- Rotation entry 4475 in the panel certificates modulo 83. -/
noncomputable def e83x4475 : Entry := ⟨((810,705,630),(-945,630,510),(30,810,-945)),0,0,56⟩
/-- Rotation entry 4476 in the panel certificates modulo 83. -/
noncomputable def e83x4476 : Entry := ⟨((705,630,810),(-810,945,-30),(630,510,-945)),0,0,60⟩
/-- Rotation entry 4477 in the panel certificates modulo 83. -/
noncomputable def e83x4477 : Entry := ⟨((990,-270,-705),(-495,-1110,-270),(570,-495,990)),0,0,61⟩
/-- Rotation entry 4478 in the panel certificates modulo 83. -/
noncomputable def e83x4478 : Entry := ⟨((-495,-270,1110),(-990,705,-270),(570,990,495)),0,0,64⟩
/-- Rotation entry 4479 in the panel certificates modulo 83. -/
noncomputable def e83x4479 : Entry := ⟨((1110,495,-270),(-495,570,-990),(270,-990,-705)),0,0,67⟩
/-- Rotation entry 4480 in the panel certificates modulo 83. -/
noncomputable def e83x4480 : Entry := ⟨((-705,270,990),(-270,1110,-495),(990,495,570)),0,0,77⟩
/-- Rotation entry 4481 in the panel certificates modulo 83. -/
noncomputable def e83x4481 : Entry := ⟨((1045,-560,-380),(220,-380,1165),(640,1045,220)),1,0,7⟩
/-- Rotation entry 4482 in the panel certificates modulo 83. -/
noncomputable def e83x4482 : Entry := ⟨((-320,-140,1195),(-1180,-205,-340),(-235,1220,80)),1,0,18⟩
/-- Rotation entry 4483 in the panel certificates modulo 83. -/
noncomputable def e83x4483 : Entry := ⟨((1045,640,220),(-380,220,1165),(-560,1045,-380)),1,0,21⟩
/-- Rotation entry 4484 in the panel certificates modulo 83. -/
noncomputable def e83x4484 : Entry := ⟨((-245,700,1000),(-700,755,-700),(1000,700,-245)),1,0,29⟩
/-- Rotation entry 4485 in the panel certificates modulo 83. -/
noncomputable def e83x4485 : Entry := ⟨((-620,205,1060),(-565,980,-520),(920,740,395)),1,0,33⟩
/-- Rotation entry 4486 in the panel certificates modulo 83. -/
noncomputable def e83x4486 : Entry := ⟨((-605,880,640),(640,880,-605),(880,-35,880)),1,0,35⟩
/-- Rotation entry 4487 in the panel certificates modulo 83. -/
noncomputable def e83x4487 : Entry := ⟨((-205,-1060,620),(980,-520,-565),(740,395,920)),1,0,36⟩
/-- Rotation entry 4488 in the panel certificates modulo 83. -/
noncomputable def e83x4488 : Entry := ⟨((1220,245,-40),(220,-1160,-395),(115,-380,1180)),1,0,37⟩
/-- Rotation entry 4489 in the panel certificates modulo 83. -/
noncomputable def e83x4489 : Entry := ⟨((355,-920,760),(-1160,-80,445),(280,835,880)),1,0,40⟩
/-- Rotation entry 4490 in the panel certificates modulo 83. -/
noncomputable def e83x4490 : Entry := ⟨((1160,-445,80),(-355,-760,920),(-280,-880,-835)),1,0,57⟩
/-- Rotation entry 4491 in the panel certificates modulo 83. -/
noncomputable def e83x4491 : Entry := ⟨((725,-880,500),(-800,-875,-380),(620,-100,-1075)),1,0,59⟩
/-- Rotation entry 4492 in the panel certificates modulo 83. -/
noncomputable def e83x4492 : Entry := ⟨((140,1205,-280),(980,-280,-715),(755,140,980)),1,0,62⟩
/-- Rotation entry 4493 in the panel certificates modulo 83. -/
noncomputable def e83x4493 : Entry := ⟨((715,-980,280),(280,-140,-1205),(-980,-755,-140)),1,0,76⟩
/-- Rotation entry 4494 in the panel certificates modulo 83. -/
noncomputable def e83x4494 : Entry := ⟨((-520,-445,1040),(320,1040,605),(1085,-520,320)),1,0,84⟩
/-- Rotation entry 4495 in the panel certificates modulo 83. -/
noncomputable def e83x4495 : Entry := ⟨((1242,30,81),(30,945,-810),(81,-810,-942)),0,2,46⟩
/-- Rotation entry 4496 in the panel certificates modulo 83. -/
noncomputable def e83x4496 : Entry := ⟨((945,30,810),(-786,-270,927),(-198,1215,186)),0,2,51⟩
/-- Rotation entry 4497 in the panel certificates modulo 83. -/
noncomputable def e83x4497 : Entry := ⟨((996,747,0),(0,0,-1245),(747,-996,0)),0,4,0⟩
/-- Rotation entry 4498 in the panel certificates modulo 83. -/
noncomputable def e83x4498 : Entry := ⟨((415,-830,-830),(166,-830,913),(1162,415,166)),1,2,0⟩
/-- Rotation entry 4499 in the panel certificates modulo 83. -/
noncomputable def e83x4499 : Entry := ⟨((-830,-415,830),(166,-1162,-415),(913,-166,830)),4,1,0⟩
/-- Rotation entry 4500 in the panel certificates modulo 83. -/
noncomputable def e83x4500 : Entry := ⟨((270,-1215,30),(270,30,-1215),(-1185,-270,-270)),0,0,1⟩
/-- Rotation entry 4501 in the panel certificates modulo 83. -/
noncomputable def e83x4501 : Entry := ⟨((-450,-975,630),(-1050,630,225),(495,450,1050)),0,0,18⟩
/-- Rotation entry 4502 in the panel certificates modulo 83. -/
noncomputable def e83x4502 : Entry := ⟨((30,-1215,-270),(-270,-270,1185),(1215,-30,270)),0,0,32⟩
/-- Rotation entry 4503 in the panel certificates modulo 83. -/
noncomputable def e83x4503 : Entry := ⟨((-270,270,1185),(30,1215,-270),(1215,30,270)),0,0,34⟩
/-- Rotation entry 4504 in the panel certificates modulo 83. -/
noncomputable def e83x4504 : Entry := ⟨((270,-1185,270),(30,-270,-1215),(-1215,-270,30)),0,0,35⟩
/-- Rotation entry 4505 in the panel certificates modulo 83. -/
noncomputable def e83x4505 : Entry := ⟨((630,-945,510),(810,30,-945),(-705,-810,-630)),0,0,37⟩
/-- Rotation entry 4506 in the panel certificates modulo 83. -/
noncomputable def e83x4506 : Entry := ⟨((810,-945,-30),(705,630,-810),(-630,-510,-945)),0,0,38⟩
/-- Rotation entry 4507 in the panel certificates modulo 83. -/
noncomputable def e83x4507 : Entry := ⟨((810,-630,-705),(-945,-510,-630),(-30,-945,810)),0,0,46⟩
/-- Rotation entry 4508 in the panel certificates modulo 83. -/
noncomputable def e83x4508 : Entry := ⟨((630,705,-810),(-510,-630,-945),(945,-810,30)),0,0,55⟩
/-- Rotation entry 4509 in the panel certificates modulo 83. -/
noncomputable def e83x4509 : Entry := ⟨((810,30,945),(705,810,-630),(630,-945,-510)),0,0,59⟩
/-- Rotation entry 4510 in the panel certificates modulo 83. -/
noncomputable def e83x4510 : Entry := ⟨((-270,-990,-705),(-495,-570,990),(1110,-495,270)),0,0,62⟩
/-- Rotation entry 4511 in the panel certificates modulo 83. -/
noncomputable def e83x4511 : Entry := ⟨((270,-705,990),(495,990,570),(1110,-270,-495)),0,0,63⟩
/-- Rotation entry 4512 in the panel certificates modulo 83. -/
noncomputable def e83x4512 : Entry := ⟨((495,-1110,-270),(-990,-270,-705),(-570,-495,990)),0,0,68⟩
/-- Rotation entry 4513 in the panel certificates modulo 83. -/
noncomputable def e83x4513 : Entry := ⟨((990,-495,570),(270,1110,495),(705,270,-990)),0,0,79⟩
/-- Rotation entry 4514 in the panel certificates modulo 83. -/
noncomputable def e83x4514 : Entry := ⟨((270,-705,-990),(-495,-990,570),(1110,-270,495)),0,0,82⟩
/-- Rotation entry 4515 in the panel certificates modulo 83. -/
noncomputable def e83x4515 : Entry := ⟨((1110,270,-495),(-270,-705,-990),(495,-990,570)),0,0,83⟩
/-- Rotation entry 4516 in the panel certificates modulo 83. -/
noncomputable def e83x4516 : Entry := ⟨((1220,80,-235),(140,-1195,320),(205,340,1180)),1,0,22⟩
/-- Rotation entry 4517 in the panel certificates modulo 83. -/
noncomputable def e83x4517 : Entry := ⟨((355,-920,760),(280,835,880),(-1160,-80,445)),1,0,40⟩
/-- Rotation entry 4518 in the panel certificates modulo 83. -/
noncomputable def e83x4518 : Entry := ⟨((880,-880,35),(640,605,-880),(-605,-640,-880)),4,0,33⟩
/-- Rotation entry 4519 in the panel certificates modulo 83. -/
noncomputable def e83x4519 : Entry := ⟨((-115,-380,1180),(-220,-1160,-395),(1220,-245,40)),4,0,40⟩
/-- Rotation entry 4520 in the panel certificates modulo 83. -/
noncomputable def e83x4520 : Entry := ⟨((445,80,1160),(-880,835,280),(760,920,-355)),4,0,45⟩
/-- Rotation entry 4521 in the panel certificates modulo 83. -/
noncomputable def e83x4521 : Entry := ⟨((40,245,1220),(1180,380,-115),(395,-1160,220)),4,0,51⟩
/-- Rotation entry 4522 in the panel certificates modulo 83. -/
noncomputable def e83x4522 : Entry := ⟨((725,880,-500),(-620,-100,-1075),(800,-875,-380)),4,0,58⟩
/-- Rotation entry 4523 in the panel certificates modulo 83. -/
noncomputable def e83x4523 : Entry := ⟨((245,-1160,-380),(-40,-395,1180),(1220,220,115)),4,0,76⟩
/-- Rotation entry 4524 in the panel certificates modulo 83. -/
noncomputable def e83x4524 : Entry := ⟨((220,-115,1220),(-395,-1180,-40),(-1160,380,245)),4,0,84⟩
/-- Rotation entry 4525 in the panel certificates modulo 83. -/
noncomputable def e83x4525 : Entry := ⟨((270,1185,270),(-753,-54,990),(954,-378,705)),0,1,29⟩
/-- Rotation entry 4526 in the panel certificates modulo 83. -/
noncomputable def e83x4526 : Entry := ⟨((513,234,-1110),(30,1215,270),(1134,-138,495)),0,1,33⟩
/-- Rotation entry 4527 in the panel certificates modulo 83. -/
noncomputable def e83x4527 : Entry := ⟨((630,-810,705),(159,-738,-990),(1062,591,-270)),0,1,45⟩
/-- Rotation entry 4528 in the panel certificates modulo 83. -/
noncomputable def e83x4528 : Entry := ⟨((1062,591,270),(-159,738,-990),(-630,810,705)),0,1,51⟩
/-- Rotation entry 4529 in the panel certificates modulo 83. -/
noncomputable def e83x4529 : Entry := ⟨((810,-927,-186),(-945,-786,-198),(30,270,-1215)),0,5,29⟩
/-- Rotation entry 4530 in the panel certificates modulo 83. -/
noncomputable def e83x4530 : Entry := ⟨((-30,-1215,-270),(-810,-186,927),(945,-198,786)),0,5,33⟩
/-- Rotation entry 4531 in the panel certificates modulo 83. -/
noncomputable def e83x4531 : Entry := ⟨((810,927,186),(-30,270,-1215),(945,-786,-198)),0,5,36⟩
/-- Rotation entry 4532 in the panel certificates modulo 83. -/
noncomputable def e83x4532 : Entry := ⟨((945,30,-810),(30,1242,81),(810,-81,942)),0,5,45⟩
/-- Rotation entry 4533 in the panel certificates modulo 83. -/
noncomputable def e83x4533 : Entry := ⟨((450,-543,1026),(630,-810,-705),(-975,-774,18)),0,5,51⟩
/-- Rotation entry 4534 in the panel certificates modulo 83. -/
noncomputable def e83x4534 : Entry := ⟨((225,1134,462),(1050,63,-666),(630,-510,945)),0,5,57⟩
/-- Rotation entry 4535 in the panel certificates modulo 83. -/
noncomputable def e83x4535 : Entry := ⟨((395,-1052,-536),(740,661,-752),(920,-80,835)),4,5,7⟩
/-- Rotation entry 4536 in the panel certificates modulo 83. -/
noncomputable def e83x4536 : Entry := ⟨((990,495,-570),(-207,-726,-990),(726,-882,495)),0,1,74⟩
/-- Rotation entry 4537 in the panel certificates modulo 83. -/
noncomputable def e83x4537 : Entry := ⟨((1110,234,-513),(-270,1215,-30),(495,138,1134)),0,5,1⟩
/-- Rotation entry 4538 in the panel certificates modulo 83. -/
noncomputable def e83x4538 : Entry := ⟨((975,738,234),(-450,234,1137),(-630,975,-450)),0,5,7⟩
/-- Rotation entry 4539 in the panel certificates modulo 83. -/
noncomputable def e83x4539 : Entry := ⟨((980,-280,-715),(140,1205,-280),(-755,-140,-980)),1,0,62⟩
/-- Rotation entry 4540 in the panel certificates modulo 83. -/
noncomputable def e83x4540 : Entry := ⟨((880,875,-100),(-725,800,620),(-500,380,-1075)),4,0,62⟩
/-- Rotation entry 4541 in the panel certificates modulo 83. -/
noncomputable def e83x4541 : Entry := ⟨((-415,830,830),(166,913,-830),(1162,166,415)),1,1,0⟩
/-- Rotation entry 4542 in the panel certificates modulo 83. -/
noncomputable def e83x4542 : Entry := ⟨((166,-1162,-415),(-830,-415,830),(913,-166,830)),4,1,0⟩
/-- Rotation entry 4543 in the panel certificates modulo 83. -/
noncomputable def e83x4543 : Entry := ⟨((880,445,760),(-280,1160,-355),(835,-80,-920)),1,0,16⟩
/-- Rotation entry 4544 in the panel certificates modulo 83. -/
noncomputable def e83x4544 : Entry := ⟨((1195,-80,340),(320,-235,-1180),(-140,-1220,205)),1,0,38⟩
/-- Rotation entry 4545 in the panel certificates modulo 83. -/
noncomputable def e83x4545 : Entry := ⟨((1180,115,-380),(-395,220,-1160),(40,-1220,-245)),1,0,41⟩
/-- Rotation entry 4546 in the panel certificates modulo 83. -/
noncomputable def e83x4546 : Entry := ⟨((235,-320,1180),(-1220,-140,205),(-80,1195,340)),1,0,55⟩
/-- Rotation entry 4547 in the panel certificates modulo 83. -/
noncomputable def e83x4547 : Entry := ⟨((1165,380,-220),(220,-1045,-640),(-380,560,-1045)),4,0,18⟩
/-- Rotation entry 4548 in the panel certificates modulo 83. -/
noncomputable def e83x4548 : Entry := ⟨((395,1060,520),(740,205,-980),(920,-620,565)),4,0,21⟩
/-- Rotation entry 4549 in the panel certificates modulo 83. -/
noncomputable def e83x4549 : Entry := ⟨((920,-395,-740),(-620,-1060,-205),(565,-520,980)),4,0,35⟩
/-- Rotation entry 4550 in the panel certificates modulo 83. -/
noncomputable def e83x4550 : Entry := ⟨((1160,-80,445),(280,-835,-880),(-355,-920,760)),4,0,37⟩
/-- Rotation entry 4551 in the panel certificates modulo 83. -/
noncomputable def e83x4551 : Entry := ⟨((1195,-340,80),(320,1180,235),(140,205,-1220)),4,0,59⟩
/-- Rotation entry 4552 in the panel certificates modulo 83. -/
noncomputable def e83x4552 : Entry := ⟨((1050,-630,225),(-666,-945,462),(63,510,1134)),0,2,17⟩
/-- Rotation entry 4553 in the panel certificates modulo 83. -/
noncomputable def e83x4553 : Entry := ⟨((126,-225,1218),(657,1050,126),(1050,-630,-225)),0,2,18⟩
/-- Rotation entry 4554 in the panel certificates modulo 83. -/
noncomputable def e83x4554 : Entry := ⟨((1215,-270,-30),(234,1110,-513),(-138,-495,-1134)),0,2,29⟩
/-- Rotation entry 4555 in the panel certificates modulo 83. -/
noncomputable def e83x4555 : Entry := ⟨((954,-705,-378),(-270,270,-1185),(753,990,54)),0,2,33⟩
/-- Rotation entry 4556 in the panel certificates modulo 83. -/
noncomputable def e83x4556 : Entry := ⟨((1215,270,-30),(-234,1110,513),(138,-495,1134)),0,2,35⟩
/-- Rotation entry 4557 in the panel certificates modulo 83. -/
noncomputable def e83x4557 : Entry := ⟨((-495,-570,990),(726,-990,-207),(882,495,726)),0,2,62⟩
/-- Rotation entry 4558 in the panel certificates modulo 83. -/
noncomputable def e83x4558 : Entry := ⟨((1110,-81,-558),(-495,450,-1050),(270,1158,369)),0,5,16⟩
/-- Rotation entry 4559 in the panel certificates modulo 83. -/
noncomputable def e83x4559 : Entry := ⟨((570,-1089,198),(-495,-450,-1050),(-990,-402,639)),0,5,18⟩
/-- Rotation entry 4560 in the panel certificates modulo 83. -/
noncomputable def e83x4560 : Entry := ⟨((990,-159,738),(270,-1062,-591),(705,630,-810)),0,5,38⟩
/-- Rotation entry 4561 in the panel certificates modulo 83. -/
noncomputable def e83x4561 : Entry := ⟨((810,942,81),(-945,810,30),(-30,-81,1242)),0,5,41⟩
/-- Rotation entry 4562 in the panel certificates modulo 83. -/
noncomputable def e83x4562 : Entry := ⟨((1232,35,176),(-149,880,868),(100,880,-875)),1,2,74⟩
/-- Rotation entry 4563 in the panel certificates modulo 83. -/
noncomputable def e83x4563 : Entry := ⟨((605,-880,-640),(-320,556,-1067),(1040,683,44)),1,5,35⟩
/-- Rotation entry 4564 in the panel certificates modulo 83. -/
noncomputable def e83x4564 : Entry := ⟨((880,875,-100),(-835,784,-488),(-280,412,1141)),4,5,62⟩
/-- Rotation entry 4565 in the panel certificates modulo 83. -/
noncomputable def e83x4565 : Entry := ⟨((747,0,-996),(0,-1245,0),(996,0,747)),0,3,0⟩
/-- Rotation entry 4566 in the panel certificates modulo 83. -/
noncomputable def e83x4566 : Entry := ⟨((630,945,-510),(-810,30,-945),(705,-810,-630)),0,0,40⟩
/-- Rotation entry 4567 in the panel certificates modulo 83. -/
noncomputable def e83x4567 : Entry := ⟨((810,-30,-945),(-705,810,-630),(-630,-945,-510)),0,0,58⟩
/-- Rotation entry 4568 in the panel certificates modulo 83. -/
noncomputable def e83x4568 : Entry := ⟨((495,-1110,270),(570,495,990),(990,270,-705)),0,0,69⟩
/-- Rotation entry 4569 in the panel certificates modulo 83. -/
noncomputable def e83x4569 : Entry := ⟨((990,570,-495),(-705,990,-270),(-270,-495,-1110)),0,0,73⟩
/-- Rotation entry 4570 in the panel certificates modulo 83. -/
noncomputable def e83x4570 : Entry := ⟨((980,-520,-565),(-205,-1060,620),(-740,-395,-920)),1,0,36⟩
/-- Rotation entry 4571 in the panel certificates modulo 83. -/
noncomputable def e83x4571 : Entry := ⟨((80,-340,-1195),(-235,-1180,320),(1220,-205,140)),1,0,45⟩
/-- Rotation entry 4572 in the panel certificates modulo 83. -/
noncomputable def e83x4572 : Entry := ⟨((1180,40,-395),(-380,-245,-1160),(115,-1220,220)),1,0,64⟩
/-- Rotation entry 4573 in the panel certificates modulo 83. -/
noncomputable def e83x4573 : Entry := ⟨((-40,-1180,395),(-1220,115,220),(245,380,1160)),1,0,75⟩
/-- Rotation entry 4574 in the panel certificates modulo 83. -/
noncomputable def e83x4574 : Entry := ⟨((980,205,-740),(-565,-620,-920),(-520,1060,-395)),4,0,19⟩
/-- Rotation entry 4575 in the panel certificates modulo 83. -/
noncomputable def e83x4575 : Entry := ⟨((700,755,-700),(-1000,700,-245),(245,700,1000)),4,0,36⟩
/-- Rotation entry 4576 in the panel certificates modulo 83. -/
noncomputable def e83x4576 : Entry := ⟨((1180,380,-115),(40,245,1220),(-395,1160,-220)),4,0,51⟩
/-- Rotation entry 4577 in the panel certificates modulo 83. -/
noncomputable def e83x4577 : Entry := ⟨((875,100,880),(380,1075,-500),(-800,620,725)),4,0,64⟩
/-- Rotation entry 4578 in the panel certificates modulo 83. -/
noncomputable def e83x4578 : Entry := ⟨((715,-280,980),(-280,-1205,-140),(980,-140,-755)),4,0,75⟩
/-- Rotation entry 4579 in the panel certificates modulo 83. -/
noncomputable def e83x4579 : Entry := ⟨((1218,-225,-126),(-126,-1050,657),(-225,-630,-1050)),0,2,7⟩
/-- Rotation entry 4580 in the panel certificates modulo 83. -/
noncomputable def e83x4580 : Entry := ⟨((81,-1110,558),(450,-495,-1050),(1158,270,369)),0,2,24⟩
/-- Rotation entry 4581 in the panel certificates modulo 83. -/
noncomputable def e83x4581 : Entry := ⟨((63,-1050,-666),(510,630,-945),(1134,-225,462)),0,2,41⟩
/-- Rotation entry 4582 in the panel certificates modulo 83. -/
noncomputable def e83x4582 : Entry := ⟨((705,-270,990),(378,1185,54),(954,-270,-753)),0,2,74⟩
/-- Rotation entry 4583 in the panel certificates modulo 83. -/
noncomputable def e83x4583 : Entry := ⟨((225,126,1218),(-1050,657,126),(-630,-1050,225)),0,5,24⟩
/-- Rotation entry 4584 in the panel certificates modulo 83. -/
noncomputable def e83x4584 : Entry := ⟨((990,54,-753),(-705,-378,-954),(-270,1185,-270)),0,5,35⟩
/-- Rotation entry 4585 in the panel certificates modulo 83. -/
noncomputable def e83x4585 : Entry := ⟨((945,-810,-30),(-30,-81,1242),(810,942,81)),0,5,41⟩
/-- Rotation entry 4586 in the panel certificates modulo 83. -/
noncomputable def e83x4586 : Entry := ⟨((630,-810,-705),(450,-543,1026),(975,774,-18)),0,5,51⟩
/-- Rotation entry 4587 in the panel certificates modulo 83. -/
noncomputable def e83x4587 : Entry := ⟨((630,-510,945),(-1050,-63,666),(-225,-1134,-462)),0,5,57⟩
/-- Rotation entry 4588 in the panel certificates modulo 83. -/
noncomputable def e83x4588 : Entry := ⟨((495,570,-990),(-450,1089,402),(1050,198,639)),0,5,62⟩
/-- Rotation entry 4589 in the panel certificates modulo 83. -/
noncomputable def e83x4589 : Entry := ⟨((495,-270,1110),(990,705,-270),(570,-990,-495)),0,0,65⟩
/-- Rotation entry 4590 in the panel certificates modulo 83. -/
noncomputable def e83x4590 : Entry := ⟨((1085,-520,320),(320,1040,605),(-520,-445,1040)),1,0,84⟩
/-- Rotation entry 4591 in the panel certificates modulo 83. -/
noncomputable def e83x4591 : Entry := ⟨((927,186,-810),(-270,1215,-30),(-786,-198,-945)),0,1,1⟩
/-- Rotation entry 4592 in the panel certificates modulo 83. -/
noncomputable def e83x4592 : Entry := ⟨((402,-639,990),(-1089,198,570),(450,1050,495)),0,1,22⟩
/-- Rotation entry 4593 in the panel certificates modulo 83. -/
noncomputable def e83x4593 : Entry := ⟨((975,-630,450),(-774,-810,543),(18,-705,-1026)),0,2,22⟩
/-- Rotation entry 4594 in the panel certificates modulo 83. -/
noncomputable def e83x4594 : Entry := ⟨((495,138,1134),(1110,234,-513),(270,-1215,30)),0,5,1⟩
/-- Rotation entry 4595 in the panel certificates modulo 83. -/
noncomputable def e83x4595 : Entry := ⟨((630,225,-1050),(-945,-462,-666),(510,-1134,63)),0,5,22⟩
/-- Rotation entry 4596 in the panel certificates modulo 83. -/
noncomputable def e83x4596 : Entry := ⟨((35,880,880),(176,-875,868),(1232,100,-149)),4,2,1⟩
/-- Rotation entry 4597 in the panel certificates modulo 83. -/
noncomputable def e83x4597 : Entry := ⟨((-620,-920,565),(205,-740,-980),(1060,-395,520)),1,0,9⟩
/-- Rotation entry 4598 in the panel certificates modulo 83. -/
noncomputable def e83x4598 : Entry := ⟨((630,-810,-705),(-450,543,-1026),(975,774,-18)),0,5,51⟩
/-- Rotation entry 4599 in the panel certificates modulo 83. -/
noncomputable def e83x4599 : Entry := ⟨((404,-980,-653),(-700,-755,700),(947,-140,796)),4,2,36⟩
/-- Rotation entry 4600 in the panel certificates modulo 83. -/
noncomputable def e83x4600 : Entry := ⟨((1137,-234,450),(-234,738,975),(-450,-975,630)),0,1,18⟩
/-- Rotation entry 4601 in the panel certificates modulo 83. -/
noncomputable def e83x4601 : Entry := ⟨((630,225,-1050),(-510,1134,-63),(945,462,666)),0,5,22⟩
/-- Rotation entry 4602 in the panel certificates modulo 83. -/
noncomputable def e83x4602 : Entry := ⟨((1185,54,-378),(-270,-753,-954),(-270,990,-705)),0,5,84⟩
/-- Rotation entry 4603 in the panel certificates modulo 83. -/
noncomputable def e83x4603 : Entry := ⟨((445,760,880),(-80,-920,835),(1160,-355,-280)),1,0,27⟩
/-- Rotation entry 4604 in the panel certificates modulo 83. -/
noncomputable def e83x4604 : Entry := ⟨((975,630,-450),(-738,975,-234),(-234,-450,-1137)),0,2,27⟩
/-- Rotation entry 4605 in the panel certificates modulo 83. -/
noncomputable def e83x4605 : Entry := ⟨((630,-225,1050),(510,1134,-63),(-945,462,666)),0,5,27⟩
/-- Rotation entry 4606 in the panel certificates modulo 83. -/
noncomputable def e83x4606 : Entry := ⟨((495,-1050,-450),(450,630,-975),(-1050,-225,-630)),0,0,13⟩
/-- Rotation entry 4607 in the panel certificates modulo 83. -/
noncomputable def e83x4607 : Entry := ⟨((630,-705,810),(510,-630,-945),(-945,-810,30)),0,0,50⟩
/-- Rotation entry 4608 in the panel certificates modulo 83. -/
noncomputable def e83x4608 : Entry := ⟨((1160,-445,80),(-280,-880,-835),(-355,-760,920)),1,0,57⟩
/-- Rotation entry 4609 in the panel certificates modulo 83. -/
noncomputable def e83x4609 : Entry := ⟨((605,1040,320),(-320,520,-1085),(1040,-445,-520)),1,0,73⟩
/-- Rotation entry 4610 in the panel certificates modulo 83. -/
noncomputable def e83x4610 : Entry := ⟨((-355,-1160,280),(-920,80,-835),(760,-445,-880)),4,0,7⟩
/-- Rotation entry 4611 in the panel certificates modulo 83. -/
noncomputable def e83x4611 : Entry := ⟨((620,-800,-725),(-100,-875,880),(1075,380,500)),4,0,73⟩
/-- Rotation entry 4612 in the panel certificates modulo 83. -/
noncomputable def e83x4612 : Entry := ⟨((-395,-1180,-40),(220,-115,1220),(1160,-380,-245)),4,0,84⟩
/-- Rotation entry 4613 in the panel certificates modulo 83. -/
noncomputable def e83x4613 : Entry := ⟨((0,0,1245),(1245,0,0),(0,-1245,0)),0,0,0⟩
/-- Rotation entry 4614 in the panel certificates modulo 83. -/
noncomputable def e83x4614 : Entry := ⟨((-830,415,-830),(-830,-830,415),(415,-830,-830)),1,0,0⟩
/-- Rotation entry 4615 in the panel certificates modulo 83. -/
noncomputable def e83x4615 : Entry := ⟨((-830,-415,-830),(415,830,-830),(-830,830,415)),3,0,0⟩
/-- Rotation entry 4616 in the panel certificates modulo 83. -/
noncomputable def e83x4616 : Entry := ⟨((0,0,-1245),(996,747,0),(-747,996,0)),0,4,0⟩
/-- Rotation entry 4617 in the panel certificates modulo 83. -/
noncomputable def e83x4617 : Entry := ⟨((-1245,0,0),(0,-747,996),(0,-996,-747)),0,6,0⟩
/-- Rotation entry 4618 in the panel certificates modulo 83. -/
noncomputable def e83x4618 : Entry := ⟨((-415,1162,166),(830,415,-830),(830,166,913)),4,5,0⟩
/-- Rotation entry 4619 in the panel certificates modulo 83. -/
noncomputable def e83x4619 : Entry := ⟨((-913,-166,830),(830,-415,830),(-166,-1162,-415)),1,4,0⟩
/-- Rotation entry 4620 in the panel certificates modulo 83. -/
noncomputable def e83x4620 : Entry := ⟨((415,1162,166),(-830,166,913),(-830,415,-830)),1,5,0⟩
/-- Rotation entry 4621 in the panel certificates modulo 83. -/
noncomputable def e83x4621 : Entry := ⟨((-166,913,-830),(1162,-166,-415),(415,830,830)),4,4,0⟩
/-- Rotation entry 4622 in the panel certificates modulo 83. -/
noncomputable def e83x4622 : Entry := ⟨((-996,747,0),(747,996,0),(0,0,1245)),0,1,0⟩
/-- Rotation entry 4623 in the panel certificates modulo 83. -/
noncomputable def e83x4623 : Entry := ⟨((-996,0,747),(0,1245,0),(747,0,996)),0,2,0⟩
/-- Rotation entry 4624 in the panel certificates modulo 83. -/
noncomputable def e83x4624 : Entry := ⟨((0,-996,747),(0,-747,-996),(-1245,0,0)),0,5,0⟩
/-- Rotation entry 4625 in the panel certificates modulo 83. -/
noncomputable def e83x4625 : Entry := ⟨((-270,-1215,30),(1185,-270,-270),(-270,30,-1215)),0,0,4⟩
/-- Rotation entry 4626 in the panel certificates modulo 83. -/
noncomputable def e83x4626 : Entry := ⟨((-225,-1050,630),(1050,-495,-450),(-630,-450,-975)),0,0,6⟩
/-- Rotation entry 4627 in the panel certificates modulo 83. -/
noncomputable def e83x4627 : Entry := ⟨((-630,975,-450),(-1050,-450,495),(-225,-630,-1050)),0,0,7⟩
/-- Rotation entry 4628 in the panel certificates modulo 83. -/
noncomputable def e83x4628 : Entry := ⟨((-225,-630,1050),(630,-975,-450),(-1050,-450,-495)),0,0,8⟩
/-- Rotation entry 4629 in the panel certificates modulo 83. -/
noncomputable def e83x4629 : Entry := ⟨((225,-630,-1050),(630,975,-450),(-1050,450,-495)),0,0,10⟩
/-- Rotation entry 4630 in the panel certificates modulo 83. -/
noncomputable def e83x4630 : Entry := ⟨((-1050,-495,450),(630,-450,975),(225,-1050,-630)),0,0,12⟩
/-- Rotation entry 4631 in the panel certificates modulo 83. -/
noncomputable def e83x4631 : Entry := ⟨((-450,-975,-630),(495,450,-1050),(-1050,630,-225)),0,0,17⟩
/-- Rotation entry 4632 in the panel certificates modulo 83. -/
noncomputable def e83x4632 : Entry := ⟨((-1050,225,630),(450,-630,975),(-495,-1050,-450)),0,0,20⟩
/-- Rotation entry 4633 in the panel certificates modulo 83. -/
noncomputable def e83x4633 : Entry := ⟨((-450,495,-1050),(630,1050,225),(-975,450,630)),0,0,23⟩
/-- Rotation entry 4634 in the panel certificates modulo 83. -/
noncomputable def e83x4634 : Entry := ⟨((-975,-630,450),(-450,1050,495),(630,-225,1050)),0,0,27⟩
/-- Rotation entry 4635 in the panel certificates modulo 83. -/
noncomputable def e83x4635 : Entry := ⟨((-1215,270,30),(270,1185,270),(-30,-270,1215)),0,0,29⟩
/-- Rotation entry 4636 in the panel certificates modulo 83. -/
noncomputable def e83x4636 : Entry := ⟨((-1215,30,270),(270,270,1185),(30,-1215,270)),0,0,31⟩
/-- Rotation entry 4637 in the panel certificates modulo 83. -/
noncomputable def e83x4637 : Entry := ⟨((-1215,-30,270),(30,1215,270),(270,-270,1185)),0,0,33⟩
/-- Rotation entry 4638 in the panel certificates modulo 83. -/
noncomputable def e83x4638 : Entry := ⟨((-630,510,945),(705,-630,810),(-810,-945,-30)),0,0,39⟩
/-- Rotation entry 4639 in the panel certificates modulo 83. -/
noncomputable def e83x4639 : Entry := ⟨((-810,30,-945),(630,945,-510),(-705,810,630)),0,0,40⟩
/-- Rotation entry 4640 in the panel certificates modulo 83. -/
noncomputable def e83x4640 : Entry := ⟨((-945,810,30),(-510,-630,945),(-630,-705,-810)),0,0,41⟩
/-- Rotation entry 4641 in the panel certificates modulo 83. -/
noncomputable def e83x4641 : Entry := ⟨((-945,-30,810),(510,945,630),(630,-810,705)),0,0,45⟩
/-- Rotation entry 4642 in the panel certificates modulo 83. -/
noncomputable def e83x4642 : Entry := ⟨((-945,-510,-630),(810,-630,-705),(30,945,-810)),0,0,46⟩
/-- Rotation entry 4643 in the panel certificates modulo 83. -/
noncomputable def e83x4643 : Entry := ⟨((-510,630,-945),(945,810,30),(-630,705,810)),0,0,48⟩
/-- Rotation entry 4644 in the panel certificates modulo 83. -/
noncomputable def e83x4644 : Entry := ⟨((-945,-630,-510),(30,-810,945),(810,-705,-630)),0,0,49⟩
/-- Rotation entry 4645 in the panel certificates modulo 83. -/
noncomputable def e83x4645 : Entry := ⟨((-810,-630,705),(-30,945,810),(945,-510,630)),0,0,53⟩
/-- Rotation entry 4646 in the panel certificates modulo 83. -/
noncomputable def e83x4646 : Entry := ⟨((-945,630,510),(810,705,630),(-30,-810,945)),0,0,56⟩
/-- Rotation entry 4647 in the panel certificates modulo 83. -/
noncomputable def e83x4647 : Entry := ⟨((-630,510,-945),(-705,630,810),(-810,-945,30)),0,0,57⟩
/-- Rotation entry 4648 in the panel certificates modulo 83. -/
noncomputable def e83x4648 : Entry := ⟨((-705,810,-630),(810,-30,-945),(630,945,510)),0,0,58⟩
/-- Rotation entry 4649 in the panel certificates modulo 83. -/
noncomputable def e83x4649 : Entry := ⟨((-810,945,-30),(705,630,810),(-630,-510,945)),0,0,60⟩
/-- Rotation entry 4650 in the panel certificates modulo 83. -/
noncomputable def e83x4650 : Entry := ⟨((-495,-1110,-270),(990,-270,-705),(-570,495,-990)),0,0,61⟩
/-- Rotation entry 4651 in the panel certificates modulo 83. -/
noncomputable def e83x4651 : Entry := ⟨((-495,-570,990),(-270,-990,-705),(-1110,495,-270)),0,0,62⟩
/-- Rotation entry 4652 in the panel certificates modulo 83. -/
noncomputable def e83x4652 : Entry := ⟨((-990,705,-270),(-495,-270,1110),(-570,-990,-495)),0,0,64⟩
/-- Rotation entry 4653 in the panel certificates modulo 83. -/
noncomputable def e83x4653 : Entry := ⟨((-495,570,-990),(1110,495,-270),(-270,990,705)),0,0,67⟩
/-- Rotation entry 4654 in the panel certificates modulo 83. -/
noncomputable def e83x4654 : Entry := ⟨((-990,-270,-705),(495,-1110,-270),(570,495,-990)),0,0,68⟩
/-- Rotation entry 4655 in the panel certificates modulo 83. -/
noncomputable def e83x4655 : Entry := ⟨((-990,705,270),(570,990,-495),(495,270,1110)),0,0,70⟩
/-- Rotation entry 4656 in the panel certificates modulo 83. -/
noncomputable def e83x4656 : Entry := ⟨((-495,-1110,270),(570,-495,-990),(-990,270,-705)),0,0,72⟩
/-- Rotation entry 4657 in the panel certificates modulo 83. -/
noncomputable def e83x4657 : Entry := ⟨((-705,270,-990),(-270,1110,495),(-990,-495,570)),0,0,74⟩
/-- Rotation entry 4658 in the panel certificates modulo 83. -/
noncomputable def e83x4658 : Entry := ⟨((-990,-570,-495),(-270,-495,1110),(705,-990,-270)),0,0,75⟩
/-- Rotation entry 4659 in the panel certificates modulo 83. -/
noncomputable def e83x4659 : Entry := ⟨((-270,1110,-495),(-705,270,990),(-990,-495,-570)),0,0,77⟩
/-- Rotation entry 4660 in the panel certificates modulo 83. -/
noncomputable def e83x4660 : Entry := ⟨((-495,-990,570),(270,-705,-990),(-1110,270,-495)),0,0,82⟩
/-- Rotation entry 4661 in the panel certificates modulo 83. -/
noncomputable def e83x4661 : Entry := ⟨((-270,-705,-990),(1110,270,-495),(-495,990,-570)),0,0,83⟩
/-- Rotation entry 4662 in the panel certificates modulo 83. -/
noncomputable def e83x4662 : Entry := ⟨((495,-570,-990),(-270,990,-705),(-1110,-495,-270)),0,0,84⟩
/-- Rotation entry 4663 in the panel certificates modulo 83. -/
noncomputable def e83x4663 : Entry := ⟨((-395,-920,-740),(520,565,-980),(1060,-620,205)),1,0,2⟩
/-- Rotation entry 4664 in the panel certificates modulo 83. -/
noncomputable def e83x4664 : Entry := ⟨((-395,-740,-920),(1060,205,-620),(520,-980,565)),1,0,3⟩
/-- Rotation entry 4665 in the panel certificates modulo 83. -/
noncomputable def e83x4665 : Entry := ⟨((205,-740,-980),(-620,-920,565),(-1060,395,-520)),1,0,9⟩
/-- Rotation entry 4666 in the panel certificates modulo 83. -/
noncomputable def e83x4666 : Entry := ⟨((-220,-1045,-640),(380,560,-1045),(-1165,380,-220)),1,0,15⟩
/-- Rotation entry 4667 in the panel certificates modulo 83. -/
noncomputable def e83x4667 : Entry := ⟨((-445,-880,-760),(80,-835,920),(1160,-280,-355)),1,0,24⟩
/-- Rotation entry 4668 in the panel certificates modulo 83. -/
noncomputable def e83x4668 : Entry := ⟨((-920,-395,-740),(565,520,-980),(-620,1060,205)),1,0,30⟩
/-- Rotation entry 4669 in the panel certificates modulo 83. -/
noncomputable def e83x4669 : Entry := ⟨((-980,565,520),(740,920,395),(205,-620,1060)),1,0,34⟩
/-- Rotation entry 4670 in the panel certificates modulo 83. -/
noncomputable def e83x4670 : Entry := ⟨((-740,-395,-920),(205,1060,-620),(-980,520,565)),1,0,36⟩
/-- Rotation entry 4671 in the panel certificates modulo 83. -/
noncomputable def e83x4671 : Entry := ⟨((220,-1160,-395),(1220,245,-40),(-115,380,-1180)),1,0,37⟩
/-- Rotation entry 4672 in the panel certificates modulo 83. -/
noncomputable def e83x4672 : Entry := ⟨((-875,-800,-380),(880,-725,-500),(100,-620,1075)),1,0,42⟩
/-- Rotation entry 4673 in the panel certificates modulo 83. -/
noncomputable def e83x4673 : Entry := ⟨((40,-245,-1220),(-395,-1160,220),(-1180,380,-115)),1,0,54⟩
/-- Rotation entry 4674 in the panel certificates modulo 83. -/
noncomputable def e83x4674 : Entry := ⟨((-800,-875,-380),(725,-880,500),(-620,100,1075)),1,0,59⟩
/-- Rotation entry 4675 in the panel certificates modulo 83. -/
noncomputable def e83x4675 : Entry := ⟨((-875,100,880),(800,620,725),(-380,1075,-500)),1,0,65⟩
/-- Rotation entry 4676 in the panel certificates modulo 83. -/
noncomputable def e83x4676 : Entry := ⟨((-320,-605,-1040),(520,-1040,445),(-1085,-320,520)),1,0,66⟩
/-- Rotation entry 4677 in the panel certificates modulo 83. -/
noncomputable def e83x4677 : Entry := ⟨((115,220,-1220),(-380,-1160,-245),(-1180,395,-40)),1,0,69⟩
/-- Rotation entry 4678 in the panel certificates modulo 83. -/
noncomputable def e83x4678 : Entry := ⟨((-1040,445,520),(-320,520,-1085),(-605,-1040,-320)),1,0,73⟩
/-- Rotation entry 4679 in the panel certificates modulo 83. -/
noncomputable def e83x4679 : Entry := ⟨((-620,-800,-725),(1075,-380,-500),(100,-875,880)),1,0,80⟩
/-- Rotation entry 4680 in the panel certificates modulo 83. -/
noncomputable def e83x4680 : Entry := ⟨((-1050,-630,225),(126,225,1218),(-657,1050,-126)),0,2,16⟩
/-- Rotation entry 4681 in the panel certificates modulo 83. -/
noncomputable def e83x4681 : Entry := ⟨((-1110,270,495),(513,30,1134),(234,1215,-138)),0,2,63⟩
/-- Rotation entry 4682 in the panel certificates modulo 83. -/
noncomputable def e83x4682 : Entry := ⟨((-270,30,1215),(270,1215,30),(-1185,270,-270)),0,0,3⟩
/-- Rotation entry 4683 in the panel certificates modulo 83. -/
noncomputable def e83x4683 : Entry := ⟨((-1050,-495,-450),(225,-1050,630),(630,-450,-975)),0,0,11⟩
/-- Rotation entry 4684 in the panel certificates modulo 83. -/
noncomputable def e83x4684 : Entry := ⟨((-630,-225,-1050),(-450,-1050,495),(975,-630,-450)),0,0,21⟩
/-- Rotation entry 4685 in the panel certificates modulo 83. -/
noncomputable def e83x4685 : Entry := ⟨((30,1215,-270),(-270,270,1185),(-1215,-30,-270)),0,0,34⟩
/-- Rotation entry 4686 in the panel certificates modulo 83. -/
noncomputable def e83x4686 : Entry := ⟨((30,-810,-945),(945,630,-510),(-810,705,-630)),0,0,47⟩
/-- Rotation entry 4687 in the panel certificates modulo 83. -/
noncomputable def e83x4687 : Entry := ⟨((-705,990,-270),(990,570,-495),(270,495,1110)),0,0,73⟩
/-- Rotation entry 4688 in the panel certificates modulo 83. -/
noncomputable def e83x4688 : Entry := ⟨((-220,-640,-1045),(1165,220,-380),(-380,1045,-560)),1,0,13⟩
/-- Rotation entry 4689 in the panel certificates modulo 83. -/
noncomputable def e83x4689 : Entry := ⟨((-280,1160,-355),(880,445,760),(-835,80,920)),1,0,16⟩
/-- Rotation entry 4690 in the panel certificates modulo 83. -/
noncomputable def e83x4690 : Entry := ⟨((-880,35,-880),(-605,880,640),(640,880,-605)),1,0,35⟩
/-- Rotation entry 4691 in the panel certificates modulo 83. -/
noncomputable def e83x4691 : Entry := ⟨((-445,1160,80),(-760,-355,920),(-880,-280,-835)),1,0,50⟩
/-- Rotation entry 4692 in the panel certificates modulo 83. -/
noncomputable def e83x4692 : Entry := ⟨((-1185,-270,270),(-54,990,753),(378,-705,954)),0,2,2⟩
/-- Rotation entry 4693 in the panel certificates modulo 83. -/
noncomputable def e83x4693 : Entry := ⟨((-927,270,-786),(-186,-1215,-198),(810,30,-945)),0,2,37⟩
/-- Rotation entry 4694 in the panel certificates modulo 83. -/
noncomputable def e83x4694 : Entry := ⟨((-990,738,159),(-270,-591,1062),(705,810,630)),0,5,37⟩
/-- Rotation entry 4695 in the panel certificates modulo 83. -/
noncomputable def e83x4695 : Entry := ⟨((-270,-753,-954),(1185,54,-378),(270,-990,705)),0,5,84⟩
/-- Rotation entry 4696 in the panel certificates modulo 83. -/
noncomputable def e83x4696 : Entry := ⟨((-803,640,-704),(-704,220,1003),(640,1045,220)),1,2,7⟩
/-- Rotation entry 4697 in the panel certificates modulo 83. -/
noncomputable def e83x4697 : Entry := ⟨((-560,-323,-1064),(-380,-1064,523),(1045,-560,-380)),1,5,7⟩
/-- Rotation entry 4698 in the panel certificates modulo 83. -/
noncomputable def e83x4698 : Entry := ⟨((-945,-30,-810),(-510,-945,630),(630,-810,-705)),0,0,51⟩
/-- Rotation entry 4699 in the panel certificates modulo 83. -/
noncomputable def e83x4699 : Entry := ⟨((-1195,140,320),(80,1220,-235),(340,205,1180)),1,0,8⟩
/-- Rotation entry 4700 in the panel certificates modulo 83. -/
noncomputable def e83x4700 : Entry := ⟨((-639,-990,-402),(-198,570,-1089),(-1050,495,450)),0,2,6⟩
/-- Rotation entry 4701 in the panel certificates modulo 83. -/
noncomputable def e83x4701 : Entry := ⟨((-945,30,-810),(-198,-1215,186),(786,-270,-927)),0,2,44⟩
/-- Rotation entry 4702 in the panel certificates modulo 83. -/
noncomputable def e83x4702 : Entry := ⟨((0,-747,-996),(0,-996,747),(1245,0,0)),0,5,0⟩
/-- Rotation entry 4703 in the panel certificates modulo 83. -/
noncomputable def e83x4703 : Entry := ⟨((-1162,415,-166),(166,830,913),(-415,-830,830)),3,2,0⟩
/-- Rotation entry 4704 in the panel certificates modulo 83. -/
noncomputable def e83x4704 : Entry := ⟨((-830,-913,166),(830,-830,-415),(-415,166,-1162)),3,5,0⟩
/-- Rotation entry 4705 in the panel certificates modulo 83. -/
noncomputable def e83x4705 : Entry := ⟨((-1050,630,225),(-450,-975,630),(-495,-450,-1050)),0,0,18⟩
/-- Rotation entry 4706 in the panel certificates modulo 83. -/
noncomputable def e83x4706 : Entry := ⟨((-975,-450,630),(630,-1050,225),(-450,-495,-1050)),0,0,25⟩
/-- Rotation entry 4707 in the panel certificates modulo 83. -/
noncomputable def e83x4707 : Entry := ⟨((-520,-565,-980),(1060,-620,-205),(395,920,-740)),2,0,1⟩
/-- Rotation entry 4708 in the panel certificates modulo 83. -/
noncomputable def e83x4708 : Entry := ⟨((-880,605,640),(35,-880,880),(-880,-640,-605)),2,0,3⟩
/-- Rotation entry 4709 in the panel certificates modulo 83. -/
noncomputable def e83x4709 : Entry := ⟨((-220,-1165,-380),(1045,-380,560),(640,220,-1045)),2,0,6⟩
/-- Rotation entry 4710 in the panel certificates modulo 83. -/
noncomputable def e83x4710 : Entry := ⟨((-640,-1045,220),(1045,-560,380),(220,-380,-1165)),2,0,8⟩
/-- Rotation entry 4711 in the panel certificates modulo 83. -/
noncomputable def e83x4711 : Entry := ⟨((-380,1165,-220),(560,380,1045),(-1045,-220,640)),2,0,24⟩
/-- Rotation entry 4712 in the panel certificates modulo 83. -/
noncomputable def e83x4712 : Entry := ⟨((-1160,355,-280),(80,920,835),(445,760,-880)),2,0,28⟩
/-- Rotation entry 4713 in the panel certificates modulo 83. -/
noncomputable def e83x4713 : Entry := ⟨((-725,880,500),(-800,-875,380),(-620,100,-1075)),2,0,37⟩
/-- Rotation entry 4714 in the panel certificates modulo 83. -/
noncomputable def e83x4714 : Entry := ⟨((-40,245,-1220),(395,1160,220),(-1180,380,115)),2,0,44⟩
/-- Rotation entry 4715 in the panel certificates modulo 83. -/
noncomputable def e83x4715 : Entry := ⟨((500,-880,-725),(380,875,-800),(-1075,-100,-620)),2,0,45⟩
/-- Rotation entry 4716 in the panel certificates modulo 83. -/
noncomputable def e83x4716 : Entry := ⟨((-1075,620,100),(500,725,880),(380,800,-875)),2,0,50⟩
/-- Rotation entry 4717 in the panel certificates modulo 83. -/
noncomputable def e83x4717 : Entry := ⟨((-1220,-245,-40),(220,-1160,395),(115,-380,-1180)),2,0,59⟩
/-- Rotation entry 4718 in the panel certificates modulo 83. -/
noncomputable def e83x4718 : Entry := ⟨((-1160,-380,245),(395,-1180,40),(-220,-115,-1220)),2,0,62⟩
/-- Rotation entry 4719 in the panel certificates modulo 83. -/
noncomputable def e83x4719 : Entry := ⟨((-880,-100,-875),(500,-1075,-380),(725,620,-800)),2,0,63⟩
/-- Rotation entry 4720 in the panel certificates modulo 83. -/
noncomputable def e83x4720 : Entry := ⟨((-715,-280,-980),(980,140,-755),(-280,1205,-140)),2,0,80⟩
/-- Rotation entry 4721 in the panel certificates modulo 83. -/
noncomputable def e83x4721 : Entry := ⟨((-1134,495,138),(513,1110,234),(30,-270,1215)),0,2,36⟩
/-- Rotation entry 4722 in the panel certificates modulo 83. -/
noncomputable def e83x4722 : Entry := ⟨((-942,810,-81),(810,945,30),(-81,30,1242)),0,2,39⟩
/-- Rotation entry 4723 in the panel certificates modulo 83. -/
noncomputable def e83x4723 : Entry := ⟨((270,705,-990),(1062,-630,-159),(-591,-810,-738)),0,2,66⟩
/-- Rotation entry 4724 in the panel certificates modulo 83. -/
noncomputable def e83x4724 : Entry := ⟨((270,-30,-1215),(1185,-270,270),(270,1215,30)),0,0,3⟩
/-- Rotation entry 4725 in the panel certificates modulo 83. -/
noncomputable def e83x4725 : Entry := ⟨((-945,630,-510),(-810,-705,630),(-30,-810,-945)),0,0,42⟩
/-- Rotation entry 4726 in the panel certificates modulo 83. -/
noncomputable def e83x4726 : Entry := ⟨((-700,-1000,-245),(-700,245,1000),(755,-700,700)),2,0,2⟩
/-- Rotation entry 4727 in the panel certificates modulo 83. -/
noncomputable def e83x4727 : Entry := ⟨((380,245,-1160),(1180,40,395),(115,-1220,-220)),2,0,70⟩
/-- Rotation entry 4728 in the panel certificates modulo 83. -/
noncomputable def e83x4728 : Entry := ⟨((450,-495,-1050),(81,-1110,558),(-1158,-270,-369)),0,2,24⟩
/-- Rotation entry 4729 in the panel certificates modulo 83. -/
noncomputable def e83x4729 : Entry := ⟨((270,705,-990),(591,810,738),(-1062,630,159)),0,2,66⟩
/-- Rotation entry 4730 in the panel certificates modulo 83. -/
noncomputable def e83x4730 : Entry := ⟨((-705,-990,-270),(-990,570,495),(270,-495,1110)),0,0,78⟩
/-- Rotation entry 4731 in the panel certificates modulo 83. -/
noncomputable def e83x4731 : Entry := ⟨((-620,205,-1060),(565,-980,-520),(920,740,-395)),2,0,34⟩
/-- Rotation entry 4732 in the panel certificates modulo 83. -/
noncomputable def e83x4732 : Entry := ⟨((245,380,-1160),(40,1180,395),(-1220,115,-220)),2,0,73⟩
/-- Rotation entry 4733 in the panel certificates modulo 83. -/
noncomputable def e83x4733 : Entry := ⟨((-630,-810,-705),(-945,30,810),(510,-945,630)),0,0,54⟩
/-- Rotation entry 4734 in the panel certificates modulo 83. -/
noncomputable def e83x4734 : Entry := ⟨((-800,-875,380),(-725,880,500),(620,-100,1075)),2,0,37⟩
/-- Rotation entry 4735 in the panel certificates modulo 83. -/
noncomputable def e83x4735 : Entry := ⟨((-495,-270,-1110),(138,-1215,234),(-1134,-30,513)),0,2,70⟩
/-- Rotation entry 4736 in the panel certificates modulo 83. -/
noncomputable def e83x4736 : Entry := ⟨((-975,630,-450),(450,1050,495),(-630,-225,1050)),0,0,22⟩
/-- Rotation entry 4737 in the panel certificates modulo 83. -/
noncomputable def e83x4737 : Entry := ⟨((-380,-245,1160),(115,-1220,-220),(-1180,-40,-395)),2,0,70⟩
/-- Rotation entry 4738 in the panel certificates modulo 83. -/
noncomputable def e83x4738 : Entry := ⟨((-11,-1160,452),(1220,80,235),(248,-445,-1136)),2,2,21⟩
/-- Rotation entry 4739 in the panel certificates modulo 83. -/
noncomputable def e83x4739 : Entry := ⟨((-1050,-450,495),(-630,975,-450),(225,630,1050)),0,0,7⟩
/-- Rotation entry 4740 in the panel certificates modulo 83. -/
noncomputable def e83x4740 : Entry := ⟨((225,-630,1050),(1050,-450,-495),(-630,-975,-450)),0,0,9⟩
/-- Rotation entry 4741 in the panel certificates modulo 83. -/
noncomputable def e83x4741 : Entry := ⟨((-30,-945,-810),(810,-630,705),(945,510,-630)),0,0,52⟩
/-- Rotation entry 4742 in the panel certificates modulo 83. -/
noncomputable def e83x4742 : Entry := ⟨((-270,-705,990),(1110,270,495),(495,-990,-570)),0,0,66⟩
/-- Rotation entry 4743 in the panel certificates modulo 83. -/
noncomputable def e83x4743 : Entry := ⟨((-445,-880,760),(1160,-280,355),(80,-835,-920)),2,0,23⟩
/-- Rotation entry 4744 in the panel certificates modulo 83. -/
noncomputable def e83x4744 : Entry := ⟨((-920,760,-355),(835,880,-280),(80,-445,-1160)),2,0,43⟩
/-- Rotation entry 4745 in the panel certificates modulo 83. -/
noncomputable def e83x4745 : Entry := ⟨((-140,-1220,-205),(1195,-80,-340),(-320,235,-1180)),2,0,60⟩
/-- Rotation entry 4746 in the panel certificates modulo 83. -/
noncomputable def e83x4746 : Entry := ⟨((-140,-755,980),(1205,140,280),(280,-980,-715)),2,0,69⟩
/-- Rotation entry 4747 in the panel certificates modulo 83. -/
noncomputable def e83x4747 : Entry := ⟨((450,-975,-630),(543,774,-810),(-1026,-18,-705)),0,1,16⟩
/-- Rotation entry 4748 in the panel certificates modulo 83. -/
noncomputable def e83x4748 : Entry := ⟨((-234,-1137,-450),(738,234,-975),(975,-450,630)),0,1,24⟩
/-- Rotation entry 4749 in the panel certificates modulo 83. -/
noncomputable def e83x4749 : Entry := ⟨((-810,-705,630),(-543,1026,450),(-774,18,-975)),0,1,42⟩
/-- Rotation entry 4750 in the panel certificates modulo 83. -/
noncomputable def e83x4750 : Entry := ⟨((-1137,-234,-450),(234,738,-975),(-450,975,630)),0,4,16⟩
/-- Rotation entry 4751 in the panel certificates modulo 83. -/
noncomputable def e83x4751 : Entry := ⟨((-975,450,-630),(-774,-543,810),(-18,-1026,-705)),0,4,24⟩
/-- Rotation entry 4752 in the panel certificates modulo 83. -/
noncomputable def e83x4752 : Entry := ⟨((-954,-378,705),(-270,1185,270),(753,-54,990)),0,4,36⟩
/-- Rotation entry 4753 in the panel certificates modulo 83. -/
noncomputable def e83x4753 : Entry := ⟨((-1062,591,270),(630,810,705),(-159,-738,990)),0,4,54⟩
/-- Rotation entry 4754 in the panel certificates modulo 83. -/
noncomputable def e83x4754 : Entry := ⟨((-942,81,-810),(81,1242,30),(810,-30,-945)),0,4,58⟩
/-- Rotation entry 4755 in the panel certificates modulo 83. -/
noncomputable def e83x4755 : Entry := ⟨((-880,35,880),(-149,-1232,-100),(-868,176,-875)),2,1,36⟩
/-- Rotation entry 4756 in the panel certificates modulo 83. -/
noncomputable def e83x4756 : Entry := ⟨((-880,-280,835),(760,355,920),(-445,1160,-80)),2,0,48⟩
/-- Rotation entry 4757 in the panel certificates modulo 83. -/
noncomputable def e83x4757 : Entry := ⟨((-1075,500,-380),(100,880,875),(-620,-725,800)),2,0,77⟩
/-- Rotation entry 4758 in the panel certificates modulo 83. -/
noncomputable def e83x4758 : Entry := ⟨((-755,-140,980),(140,1205,280),(-980,280,-715)),2,0,81⟩
/-- Rotation entry 4759 in the panel certificates modulo 83. -/
noncomputable def e83x4759 : Entry := ⟨((234,-138,-1215),(-1110,495,-270),(-513,-1134,30)),0,1,62⟩
/-- Rotation entry 4760 in the panel certificates modulo 83. -/
noncomputable def e83x4760 : Entry := ⟨((-159,-1062,630),(990,270,705),(-738,591,810)),0,1,68⟩
/-- Rotation entry 4761 in the panel certificates modulo 83. -/
noncomputable def e83x4761 : Entry := ⟨((-753,-954,-270),(-54,378,-1185),(990,-705,-270)),0,1,70⟩
/-- Rotation entry 4762 in the panel certificates modulo 83. -/
noncomputable def e83x4762 : Entry := ⟨((-810,-945,-30),(927,-786,-270),(-186,198,-1215)),0,4,39⟩
/-- Rotation entry 4763 in the panel certificates modulo 83. -/
noncomputable def e83x4763 : Entry := ⟨((-630,-810,-705),(159,738,-990),(1062,-591,-270)),0,4,54⟩
/-- Rotation entry 4764 in the panel certificates modulo 83. -/
noncomputable def e83x4764 : Entry := ⟨((-705,-810,630),(1026,-543,450),(18,-774,-975)),0,4,59⟩
/-- Rotation entry 4765 in the panel certificates modulo 83. -/
noncomputable def e83x4765 : Entry := ⟨((-1062,-159,630),(270,990,705),(591,-738,810)),0,4,62⟩
/-- Rotation entry 4766 in the panel certificates modulo 83. -/
noncomputable def e83x4766 : Entry := ⟨((-138,234,-1215),(495,-1110,-270),(-1134,-513,30)),0,4,68⟩
/-- Rotation entry 4767 in the panel certificates modulo 83. -/
noncomputable def e83x4767 : Entry := ⟨((-908,781,-340),(-115,380,1180),(-844,-892,205)),2,1,59⟩
/-- Rotation entry 4768 in the panel certificates modulo 83. -/
noncomputable def e83x4768 : Entry := ⟨((-700,245,1000),(700,1000,245),(-755,700,-700)),2,0,2⟩
/-- Rotation entry 4769 in the panel certificates modulo 83. -/
noncomputable def e83x4769 : Entry := ⟨((-1085,520,320),(-320,-1040,605),(-520,-445,-1040)),2,0,67⟩
/-- Rotation entry 4770 in the panel certificates modulo 83. -/
noncomputable def e83x4770 : Entry := ⟨((-415,830,-830),(166,913,830),(-1162,-166,415)),2,1,0⟩
/-- Rotation entry 4771 in the panel certificates modulo 83. -/
noncomputable def e83x4771 : Entry := ⟨((-810,-705,630),(-945,630,-510),(30,810,945)),0,0,42⟩
/-- Rotation entry 4772 in the panel certificates modulo 83. -/
noncomputable def e83x4772 : Entry := ⟨((-1220,-140,-205),(-235,320,1180),(80,-1195,340)),2,0,41⟩
/-- Rotation entry 4773 in the panel certificates modulo 83. -/
noncomputable def e83x4773 : Entry := ⟨((-280,-835,880),(-355,920,760),(1160,80,445)),2,0,58⟩
/-- Rotation entry 4774 in the panel certificates modulo 83. -/
noncomputable def e83x4774 : Entry := ⟨((500,-1075,-380),(-880,-100,-875),(-725,-620,800)),2,0,63⟩
/-- Rotation entry 4775 in the panel certificates modulo 83. -/
noncomputable def e83x4775 : Entry := ⟨((-875,100,-880),(-380,1075,500),(-800,-620,725)),2,0,71⟩
/-- Rotation entry 4776 in the panel certificates modulo 83. -/
noncomputable def e83x4776 : Entry := ⟨((270,-1215,-30),(786,198,-945),(-927,-186,-810)),0,1,2⟩
/-- Rotation entry 4777 in the panel certificates modulo 83. -/
noncomputable def e83x4777 : Entry := ⟨((-810,-630,-705),(738,159,-990),(-591,1062,-270)),0,1,43⟩
/-- Rotation entry 4778 in the panel certificates modulo 83. -/
noncomputable def e83x4778 : Entry := ⟨((-990,-570,495),(-402,1089,450),(639,-198,1050)),0,1,73⟩
/-- Rotation entry 4779 in the panel certificates modulo 83. -/
noncomputable def e83x4779 : Entry := ⟨((-1215,270,-30),(198,786,-945),(-186,-927,-810)),0,4,30⟩
/-- Rotation entry 4780 in the panel certificates modulo 83. -/
noncomputable def e83x4780 : Entry := ⟨((-945,510,630),(666,-63,1050),(-462,-1134,225)),0,4,43⟩
/-- Rotation entry 4781 in the panel certificates modulo 83. -/
noncomputable def e83x4781 : Entry := ⟨((-1062,-159,630),(591,-738,810),(270,990,705)),0,4,62⟩
/-- Rotation entry 4782 in the panel certificates modulo 83. -/
noncomputable def e83x4782 : Entry := ⟨((-954,-753,-270),(378,-54,-1185),(705,-990,270)),0,4,73⟩
/-- Rotation entry 4783 in the panel certificates modulo 83. -/
noncomputable def e83x4783 : Entry := ⟨((707,-1024,40),(224,107,-1220),(-1000,-700,-245)),2,1,30⟩
/-- Rotation entry 4784 in the panel certificates modulo 83. -/
noncomputable def e83x4784 : Entry := ⟨((0,1245,0),(-996,0,747),(-747,0,-996)),0,2,0⟩
/-- Rotation entry 4785 in the panel certificates modulo 83. -/
noncomputable def e83x4785 : Entry := ⟨((-270,1215,30),(1185,270,-270),(270,30,1215)),0,0,2⟩
/-- Rotation entry 4786 in the panel certificates modulo 83. -/
noncomputable def e83x4786 : Entry := ⟨((-450,975,630),(1050,630,-225),(495,-450,1050)),0,0,16⟩
/-- Rotation entry 4787 in the panel certificates modulo 83. -/
noncomputable def e83x4787 : Entry := ⟨((630,1050,-225),(-450,495,1050),(-975,450,-630)),0,0,24⟩
/-- Rotation entry 4788 in the panel certificates modulo 83. -/
noncomputable def e83x4788 : Entry := ⟨((450,495,-1050),(975,450,630),(-630,1050,225)),0,0,26⟩
/-- Rotation entry 4789 in the panel certificates modulo 83. -/
noncomputable def e83x4789 : Entry := ⟨((30,1215,270),(-1215,-30,270),(-270,270,-1185)),0,0,33⟩
/-- Rotation entry 4790 in the panel certificates modulo 83. -/
noncomputable def e83x4790 : Entry := ⟨((-630,705,810),(510,-630,945),(945,810,30)),0,0,48⟩
/-- Rotation entry 4791 in the panel certificates modulo 83. -/
noncomputable def e83x4791 : Entry := ⟨((-30,945,810),(-810,-630,705),(-945,510,-630)),0,0,53⟩
/-- Rotation entry 4792 in the panel certificates modulo 83. -/
noncomputable def e83x4792 : Entry := ⟨((-945,30,810),(-630,-810,-705),(-510,945,-630)),0,0,54⟩
/-- Rotation entry 4793 in the panel certificates modulo 83. -/
noncomputable def e83x4793 : Entry := ⟨((-510,-630,-945),(630,705,-810),(-945,810,-30)),0,0,55⟩
/-- Rotation entry 4794 in the panel certificates modulo 83. -/
noncomputable def e83x4794 : Entry := ⟨((-270,990,-705),(495,-570,-990),(1110,495,270)),0,0,84⟩
/-- Rotation entry 4795 in the panel certificates modulo 83. -/
noncomputable def e83x4795 : Entry := ⟨((35,880,880),(-880,-605,640),(-880,640,-605)),4,0,1⟩
/-- Rotation entry 4796 in the panel certificates modulo 83. -/
noncomputable def e83x4796 : Entry := ⟨((-700,1000,-245),(755,700,700),(-700,-245,1000)),4,0,4⟩
/-- Rotation entry 4797 in the panel certificates modulo 83. -/
noncomputable def e83x4797 : Entry := ⟨((-620,920,-565),(1060,395,-520),(205,740,980)),4,0,8⟩
/-- Rotation entry 4798 in the panel certificates modulo 83. -/
noncomputable def e83x4798 : Entry := ⟨((-640,220,1045),(220,-1165,380),(-1045,-380,-560)),4,0,12⟩
/-- Rotation entry 4799 in the panel certificates modulo 83. -/
noncomputable def e83x4799 : Entry := ⟨((-235,-80,-1220),(1180,-340,-205),(320,1195,-140)),4,0,13⟩
/-- Rotation entry 4800 in the panel certificates modulo 83. -/
noncomputable def e83x4800 : Entry := ⟨((-835,-920,-80),(880,-760,-445),(-280,355,-1160)),4,0,14⟩
/-- Rotation entry 4801 in the panel certificates modulo 83. -/
noncomputable def e83x4801 : Entry := ⟨((235,1220,80),(320,-140,1195),(-1180,205,340)),4,0,15⟩
/-- Rotation entry 4802 in the panel certificates modulo 83. -/
noncomputable def e83x4802 : Entry := ⟨((-980,-205,740),(520,-1060,395),(-565,-620,-920)),4,0,19⟩
/-- Rotation entry 4803 in the panel certificates modulo 83. -/
noncomputable def e83x4803 : Entry := ⟨((-725,500,-880),(800,-380,-875),(-620,-1075,-100)),4,0,38⟩
/-- Rotation entry 4804 in the panel certificates modulo 83. -/
noncomputable def e83x4804 : Entry := ⟨((100,620,-1075),(875,-800,-380),(880,725,500)),4,0,47⟩
/-- Rotation entry 4805 in the panel certificates modulo 83. -/
noncomputable def e83x4805 : Entry := ⟨((320,1180,235),(140,205,-1220),(-1195,340,-80)),4,0,59⟩
/-- Rotation entry 4806 in the panel certificates modulo 83. -/
noncomputable def e83x4806 : Entry := ⟨((-980,140,755),(-280,-1205,-140),(-715,280,-980)),4,0,75⟩
/-- Rotation entry 4807 in the panel certificates modulo 83. -/
noncomputable def e83x4807 : Entry := ⟨((-980,-715,-280),(755,-980,-140),(140,280,-1205)),4,0,82⟩
/-- Rotation entry 4808 in the panel certificates modulo 83. -/
noncomputable def e83x4808 : Entry := ⟨((-369,270,-1158),(1050,-495,-450),(-558,-1110,-81)),0,3,6⟩
/-- Rotation entry 4809 in the panel certificates modulo 83. -/
noncomputable def e83x4809 : Entry := ⟨((-1218,-225,-126),(225,-630,-1050),(126,-1050,657)),0,3,10⟩
/-- Rotation entry 4810 in the panel certificates modulo 83. -/
noncomputable def e83x4810 : Entry := ⟨((-630,945,-510),(1071,510,-378),(78,630,1071)),0,3,37⟩
/-- Rotation entry 4811 in the panel certificates modulo 83. -/
noncomputable def e83x4811 : Entry := ⟨((-510,945,630),(1071,630,-78),(-378,510,-1071)),0,3,44⟩
/-- Rotation entry 4812 in the panel certificates modulo 83. -/
noncomputable def e83x4812 : Entry := ⟨((-630,705,-810),(-159,-990,-738),(-1062,-270,591)),0,3,50⟩
/-- Rotation entry 4813 in the panel certificates modulo 83. -/
noncomputable def e83x4813 : Entry := ⟨((30,945,810),(81,-810,942),(-1242,-30,81)),0,3,52⟩
/-- Rotation entry 4814 in the panel certificates modulo 83. -/
noncomputable def e83x4814 : Entry := ⟨((-591,810,738),(-1062,-630,-159),(-270,705,-990)),0,3,63⟩
/-- Rotation entry 4815 in the panel certificates modulo 83. -/
noncomputable def e83x4815 : Entry := ⟨((-1108,-320,469),(565,-520,980),(-56,1085,608)),4,3,35⟩
/-- Rotation entry 4816 in the panel certificates modulo 83. -/
noncomputable def e83x4816 : Entry := ⟨((-844,205,892),(115,-1180,380),(-908,-340,-781)),4,3,57⟩
/-- Rotation entry 4817 in the panel certificates modulo 83. -/
noncomputable def e83x4817 : Entry := ⟨((415,830,830),(166,830,-913),(-1162,415,166)),4,3,0⟩
/-- Rotation entry 4818 in the panel certificates modulo 83. -/
noncomputable def e83x4818 : Entry := ⟨((-415,-830,-830),(1162,-415,-166),(166,830,-913)),4,3,0⟩
/-- Rotation entry 4819 in the panel certificates modulo 83. -/
noncomputable def e83x4819 : Entry := ⟨((630,450,-975),(225,1050,630),(-1050,495,-450)),0,0,5⟩
/-- Rotation entry 4820 in the panel certificates modulo 83. -/
noncomputable def e83x4820 : Entry := ⟨((-450,-630,-975),(495,-1050,450),(1050,225,-630)),0,0,14⟩
/-- Rotation entry 4821 in the panel certificates modulo 83. -/
noncomputable def e83x4821 : Entry := ⟨((-1180,205,340),(-235,-1220,-80),(320,-140,1195)),4,0,15⟩
/-- Rotation entry 4822 in the panel certificates modulo 83. -/
noncomputable def e83x4822 : Entry := ⟨((-620,-1060,-205),(920,-395,-740),(-565,520,-980)),4,0,35⟩
/-- Rotation entry 4823 in the panel certificates modulo 83. -/
noncomputable def e83x4823 : Entry := ⟨((-920,-355,-760),(-835,280,880),(80,-1160,445)),4,0,42⟩
/-- Rotation entry 4824 in the panel certificates modulo 83. -/
noncomputable def e83x4824 : Entry := ⟨((-880,835,280),(445,80,1160),(-760,-920,355)),4,0,45⟩
/-- Rotation entry 4825 in the panel certificates modulo 83. -/
noncomputable def e83x4825 : Entry := ⟨((-1085,320,-520),(-320,605,1040),(520,1040,-445)),4,0,63⟩
/-- Rotation entry 4826 in the panel certificates modulo 83. -/
noncomputable def e83x4826 : Entry := ⟨((380,-245,-1160),(-115,-1220,220),(-1180,40,-395)),4,0,65⟩
/-- Rotation entry 4827 in the panel certificates modulo 83. -/
noncomputable def e83x4827 : Entry := ⟨((-1110,-513,-234),(495,-1134,138),(270,-30,-1215)),0,5,3⟩
/-- Rotation entry 4828 in the panel certificates modulo 83. -/
noncomputable def e83x4828 : Entry := ⟨((-975,-234,738),(630,450,975),(-450,1137,-234)),0,5,6⟩
/-- Rotation entry 4829 in the panel certificates modulo 83. -/
noncomputable def e83x4829 : Entry := ⟨((-495,450,-1050),(1110,-81,-558),(-270,-1158,-369)),0,5,16⟩
/-- Rotation entry 4830 in the panel certificates modulo 83. -/
noncomputable def e83x4830 : Entry := ⟨((-810,-186,927),(-30,-1215,-270),(-945,198,-786)),0,5,33⟩
/-- Rotation entry 4831 in the panel certificates modulo 83. -/
noncomputable def e83x4831 : Entry := ⟨((-630,705,-810),(975,-18,-774),(450,1026,543)),0,5,50⟩
/-- Rotation entry 4832 in the panel certificates modulo 83. -/
noncomputable def e83x4832 : Entry := ⟨((-225,462,-1134),(630,-945,-510),(1050,666,63)),0,5,59⟩
/-- Rotation entry 4833 in the panel certificates modulo 83. -/
noncomputable def e83x4833 : Entry := ⟨((-605,-880,-640),(1040,-683,-44),(320,556,-1067)),4,5,30⟩
/-- Rotation entry 4834 in the panel certificates modulo 83. -/
noncomputable def e83x4834 : Entry := ⟨((-920,821,-172),(-835,-872,304),(80,340,1195)),4,5,44⟩
/-- Rotation entry 4835 in the panel certificates modulo 83. -/
noncomputable def e83x4835 : Entry := ⟨((830,415,-830),(-415,1162,166),(-830,-166,-913)),4,5,0⟩
/-- Rotation entry 4836 in the panel certificates modulo 83. -/
noncomputable def e83x4836 : Entry := ⟨((395,-740,-920),(-520,-980,565),(-1060,205,-620)),4,0,2⟩
/-- Rotation entry 4837 in the panel certificates modulo 83. -/
noncomputable def e83x4837 : Entry := ⟨((-1195,-320,-140),(-340,1180,205),(-80,-235,1220)),4,0,6⟩
/-- Rotation entry 4838 in the panel certificates modulo 83. -/
noncomputable def e83x4838 : Entry := ⟨((-395,-40,-1180),(220,1220,-115),(-1160,245,380)),4,0,66⟩
/-- Rotation entry 4839 in the panel certificates modulo 83. -/
noncomputable def e83x4839 : Entry := ⟨((495,-450,-1050),(570,1089,-198),(-990,402,-639)),0,5,15⟩
/-- Rotation entry 4840 in the panel certificates modulo 83. -/
noncomputable def e83x4840 : Entry := ⟨((-1050,657,126),(225,126,1218),(630,1050,-225)),0,5,24⟩
/-- Rotation entry 4841 in the panel certificates modulo 83. -/
noncomputable def e83x4841 : Entry := ⟨((225,1218,-126),(630,-225,-1050),(-1050,126,-657)),0,5,28⟩
/-- Rotation entry 4842 in the panel certificates modulo 83. -/
noncomputable def e83x4842 : Entry := ⟨((-270,-1185,270),(705,-378,-954),(-990,54,-753)),0,5,30⟩
/-- Rotation entry 4843 in the panel certificates modulo 83. -/
noncomputable def e83x4843 : Entry := ⟨((-450,1089,402),(495,570,-990),(-1050,-198,-639)),0,5,62⟩
/-- Rotation entry 4844 in the panel certificates modulo 83. -/
noncomputable def e83x4844 : Entry := ⟨((-80,-340,-1195),(920,-821,172),(835,872,-304)),4,5,44⟩
/-- Rotation entry 4845 in the panel certificates modulo 83. -/
noncomputable def e83x4845 : Entry := ⟨((-990,495,570),(270,1110,-495),(705,270,990)),0,0,76⟩
/-- Rotation entry 4846 in the panel certificates modulo 83. -/
noncomputable def e83x4846 : Entry := ⟨((-755,700,700),(700,1000,-245),(700,-245,1000)),1,0,1⟩
/-- Rotation entry 4847 in the panel certificates modulo 83. -/
noncomputable def e83x4847 : Entry := ⟨((-1060,395,-520),(620,920,-565),(-205,740,980)),1,0,9⟩
/-- Rotation entry 4848 in the panel certificates modulo 83. -/
noncomputable def e83x4848 : Entry := ⟨((-1165,-220,380),(-220,-640,-1045),(380,-1045,560)),1,0,13⟩
/-- Rotation entry 4849 in the panel certificates modulo 83. -/
noncomputable def e83x4849 : Entry := ⟨((-520,-1060,395),(565,-620,-920),(-980,205,-740)),1,0,14⟩
/-- Rotation entry 4850 in the panel certificates modulo 83. -/
noncomputable def e83x4850 : Entry := ⟨((-920,355,760),(835,280,880),(-80,-1160,445)),1,0,47⟩
/-- Rotation entry 4851 in the panel certificates modulo 83. -/
noncomputable def e83x4851 : Entry := ⟨((-875,-380,-800),(-100,-1075,620),(-880,500,725)),1,0,52⟩
/-- Rotation entry 4852 in the panel certificates modulo 83. -/
noncomputable def e83x4852 : Entry := ⟨((-1045,-560,-380),(-220,-380,1165),(640,-1045,-220)),4,0,10⟩
/-- Rotation entry 4853 in the panel certificates modulo 83. -/
noncomputable def e83x4853 : Entry := ⟨((-1160,80,-445),(355,920,-760),(280,-835,-880)),4,0,37⟩
/-- Rotation entry 4854 in the panel certificates modulo 83. -/
noncomputable def e83x4854 : Entry := ⟨((100,620,-1075),(875,-800,-380),(-880,-725,-500)),4,0,47⟩
/-- Rotation entry 4855 in the panel certificates modulo 83. -/
noncomputable def e83x4855 : Entry := ⟨((-835,880,280),(80,445,-1160),(920,760,355)),4,0,52⟩
/-- Rotation entry 4856 in the panel certificates modulo 83. -/
noncomputable def e83x4856 : Entry := ⟨((-927,-810,186),(786,-945,-198),(270,-30,1215)),0,3,4⟩
/-- Rotation entry 4857 in the panel certificates modulo 83. -/
noncomputable def e83x4857 : Entry := ⟨((-462,945,666),(1134,510,63),(225,-630,1050)),0,3,9⟩
/-- Rotation entry 4858 in the panel certificates modulo 83. -/
noncomputable def e83x4858 : Entry := ⟨((-975,630,450),(-18,705,-1026),(774,810,543)),0,3,21⟩
/-- Rotation entry 4859 in the panel certificates modulo 83. -/
noncomputable def e83x4859 : Entry := ⟨((-450,495,1050),(-402,990,-639),(-1089,-570,-198)),0,3,24⟩
/-- Rotation entry 4860 in the panel certificates modulo 83. -/
noncomputable def e83x4860 : Entry := ⟨((-1215,270,-30),(-138,-495,1134),(-234,-1110,-513)),0,3,30⟩
/-- Rotation entry 4861 in the panel certificates modulo 83. -/
noncomputable def e83x4861 : Entry := ⟨((-810,945,30),(942,810,-81),(81,30,1242)),0,3,38⟩
/-- Rotation entry 4862 in the panel certificates modulo 83. -/
noncomputable def e83x4862 : Entry := ⟨((-270,705,-990),(591,-810,-738),(-1062,-630,-159)),0,3,63⟩
/-- Rotation entry 4863 in the panel certificates modulo 83. -/
noncomputable def e83x4863 : Entry := ⟨((-495,138,1134),(270,1215,-30),(-1110,234,-513)),0,5,4⟩
/-- Rotation entry 4864 in the panel certificates modulo 83. -/
noncomputable def e83x4864 : Entry := ⟨((-705,-630,810),(270,-1062,-591),(-990,159,-738)),0,5,38⟩
/-- Rotation entry 4865 in the panel certificates modulo 83. -/
noncomputable def e83x4865 : Entry := ⟨((-1220,-235,80),(-140,320,-1195),(205,-1180,-340)),4,0,24⟩
/-- Rotation entry 4866 in the panel certificates modulo 83. -/
noncomputable def e83x4866 : Entry := ⟨((-639,1050,-198),(402,450,1089),(990,495,-570)),0,3,74⟩
/-- Rotation entry 4867 in the panel certificates modulo 83. -/
noncomputable def e83x4867 : Entry := ⟨((-880,-445,-760),(-835,80,920),(-280,1160,-355)),1,0,16⟩
/-- Rotation entry 4868 in the panel certificates modulo 83. -/
noncomputable def e83x4868 : Entry := ⟨((-513,-1110,234),(-30,270,1215),(-1134,495,-138)),0,3,35⟩
/-- Rotation entry 4869 in the panel certificates modulo 83. -/
noncomputable def e83x4869 : Entry := ⟨((-810,-945,30),(81,-30,1242),(942,-810,-81)),0,3,57⟩
/-- Rotation entry 4870 in the panel certificates modulo 83. -/
noncomputable def e83x4870 : Entry := ⟨((-705,-378,-954),(990,54,-753),(270,-1185,270)),0,5,35⟩
/-- Rotation entry 4871 in the panel certificates modulo 83. -/
noncomputable def e83x4871 : Entry := ⟨((-166,-415,-1162),(913,-830,166),(830,830,-415)),1,3,0⟩
/-- Rotation entry 4872 in the panel certificates modulo 83. -/
noncomputable def e83x4872 : Entry := ⟨((520,565,-980),(395,920,740),(-1060,620,-205)),1,0,2⟩
/-- Rotation entry 4873 in the panel certificates modulo 83. -/
noncomputable def e83x4873 : Entry := ⟨((-1165,-172,404),(-220,1220,-115),(380,179,1172)),1,5,63⟩
/-- Rotation entry 4874 in the panel certificates modulo 83. -/
noncomputable def e83x4874 : Entry := ⟨((-280,-880,-835),(1160,-445,80),(355,760,-920)),1,0,57⟩
/-- Rotation entry 4875 in the panel certificates modulo 83. -/
noncomputable def e83x4875 : Entry := ⟨((-875,784,412),(880,835,280),(100,-488,1141)),1,5,44⟩
/-- Rotation entry 4876 in the panel certificates modulo 83. -/
noncomputable def e83x4876 : Entry := ⟨((30,-1242,-81),(810,81,-942),(-945,30,-810)),0,5,44⟩
/-- Rotation entry 4877 in the panel certificates modulo 83. -/
noncomputable def e83x4877 : Entry := ⟨((-220,-640,-1045),(-1165,-220,380),(-380,1045,-560)),1,0,13⟩
/-- Rotation entry 4878 in the panel certificates modulo 83. -/
noncomputable def e83x4878 : Entry := ⟨((-1060,-620,205),(395,-920,-740),(520,-565,980)),4,0,3⟩
/-- Rotation entry 4879 in the panel certificates modulo 83. -/
noncomputable def e83x4879 : Entry := ⟨((-220,1220,-115),(1165,172,-404),(-380,-179,-1172)),1,5,63⟩
/-- Rotation entry 4880 in the panel certificates modulo 83. -/
noncomputable def e83x4880 : Entry := ⟨((395,1180,40),(-520,136,1123),(-1060,373,-536)),4,5,84⟩
/-- Rotation entry 4881 in the panel certificates modulo 83. -/
noncomputable def e83x4881 : Entry := ⟨((-378,-705,-954),(54,990,-753),(-1185,270,270)),0,2,4⟩
/-- Rotation entry 4882 in the panel certificates modulo 83. -/
noncomputable def e83x4882 : Entry := ⟨((-520,-445,1040),(-676,1040,107),(-907,-520,-676)),1,2,84⟩
/-- Rotation entry 4883 in the panel certificates modulo 83. -/
noncomputable def e83x4883 : Entry := ⟨((-1220,205,-140),(80,-340,-1195),(-235,-1180,320)),1,0,45⟩
/-- Rotation entry 4884 in the panel certificates modulo 83. -/
noncomputable def e83x4884 : Entry := ⟨((-715,980,-280),(280,-140,-1205),(-980,-755,-140)),1,0,76⟩
/-- Rotation entry 4885 in the panel certificates modulo 83. -/
noncomputable def e83x4885 : Entry := ⟨((-80,1160,-445),(920,355,760),(835,-280,-880)),4,0,42⟩
/-- Rotation entry 4886 in the panel certificates modulo 83. -/
noncomputable def e83x4886 : Entry := ⟨((-1185,-270,-270),(54,-990,753),(-378,705,954)),0,3,1⟩
/-- Rotation entry 4887 in the panel certificates modulo 83. -/
noncomputable def e83x4887 : Entry := ⟨((-270,30,-1215),(927,810,-186),(-786,945,198)),0,3,4⟩
/-- Rotation entry 4888 in the panel certificates modulo 83. -/
noncomputable def e83x4888 : Entry := ⟨((-666,945,-462),(-63,510,1134),(1050,630,-225)),0,3,16⟩
/-- Rotation entry 4889 in the panel certificates modulo 83. -/
noncomputable def e83x4889 : Entry := ⟨((-975,-630,-450),(234,450,-1137),(-738,975,234)),0,3,28⟩
/-- Rotation entry 4890 in the panel certificates modulo 83. -/
noncomputable def e83x4890 : Entry := ⟨((-705,18,-1026),(810,774,-543),(630,-975,-450)),0,5,8⟩
/-- Rotation entry 4891 in the panel certificates modulo 83. -/
noncomputable def e83x4891 : Entry := ⟨((-1215,198,-186),(-270,-786,927),(-30,-945,-810)),0,5,52⟩
/-- Rotation entry 4892 in the panel certificates modulo 83. -/
noncomputable def e83x4892 : Entry := ⟨((-340,-205,-1180),(1004,620,-397),(653,-1060,-4)),1,3,8⟩
/-- Rotation entry 4893 in the panel certificates modulo 83. -/
noncomputable def e83x4893 : Entry := ⟨((-1160,280,355),(308,1205,56),(-331,140,-1192)),1,3,24⟩
/-- Rotation entry 4894 in the panel certificates modulo 83. -/
noncomputable def e83x4894 : Entry := ⟨((-488,-100,-1141),(835,-880,-280),(784,875,-412)),4,3,52⟩
/-- Rotation entry 4895 in the panel certificates modulo 83. -/
noncomputable def e83x4895 : Entry := ⟨((-1220,-220,-115),(179,-380,-1172),(-172,1165,-404)),4,3,76⟩
/-- Rotation entry 4896 in the panel certificates modulo 83. -/
noncomputable def e83x4896 : Entry := ⟨((-235,1024,-668),(1180,368,149),(320,-605,-1040)),4,5,63⟩
/-- Rotation entry 4897 in the panel certificates modulo 83. -/
noncomputable def e83x4897 : Entry := ⟨((-1195,-224,268),(140,568,1099),(320,-1085,520)),4,5,74⟩
/-- Rotation entry 4898 in the panel certificates modulo 83. -/
noncomputable def e83x4898 : Entry := ⟨((-830,830,-415),(-166,415,1162),(-913,-830,166)),4,2,0⟩
/-- Rotation entry 4899 in the panel certificates modulo 83. -/
noncomputable def e83x4899 : Entry := ⟨((-225,1218,-126),(-1050,-126,657),(-630,-225,-1050)),0,5,21⟩
/-- Rotation entry 4900 in the panel certificates modulo 83. -/
noncomputable def e83x4900 : Entry := ⟨((-323,-560,-1064),(-1064,-380,523),(-560,1045,-380)),1,2,21⟩
/-- Rotation entry 4901 in the panel certificates modulo 83. -/
noncomputable def e83x4901 : Entry := ⟨((-445,-880,-760),(976,-725,268),(-632,-500,949)),1,2,24⟩
/-- Rotation entry 4902 in the panel certificates modulo 83. -/
noncomputable def e83x4902 : Entry := ⟨((-1141,-100,488),(412,-875,784),(-280,-880,-835)),1,3,57⟩
/-- Rotation entry 4903 in the panel certificates modulo 83. -/
noncomputable def e83x4903 : Entry := ⟨((830,830,415),(415,-830,830),(-830,415,830)),2,0,0⟩
/-- Rotation entry 4904 in the panel certificates modulo 83. -/
noncomputable def e83x4904 : Entry := ⟨((415,830,830),(830,-830,415),(-830,-415,830)),4,0,0⟩
/-- Rotation entry 4905 in the panel certificates modulo 83. -/
noncomputable def e83x4905 : Entry := ⟨((270,1185,270),(-1215,270,30),(30,270,-1215)),0,0,29⟩
/-- Rotation entry 4906 in the panel certificates modulo 83. -/
noncomputable def e83x4906 : Entry := ⟨((-270,-270,1185),(30,-1215,-270),(-1215,30,-270)),0,0,32⟩
/-- Rotation entry 4907 in the panel certificates modulo 83. -/
noncomputable def e83x4907 : Entry := ⟨((1215,270,30),(30,-270,1215),(-270,1185,270)),0,0,36⟩
/-- Rotation entry 4908 in the panel certificates modulo 83. -/
noncomputable def e83x4908 : Entry := ⟨((810,630,705),(945,-510,-630),(30,-945,810)),0,0,43⟩
/-- Rotation entry 4909 in the panel certificates modulo 83. -/
noncomputable def e83x4909 : Entry := ⟨((-705,630,810),(-630,510,-945),(810,945,-30)),0,0,57⟩
/-- Rotation entry 4910 in the panel certificates modulo 83. -/
noncomputable def e83x4910 : Entry := ⟨((705,810,-630),(810,30,945),(-630,945,510)),0,0,59⟩
/-- Rotation entry 4911 in the panel certificates modulo 83. -/
noncomputable def e83x4911 : Entry := ⟨((495,990,570),(270,-705,990),(-1110,270,495)),0,0,63⟩
/-- Rotation entry 4912 in the panel certificates modulo 83. -/
noncomputable def e83x4912 : Entry := ⟨((990,705,-270),(495,-270,1110),(-570,990,495)),0,0,65⟩
/-- Rotation entry 4913 in the panel certificates modulo 83. -/
noncomputable def e83x4913 : Entry := ⟨((1110,270,495),(-270,-705,990),(-495,990,570)),0,0,66⟩
/-- Rotation entry 4914 in the panel certificates modulo 83. -/
noncomputable def e83x4914 : Entry := ⟨((570,495,990),(495,-1110,270),(-990,-270,705)),0,0,69⟩
/-- Rotation entry 4915 in the panel certificates modulo 83. -/
noncomputable def e83x4915 : Entry := ⟨((990,705,270),(570,-990,495),(-495,270,1110)),0,0,71⟩
/-- Rotation entry 4916 in the panel certificates modulo 83. -/
noncomputable def e83x4916 : Entry := ⟨((-270,1110,495),(-705,270,-990),(990,495,-570)),0,0,74⟩
/-- Rotation entry 4917 in the panel certificates modulo 83. -/
noncomputable def e83x4917 : Entry := ⟨((-990,570,495),(-705,-990,-270),(-270,495,-1110)),0,0,78⟩
/-- Rotation entry 4918 in the panel certificates modulo 83. -/
noncomputable def e83x4918 : Entry := ⟨((270,1110,495),(990,-495,570),(-705,-270,990)),0,0,79⟩
/-- Rotation entry 4919 in the panel certificates modulo 83. -/
noncomputable def e83x4919 : Entry := ⟨((-270,495,1110),(990,-570,495),(-705,-990,270)),0,0,80⟩
/-- Rotation entry 4920 in the panel certificates modulo 83. -/
noncomputable def e83x4920 : Entry := ⟨((495,570,990),(1110,-495,-270),(-270,-990,705)),0,0,81⟩
/-- Rotation entry 4921 in the panel certificates modulo 83. -/
noncomputable def e83x4921 : Entry := ⟨((-1060,-205,620),(-520,980,-565),(395,740,920)),1,0,3⟩
/-- Rotation entry 4922 in the panel certificates modulo 83. -/
noncomputable def e83x4922 : Entry := ⟨((205,-620,1060),(980,-565,-520),(740,920,395)),1,0,34⟩
/-- Rotation entry 4923 in the panel certificates modulo 83. -/
noncomputable def e83x4923 : Entry := ⟨((-880,725,500),(-875,-800,-380),(-100,620,-1075)),1,0,42⟩
/-- Rotation entry 4924 in the panel certificates modulo 83. -/
noncomputable def e83x4924 : Entry := ⟨((835,280,880),(-920,355,760),(80,1160,-445)),1,0,47⟩
/-- Rotation entry 4925 in the panel certificates modulo 83. -/
noncomputable def e83x4925 : Entry := ⟨((-205,140,1220),(-1180,320,-235),(-340,-1195,80)),1,0,49⟩
/-- Rotation entry 4926 in the panel certificates modulo 83. -/
noncomputable def e83x4926 : Entry := ⟨((-980,715,280),(-140,280,-1205),(-755,-980,-140)),1,0,83⟩
/-- Rotation entry 4927 in the panel certificates modulo 83. -/
noncomputable def e83x4927 : Entry := ⟨((30,945,810),(-270,-786,927),(1215,-198,186)),0,5,52⟩
/-- Rotation entry 4928 in the panel certificates modulo 83. -/
noncomputable def e83x4928 : Entry := ⟨((-270,-495,1110),(-990,-570,-495),(-705,990,270)),0,0,75⟩
/-- Rotation entry 4929 in the panel certificates modulo 83. -/
noncomputable def e83x4929 : Entry := ⟨((445,880,760),(1160,-280,-355),(-80,835,-920)),1,0,24⟩
/-- Rotation entry 4930 in the panel certificates modulo 83. -/
noncomputable def e83x4930 : Entry := ⟨((-320,235,1180),(-140,-1220,205),(1195,-80,340)),1,0,38⟩
/-- Rotation entry 4931 in the panel certificates modulo 83. -/
noncomputable def e83x4931 : Entry := ⟨((340,1195,-80),(205,-140,-1220),(1180,-320,235)),1,0,49⟩
/-- Rotation entry 4932 in the panel certificates modulo 83. -/
noncomputable def e83x4932 : Entry := ⟨((1060,395,520),(205,740,-980),(-620,920,565)),3,0,7⟩
/-- Rotation entry 4933 in the panel certificates modulo 83. -/
noncomputable def e83x4933 : Entry := ⟨((380,1165,-220),(-1045,220,-640),(560,-380,-1045)),3,0,25⟩
/-- Rotation entry 4934 in the panel certificates modulo 83. -/
noncomputable def e83x4934 : Entry := ⟨((-340,1195,80),(1180,320,235),(205,140,-1220)),3,0,42⟩
/-- Rotation entry 4935 in the panel certificates modulo 83. -/
noncomputable def e83x4935 : Entry := ⟨((-380,-115,1180),(-1160,-220,-395),(-245,1220,40)),3,0,47⟩
/-- Rotation entry 4936 in the panel certificates modulo 83. -/
noncomputable def e83x4936 : Entry := ⟨((100,620,1075),(880,725,-500),(875,-800,380)),3,0,49⟩
/-- Rotation entry 4937 in the panel certificates modulo 83. -/
noncomputable def e83x4937 : Entry := ⟨((-80,1160,445),(-835,280,-880),(-920,-355,760)),3,0,56⟩
/-- Rotation entry 4938 in the panel certificates modulo 83. -/
noncomputable def e83x4938 : Entry := ⟨((-395,-40,1180),(-1160,245,-380),(220,1220,115)),3,0,83⟩
/-- Rotation entry 4939 in the panel certificates modulo 83. -/
noncomputable def e83x4939 : Entry := ⟨((-927,810,-186),(-786,-945,-198),(270,30,-1215)),0,2,1⟩
/-- Rotation entry 4940 in the panel certificates modulo 83. -/
noncomputable def e83x4940 : Entry := ⟨((-81,1110,-558),(450,-495,-1050),(1158,270,369)),0,2,24⟩
/-- Rotation entry 4941 in the panel certificates modulo 83. -/
noncomputable def e83x4941 : Entry := ⟨((-1089,570,198),(-450,-495,-1050),(-402,-990,639)),0,2,25⟩
/-- Rotation entry 4942 in the panel certificates modulo 83. -/
noncomputable def e83x4942 : Entry := ⟨((1158,-270,369),(-450,-495,1050),(81,1110,558)),0,2,26⟩
/-- Rotation entry 4943 in the panel certificates modulo 83. -/
noncomputable def e83x4943 : Entry := ⟨((234,1110,-513),(1215,-270,-30),(138,495,1134)),0,2,29⟩
/-- Rotation entry 4944 in the panel certificates modulo 83. -/
noncomputable def e83x4944 : Entry := ⟨((-1215,-30,-270),(-186,-810,927),(-198,945,786)),0,2,34⟩
/-- Rotation entry 4945 in the panel certificates modulo 83. -/
noncomputable def e83x4945 : Entry := ⟨((1134,225,462),(63,1050,-666),(-510,630,945)),0,2,50⟩
/-- Rotation entry 4946 in the panel certificates modulo 83. -/
noncomputable def e83x4946 : Entry := ⟨((-543,450,1026),(-810,630,-705),(-774,-975,18)),0,2,52⟩
/-- Rotation entry 4947 in the panel certificates modulo 83. -/
noncomputable def e83x4947 : Entry := ⟨((-159,990,738),(-1062,270,-591),(630,705,-810)),0,2,55⟩
/-- Rotation entry 4948 in the panel certificates modulo 83. -/
noncomputable def e83x4948 : Entry := ⟨((942,810,81),(810,-945,30),(-81,-30,1242)),0,2,60⟩
/-- Rotation entry 4949 in the panel certificates modulo 83. -/
noncomputable def e83x4949 : Entry := ⟨((882,495,726),(726,-990,-207),(-495,-570,990)),0,2,62⟩
/-- Rotation entry 4950 in the panel certificates modulo 83. -/
noncomputable def e83x4950 : Entry := ⟨((-270,705,990),(-1062,-630,159),(-591,810,-738)),0,2,82⟩
/-- Rotation entry 4951 in the panel certificates modulo 83. -/
noncomputable def e83x4951 : Entry := ⟨((270,1215,-30),(1110,-234,513),(-495,138,1134)),0,5,4⟩
/-- Rotation entry 4952 in the panel certificates modulo 83. -/
noncomputable def e83x4952 : Entry := ⟨((-225,126,1218),(1050,657,126),(-630,1050,-225)),0,5,25⟩
/-- Rotation entry 4953 in the panel certificates modulo 83. -/
noncomputable def e83x4953 : Entry := ⟨((-705,954,-378),(270,-270,-1185),(990,753,54)),0,5,34⟩
/-- Rotation entry 4954 in the panel certificates modulo 83. -/
noncomputable def e83x4954 : Entry := ⟨((-570,-495,990),(-990,726,-207),(495,882,726)),0,5,68⟩
/-- Rotation entry 4955 in the panel certificates modulo 83. -/
noncomputable def e83x4955 : Entry := ⟨((-880,605,-640),(556,-320,-1067),(683,1040,44)),1,2,4⟩
/-- Rotation entry 4956 in the panel certificates modulo 83. -/
noncomputable def e83x4956 : Entry := ⟨((35,1232,176),(880,-149,868),(880,100,-875)),1,5,82⟩
/-- Rotation entry 4957 in the panel certificates modulo 83. -/
noncomputable def e83x4957 : Entry := ⟨((-1052,395,-536),(661,740,-752),(-80,920,835)),3,2,21⟩
/-- Rotation entry 4958 in the panel certificates modulo 83. -/
noncomputable def e83x4958 : Entry := ⟨((875,880,-100),(784,-835,-488),(412,-280,1141)),3,2,68⟩
/-- Rotation entry 4959 in the panel certificates modulo 83. -/
noncomputable def e83x4959 : Entry := ⟨((-495,450,1050),(1050,630,225),(450,-975,630)),0,0,15⟩
/-- Rotation entry 4960 in the panel certificates modulo 83. -/
noncomputable def e83x4960 : Entry := ⟨((-1050,225,-630),(495,1050,-450),(-450,630,975)),0,0,19⟩
/-- Rotation entry 4961 in the panel certificates modulo 83. -/
noncomputable def e83x4961 : Entry := ⟨((-280,980,-715),(1205,140,-280),(-140,-755,-980)),1,0,68⟩
/-- Rotation entry 4962 in the panel certificates modulo 83. -/
noncomputable def e83x4962 : Entry := ⟨((880,725,-500),(-100,-620,-1075),(-875,800,-380)),3,0,49⟩
/-- Rotation entry 4963 in the panel certificates modulo 83. -/
noncomputable def e83x4963 : Entry := ⟨((245,40,1220),(380,1180,-115),(-1160,395,220)),3,0,52⟩
/-- Rotation entry 4964 in the panel certificates modulo 83. -/
noncomputable def e83x4964 : Entry := ⟨((738,975,234),(234,-450,1137),(975,-630,-450)),0,2,21⟩
/-- Rotation entry 4965 in the panel certificates modulo 83. -/
noncomputable def e83x4965 : Entry := ⟨((-415,-830,830),(-1162,166,-415),(-166,913,830)),3,4,0⟩
/-- Rotation entry 4966 in the panel certificates modulo 83. -/
noncomputable def e83x4966 : Entry := ⟨((80,445,1160),(835,-880,280),(920,760,-355)),3,0,46⟩
/-- Rotation entry 4967 in the panel certificates modulo 83. -/
noncomputable def e83x4967 : Entry := ⟨((30,945,-810),(1242,30,81),(-81,810,942)),0,2,46⟩
/-- Rotation entry 4968 in the panel certificates modulo 83. -/
noncomputable def e83x4968 : Entry := ⟨((1185,270,270),(-54,-753,990),(-378,954,705)),0,4,1⟩
/-- Rotation entry 4969 in the panel certificates modulo 83. -/
noncomputable def e83x4969 : Entry := ⟨((234,513,-1110),(1215,30,270),(-138,1134,495)),0,4,34⟩
/-- Rotation entry 4970 in the panel certificates modulo 83. -/
noncomputable def e83x4970 : Entry := ⟨((-810,630,705),(-738,159,-990),(591,1062,-270)),0,4,46⟩
/-- Rotation entry 4971 in the panel certificates modulo 83. -/
noncomputable def e83x4971 : Entry := ⟨((591,1062,270),(738,-159,-990),(810,-630,705)),0,4,52⟩
/-- Rotation entry 4972 in the panel certificates modulo 83. -/
noncomputable def e83x4972 : Entry := ⟨((495,990,-570),(-726,-207,-990),(-882,726,495)),0,4,82⟩
/-- Rotation entry 4973 in the panel certificates modulo 83. -/
noncomputable def e83x4973 : Entry := ⟨((80,1220,-235),(-1195,140,320),(340,205,1180)),1,0,8⟩
/-- Rotation entry 4974 in the panel certificates modulo 83. -/
noncomputable def e83x4974 : Entry := ⟨((-520,980,-565),(-1060,-205,620),(-395,-740,-920)),1,0,3⟩
/-- Rotation entry 4975 in the panel certificates modulo 83. -/
noncomputable def e83x4975 : Entry := ⟨((760,880,445),(355,280,-1160),(920,-835,80)),1,0,12⟩
/-- Rotation entry 4976 in the panel certificates modulo 83. -/
noncomputable def e83x4976 : Entry := ⟨((-340,80,-1195),(-1180,-235,320),(-205,1220,140)),1,0,46⟩
/-- Rotation entry 4977 in the panel certificates modulo 83. -/
noncomputable def e83x4977 : Entry := ⟨((-1180,-40,395),(115,-1220,220),(380,245,1160)),1,0,64⟩
/-- Rotation entry 4978 in the panel certificates modulo 83. -/
noncomputable def e83x4978 : Entry := ⟨((755,700,-700),(700,-1000,-245),(700,245,1000)),3,0,3⟩
/-- Rotation entry 4979 in the panel certificates modulo 83. -/
noncomputable def e83x4979 : Entry := ⟨((205,980,-740),(-620,-565,-920),(1060,-520,-395)),3,0,12⟩
/-- Rotation entry 4980 in the panel certificates modulo 83. -/
noncomputable def e83x4980 : Entry := ⟨((380,1180,-115),(245,40,1220),(1160,-395,-220)),3,0,52⟩
/-- Rotation entry 4981 in the panel certificates modulo 83. -/
noncomputable def e83x4981 : Entry := ⟨((-280,715,980),(-1205,-280,-140),(-140,980,-755)),3,0,64⟩
/-- Rotation entry 4982 in the panel certificates modulo 83. -/
noncomputable def e83x4982 : Entry := ⟨((100,875,880),(1075,380,-500),(620,-800,725)),3,0,75⟩
/-- Rotation entry 4983 in the panel certificates modulo 83. -/
noncomputable def e83x4983 : Entry := ⟨((54,990,-753),(-378,-705,-954),(1185,-270,-270)),0,2,4⟩
/-- Rotation entry 4984 in the panel certificates modulo 83. -/
noncomputable def e83x4984 : Entry := ⟨((126,225,1218),(657,-1050,126),(-1050,-630,225)),0,2,16⟩
/-- Rotation entry 4985 in the panel certificates modulo 83. -/
noncomputable def e83x4985 : Entry := ⟨((-510,630,945),(-63,-1050,666),(-1134,-225,-462)),0,2,50⟩
/-- Rotation entry 4986 in the panel certificates modulo 83. -/
noncomputable def e83x4986 : Entry := ⟨((-810,630,-705),(-543,450,1026),(774,975,-18)),0,2,52⟩
/-- Rotation entry 4987 in the panel certificates modulo 83. -/
noncomputable def e83x4987 : Entry := ⟨((54,1185,-378),(-753,-270,-954),(990,-270,-705)),0,2,61⟩
/-- Rotation entry 4988 in the panel certificates modulo 83. -/
noncomputable def e83x4988 : Entry := ⟨((-1110,81,558),(-495,450,-1050),(270,1158,369)),0,5,16⟩
/-- Rotation entry 4989 in the panel certificates modulo 83. -/
noncomputable def e83x4989 : Entry := ⟨((-1050,63,-666),(630,510,-945),(-225,1134,462)),0,5,60⟩
/-- Rotation entry 4990 in the panel certificates modulo 83. -/
noncomputable def e83x4990 : Entry := ⟨((-570,495,-990),(990,726,-207),(-495,882,726)),0,5,61⟩
/-- Rotation entry 4991 in the panel certificates modulo 83. -/
noncomputable def e83x4991 : Entry := ⟨((-270,705,990),(1185,378,54),(-270,954,-753)),0,5,82⟩
/-- Rotation entry 4992 in the panel certificates modulo 83. -/
noncomputable def e83x4992 : Entry := ⟨((570,495,-990),(1089,-450,402),(198,1050,639)),0,2,68⟩
/-- Rotation entry 4993 in the panel certificates modulo 83. -/
noncomputable def e83x4993 : Entry := ⟨((-1045,220,-640),(380,1165,-220),(-560,380,1045)),3,0,25⟩
/-- Rotation entry 4994 in the panel certificates modulo 83. -/
noncomputable def e83x4994 : Entry := ⟨((-234,1137,450),(738,-234,975),(-975,-450,630)),0,4,25⟩
/-- Rotation entry 4995 in the panel certificates modulo 83. -/
noncomputable def e83x4995 : Entry := ⟨((186,927,-810),(1215,-270,-30),(-198,-786,-945)),0,4,29⟩
/-- Rotation entry 4996 in the panel certificates modulo 83. -/
noncomputable def e83x4996 : Entry := ⟨((-975,18,774),(-450,-1026,-543),(630,-705,810)),0,5,50⟩
/-- Rotation entry 4997 in the panel certificates modulo 83. -/
noncomputable def e83x4997 : Entry := ⟨((-980,404,-653),(-755,-700,700),(-140,947,796)),3,5,3⟩
/-- Rotation entry 4998 in the panel certificates modulo 83. -/
noncomputable def e83x4998 : Entry := ⟨((225,630,-1050),(-462,-945,-666),(-1134,510,63)),0,2,8⟩
/-- Rotation entry 4999 in the panel certificates modulo 83. -/
noncomputable def e83x4999 : Entry := ⟨((138,495,1134),(234,1110,-513),(-1215,270,30)),0,2,29⟩
/-- Rotation entry 5000 in the panel certificates modulo 83. -/
noncomputable def e83x5000 : Entry := ⟨((-639,402,990),(198,-1089,570),(1050,450,495)),0,4,8⟩
/-- Rotation entry 5001 in the panel certificates modulo 83. -/
noncomputable def e83x5001 : Entry := ⟨((-630,975,450),(-810,-774,543),(-705,18,-1026)),0,5,8⟩
/-- Rotation entry 5002 in the panel certificates modulo 83. -/
noncomputable def e83x5002 : Entry := ⟨((-1185,-378,-54),(-270,954,-753),(-270,705,990)),0,5,82⟩
/-- Rotation entry 5003 in the panel certificates modulo 83. -/
noncomputable def e83x5003 : Entry := ⟨((-920,-620,565),(-740,205,-980),(-395,1060,520)),1,0,28⟩
/-- Rotation entry 5004 in the panel certificates modulo 83. -/
noncomputable def e83x5004 : Entry := ⟨((205,-340,1180),(-1220,80,235),(140,1195,320)),3,0,28⟩
/-- Rotation entry 5005 in the panel certificates modulo 83. -/
noncomputable def e83x5005 : Entry := ⟨((-810,630,-705),(543,-450,-1026),(774,975,-18)),0,2,52⟩
/-- Rotation entry 5006 in the panel certificates modulo 83. -/
noncomputable def e83x5006 : Entry := ⟨((225,630,-1050),(1134,-510,-63),(462,945,666)),0,2,8⟩
/-- Rotation entry 5007 in the panel certificates modulo 83. -/
noncomputable def e83x5007 : Entry := ⟨((880,35,880),(-875,176,868),(100,1232,-149)),3,5,29⟩
/-- Rotation entry 5008 in the panel certificates modulo 83. -/
noncomputable def e83x5008 : Entry := ⟨((-225,630,1050),(1134,510,-63),(462,-945,666)),0,2,10⟩
/-- Rotation entry 5009 in the panel certificates modulo 83. -/
noncomputable def e83x5009 : Entry := ⟨((-445,1160,80),(-880,-280,-835),(-760,-355,920)),1,0,50⟩
/-- Rotation entry 5010 in the panel certificates modulo 83. -/
noncomputable def e83x5010 : Entry := ⟨((-1160,-355,280),(80,-920,-835),(-445,760,-880)),3,0,21⟩
/-- Rotation entry 5011 in the panel certificates modulo 83. -/
noncomputable def e83x5011 : Entry := ⟨((-1180,-395,-40),(-115,220,1220),(-380,1160,-245)),3,0,61⟩
/-- Rotation entry 5012 in the panel certificates modulo 83. -/
noncomputable def e83x5012 : Entry := ⟨((415,-830,830),(830,830,415),(830,-415,-830)),2,0,0⟩
/-- Rotation entry 5013 in the panel certificates modulo 83. -/
noncomputable def e83x5013 : Entry := ⟨((1162,415,166),(166,-830,913),(415,-830,-830)),1,2,0⟩
/-- Rotation entry 5014 in the panel certificates modulo 83. -/
noncomputable def e83x5014 : Entry := ⟨((1050,-450,-495),(225,-630,1050),(630,975,450)),0,0,9⟩
/-- Rotation entry 5015 in the panel certificates modulo 83. -/
noncomputable def e83x5015 : Entry := ⟨((630,-225,-1050),(975,630,450),(-450,1050,-495)),0,0,28⟩
/-- Rotation entry 5016 in the panel certificates modulo 83. -/
noncomputable def e83x5016 : Entry := ⟨((945,-510,-630),(810,630,705),(-30,945,-810)),0,0,43⟩
/-- Rotation entry 5017 in the panel certificates modulo 83. -/
noncomputable def e83x5017 : Entry := ⟨((570,-990,495),(990,705,270),(495,-270,-1110)),0,0,71⟩
/-- Rotation entry 5018 in the panel certificates modulo 83. -/
noncomputable def e83x5018 : Entry := ⟨((990,-570,495),(-270,495,1110),(705,990,-270)),0,0,80⟩
/-- Rotation entry 5019 in the panel certificates modulo 83. -/
noncomputable def e83x5019 : Entry := ⟨((1110,-495,-270),(495,570,990),(270,990,-705)),0,0,81⟩
/-- Rotation entry 5020 in the panel certificates modulo 83. -/
noncomputable def e83x5020 : Entry := ⟨((1195,320,-140),(-340,1180,-205),(-80,-235,-1220)),3,0,5⟩
/-- Rotation entry 5021 in the panel certificates modulo 83. -/
noncomputable def e83x5021 : Entry := ⟨((-920,-835,-80),(-760,880,-445),(355,-280,-1160)),3,0,6⟩
/-- Rotation entry 5022 in the panel certificates modulo 83. -/
noncomputable def e83x5022 : Entry := ⟨((920,-620,-565),(395,1060,-520),(740,205,980)),3,0,22⟩
/-- Rotation entry 5023 in the panel certificates modulo 83. -/
noncomputable def e83x5023 : Entry := ⟨((205,-1180,340),(-1220,-235,-80),(-140,320,1195)),3,0,23⟩
/-- Rotation entry 5024 in the panel certificates modulo 83. -/
noncomputable def e83x5024 : Entry := ⟨((1000,-700,-245),(700,755,700),(-245,-700,1000)),3,0,35⟩
/-- Rotation entry 5025 in the panel certificates modulo 83. -/
noncomputable def e83x5025 : Entry := ⟨((1180,320,235),(205,140,-1220),(340,-1195,-80)),3,0,42⟩
/-- Rotation entry 5026 in the panel certificates modulo 83. -/
noncomputable def e83x5026 : Entry := ⟨((500,-725,-880),(-380,800,-875),(-1075,-620,-100)),3,0,55⟩
/-- Rotation entry 5027 in the panel certificates modulo 83. -/
noncomputable def e83x5027 : Entry := ⟨((140,-980,755),(-1205,-280,-140),(280,-715,-980)),3,0,64⟩
/-- Rotation entry 5028 in the panel certificates modulo 83. -/
noncomputable def e83x5028 : Entry := ⟨((-715,-980,-280),(-980,755,-140),(280,140,-1205)),3,0,74⟩
/-- Rotation entry 5029 in the panel certificates modulo 83. -/
noncomputable def e83x5029 : Entry := ⟨((495,-1050,450),(-1110,-558,-81),(270,-369,-1158)),0,6,14⟩
/-- Rotation entry 5030 in the panel certificates modulo 83. -/
noncomputable def e83x5030 : Entry := ⟨((-225,-1218,-126),(-630,225,-1050),(-1050,126,657)),0,6,27⟩
/-- Rotation entry 5031 in the panel certificates modulo 83. -/
noncomputable def e83x5031 : Entry := ⟨((945,30,810),(-810,81,942),(-30,-1242,81)),0,6,51⟩
/-- Rotation entry 5032 in the panel certificates modulo 83. -/
noncomputable def e83x5032 : Entry := ⟨((945,-510,630),(630,1071,-78),(510,-378,-1071)),0,6,53⟩
/-- Rotation entry 5033 in the panel certificates modulo 83. -/
noncomputable def e83x5033 : Entry := ⟨((945,-630,-510),(510,1071,-378),(630,78,1071)),0,6,56⟩
/-- Rotation entry 5034 in the panel certificates modulo 83. -/
noncomputable def e83x5034 : Entry := ⟨((705,-630,-810),(-990,-159,-738),(-270,-1062,591)),0,6,57⟩
/-- Rotation entry 5035 in the panel certificates modulo 83. -/
noncomputable def e83x5035 : Entry := ⟨((705,-270,-990),(-810,591,-738),(-630,-1062,-159)),0,6,77⟩
/-- Rotation entry 5036 in the panel certificates modulo 83. -/
noncomputable def e83x5036 : Entry := ⟨((-320,-1108,469),(-520,565,980),(1085,-56,608)),3,6,4⟩
/-- Rotation entry 5037 in the panel certificates modulo 83. -/
noncomputable def e83x5037 : Entry := ⟨((205,-844,892),(-1180,115,380),(-340,-908,-781)),3,6,50⟩
/-- Rotation entry 5038 in the panel certificates modulo 83. -/
noncomputable def e83x5038 : Entry := ⟨((830,415,830),(830,166,-913),(415,-1162,166)),3,6,0⟩
/-- Rotation entry 5039 in the panel certificates modulo 83. -/
noncomputable def e83x5039 : Entry := ⟨((-1060,-620,-205),(-395,920,-740),(520,-565,-980)),3,0,4⟩
/-- Rotation entry 5040 in the panel certificates modulo 83. -/
noncomputable def e83x5040 : Entry := ⟨((-80,-235,-1220),(-340,1180,-205),(1195,320,-140)),3,0,5⟩
/-- Rotation entry 5041 in the panel certificates modulo 83. -/
noncomputable def e83x5041 : Entry := ⟨((640,-880,-605),(-605,-880,640),(880,35,880)),3,0,29⟩
/-- Rotation entry 5042 in the panel certificates modulo 83. -/
noncomputable def e83x5042 : Entry := ⟨((835,-880,280),(80,445,1160),(-920,-760,355)),3,0,46⟩
/-- Rotation entry 5043 in the panel certificates modulo 83. -/
noncomputable def e83x5043 : Entry := ⟨((1040,-605,320),(445,1040,520),(520,320,-1085)),3,0,65⟩
/-- Rotation entry 5044 in the panel certificates modulo 83. -/
noncomputable def e83x5044 : Entry := ⟨((320,-1085,-520),(605,-320,1040),(1040,520,-445)),3,0,77⟩
/-- Rotation entry 5045 in the panel certificates modulo 83. -/
noncomputable def e83x5045 : Entry := ⟨((-245,380,-1160),(-1220,-115,220),(40,-1180,-395)),3,0,80⟩
/-- Rotation entry 5046 in the panel certificates modulo 83. -/
noncomputable def e83x5046 : Entry := ⟨((-234,-975,738),(450,630,975),(1137,-450,-234)),0,2,14⟩
/-- Rotation entry 5047 in the panel certificates modulo 83. -/
noncomputable def e83x5047 : Entry := ⟨((450,-495,-1050),(-81,1110,-558),(-1158,-270,-369)),0,2,24⟩
/-- Rotation entry 5048 in the panel certificates modulo 83. -/
noncomputable def e83x5048 : Entry := ⟨((-186,-810,927),(-1215,-30,-270),(198,-945,-786)),0,2,34⟩
/-- Rotation entry 5049 in the panel certificates modulo 83. -/
noncomputable def e83x5049 : Entry := ⟨((-513,-1110,-234),(-1134,495,138),(-30,270,-1215)),0,2,36⟩
/-- Rotation entry 5050 in the panel certificates modulo 83. -/
noncomputable def e83x5050 : Entry := ⟨((462,-225,-1134),(-945,630,-510),(666,1050,63)),0,2,42⟩
/-- Rotation entry 5051 in the panel certificates modulo 83. -/
noncomputable def e83x5051 : Entry := ⟨((-63,-1050,666),(-510,630,945),(1134,225,462)),0,2,50⟩
/-- Rotation entry 5052 in the panel certificates modulo 83. -/
noncomputable def e83x5052 : Entry := ⟨((738,-990,159),(-591,-270,1062),(810,705,630)),0,2,56⟩
/-- Rotation entry 5053 in the panel certificates modulo 83. -/
noncomputable def e83x5053 : Entry := ⟨((-880,-605,-640),(-683,1040,-44),(556,320,-1067)),3,2,2⟩
/-- Rotation entry 5054 in the panel certificates modulo 83. -/
noncomputable def e83x5054 : Entry := ⟨((821,-920,-172),(-872,-835,304),(340,80,1195)),3,2,53⟩
/-- Rotation entry 5055 in the panel certificates modulo 83. -/
noncomputable def e83x5055 : Entry := ⟨((830,-830,415),(415,830,830),(830,415,-830)),4,0,0⟩
/-- Rotation entry 5056 in the panel certificates modulo 83. -/
noncomputable def e83x5056 : Entry := ⟨((-630,-810,705),(945,-30,810),(510,-945,-630)),0,0,44⟩
/-- Rotation entry 5057 in the panel certificates modulo 83. -/
noncomputable def e83x5057 : Entry := ⟨((510,-630,-945),(630,-705,810),(945,810,-30)),0,0,50⟩
/-- Rotation entry 5058 in the panel certificates modulo 83. -/
noncomputable def e83x5058 : Entry := ⟨((-320,-1195,-140),(1180,-340,205),(-235,-80,1220)),3,0,14⟩
/-- Rotation entry 5059 in the panel certificates modulo 83. -/
noncomputable def e83x5059 : Entry := ⟨((-740,395,-920),(-980,-520,565),(205,-1060,-620)),3,0,30⟩
/-- Rotation entry 5060 in the panel certificates modulo 83. -/
noncomputable def e83x5060 : Entry := ⟨((1218,225,-126),(-225,630,-1050),(126,-1050,-657)),0,2,9⟩
/-- Rotation entry 5061 in the panel certificates modulo 83. -/
noncomputable def e83x5061 : Entry := ⟨((657,-1050,126),(126,225,1218),(1050,630,-225)),0,2,16⟩
/-- Rotation entry 5062 in the panel certificates modulo 83. -/
noncomputable def e83x5062 : Entry := ⟨((-450,495,-1050),(1089,570,-198),(402,-990,-639)),0,2,23⟩
/-- Rotation entry 5063 in the panel certificates modulo 83. -/
noncomputable def e83x5063 : Entry := ⟨((-753,-270,-954),(54,1185,-378),(-990,270,705)),0,2,61⟩
/-- Rotation entry 5064 in the panel certificates modulo 83. -/
noncomputable def e83x5064 : Entry := ⟨((1089,-450,402),(570,495,-990),(-198,-1050,-639)),0,2,68⟩
/-- Rotation entry 5065 in the panel certificates modulo 83. -/
noncomputable def e83x5065 : Entry := ⟨((-340,-80,-1195),(-821,920,172),(872,835,-304)),3,2,53⟩
/-- Rotation entry 5066 in the panel certificates modulo 83. -/
noncomputable def e83x5066 : Entry := ⟨((30,-270,1215),(1215,270,30),(270,-1185,-270)),0,0,36⟩
/-- Rotation entry 5067 in the panel certificates modulo 83. -/
noncomputable def e83x5067 : Entry := ⟨((-235,-1220,80),(320,-140,-1195),(-1180,205,-340)),3,0,16⟩
/-- Rotation entry 5068 in the panel certificates modulo 83. -/
noncomputable def e83x5068 : Entry := ⟨((-560,-1045,-380),(-380,-220,1165),(-1045,640,-220)),3,0,27⟩
/-- Rotation entry 5069 in the panel certificates modulo 83. -/
noncomputable def e83x5069 : Entry := ⟨((620,100,-1075),(-800,875,-380),(-725,-880,-500)),3,0,40⟩
/-- Rotation entry 5070 in the panel certificates modulo 83. -/
noncomputable def e83x5070 : Entry := ⟨((80,-1160,-445),(920,355,-760),(-835,280,-880)),3,0,56⟩
/-- Rotation entry 5071 in the panel certificates modulo 83. -/
noncomputable def e83x5071 : Entry := ⟨((495,138,-1134),(-1110,-234,-513),(270,-1215,-30)),0,6,2⟩
/-- Rotation entry 5072 in the panel certificates modulo 83. -/
noncomputable def e83x5072 : Entry := ⟨((630,-975,450),(-705,18,1026),(810,774,543)),0,6,7⟩
/-- Rotation entry 5073 in the panel certificates modulo 83. -/
noncomputable def e83x5073 : Entry := ⟨((-495,-990,570),(450,402,1089),(-1050,639,198)),0,6,82⟩
/-- Rotation entry 5074 in the panel certificates modulo 83. -/
noncomputable def e83x5074 : Entry := ⟨((-220,-1165,380),(-640,-220,-1045),(-1045,380,560)),1,0,5⟩
/-- Rotation entry 5075 in the panel certificates modulo 83. -/
noncomputable def e83x5075 : Entry := ⟨((-1060,-520,395),(-620,565,-920),(205,-980,-740)),1,0,6⟩
/-- Rotation entry 5076 in the panel certificates modulo 83. -/
noncomputable def e83x5076 : Entry := ⟨((140,-1195,320),(1220,80,-235),(205,340,1180)),1,0,22⟩
/-- Rotation entry 5077 in the panel certificates modulo 83. -/
noncomputable def e83x5077 : Entry := ⟨((-1045,-220,-640),(560,380,-1045),(380,-1165,-220)),1,0,23⟩
/-- Rotation entry 5078 in the panel certificates modulo 83. -/
noncomputable def e83x5078 : Entry := ⟨((1160,-355,-280),(80,920,-835),(-445,-760,-880)),1,0,27⟩
/-- Rotation entry 5079 in the panel certificates modulo 83. -/
noncomputable def e83x5079 : Entry := ⟨((395,-1060,-520),(920,620,-565),(740,-205,980)),1,0,28⟩
/-- Rotation entry 5080 in the panel certificates modulo 83. -/
noncomputable def e83x5080 : Entry := ⟨((-875,-800,-380),(-880,725,500),(100,-620,1075)),1,0,42⟩
/-- Rotation entry 5081 in the panel certificates modulo 83. -/
noncomputable def e83x5081 : Entry := ⟨((-380,-875,-800),(-1075,-100,620),(500,-880,725)),1,0,51⟩
/-- Rotation entry 5082 in the panel certificates modulo 83. -/
noncomputable def e83x5082 : Entry := ⟨((138,-495,1134),(1215,270,-30),(234,-1110,-513)),0,2,35⟩
/-- Rotation entry 5083 in the panel certificates modulo 83. -/
noncomputable def e83x5083 : Entry := ⟨((-630,-705,810),(-1062,270,-591),(159,-990,-738)),0,2,55⟩
/-- Rotation entry 5084 in the panel certificates modulo 83. -/
noncomputable def e83x5084 : Entry := ⟨((630,-975,450),(705,-18,-1026),(810,774,543)),0,6,7⟩
/-- Rotation entry 5085 in the panel certificates modulo 83. -/
noncomputable def e83x5085 : Entry := ⟨((495,-450,1050),(990,-402,-639),(-570,-1089,-198)),0,6,16⟩
/-- Rotation entry 5086 in the panel certificates modulo 83. -/
noncomputable def e83x5086 : Entry := ⟨((-810,-927,186),(-945,786,-198),(-30,270,1215)),0,6,35⟩
/-- Rotation entry 5087 in the panel certificates modulo 83. -/
noncomputable def e83x5087 : Entry := ⟨((945,-810,30),(810,942,-81),(30,81,1242)),0,6,55⟩
/-- Rotation entry 5088 in the panel certificates modulo 83. -/
noncomputable def e83x5088 : Entry := ⟨((-640,-220,-1045),(220,1165,-380),(1045,-380,-560)),1,0,5⟩
/-- Rotation entry 5089 in the panel certificates modulo 83. -/
noncomputable def e83x5089 : Entry := ⟨((205,-1220,-140),(-340,80,-1195),(-1180,-235,320)),1,0,46⟩
/-- Rotation entry 5090 in the panel certificates modulo 83. -/
noncomputable def e83x5090 : Entry := ⟨((-800,-875,-380),(-725,880,-500),(-620,100,1075)),1,0,59⟩
/-- Rotation entry 5091 in the panel certificates modulo 83. -/
noncomputable def e83x5091 : Entry := ⟨((980,-715,-280),(-140,280,-1205),(-755,-980,-140)),1,0,83⟩
/-- Rotation entry 5092 in the panel certificates modulo 83. -/
noncomputable def e83x5092 : Entry := ⟨((1160,-80,-445),(355,920,760),(-280,835,-880)),3,0,59⟩
/-- Rotation entry 5093 in the panel certificates modulo 83. -/
noncomputable def e83x5093 : Entry := ⟨((198,-1215,-186),(-786,-270,927),(-945,-30,-810)),0,2,51⟩
/-- Rotation entry 5094 in the panel certificates modulo 83. -/
noncomputable def e83x5094 : Entry := ⟨((-513,30,-1134),(-1110,-270,495),(234,-1215,-138)),0,2,83⟩
/-- Rotation entry 5095 in the panel certificates modulo 83. -/
noncomputable def e83x5095 : Entry := ⟨((-1110,-513,234),(270,-30,1215),(495,-1134,-138)),0,6,4⟩
/-- Rotation entry 5096 in the panel certificates modulo 83. -/
noncomputable def e83x5096 : Entry := ⟨((-630,-975,-450),(450,234,-1137),(975,-738,234)),0,6,9⟩
/-- Rotation entry 5097 in the panel certificates modulo 83. -/
noncomputable def e83x5097 : Entry := ⟨((945,-666,-462),(510,-63,1134),(630,1050,-225)),0,6,24⟩
/-- Rotation entry 5098 in the panel certificates modulo 83. -/
noncomputable def e83x5098 : Entry := ⟨((-270,-1185,-270),(-990,54,753),(705,-378,954)),0,6,29⟩
/-- Rotation entry 5099 in the panel certificates modulo 83. -/
noncomputable def e83x5099 : Entry := ⟨((30,-270,-1215),(810,927,-186),(945,-786,198)),0,6,35⟩
/-- Rotation entry 5100 in the panel certificates modulo 83. -/
noncomputable def e83x5100 : Entry := ⟨((1050,-639,-198),(450,402,1089),(495,990,-570)),0,6,82⟩
/-- Rotation entry 5101 in the panel certificates modulo 83. -/
noncomputable def e83x5101 : Entry := ⟨((784,-875,412),(835,880,280),(-488,100,1141)),1,2,53⟩
/-- Rotation entry 5102 in the panel certificates modulo 83. -/
noncomputable def e83x5102 : Entry := ⟨((1220,-220,-115),(172,1165,-404),(-179,-380,-1172)),1,2,77⟩
/-- Rotation entry 5103 in the panel certificates modulo 83. -/
noncomputable def e83x5103 : Entry := ⟨((280,-1160,355),(1205,308,56),(140,-331,-1192)),1,6,16⟩
/-- Rotation entry 5104 in the panel certificates modulo 83. -/
noncomputable def e83x5104 : Entry := ⟨((-205,-340,-1180),(620,1004,-397),(-1060,653,-4)),1,6,22⟩
/-- Rotation entry 5105 in the panel certificates modulo 83. -/
noncomputable def e83x5105 : Entry := ⟨((1024,-235,-668),(368,1180,149),(-605,320,-1040)),3,2,77⟩
/-- Rotation entry 5106 in the panel certificates modulo 83. -/
noncomputable def e83x5106 : Entry := ⟨((1085,-320,-520),(224,1195,-268),(-568,-140,-1099)),3,2,82⟩
/-- Rotation entry 5107 in the panel certificates modulo 83. -/
noncomputable def e83x5107 : Entry := ⟨((-100,-488,-1141),(-880,835,-280),(875,784,-412)),3,6,51⟩
/-- Rotation entry 5108 in the panel certificates modulo 83. -/
noncomputable def e83x5108 : Entry := ⟨((-220,-1220,-115),(-380,179,-1172),(1165,-172,-404)),3,6,83⟩
/-- Rotation entry 5109 in the panel certificates modulo 83. -/
noncomputable def e83x5109 : Entry := ⟨((-945,-810,30),(-30,81,1242),(-810,942,-81)),0,6,50⟩
/-- Rotation entry 5110 in the panel certificates modulo 83. -/
noncomputable def e83x5110 : Entry := ⟨((-415,-166,-1162),(-830,913,166),(830,830,-415)),1,6,0⟩
/-- Rotation entry 5111 in the panel certificates modulo 83. -/
noncomputable def e83x5111 : Entry := ⟨((-880,-280,-835),(-445,1160,80),(760,355,-920)),1,0,50⟩
/-- Rotation entry 5112 in the panel certificates modulo 83. -/
noncomputable def e83x5112 : Entry := ⟨((1160,-280,-355),(445,880,760),(80,-835,920)),1,0,24⟩
/-- Rotation entry 5113 in the panel certificates modulo 83. -/
noncomputable def e83x5113 : Entry := ⟨((565,520,-980),(920,395,740),(620,-1060,-205)),1,0,30⟩
/-- Rotation entry 5114 in the panel certificates modulo 83. -/
noncomputable def e83x5114 : Entry := ⟨((445,520,-1040),(1144,-395,292),(-208,-1060,-619)),1,2,61⟩
/-- Rotation entry 5115 in the panel certificates modulo 83. -/
noncomputable def e83x5115 : Entry := ⟨((-640,-220,-1045),(-220,-1165,380),(1045,-380,-560)),1,0,5⟩
/-- Rotation entry 5116 in the panel certificates modulo 83. -/
noncomputable def e83x5116 : Entry := ⟨((-800,-620,-725),(-380,1075,-500),(-875,100,880)),1,0,65⟩
/-- Rotation entry 5117 in the panel certificates modulo 83. -/
noncomputable def e83x5117 : Entry := ⟨((100,-875,880),(620,800,725),(1075,-380,-500)),1,0,80⟩
/-- Rotation entry 5118 in the panel certificates modulo 83. -/
noncomputable def e83x5118 : Entry := ⟨((-620,-1060,205),(-920,395,-740),(-565,520,980)),3,0,36⟩
/-- Rotation entry 5119 in the panel certificates modulo 83. -/
noncomputable def e83x5119 : Entry := ⟨((1180,395,40),(136,-520,1123),(373,-1060,-536)),3,2,61⟩
/-- Rotation entry 5120 in the panel certificates modulo 83. -/
noncomputable def e83x5120 : Entry := ⟨((-605,-320,-1040),(-1040,520,445),(-320,-1085,520)),1,0,79⟩
/-- Rotation entry 5121 in the panel certificates modulo 83. -/
noncomputable def e83x5121 : Entry := ⟨((-30,-270,-1215),(1134,495,-138),(-513,1110,-234)),0,2,30⟩
/-- Rotation entry 5122 in the panel certificates modulo 83. -/
noncomputable def e83x5122 : Entry := ⟨((-1242,30,-81),(81,810,-942),(30,-945,-810)),0,2,53⟩
/-- Rotation entry 5123 in the panel certificates modulo 83. -/
noncomputable def e83x5123 : Entry := ⟨((-990,-639,-402),(570,-198,-1089),(495,-1050,450)),0,5,14⟩
/-- Rotation entry 5124 in the panel certificates modulo 83. -/
noncomputable def e83x5124 : Entry := ⟨((270,-927,-786),(-1215,-186,-198),(30,810,-945)),0,5,56⟩
/-- Rotation entry 5125 in the panel certificates modulo 83. -/
noncomputable def e83x5125 : Entry := ⟨((270,-1110,495),(-1215,-234,138),(-30,-513,-1134)),0,5,77⟩
/-- Rotation entry 5126 in the panel certificates modulo 83. -/
noncomputable def e83x5126 : Entry := ⟨((-172,-1165,404),(1220,-220,-115),(179,380,1172)),1,2,77⟩
/-- Rotation entry 5127 in the panel certificates modulo 83. -/
noncomputable def e83x5127 : Entry := ⟨((-445,-520,1040),(1040,-676,107),(-520,-907,-676)),1,5,61⟩
/-- Rotation entry 5128 in the panel certificates modulo 83. -/
noncomputable def e83x5128 : Entry := ⟨((975,-18,-774),(-630,705,-810),(-450,-1026,-543)),0,5,50⟩
/-- Rotation entry 5129 in the panel certificates modulo 83. -/
noncomputable def e83x5129 : Entry := ⟨((-880,-445,-760),(-725,976,268),(-500,-632,949)),1,5,16⟩
/-- Rotation entry 5130 in the panel certificates modulo 83. -/
noncomputable def e83x5130 : Entry := ⟨((-100,-1141,488),(-875,412,784),(-880,-280,-835)),1,6,50⟩
/-- Rotation entry 5131 in the panel certificates modulo 83. -/
noncomputable def e83x5131 : Entry := ⟨((-830,-830,415),(-830,415,-830),(-415,830,830)),1,0,0⟩
/-- Rotation entry 5132 in the panel certificates modulo 83. -/
noncomputable def e83x5132 : Entry := ⟨((35,-880,-880),(880,-605,640),(880,640,-605)),1,0,4⟩
/-- Rotation entry 5133 in the panel certificates modulo 83. -/
noncomputable def e83x5133 : Entry := ⟨((220,115,-1220),(-1160,-380,-245),(395,-1180,-40)),1,0,81⟩
/-- Rotation entry 5134 in the panel certificates modulo 83. -/
noncomputable def e83x5134 : Entry := ⟨((640,-803,-704),(220,-704,1003),(1045,640,220)),1,5,21⟩
/-- Rotation entry 5135 in the panel certificates modulo 83. -/
noncomputable def e83x5135 : Entry := ⟨((30,-945,-810),(-1215,-198,186),(-270,786,-927)),0,5,53⟩
/-- Rotation entry 5136 in the panel certificates modulo 83. -/
noncomputable def e83x5136 : Entry := ⟨((-630,-1050,225),(225,126,1218),(1050,-657,-126)),0,5,24⟩
/-- Rotation entry 5137 in the panel certificates modulo 83. -/
noncomputable def e83x5137 : Entry := ⟨((565,-980,520),(920,740,395),(-620,205,1060)),1,0,33⟩
/-- Rotation entry 5138 in the panel certificates modulo 83. -/
noncomputable def e83x5138 : Entry := ⟨((-245,40,-1220),(-1160,-395,220),(380,-1180,-115)),1,0,43⟩
/-- Rotation entry 5139 in the panel certificates modulo 83. -/
noncomputable def e83x5139 : Entry := ⟨((-1160,220,-395),(245,1220,-40),(380,-115,-1180)),1,0,56⟩
/-- Rotation entry 5140 in the panel certificates modulo 83. -/
noncomputable def e83x5140 : Entry := ⟨((445,-1040,520),(520,-320,-1085),(-1040,-605,-320)),1,0,70⟩
/-- Rotation entry 5141 in the panel certificates modulo 83. -/
noncomputable def e83x5141 : Entry := ⟨((913,-830,-166),(166,415,-1162),(-830,-830,-415)),2,2,0⟩
/-- Rotation entry 5142 in the panel certificates modulo 83. -/
noncomputable def e83x5142 : Entry := ⟨((-913,-830,166),(-830,830,-415),(166,-415,-1162)),4,2,0⟩
/-- Rotation entry 5143 in the panel certificates modulo 83. -/
noncomputable def e83x5143 : Entry := ⟨((415,-1162,-166),(830,166,913),(-830,-415,830)),4,5,0⟩
/-- Rotation entry 5144 in the panel certificates modulo 83. -/
noncomputable def e83x5144 : Entry := ⟨((355,-1160,-280),(920,80,835),(760,445,-880)),2,0,9⟩
/-- Rotation entry 5145 in the panel certificates modulo 83. -/
noncomputable def e83x5145 : Entry := ⟨((-1045,-640,220),(-560,1045,380),(-380,220,-1165)),2,0,22⟩
/-- Rotation entry 5146 in the panel certificates modulo 83. -/
noncomputable def e83x5146 : Entry := ⟨((620,-1075,100),(725,500,880),(800,380,-875)),2,0,57⟩
/-- Rotation entry 5147 in the panel certificates modulo 83. -/
noncomputable def e83x5147 : Entry := ⟨((-380,-1160,245),(-1180,395,40),(-115,-220,-1220)),2,0,68⟩
/-- Rotation entry 5148 in the panel certificates modulo 83. -/
noncomputable def e83x5148 : Entry := ⟨((-980,280,-715),(-755,-140,980),(-140,-1205,-280)),2,0,81⟩
/-- Rotation entry 5149 in the panel certificates modulo 83. -/
noncomputable def e83x5149 : Entry := ⟨((495,-1134,138),(1110,513,234),(-270,30,1215)),0,5,3⟩
/-- Rotation entry 5150 in the panel certificates modulo 83. -/
noncomputable def e83x5150 : Entry := ⟨((810,-942,-81),(945,810,30),(30,-81,1242)),0,5,48⟩
/-- Rotation entry 5151 in the panel certificates modulo 83. -/
noncomputable def e83x5151 : Entry := ⟨((-270,-495,-1110),(-1215,138,234),(-30,-1134,513)),0,5,73⟩
/-- Rotation entry 5152 in the panel certificates modulo 83. -/
noncomputable def e83x5152 : Entry := ⟨((705,270,-990),(-630,1062,-159),(-810,-591,-738)),0,5,79⟩
/-- Rotation entry 5153 in the panel certificates modulo 83. -/
noncomputable def e83x5153 : Entry := ⟨((880,280,-835),(-445,1160,-80),(-760,-355,-920)),2,0,48⟩
/-- Rotation entry 5154 in the panel certificates modulo 83. -/
noncomputable def e83x5154 : Entry := ⟨((-495,450,-1050),(-1110,81,558),(-270,-1158,-369)),0,5,16⟩
/-- Rotation entry 5155 in the panel certificates modulo 83. -/
noncomputable def e83x5155 : Entry := ⟨((205,-620,-1060),(-980,565,-520),(740,920,-395)),2,0,33⟩
/-- Rotation entry 5156 in the panel certificates modulo 83. -/
noncomputable def e83x5156 : Entry := ⟨((115,-1220,-220),(-380,-245,1160),(1180,40,395)),2,0,70⟩
/-- Rotation entry 5157 in the panel certificates modulo 83. -/
noncomputable def e83x5157 : Entry := ⟨((-875,-800,380),(880,-725,500),(-100,620,1075)),2,0,56⟩
/-- Rotation entry 5158 in the panel certificates modulo 83. -/
noncomputable def e83x5158 : Entry := ⟨((920,-760,355),(835,880,-280),(80,-445,-1160)),2,0,43⟩
/-- Rotation entry 5159 in the panel certificates modulo 83. -/
noncomputable def e83x5159 : Entry := ⟨((-1160,-11,452),(80,1220,235),(-445,248,-1136)),2,5,7⟩
/-- Rotation entry 5160 in the panel certificates modulo 83. -/
noncomputable def e83x5160 : Entry := ⟨((760,-920,-355),(880,835,-280),(-445,80,-1160)),2,0,54⟩
/-- Rotation entry 5161 in the panel certificates modulo 83. -/
noncomputable def e83x5161 : Entry := ⟨((520,-1085,320),(-445,-520,-1040),(-1040,-320,605)),2,0,72⟩
/-- Rotation entry 5162 in the panel certificates modulo 83. -/
noncomputable def e83x5162 : Entry := ⟨((591,-1062,270),(810,630,705),(-738,-159,990)),0,1,43⟩
/-- Rotation entry 5163 in the panel certificates modulo 83. -/
noncomputable def e83x5163 : Entry := ⟨((81,-942,-810),(1242,81,30),(-30,810,-945)),0,1,49⟩
/-- Rotation entry 5164 in the panel certificates modulo 83. -/
noncomputable def e83x5164 : Entry := ⟨((245,-700,1000),(1000,700,245),(700,-755,-700)),2,0,30⟩
/-- Rotation entry 5165 in the panel certificates modulo 83. -/
noncomputable def e83x5165 : Entry := ⟨((-280,-880,835),(355,760,920),(1160,-445,-80)),2,0,39⟩
/-- Rotation entry 5166 in the panel certificates modulo 83. -/
noncomputable def e83x5166 : Entry := ⟨((-945,-810,-30),(-786,927,-270),(198,-186,-1215)),0,1,48⟩
/-- Rotation entry 5167 in the panel certificates modulo 83. -/
noncomputable def e83x5167 : Entry := ⟨((-378,-1071,-510),(1071,-78,-630),(-510,630,-945)),0,4,48⟩
/-- Rotation entry 5168 in the panel certificates modulo 83. -/
noncomputable def e83x5168 : Entry := ⟨((-954,-753,-270),(378,-54,-1185),(-705,990,-270)),0,4,73⟩
/-- Rotation entry 5169 in the panel certificates modulo 83. -/
noncomputable def e83x5169 : Entry := ⟨((781,-908,-340),(380,-115,1180),(-892,-844,205)),2,4,42⟩
/-- Rotation entry 5170 in the panel certificates modulo 83. -/
noncomputable def e83x5170 : Entry := ⟨((-716,-437,920),(437,884,760),(920,-760,355)),2,4,43⟩
/-- Rotation entry 5171 in the panel certificates modulo 83. -/
noncomputable def e83x5171 : Entry := ⟨((-159,-1062,630),(-738,591,810),(990,270,705)),0,1,68⟩
/-- Rotation entry 5172 in the panel certificates modulo 83. -/
noncomputable def e83x5172 : Entry := ⟨((-570,-990,495),(1089,-402,450),(-198,639,1050)),0,4,70⟩
/-- Rotation entry 5173 in the panel certificates modulo 83. -/
noncomputable def e83x5173 : Entry := ⟨((107,224,-1220),(-1024,707,40),(-700,-1000,-245)),2,4,2⟩
/-- Rotation entry 5174 in the panel certificates modulo 83. -/
noncomputable def e83x5174 : Entry := ⟨((415,830,-830),(-830,-415,-830),(830,-830,-415)),3,0,0⟩
/-- Rotation entry 5175 in the panel certificates modulo 83. -/
noncomputable def e83x5175 : Entry := ⟨((495,1050,-450),(-1050,225,-630),(450,-630,-975)),0,0,19⟩
/-- Rotation entry 5176 in the panel certificates modulo 83. -/
noncomputable def e83x5176 : Entry := ⟨((1215,-270,30),(30,270,1215),(270,1185,-270)),0,0,30⟩
/-- Rotation entry 5177 in the panel certificates modulo 83. -/
noncomputable def e83x5177 : Entry := ⟨((810,30,-945),(630,-945,510),(705,810,630)),0,0,37⟩
/-- Rotation entry 5178 in the panel certificates modulo 83. -/
noncomputable def e83x5178 : Entry := ⟨((570,990,-495),(-990,705,270),(-495,-270,-1110)),0,0,70⟩
/-- Rotation entry 5179 in the panel certificates modulo 83. -/
noncomputable def e83x5179 : Entry := ⟨((560,-1045,-380),(-1045,-640,220),(380,-220,1165)),2,0,22⟩
/-- Rotation entry 5180 in the panel certificates modulo 83. -/
noncomputable def e83x5180 : Entry := ⟨((-205,-1060,-620),(980,-520,565),(-740,-395,920)),2,0,35⟩
/-- Rotation entry 5181 in the panel certificates modulo 83. -/
noncomputable def e83x5181 : Entry := ⟨((1205,-280,-140),(280,715,980),(140,980,-755)),2,0,65⟩
/-- Rotation entry 5182 in the panel certificates modulo 83. -/
noncomputable def e83x5182 : Entry := ⟨((-1075,380,-500),(-620,-800,725),(100,-875,-880)),2,0,78⟩
/-- Rotation entry 5183 in the panel certificates modulo 83. -/
noncomputable def e83x5183 : Entry := ⟨((-495,-450,-1050),(-270,1158,-369),(1110,81,-558)),0,6,18⟩
/-- Rotation entry 5184 in the panel certificates modulo 83. -/
noncomputable def e83x5184 : Entry := ⟨((270,927,-786),(-30,810,945),(1215,-186,198)),0,6,47⟩
/-- Rotation entry 5185 in the panel certificates modulo 83. -/
noncomputable def e83x5185 : Entry := ⟨((1050,-558,369),(-495,-1110,-270),(450,81,-1158)),0,6,61⟩
/-- Rotation entry 5186 in the panel certificates modulo 83. -/
noncomputable def e83x5186 : Entry := ⟨((810,-738,-591),(-705,-990,270),(630,-159,1062)),0,6,80⟩
/-- Rotation entry 5187 in the panel certificates modulo 83. -/
noncomputable def e83x5187 : Entry := ⟨((700,-653,-796),(-755,-980,140),(700,-404,947)),2,6,66⟩
/-- Rotation entry 5188 in the panel certificates modulo 83. -/
noncomputable def e83x5188 : Entry := ⟨((1165,380,-220),(-380,560,-1045),(220,-1045,-640)),4,0,18⟩
/-- Rotation entry 5189 in the panel certificates modulo 83. -/
noncomputable def e83x5189 : Entry := ⟨((-80,920,-835),(-445,760,880),(-1160,-355,-280)),4,0,22⟩
/-- Rotation entry 5190 in the panel certificates modulo 83. -/
noncomputable def e83x5190 : Entry := ⟨((-980,-565,-520),(205,620,-1060),(740,-920,-395)),4,0,31⟩
/-- Rotation entry 5191 in the panel certificates modulo 83. -/
noncomputable def e83x5191 : Entry := ⟨((395,220,-1160),(40,1220,245),(-1180,115,-380)),4,0,48⟩
/-- Rotation entry 5192 in the panel certificates modulo 83. -/
noncomputable def e83x5192 : Entry := ⟨((875,-380,-800),(-100,1075,-620),(-880,-500,-725)),4,0,53⟩
/-- Rotation entry 5193 in the panel certificates modulo 83. -/
noncomputable def e83x5193 : Entry := ⟨((-760,355,-920),(445,1160,80),(880,-280,-835)),4,0,55⟩
/-- Rotation entry 5194 in the panel certificates modulo 83. -/
noncomputable def e83x5194 : Entry := ⟨((-1180,40,-395),(-115,-1220,220),(380,-245,-1160)),4,0,65⟩
/-- Rotation entry 5195 in the panel certificates modulo 83. -/
noncomputable def e83x5195 : Entry := ⟨((620,-725,-800),(-1075,-500,-380),(100,-880,875)),4,0,79⟩
/-- Rotation entry 5196 in the panel certificates modulo 83. -/
noncomputable def e83x5196 : Entry := ⟨((-495,-1134,-138),(-270,-30,1215),(1110,-513,234)),0,6,1⟩
/-- Rotation entry 5197 in the panel certificates modulo 83. -/
noncomputable def e83x5197 : Entry := ⟨((-810,-942,81),(945,-810,30),(-30,-81,-1242)),0,6,55⟩
/-- Rotation entry 5198 in the panel certificates modulo 83. -/
noncomputable def e83x5198 : Entry := ⟨((1220,205,-140),(-140,1148,461),(-205,436,-1148)),4,6,44⟩
/-- Rotation entry 5199 in the panel certificates modulo 83. -/
noncomputable def e83x5199 : Entry := ⟨((-1000,-707,-224),(-245,-40,1220),(700,-1024,107)),4,6,46⟩
/-- Rotation entry 5200 in the panel certificates modulo 83. -/
noncomputable def e83x5200 : Entry := ⟨((220,-1045,-640),(1165,380,-220),(380,-560,1045)),4,0,18⟩
/-- Rotation entry 5201 in the panel certificates modulo 83. -/
noncomputable def e83x5201 : Entry := ⟨((-1160,-355,-280),(-445,760,880),(-80,920,-835)),4,0,22⟩
/-- Rotation entry 5202 in the panel certificates modulo 83. -/
noncomputable def e83x5202 : Entry := ⟨((1075,620,-100),(500,-725,880),(380,-800,-875)),4,0,41⟩
/-- Rotation entry 5203 in the panel certificates modulo 83. -/
noncomputable def e83x5203 : Entry := ⟨((-380,500,-1075),(-800,725,620),(-875,-880,-100)),4,0,69⟩
/-- Rotation entry 5204 in the panel certificates modulo 83. -/
noncomputable def e83x5204 : Entry := ⟨((1040,-605,-320),(520,320,1085),(445,1040,-520)),4,0,71⟩
/-- Rotation entry 5205 in the panel certificates modulo 83. -/
noncomputable def e83x5205 : Entry := ⟨((-450,-543,-1026),(975,-774,-18),(-630,-810,705)),0,6,44⟩
/-- Rotation entry 5206 in the panel certificates modulo 83. -/
noncomputable def e83x5206 : Entry := ⟨((-270,-786,-927),(1215,-198,-186),(-30,-945,810)),0,6,46⟩
/-- Rotation entry 5207 in the panel certificates modulo 83. -/
noncomputable def e83x5207 : Entry := ⟨((810,942,-81),(945,-810,30),(-30,-81,-1242)),0,6,55⟩
/-- Rotation entry 5208 in the panel certificates modulo 83. -/
noncomputable def e83x5208 : Entry := ⟨((-830,-913,-166),(-415,166,1162),(830,-830,415)),4,6,0⟩
/-- Rotation entry 5209 in the panel certificates modulo 83. -/
noncomputable def e83x5209 : Entry := ⟨((1045,220,-640),(560,380,1045),(380,-1165,220)),2,0,24⟩
/-- Rotation entry 5210 in the panel certificates modulo 83. -/
noncomputable def e83x5210 : Entry := ⟨((990,-402,-639),(495,-450,1050),(570,1089,198)),0,6,16⟩
/-- Rotation entry 5211 in the panel certificates modulo 83. -/
noncomputable def e83x5211 : Entry := ⟨((-755,-980,140),(-700,653,796),(-700,404,-947)),2,6,66⟩
/-- Rotation entry 5212 in the panel certificates modulo 83. -/
noncomputable def e83x5212 : Entry := ⟨((-340,-1180,205),(-80,235,1220),(1195,-320,140)),2,0,12⟩
/-- Rotation entry 5213 in the panel certificates modulo 83. -/
noncomputable def e83x5213 : Entry := ⟨((875,380,-800),(-880,500,-725),(100,1075,620)),2,0,46⟩
/-- Rotation entry 5214 in the panel certificates modulo 83. -/
noncomputable def e83x5214 : Entry := ⟨((980,-715,280),(-140,280,1205),(755,980,-140)),2,0,66⟩
/-- Rotation entry 5215 in the panel certificates modulo 83. -/
noncomputable def e83x5215 : Entry := ⟨((-630,-1050,-225),(-225,-126,1218),(-1050,657,-126)),0,6,23⟩
/-- Rotation entry 5216 in the panel certificates modulo 83. -/
noncomputable def e83x5216 : Entry := ⟨((945,786,-198),(-810,927,-186),(-30,-270,-1215)),0,6,30⟩
/-- Rotation entry 5217 in the panel certificates modulo 83. -/
noncomputable def e83x5217 : Entry := ⟨((740,-973,-236),(205,-140,1220),(980,764,-77)),2,6,47⟩
/-- Rotation entry 5218 in the panel certificates modulo 83. -/
noncomputable def e83x5218 : Entry := ⟨((-270,-927,786),(1215,-186,198),(30,-810,-945)),0,6,47⟩
/-- Rotation entry 5219 in the panel certificates modulo 83. -/
noncomputable def e83x5219 : Entry := ⟨((-235,80,-1220),(-320,1195,140),(-1180,-340,205)),2,0,19⟩
/-- Rotation entry 5220 in the panel certificates modulo 83. -/
noncomputable def e83x5220 : Entry := ⟨((-495,270,-1110),(450,1158,81),(-1050,369,558)),0,6,65⟩
/-- Rotation entry 5221 in the panel certificates modulo 83. -/
noncomputable def e83x5221 : Entry := ⟨((-205,-1228,4),(620,-100,1075),(-1060,179,628)),2,6,37⟩
/-- Rotation entry 5222 in the panel certificates modulo 83. -/
noncomputable def e83x5222 : Entry := ⟨((-415,-1162,166),(-830,415,830),(830,-166,913)),2,6,0⟩
/-- Rotation entry 5223 in the panel certificates modulo 83. -/
noncomputable def e83x5223 : Entry := ⟨((270,30,-1215),(270,-1215,30),(1185,270,270)),0,0,1⟩
/-- Rotation entry 5224 in the panel certificates modulo 83. -/
noncomputable def e83x5224 : Entry := ⟨((-270,1215,30),(270,30,1215),(1185,270,-270)),0,0,2⟩
/-- Rotation entry 5225 in the panel certificates modulo 83. -/
noncomputable def e83x5225 : Entry := ⟨((450,630,-975),(495,-1050,-450),(1050,225,630)),0,0,13⟩
/-- Rotation entry 5226 in the panel certificates modulo 83. -/
noncomputable def e83x5226 : Entry := ⟨((270,1110,-495),(-990,495,570),(-705,-270,-990)),0,0,76⟩
/-- Rotation entry 5227 in the panel certificates modulo 83. -/
noncomputable def e83x5227 : Entry := ⟨((-1060,-205,-620),(-520,980,565),(-395,-740,920)),2,0,4⟩
/-- Rotation entry 5228 in the panel certificates modulo 83. -/
noncomputable def e83x5228 : Entry := ⟨((-1045,560,-380),(-640,-1045,220),(-220,380,1165)),2,0,8⟩
/-- Rotation entry 5229 in the panel certificates modulo 83. -/
noncomputable def e83x5229 : Entry := ⟨((-450,-495,-1050),(1158,-270,-369),(81,1110,-558)),0,3,25⟩
/-- Rotation entry 5230 in the panel certificates modulo 83. -/
noncomputable def e83x5230 : Entry := ⟨((927,270,-786),(810,-30,945),(-186,1215,198)),0,3,40⟩
/-- Rotation entry 5231 in the panel certificates modulo 83. -/
noncomputable def e83x5231 : Entry := ⟨((513,-30,-1134),(234,-1215,138),(1110,270,495)),0,3,66⟩
/-- Rotation entry 5232 in the panel certificates modulo 83. -/
noncomputable def e83x5232 : Entry := ⟨((-558,1050,369),(-1110,-495,-270),(81,450,-1158)),0,3,84⟩
/-- Rotation entry 5233 in the panel certificates modulo 83. -/
noncomputable def e83x5233 : Entry := ⟨((-653,700,-796),(-980,-755,140),(-404,700,947)),2,3,79⟩
/-- Rotation entry 5234 in the panel certificates modulo 83. -/
noncomputable def e83x5234 : Entry := ⟨((-740,-980,-205),(395,-520,1060),(920,-565,-620)),2,0,25⟩
/-- Rotation entry 5235 in the panel certificates modulo 83. -/
noncomputable def e83x5235 : Entry := ⟨((-280,1205,-140),(715,280,980),(980,140,-755)),2,0,80⟩
/-- Rotation entry 5236 in the panel certificates modulo 83. -/
noncomputable def e83x5236 : Entry := ⟨((-355,-1160,-280),(760,-445,880),(920,-80,-835)),3,0,8⟩
/-- Rotation entry 5237 in the panel certificates modulo 83. -/
noncomputable def e83x5237 : Entry := ⟨((-1045,640,-220),(-380,-220,1165),(-560,-1045,-380)),3,0,27⟩
/-- Rotation entry 5238 in the panel certificates modulo 83. -/
noncomputable def e83x5238 : Entry := ⟨((-565,-980,-520),(620,205,-1060),(-920,740,-395)),3,0,31⟩
/-- Rotation entry 5239 in the panel certificates modulo 83. -/
noncomputable def e83x5239 : Entry := ⟨((355,-760,-920),(1160,445,80),(-280,880,-835)),3,0,38⟩
/-- Rotation entry 5240 in the panel certificates modulo 83. -/
noncomputable def e83x5240 : Entry := ⟨((220,395,-1160),(1220,40,245),(115,-1180,-380)),3,0,39⟩
/-- Rotation entry 5241 in the panel certificates modulo 83. -/
noncomputable def e83x5241 : Entry := ⟨((620,1075,-100),(-725,500,880),(-800,380,-875)),3,0,60⟩
/-- Rotation entry 5242 in the panel certificates modulo 83. -/
noncomputable def e83x5242 : Entry := ⟨((40,-1180,-395),(-1220,-115,220),(-245,380,-1160)),3,0,80⟩
/-- Rotation entry 5243 in the panel certificates modulo 83. -/
noncomputable def e83x5243 : Entry := ⟨((-1134,-495,-138),(-30,-270,1215),(-513,1110,234)),0,3,29⟩
/-- Rotation entry 5244 in the panel certificates modulo 83. -/
noncomputable def e83x5244 : Entry := ⟨((942,810,-81),(-810,945,30),(-81,-30,-1242)),0,3,38⟩
/-- Rotation entry 5245 in the panel certificates modulo 83. -/
noncomputable def e83x5245 : Entry := ⟨((-786,-270,-927),(-198,1215,-186),(-945,-30,810)),0,3,45⟩
/-- Rotation entry 5246 in the panel certificates modulo 83. -/
noncomputable def e83x5246 : Entry := ⟨((-543,-450,-1026),(-774,975,-18),(-810,-630,705)),0,3,53⟩
/-- Rotation entry 5247 in the panel certificates modulo 83. -/
noncomputable def e83x5247 : Entry := ⟨((920,-80,-835),(760,-445,880),(-355,-1160,-280)),3,0,8⟩
/-- Rotation entry 5248 in the panel certificates modulo 83. -/
noncomputable def e83x5248 : Entry := ⟨((-942,-810,81),(-810,945,30),(-81,-30,-1242)),0,3,38⟩
/-- Rotation entry 5249 in the panel certificates modulo 83. -/
noncomputable def e83x5249 : Entry := ⟨((-707,-1000,-224),(-40,-245,1220),(-1024,700,107)),3,3,45⟩
/-- Rotation entry 5250 in the panel certificates modulo 83. -/
noncomputable def e83x5250 : Entry := ⟨((205,1220,-140),(1148,-140,461),(436,-205,-1148)),3,3,53⟩
/-- Rotation entry 5251 in the panel certificates modulo 83. -/
noncomputable def e83x5251 : Entry := ⟨((220,1045,-640),(380,560,1045),(-1165,380,220)),2,0,16⟩
/-- Rotation entry 5252 in the panel certificates modulo 83. -/
noncomputable def e83x5252 : Entry := ⟨((-402,990,-639),(-1089,-570,-198),(450,-495,-1050)),0,3,24⟩
/-- Rotation entry 5253 in the panel certificates modulo 83. -/
noncomputable def e83x5253 : Entry := ⟨((-990,-705,270),(738,-810,591),(159,-630,-1062)),0,3,65⟩
/-- Rotation entry 5254 in the panel certificates modulo 83. -/
noncomputable def e83x5254 : Entry := ⟨((380,875,-800),(500,-880,-725),(1075,100,620)),2,0,45⟩
/-- Rotation entry 5255 in the panel certificates modulo 83. -/
noncomputable def e83x5255 : Entry := ⟨((-715,980,280),(280,-140,1205),(980,755,-140)),2,0,79⟩
/-- Rotation entry 5256 in the panel certificates modulo 83. -/
noncomputable def e83x5256 : Entry := ⟨((-1050,-630,-225),(-126,-225,1218),(657,-1050,-126)),0,3,15⟩
/-- Rotation entry 5257 in the panel certificates modulo 83. -/
noncomputable def e83x5257 : Entry := ⟨((786,945,-198),(927,-810,-186),(-270,-30,-1215)),0,3,2⟩
/-- Rotation entry 5258 in the panel certificates modulo 83. -/
noncomputable def e83x5258 : Entry := ⟨((-973,740,-236),(-140,205,1220),(764,980,-77)),2,3,40⟩
/-- Rotation entry 5259 in the panel certificates modulo 83. -/
noncomputable def e83x5259 : Entry := ⟨((-927,-270,786),(-186,1215,198),(-810,30,-945)),0,3,40⟩
/-- Rotation entry 5260 in the panel certificates modulo 83. -/
noncomputable def e83x5260 : Entry := ⟨((-980,565,-520),(-205,620,1060),(-740,-920,395)),2,0,33⟩
/-- Rotation entry 5261 in the panel certificates modulo 83. -/
noncomputable def e83x5261 : Entry := ⟨((-369,1050,-558),(1158,450,81),(-270,495,1110)),0,3,80⟩
/-- Rotation entry 5262 in the panel certificates modulo 83. -/
noncomputable def e83x5262 : Entry := ⟨((-1228,-205,4),(-100,620,1075),(179,-1060,628)),2,3,56⟩
/-- Rotation entry 5263 in the panel certificates modulo 83. -/
noncomputable def e83x5263 : Entry := ⟨((-1162,-415,166),(415,-830,830),(-166,830,913)),2,3,0⟩
/-- Rotation entry 5264 in the panel certificates modulo 83. -/
noncomputable def e83x5264 : Entry := ⟨((1165,-380,220),(380,560,-1045),(220,1045,640)),1,0,15⟩
/-- Rotation entry 5265 in the panel certificates modulo 83. -/
noncomputable def e83x5265 : Entry := ⟨((565,-920,-620),(-520,395,-1060),(-980,-740,205)),1,0,17⟩
/-- Rotation entry 5266 in the panel certificates modulo 83. -/
noncomputable def e83x5266 : Entry := ⟨((320,-140,1195),(235,1220,80),(1180,-205,-340)),4,0,15⟩
/-- Rotation entry 5267 in the panel certificates modulo 83. -/
noncomputable def e83x5267 : Entry := ⟨((880,-445,-760),(-835,-80,-920),(-280,-1160,355)),4,0,17⟩
/-- Rotation entry 5268 in the panel certificates modulo 83. -/
noncomputable def e83x5268 : Entry := ⟨((880,-280,-835),(-760,355,-920),(-445,-1160,-80)),4,0,55⟩
/-- Rotation entry 5269 in the panel certificates modulo 83. -/
noncomputable def e83x5269 : Entry := ⟨((369,-1158,-270),(-558,81,-1110),(-1050,-450,495)),0,1,7⟩
/-- Rotation entry 5270 in the panel certificates modulo 83. -/
noncomputable def e83x5270 : Entry := ⟨((402,-639,-990),(450,1050,-495),(1089,-198,570)),0,1,21⟩
/-- Rotation entry 5271 in the panel certificates modulo 83. -/
noncomputable def e83x5271 : Entry := ⟨((1134,-138,495),(-513,-234,1110),(30,1215,270)),0,1,33⟩
/-- Rotation entry 5272 in the panel certificates modulo 83. -/
noncomputable def e83x5272 : Entry := ⟨((126,225,1218),(-1050,-630,225),(657,-1050,126)),0,2,16⟩
/-- Rotation entry 5273 in the panel certificates modulo 83. -/
noncomputable def e83x5273 : Entry := ⟨((510,945,630),(-1071,630,-78),(-378,-510,1071)),0,2,45⟩
/-- Rotation entry 5274 in the panel certificates modulo 83. -/
noncomputable def e83x5274 : Entry := ⟨((1045,-560,-380),(-380,-1064,523),(-560,-323,-1064)),1,5,7⟩
/-- Rotation entry 5275 in the panel certificates modulo 83. -/
noncomputable def e83x5275 : Entry := ⟨((500,-380,1075),(-269,-1180,-292),(1108,-115,-556)),4,2,62⟩
/-- Rotation entry 5276 in the panel certificates modulo 83. -/
noncomputable def e83x5276 : Entry := ⟨((495,450,-1050),(-450,-975,-630),(1050,-630,225)),0,0,17⟩
/-- Rotation entry 5277 in the panel certificates modulo 83. -/
noncomputable def e83x5277 : Entry := ⟨((640,-605,880),(-880,-880,35),(-605,640,880)),1,0,32⟩
/-- Rotation entry 5278 in the panel certificates modulo 83. -/
noncomputable def e83x5278 : Entry := ⟨((830,830,-415),(-415,-166,-1162),(830,-913,-166)),1,6,0⟩
/-- Rotation entry 5279 in the panel certificates modulo 83. -/
noncomputable def e83x5279 : Entry := ⟨((880,35,-880),(605,880,640),(640,-880,605)),4,0,30⟩
/-- Rotation entry 5280 in the panel certificates modulo 83. -/
noncomputable def e83x5280 : Entry := ⟨((800,-380,-875),(-725,500,-880),(620,1075,100)),4,0,38⟩
/-- Rotation entry 5281 in the panel certificates modulo 83. -/
noncomputable def e83x5281 : Entry := ⟨((-369,-270,1158),(-558,1110,81),(1050,495,450)),0,2,11⟩
/-- Rotation entry 5282 in the panel certificates modulo 83. -/
noncomputable def e83x5282 : Entry := ⟨((495,1134,138),(-270,-30,1215),(1110,-513,234)),0,6,1⟩
/-- Rotation entry 5283 in the panel certificates modulo 83. -/
noncomputable def e83x5283 : Entry := ⟨((1050,630,225),(-495,450,1050),(-450,975,-630)),0,0,15⟩
/-- Rotation entry 5284 in the panel certificates modulo 83. -/
noncomputable def e83x5284 : Entry := ⟨((80,-445,1160),(-920,760,355),(835,880,280)),1,0,53⟩
/-- Rotation entry 5285 in the panel certificates modulo 83. -/
noncomputable def e83x5285 : Entry := ⟨((-395,-1160,220),(40,-245,-1220),(1180,-380,115)),1,0,54⟩
/-- Rotation entry 5286 in the panel certificates modulo 83. -/
noncomputable def e83x5286 : Entry := ⟨((1220,-140,205),(-80,-1195,-340),(235,320,-1180)),4,0,50⟩
/-- Rotation entry 5287 in the panel certificates modulo 83. -/
noncomputable def e83x5287 : Entry := ⟨((657,126,-1050),(-126,-1218,-225),(1050,-225,630)),0,1,19⟩
/-- Rotation entry 5288 in the panel certificates modulo 83. -/
noncomputable def e83x5288 : Entry := ⟨((954,-378,705),(-753,-54,990),(270,1185,270)),0,1,29⟩
/-- Rotation entry 5289 in the panel certificates modulo 83. -/
noncomputable def e83x5289 : Entry := ⟨((186,-927,810),(-1215,-270,-30),(-198,786,945)),0,1,36⟩
/-- Rotation entry 5290 in the panel certificates modulo 83. -/
noncomputable def e83x5290 : Entry := ⟨((81,-1242,30),(-810,-30,945),(942,81,810)),0,1,37⟩
/-- Rotation entry 5291 in the panel certificates modulo 83. -/
noncomputable def e83x5291 : Entry := ⟨((945,810,-30),(-198,186,-1215),(-786,927,270)),0,1,50⟩
/-- Rotation entry 5292 in the panel certificates modulo 83. -/
noncomputable def e83x5292 : Entry := ⟨((-186,-1215,-198),(810,30,-945),(927,-270,786)),0,2,37⟩
/-- Rotation entry 5293 in the panel certificates modulo 83. -/
noncomputable def e83x5293 : Entry := ⟨((975,-774,18),(450,543,-1026),(630,810,705)),0,5,54⟩
/-- Rotation entry 5294 in the panel certificates modulo 83. -/
noncomputable def e83x5294 : Entry := ⟨((-700,245,-1000),(184,-1160,-413),(-1013,-380,616)),1,2,1⟩
/-- Rotation entry 5295 in the panel certificates modulo 83. -/
noncomputable def e83x5295 : Entry := ⟨((-1050,450,495),(-198,-1089,570),(-639,-402,-990)),0,1,9⟩
/-- Rotation entry 5296 in the panel certificates modulo 83. -/
noncomputable def e83x5296 : Entry := ⟨((80,835,-920),(1160,280,355),(-445,880,760)),4,0,25⟩
/-- Rotation entry 5297 in the panel certificates modulo 83. -/
noncomputable def e83x5297 : Entry := ⟨((-1075,-500,-380),(620,-725,-800),(-100,880,-875)),4,0,79⟩
/-- Rotation entry 5298 in the panel certificates modulo 83. -/
noncomputable def e83x5298 : Entry := ⟨((-630,450,-975),(-705,-1026,-18),(810,-543,-774)),0,5,12⟩
/-- Rotation entry 5299 in the panel certificates modulo 83. -/
noncomputable def e83x5299 : Entry := ⟨((-990,639,402),(570,198,1089),(-495,-1050,450)),0,5,19⟩
/-- Rotation entry 5300 in the panel certificates modulo 83. -/
noncomputable def e83x5300 : Entry := ⟨((-945,786,198),(30,-270,1215),(810,927,186)),0,5,36⟩
/-- Rotation entry 5301 in the panel certificates modulo 83. -/
noncomputable def e83x5301 : Entry := ⟨((-1050,369,-558),(495,-270,-1110),(-450,-1158,81)),0,5,71⟩
/-- Rotation entry 5302 in the panel certificates modulo 83. -/
noncomputable def e83x5302 : Entry := ⟨((-395,220,-1160),(1180,115,-380),(-40,1220,245)),1,0,41⟩
/-- Rotation entry 5303 in the panel certificates modulo 83. -/
noncomputable def e83x5303 : Entry := ⟨((-445,80,1160),(760,-920,355),(-880,-835,-280)),1,0,44⟩
/-- Rotation entry 5304 in the panel certificates modulo 83. -/
noncomputable def e83x5304 : Entry := ⟨((-1220,115,220),(-40,-1180,395),(-245,-380,-1160)),1,0,75⟩
/-- Rotation entry 5305 in the panel certificates modulo 83. -/
noncomputable def e83x5305 : Entry := ⟨((-753,-990,-54),(-270,270,-1185),(-954,705,378)),0,2,33⟩
/-- Rotation entry 5306 in the panel certificates modulo 83. -/
noncomputable def e83x5306 : Entry := ⟨((-1026,450,-543),(-18,-975,-774),(705,630,-810)),0,2,38⟩
/-- Rotation entry 5307 in the panel certificates modulo 83. -/
noncomputable def e83x5307 : Entry := ⟨((-234,1215,138),(513,-30,1134),(1110,270,-495)),0,2,83⟩
/-- Rotation entry 5308 in the panel certificates modulo 83. -/
noncomputable def e83x5308 : Entry := ⟨((-945,-462,-666),(630,225,-1050),(-510,1134,-63)),0,5,22⟩
/-- Rotation entry 5309 in the panel certificates modulo 83. -/
noncomputable def e83x5309 : Entry := ⟨((-630,-1062,159),(705,-270,990),(-810,591,738)),0,5,74⟩
/-- Rotation entry 5310 in the panel certificates modulo 83. -/
noncomputable def e83x5310 : Entry := ⟨((0,-1245,0),(747,0,-996),(-996,0,-747)),0,3,0⟩
/-- Rotation entry 5311 in the panel certificates modulo 83. -/
noncomputable def e83x5311 : Entry := ⟨((270,30,-1215),(-786,-945,-198),(-927,810,-186)),0,2,1⟩
/-- Rotation entry 5312 in the panel certificates modulo 83. -/
noncomputable def e83x5312 : Entry := ⟨((-234,1110,513),(1215,270,-30),(-138,495,-1134)),0,2,35⟩
/-- Rotation entry 5313 in the panel certificates modulo 83. -/
noncomputable def e83x5313 : Entry := ⟨((-605,640,880),(-880,-880,35),(640,-605,880)),1,0,32⟩
/-- Rotation entry 5314 in the panel certificates modulo 83. -/
noncomputable def e83x5314 : Entry := ⟨((-920,565,-620),(395,-520,-1060),(-740,-980,205)),1,0,26⟩
/-- Rotation entry 5315 in the panel certificates modulo 83. -/
noncomputable def e83x5315 : Entry := ⟨((-380,1165,220),(560,380,-1045),(1045,220,640)),1,0,23⟩
/-- Rotation entry 5316 in the panel certificates modulo 83. -/
noncomputable def e83x5316 : Entry := ⟨((-140,320,1195),(1220,235,80),(-205,1180,-340)),3,0,23⟩
/-- Rotation entry 5317 in the panel certificates modulo 83. -/
noncomputable def e83x5317 : Entry := ⟨((-280,880,-835),(355,-760,-920),(-1160,-445,-80)),3,0,38⟩
/-- Rotation entry 5318 in the panel certificates modulo 83. -/
noncomputable def e83x5318 : Entry := ⟨((-639,402,-990),(1050,450,-495),(-198,1089,570)),0,4,7⟩
/-- Rotation entry 5319 in the panel certificates modulo 83. -/
noncomputable def e83x5319 : Entry := ⟨((-1158,369,-270),(81,-558,-1110),(-450,-1050,495)),0,4,21⟩
/-- Rotation entry 5320 in the panel certificates modulo 83. -/
noncomputable def e83x5320 : Entry := ⟨((-138,1134,495),(-234,-513,1110),(1215,30,270)),0,4,34⟩
/-- Rotation entry 5321 in the panel certificates modulo 83. -/
noncomputable def e83x5321 : Entry := ⟨((-560,1045,-380),(-1064,-380,523),(-323,-560,-1064)),1,2,21⟩
/-- Rotation entry 5322 in the panel certificates modulo 83. -/
noncomputable def e83x5322 : Entry := ⟨((830,830,-415),(-166,-415,-1162),(-913,830,-166)),1,3,0⟩
/-- Rotation entry 5323 in the panel certificates modulo 83. -/
noncomputable def e83x5323 : Entry := ⟨((35,880,-880),(880,605,640),(-880,640,605)),3,0,2⟩
/-- Rotation entry 5324 in the panel certificates modulo 83. -/
noncomputable def e83x5324 : Entry := ⟨((-380,800,-875),(500,-725,-880),(1075,620,100)),3,0,55⟩
/-- Rotation entry 5325 in the panel certificates modulo 83. -/
noncomputable def e83x5325 : Entry := ⟨((-1185,270,-270),(378,705,-954),(54,990,753)),0,3,3⟩
/-- Rotation entry 5326 in the panel certificates modulo 83. -/
noncomputable def e83x5326 : Entry := ⟨((-63,510,1134),(-1050,-630,225),(-666,945,-462)),0,3,16⟩
/-- Rotation entry 5327 in the panel certificates modulo 83. -/
noncomputable def e83x5327 : Entry := ⟨((1134,495,138),(-30,-270,1215),(-513,1110,234)),0,3,29⟩
/-- Rotation entry 5328 in the panel certificates modulo 83. -/
noncomputable def e83x5328 : Entry := ⟨((159,990,738),(1062,270,-591),(630,-705,810)),0,3,50⟩
/-- Rotation entry 5329 in the panel certificates modulo 83. -/
noncomputable def e83x5329 : Entry := ⟨((-1026,450,543),(-705,-630,-810),(-18,-975,774)),0,3,60⟩
/-- Rotation entry 5330 in the panel certificates modulo 83. -/
noncomputable def e83x5330 : Entry := ⟨((-270,-369,1158),(1110,-558,81),(495,1050,450)),0,5,20⟩
/-- Rotation entry 5331 in the panel certificates modulo 83. -/
noncomputable def e83x5331 : Entry := ⟨((-1160,-395,220),(-245,40,-1220),(-380,1180,115)),1,0,43⟩
/-- Rotation entry 5332 in the panel certificates modulo 83. -/
noncomputable def e83x5332 : Entry := ⟨((-445,80,1160),(760,-920,355),(880,835,280)),1,0,44⟩
/-- Rotation entry 5333 in the panel certificates modulo 83. -/
noncomputable def e83x5333 : Entry := ⟨((380,1165,-220),(560,-380,-1045),(-1045,220,-640)),3,0,25⟩
/-- Rotation entry 5334 in the panel certificates modulo 83. -/
noncomputable def e83x5334 : Entry := ⟨((-140,1220,205),(-1195,-80,-340),(320,235,-1180)),3,0,57⟩
/-- Rotation entry 5335 in the panel certificates modulo 83. -/
noncomputable def e83x5335 : Entry := ⟨((378,705,954),(54,990,-753),(-1185,270,270)),0,2,4⟩
/-- Rotation entry 5336 in the panel certificates modulo 83. -/
noncomputable def e83x5336 : Entry := ⟨((198,570,1089),(639,-990,402),(1050,495,-450)),0,2,12⟩
/-- Rotation entry 5337 in the panel certificates modulo 83. -/
noncomputable def e83x5337 : Entry := ⟨((-774,975,18),(543,450,-1026),(810,630,705)),0,2,43⟩
/-- Rotation entry 5338 in the panel certificates modulo 83. -/
noncomputable def e83x5338 : Entry := ⟨((1220,235,80),(-140,320,1195),(205,-1180,340)),3,0,23⟩
/-- Rotation entry 5339 in the panel certificates modulo 83. -/
noncomputable def e83x5339 : Entry := ⟨((786,-945,198),(-270,30,1215),(927,810,186)),0,2,3⟩
/-- Rotation entry 5340 in the panel certificates modulo 83. -/
noncomputable def e83x5340 : Entry := ⟨((639,-990,402),(198,570,1089),(-1050,-495,450)),0,2,12⟩
/-- Rotation entry 5341 in the panel certificates modulo 83. -/
noncomputable def e83x5341 : Entry := ⟨((450,-630,-975),(-1026,-705,-18),(-543,810,-774)),0,2,19⟩
/-- Rotation entry 5342 in the panel certificates modulo 83. -/
noncomputable def e83x5342 : Entry := ⟨((30,-945,-810),(-81,-810,942),(1242,-30,81)),0,2,53⟩
/-- Rotation entry 5343 in the panel certificates modulo 83. -/
noncomputable def e83x5343 : Entry := ⟨((369,-1050,-558),(-270,495,-1110),(-1158,-450,81)),0,2,78⟩
/-- Rotation entry 5344 in the panel certificates modulo 83. -/
noncomputable def e83x5344 : Entry := ⟨((80,-445,1160),(-920,760,355),(-835,-880,-280)),1,0,53⟩
/-- Rotation entry 5345 in the panel certificates modulo 83. -/
noncomputable def e83x5345 : Entry := ⟨((220,-395,-1160),(115,1180,-380),(1220,-40,245)),1,0,60⟩
/-- Rotation entry 5346 in the panel certificates modulo 83. -/
noncomputable def e83x5346 : Entry := ⟨((115,-1220,220),(-1180,-40,395),(-380,-245,-1160)),1,0,64⟩
/-- Rotation entry 5347 in the panel certificates modulo 83. -/
noncomputable def e83x5347 : Entry := ⟨((-462,-945,-666),(225,630,-1050),(1134,-510,-63)),0,2,8⟩
/-- Rotation entry 5348 in the panel certificates modulo 83. -/
noncomputable def e83x5348 : Entry := ⟨((225,-630,1050),(-126,1050,657),(-1218,-225,126)),0,2,9⟩
/-- Rotation entry 5349 in the panel certificates modulo 83. -/
noncomputable def e83x5349 : Entry := ⟨((975,-630,-450),(234,-450,1137),(738,975,234)),0,2,21⟩
/-- Rotation entry 5350 in the panel certificates modulo 83. -/
noncomputable def e83x5350 : Entry := ⟨((-1062,-630,159),(-270,705,990),(591,-810,738)),0,2,82⟩
/-- Rotation entry 5351 in the panel certificates modulo 83. -/
noncomputable def e83x5351 : Entry := ⟨((-990,-753,-54),(270,-270,-1185),(705,-954,378)),0,5,34⟩
/-- Rotation entry 5352 in the panel certificates modulo 83. -/
noncomputable def e83x5352 : Entry := ⟨((450,-1026,-543),(-975,-18,-774),(630,705,-810)),0,5,55⟩
/-- Rotation entry 5353 in the panel certificates modulo 83. -/
noncomputable def e83x5353 : Entry := ⟨((1215,-234,138),(-30,513,1134),(270,1110,-495)),0,5,76⟩
/-- Rotation entry 5354 in the panel certificates modulo 83. -/
noncomputable def e83x5354 : Entry := ⟨((-945,-462,666),(630,225,1050),(510,-1134,-63)),0,6,21⟩
/-- Rotation entry 5355 in the panel certificates modulo 83. -/
noncomputable def e83x5355 : Entry := ⟨((-705,-270,-990),(-810,-591,738),(630,-1062,-159)),0,6,76⟩
/-- Rotation entry 5356 in the panel certificates modulo 83. -/
noncomputable def e83x5356 : Entry := ⟨((1110,-234,513),(270,1215,-30),(495,-138,-1134)),0,5,4⟩
/-- Rotation entry 5357 in the panel certificates modulo 83. -/
noncomputable def e83x5357 : Entry := ⟨((-245,-1220,40),(392,-40,1181),(1156,-245,-392)),1,2,56⟩
/-- Rotation entry 5358 in the panel certificates modulo 83. -/
noncomputable def e83x5358 : Entry := ⟨((-1040,-605,320),(-445,1040,520),(520,-320,1085)),2,0,64⟩
/-- Rotation entry 5359 in the panel certificates modulo 83. -/
noncomputable def e83x5359 : Entry := ⟨((-753,-954,-270),(-54,378,-1185),(-990,705,270)),0,1,70⟩
/-- Rotation entry 5360 in the panel certificates modulo 83. -/
noncomputable def e83x5360 : Entry := ⟨((450,-1050,495),(-1089,-198,570),(-402,-639,-990)),0,4,28⟩
/-- Rotation entry 5361 in the panel certificates modulo 83. -/
noncomputable def e83x5361 : Entry := ⟨((-990,495,-570),(-207,726,990),(-726,-882,495)),0,4,79⟩
/-- Rotation entry 5362 in the panel certificates modulo 83. -/
noncomputable def e83x5362 : Entry := ⟨((166,913,830),(-415,830,-830),(1162,166,-415)),2,1,0⟩
/-- Rotation entry 5363 in the panel certificates modulo 83. -/
noncomputable def e83x5363 : Entry := ⟨((740,-205,-980),(395,-1060,520),(920,620,565)),2,0,27⟩
/-- Rotation entry 5364 in the panel certificates modulo 83. -/
noncomputable def e83x5364 : Entry := ⟨((270,-495,-1110),(1158,450,81),(369,-1050,558)),0,3,80⟩
/-- Rotation entry 5365 in the panel certificates modulo 83. -/
noncomputable def e83x5365 : Entry := ⟨((560,-1045,-380),(-1064,-380,-523),(323,560,-1064)),2,3,22⟩
end Sun273568.Panels
