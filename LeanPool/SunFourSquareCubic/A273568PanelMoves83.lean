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
def e83_0 : Entry := ⟨((1245,0,0),(0,0,-1245),(0,1245,0)),0,0,0⟩
/-- Rotation entry 1 in the panel certificates modulo 83. -/
def e83_1 : Entry := ⟨((0,0,-1245),(-1245,0,0),(0,-1245,0)),0,0,0⟩
/-- Rotation entry 2 in the panel certificates modulo 83. -/
def e83_2 : Entry := ⟨((830,-415,830),(-415,830,830),(830,830,-415)),1,0,0⟩
/-- Rotation entry 3 in the panel certificates modulo 83. -/
def e83_3 : Entry := ⟨((830,-830,-415),(415,830,-830),(830,415,830)),3,0,0⟩
/-- Rotation entry 4 in the panel certificates modulo 83. -/
def e83_4 : Entry := ⟨((415,830,830),(-830,-415,830),(830,-830,415)),4,0,0⟩
/-- Rotation entry 5 in the panel certificates modulo 83. -/
def e83_5 : Entry := ⟨((747,996,0),(-996,747,0),(0,0,1245)),0,1,0⟩
/-- Rotation entry 6 in the panel certificates modulo 83. -/
def e83_6 : Entry := ⟨((747,0,996),(0,-1245,0),(996,0,-747)),0,2,0⟩
/-- Rotation entry 7 in the panel certificates modulo 83. -/
def e83_7 : Entry := ⟨((996,747,0),(-747,996,0),(0,0,-1245)),0,4,0⟩
/-- Rotation entry 8 in the panel certificates modulo 83. -/
def e83_8 : Entry := ⟨((1245,0,0),(0,-747,-996),(0,-996,747)),0,5,0⟩
/-- Rotation entry 9 in the panel certificates modulo 83. -/
def e83_9 : Entry := ⟨((415,-830,830),(166,-830,-913),(1162,415,-166)),2,3,0⟩
/-- Rotation entry 10 in the panel certificates modulo 83. -/
def e83_10 : Entry := ⟨((415,1162,-166),(-830,415,830),(-830,166,-913)),2,6,0⟩
/-- Rotation entry 11 in the panel certificates modulo 83. -/
def e83_11 : Entry := ⟨((830,-830,-415),(830,415,830),(415,830,-830)),3,0,0⟩
/-- Rotation entry 12 in the panel certificates modulo 83. -/
def e83_12 : Entry := ⟨((0,-996,-747),(0,-747,996),(1245,0,0)),0,6,0⟩
/-- Rotation entry 13 in the panel certificates modulo 83. -/
def e83_13 : Entry := ⟨((166,830,-913),(-1162,415,166),(415,830,830)),4,3,0⟩
/-- Rotation entry 14 in the panel certificates modulo 83. -/
def e83_14 : Entry := ⟨((-415,830,-830),(-830,-830,-415),(830,-415,-830)),2,0,0⟩
/-- Rotation entry 15 in the panel certificates modulo 83. -/
def e83_15 : Entry := ⟨((830,-830,415),(-830,-913,-166),(415,-166,-1162)),4,6,0⟩
/-- Rotation entry 16 in the panel certificates modulo 83. -/
def e83_16 : Entry := ⟨((-1245,0,0),(0,0,-1245),(0,1245,0)),0,0,0⟩
/-- Rotation entry 17 in the panel certificates modulo 83. -/
def e83_17 : Entry := ⟨((0,0,-1245),(1245,0,0),(0,-1245,0)),0,0,0⟩
/-- Rotation entry 18 in the panel certificates modulo 83. -/
def e83_18 : Entry := ⟨((-415,830,830),(830,-415,830),(-830,-830,415)),1,0,0⟩
/-- Rotation entry 19 in the panel certificates modulo 83. -/
def e83_19 : Entry := ⟨((-830,-830,-415),(-415,830,-830),(-830,415,830)),2,0,0⟩
/-- Rotation entry 20 in the panel certificates modulo 83. -/
def e83_20 : Entry := ⟨((-830,-415,830),(415,830,830),(-830,830,-415)),4,0,0⟩
/-- Rotation entry 21 in the panel certificates modulo 83. -/
def e83_21 : Entry := ⟨((-996,747,0),(747,996,0),(0,0,-1245)),0,1,0⟩
/-- Rotation entry 22 in the panel certificates modulo 83. -/
def e83_22 : Entry := ⟨((-747,0,996),(0,-1245,0),(-996,0,-747)),0,3,0⟩
/-- Rotation entry 23 in the panel certificates modulo 83. -/
def e83_23 : Entry := ⟨((-747,996,0),(996,747,0),(0,0,1245)),0,4,0⟩
/-- Rotation entry 24 in the panel certificates modulo 83. -/
def e83_24 : Entry := ⟨((-1245,0,0),(0,-747,-996),(0,-996,747)),0,5,0⟩
/-- Rotation entry 25 in the panel certificates modulo 83. -/
def e83_25 : Entry := ⟨((-415,-830,830),(-166,-830,-913),(-1162,415,-166)),3,2,0⟩
/-- Rotation entry 26 in the panel certificates modulo 83. -/
def e83_26 : Entry := ⟨((-415,1162,-166),(830,415,830),(830,166,-913)),3,6,0⟩
/-- Rotation entry 27 in the panel certificates modulo 83. -/
def e83_27 : Entry := ⟨((-830,-830,-415),(-830,415,830),(-415,830,-830)),2,0,0⟩
/-- Rotation entry 28 in the panel certificates modulo 83. -/
def e83_28 : Entry := ⟨((0,-996,-747),(0,-747,996),(-1245,0,0)),0,6,0⟩
/-- Rotation entry 29 in the panel certificates modulo 83. -/
def e83_29 : Entry := ⟨((-166,830,-913),(1162,415,166),(-415,830,830)),1,2,0⟩
/-- Rotation entry 30 in the panel certificates modulo 83. -/
def e83_30 : Entry := ⟨((415,830,-830),(830,-830,-415),(-830,-415,-830)),3,0,0⟩
/-- Rotation entry 31 in the panel certificates modulo 83. -/
def e83_31 : Entry := ⟨((-830,-830,415),(830,-913,-166),(-415,-166,-1162)),1,6,0⟩
/-- Rotation entry 32 in the panel certificates modulo 83. -/
def e83_32 : Entry := ⟨((830,830,-415),(415,-830,-830),(-830,415,-830)),1,0,0⟩
/-- Rotation entry 33 in the panel certificates modulo 83. -/
def e83_33 : Entry := ⟨((-830,830,-415),(-415,-830,-830),(830,415,-830)),4,0,0⟩
/-- Rotation entry 34 in the panel certificates modulo 83. -/
def e83_34 : Entry := ⟨((415,-830,-830),(830,830,-415),(830,-415,830)),1,0,0⟩
/-- Rotation entry 35 in the panel certificates modulo 83. -/
def e83_35 : Entry := ⟨((-415,-830,-830),(-830,830,-415),(-830,-415,830)),4,0,0⟩
/-- Rotation entry 36 in the panel certificates modulo 83. -/
def e83_36 : Entry := ⟨((996,0,-747),(0,1245,0),(-747,0,-996)),0,2,0⟩
/-- Rotation entry 37 in the panel certificates modulo 83. -/
def e83_37 : Entry := ⟨((0,-1245,0),(-747,0,996),(996,0,747)),0,3,0⟩
/-- Rotation entry 38 in the panel certificates modulo 83. -/
def e83_38 : Entry := ⟨((996,747,0),(0,0,1245),(747,-996,0)),0,4,0⟩
/-- Rotation entry 39 in the panel certificates modulo 83. -/
def e83_39 : Entry := ⟨((0,-747,996),(0,-996,-747),(1245,0,0)),0,6,0⟩
/-- Rotation entry 40 in the panel certificates modulo 83. -/
def e83_40 : Entry := ⟨((1185,270,270),(-270,1215,-30),(-270,-30,1215)),0,0,1⟩
/-- Rotation entry 41 in the panel certificates modulo 83. -/
def e83_41 : Entry := ⟨((270,-1215,-30),(-1185,-270,270),(270,30,1215)),0,0,2⟩
/-- Rotation entry 42 in the panel certificates modulo 83. -/
def e83_42 : Entry := ⟨((-270,-1215,-30),(-270,30,1215),(1185,-270,270)),0,0,3⟩
/-- Rotation entry 43 in the panel certificates modulo 83. -/
def e83_43 : Entry := ⟨((1185,-270,-270),(270,-30,1215),(-270,-1215,30)),0,0,4⟩
/-- Rotation entry 44 in the panel certificates modulo 83. -/
def e83_44 : Entry := ⟨((1050,-495,-450),(-630,-450,-975),(-225,-1050,630)),0,0,6⟩
/-- Rotation entry 45 in the panel certificates modulo 83. -/
def e83_45 : Entry := ⟨((-225,-630,-1050),(-1050,-450,495),(630,-975,450)),0,0,7⟩
/-- Rotation entry 46 in the panel certificates modulo 83. -/
def e83_46 : Entry := ⟨((-225,-630,1050),(-630,975,450),(1050,450,495)),0,0,8⟩
/-- Rotation entry 47 in the panel certificates modulo 83. -/
def e83_47 : Entry := ⟨((225,-630,1050),(630,975,450),(-1050,450,495)),0,0,9⟩
/-- Rotation entry 48 in the panel certificates modulo 83. -/
def e83_48 : Entry := ⟨((225,-630,-1050),(-630,-975,450),(1050,-450,495)),0,0,10⟩
/-- Rotation entry 49 in the panel certificates modulo 83. -/
def e83_49 : Entry := ⟨((225,-1050,-630),(-1050,-495,450),(630,-450,975)),0,0,12⟩
/-- Rotation entry 50 in the panel certificates modulo 83. -/
def e83_50 : Entry := ⟨((495,-1050,-450),(-450,-630,975),(-1050,-225,-630)),0,0,13⟩
/-- Rotation entry 51 in the panel certificates modulo 83. -/
def e83_51 : Entry := ⟨((495,-1050,450),(450,630,975),(-1050,-225,630)),0,0,14⟩
/-- Rotation entry 52 in the panel certificates modulo 83. -/
def e83_52 : Entry := ⟨((450,-975,630),(-495,450,1050),(1050,630,225)),0,0,15⟩
/-- Rotation entry 53 in the panel certificates modulo 83. -/
def e83_53 : Entry := ⟨((450,-975,-630),(1050,630,-225),(-495,450,-1050)),0,0,16⟩
/-- Rotation entry 54 in the panel certificates modulo 83. -/
def e83_54 : Entry := ⟨((-450,-975,-630),(-1050,630,-225),(495,450,-1050)),0,0,17⟩
/-- Rotation entry 55 in the panel certificates modulo 83. -/
def e83_55 : Entry := ⟨((-495,-1050,450),(-450,630,975),(1050,-225,630)),0,0,19⟩
/-- Rotation entry 56 in the panel certificates modulo 83. -/
def e83_56 : Entry := ⟨((-495,-1050,-450),(450,-630,975),(1050,-225,-630)),0,0,20⟩
/-- Rotation entry 57 in the panel certificates modulo 83. -/
def e83_57 : Entry := ⟨((975,-630,-450),(450,1050,-495),(-630,-225,-1050)),0,0,21⟩
/-- Rotation entry 58 in the panel certificates modulo 83. -/
def e83_58 : Entry := ⟨((975,-450,-630),(-630,-1050,-225),(450,-495,1050)),0,0,23⟩
/-- Rotation entry 59 in the panel certificates modulo 83. -/
def e83_59 : Entry := ⟨((975,450,-630),(450,495,1050),(630,-1050,225)),0,0,25⟩
/-- Rotation entry 60 in the panel certificates modulo 83. -/
def e83_60 : Entry := ⟨((630,-1050,-225),(-975,-450,-630),(450,495,-1050)),0,0,26⟩
/-- Rotation entry 61 in the panel certificates modulo 83. -/
def e83_61 : Entry := ⟨((1215,-270,-30),(30,270,-1215),(270,1185,270)),0,0,29⟩
/-- Rotation entry 62 in the panel certificates modulo 83. -/
def e83_62 : Entry := ⟨((-30,-270,-1215),(-1215,270,-30),(-270,-1185,270)),0,0,30⟩
/-- Rotation entry 63 in the panel certificates modulo 83. -/
def e83_63 : Entry := ⟨((1215,-30,-270),(-30,1215,-270),(-270,-270,-1185)),0,0,31⟩
/-- Rotation entry 64 in the panel certificates modulo 83. -/
def e83_64 : Entry := ⟨((1215,30,-270),(-270,270,-1185),(-30,-1215,-270)),0,0,33⟩
/-- Rotation entry 65 in the panel certificates modulo 83. -/
def e83_65 : Entry := ⟨((-30,-1215,270),(270,-270,-1185),(-1215,-30,-270)),0,0,34⟩
/-- Rotation entry 66 in the panel certificates modulo 83. -/
def e83_66 : Entry := ⟨((1215,270,-30),(-270,1185,-270),(30,-270,-1215)),0,0,35⟩
/-- Rotation entry 67 in the panel certificates modulo 83. -/
def e83_67 : Entry := ⟨((270,-1185,-270),(30,-270,1215),(-1215,-270,-30)),0,0,36⟩
/-- Rotation entry 68 in the panel certificates modulo 83. -/
def e83_68 : Entry := ⟨((810,30,-945),(705,810,630),(630,-945,510)),0,0,37⟩
/-- Rotation entry 69 in the panel certificates modulo 83. -/
def e83_69 : Entry := ⟨((630,510,945),(705,630,-810),(810,-945,-30)),0,0,38⟩
/-- Rotation entry 70 in the panel certificates modulo 83. -/
def e83_70 : Entry := ⟨((810,-30,945),(-705,810,630),(-630,-945,510)),0,0,40⟩
/-- Rotation entry 71 in the panel certificates modulo 83. -/
def e83_71 : Entry := ⟨((-630,-705,-810),(-510,-630,945),(945,-810,-30)),0,0,41⟩
/-- Rotation entry 72 in the panel certificates modulo 83. -/
def e83_72 : Entry := ⟨((30,-945,810),(-810,-630,-705),(-945,510,630)),0,0,43⟩
/-- Rotation entry 73 in the panel certificates modulo 83. -/
def e83_73 : Entry := ⟨((-630,-810,705),(-945,30,-810),(510,-945,-630)),0,0,44⟩
/-- Rotation entry 74 in the panel certificates modulo 83. -/
def e83_74 : Entry := ⟨((810,-630,-705),(30,945,-810),(-945,-510,-630)),0,0,46⟩
/-- Rotation entry 75 in the panel certificates modulo 83. -/
def e83_75 : Entry := ⟨((510,-630,945),(-630,705,810),(945,810,30)),0,0,48⟩
/-- Rotation entry 76 in the panel certificates modulo 83. -/
def e83_76 : Entry := ⟨((810,-705,-630),(945,630,510),(-30,810,-945)),0,0,49⟩
/-- Rotation entry 77 in the panel certificates modulo 83. -/
def e83_77 : Entry := ⟨((510,-630,-945),(945,810,-30),(-630,705,-810)),0,0,50⟩
/-- Rotation entry 78 in the panel certificates modulo 83. -/
def e83_78 : Entry := ⟨((630,-810,-705),(-945,-30,-810),(-510,-945,630)),0,0,51⟩
/-- Rotation entry 79 in the panel certificates modulo 83. -/
def e83_79 : Entry := ⟨((810,-630,705),(-945,-510,630),(-30,-945,-810)),0,0,52⟩
/-- Rotation entry 80 in the panel certificates modulo 83. -/
def e83_80 : Entry := ⟨((945,-510,630),(810,630,-705),(-30,945,810)),0,0,53⟩
/-- Rotation entry 81 in the panel certificates modulo 83. -/
def e83_81 : Entry := ⟨((945,-30,-810),(-510,945,-630),(-630,-810,-705)),0,0,54⟩
/-- Rotation entry 82 in the panel certificates modulo 83. -/
def e83_82 : Entry := ⟨((-30,-810,945),(-945,630,510),(810,705,630)),0,0,56⟩
/-- Rotation entry 83 in the panel certificates modulo 83. -/
def e83_83 : Entry := ⟨((705,-630,-810),(-630,510,-945),(810,945,-30)),0,0,57⟩
/-- Rotation entry 84 in the panel certificates modulo 83. -/
def e83_84 : Entry := ⟨((-630,-945,-510),(-810,30,945),(705,-810,630)),0,0,58⟩
/-- Rotation entry 85 in the panel certificates modulo 83. -/
def e83_85 : Entry := ⟨((810,30,945),(-630,945,510),(705,810,-630)),0,0,59⟩
/-- Rotation entry 86 in the panel certificates modulo 83. -/
def e83_86 : Entry := ⟨((810,-945,30),(705,630,810),(-630,-510,945)),0,0,60⟩
/-- Rotation entry 87 in the panel certificates modulo 83. -/
def e83_87 : Entry := ⟨((-495,-1110,-270),(-570,495,-990),(-990,270,705)),0,0,61⟩
/-- Rotation entry 88 in the panel certificates modulo 83. -/
def e83_88 : Entry := ⟨((-495,-570,990),(270,990,705),(1110,-495,270)),0,0,62⟩
/-- Rotation entry 89 in the panel certificates modulo 83. -/
def e83_89 : Entry := ⟨((270,-705,990),(-495,-990,-570),(1110,-270,-495)),0,0,63⟩
/-- Rotation entry 90 in the panel certificates modulo 83. -/
def e83_90 : Entry := ⟨((-570,-990,-495),(-990,705,-270),(-495,-270,1110)),0,0,64⟩
/-- Rotation entry 91 in the panel certificates modulo 83. -/
def e83_91 : Entry := ⟨((570,-990,-495),(990,705,-270),(495,-270,1110)),0,0,65⟩
/-- Rotation entry 92 in the panel certificates modulo 83. -/
def e83_92 : Entry := ⟨((1110,270,495),(-270,-705,990),(495,-990,-570)),0,0,66⟩
/-- Rotation entry 93 in the panel certificates modulo 83. -/
def e83_93 : Entry := ⟨((495,-570,990),(-270,990,705),(-1110,-495,270)),0,0,67⟩
/-- Rotation entry 94 in the panel certificates modulo 83. -/
def e83_94 : Entry := ⟨((495,-1110,-270),(570,495,-990),(990,270,705)),0,0,68⟩
/-- Rotation entry 95 in the panel certificates modulo 83. -/
def e83_95 : Entry := ⟨((495,-1110,270),(-990,-270,705),(-570,-495,-990)),0,0,69⟩
/-- Rotation entry 96 in the panel certificates modulo 83. -/
def e83_96 : Entry := ⟨((495,-270,-1110),(990,705,270),(570,-990,495)),0,0,71⟩
/-- Rotation entry 97 in the panel certificates modulo 83. -/
def e83_97 : Entry := ⟨((-495,-1110,270),(990,-270,705),(570,-495,-990)),0,0,72⟩
/-- Rotation entry 98 in the panel certificates modulo 83. -/
def e83_98 : Entry := ⟨((705,-990,270),(990,570,-495),(-270,-495,-1110)),0,0,73⟩
/-- Rotation entry 99 in the panel certificates modulo 83. -/
def e83_99 : Entry := ⟨((705,270,990),(270,1110,-495),(990,-495,-570)),0,0,76⟩
/-- Rotation entry 100 in the panel certificates modulo 83. -/
def e83_100 : Entry := ⟨((990,-570,-495),(-270,495,-1110),(705,990,270)),0,0,78⟩
/-- Rotation entry 101 in the panel certificates modulo 83. -/
def e83_101 : Entry := ⟨((-705,-990,270),(-990,570,-495),(270,-495,-1110)),0,0,80⟩
/-- Rotation entry 102 in the panel certificates modulo 83. -/
def e83_102 : Entry := ⟨((-270,-990,705),(-495,-570,-990),(1110,-495,-270)),0,0,81⟩
/-- Rotation entry 103 in the panel certificates modulo 83. -/
def e83_103 : Entry := ⟨((270,-705,-990),(495,990,-570),(1110,-270,495)),0,0,82⟩
/-- Rotation entry 104 in the panel certificates modulo 83. -/
def e83_104 : Entry := ⟨((-270,-705,-990),(1110,270,-495),(495,-990,570)),0,0,83⟩
/-- Rotation entry 105 in the panel certificates modulo 83. -/
def e83_105 : Entry := ⟨((1110,495,270),(-495,570,990),(270,-990,705)),0,0,84⟩
/-- Rotation entry 106 in the panel certificates modulo 83. -/
def e83_106 : Entry := ⟨((920,-835,-80),(-355,-280,-1160),(-760,-880,445)),2,0,11⟩
/-- Rotation entry 107 in the panel certificates modulo 83. -/
def e83_107 : Entry := ⟨((565,-920,620),(-520,395,1060),(-980,-740,-205)),2,0,18⟩
/-- Rotation entry 108 in the panel certificates modulo 83. -/
def e83_108 : Entry := ⟨((1160,-355,280),(80,920,835),(-445,-760,880)),2,0,28⟩
/-- Rotation entry 109 in the panel certificates modulo 83. -/
def e83_109 : Entry := ⟨((245,-1000,700),(-700,-700,-755),(-1000,245,700)),2,0,32⟩
/-- Rotation entry 110 in the panel certificates modulo 83. -/
def e83_110 : Entry := ⟨((-380,-875,800),(-1075,-100,-620),(500,-880,-725)),2,0,45⟩
/-- Rotation entry 111 in the panel certificates modulo 83. -/
def e83_111 : Entry := ⟨((1180,115,380),(-395,220,1160),(40,-1220,245)),2,0,55⟩
/-- Rotation entry 112 in the panel certificates modulo 83. -/
def e83_112 : Entry := ⟨((1180,40,395),(-380,-245,1160),(115,-1220,-220)),2,0,70⟩
/-- Rotation entry 113 in the panel certificates modulo 83. -/
def e83_113 : Entry := ⟨((40,-395,-1180),(-245,-1160,380),(1220,-220,115)),2,0,74⟩
/-- Rotation entry 114 in the panel certificates modulo 83. -/
def e83_114 : Entry := ⟨((320,-520,-1085),(-1040,445,-520),(-605,-1040,320)),2,0,75⟩
/-- Rotation entry 115 in the panel certificates modulo 83. -/
def e83_115 : Entry := ⟨((1075,-500,380),(-620,-725,800),(100,880,875)),2,0,77⟩
/-- Rotation entry 116 in the panel certificates modulo 83. -/
def e83_116 : Entry := ⟨((-980,-755,140),(280,-140,1205),(715,-980,-280)),2,0,79⟩
/-- Rotation entry 117 in the panel certificates modulo 83. -/
def e83_117 : Entry := ⟨((126,-657,1050),(-1218,126,225),(225,1050,630)),0,1,5⟩
/-- Rotation entry 118 in the panel certificates modulo 83. -/
def e83_118 : Entry := ⟨((-450,-1050,-495),(402,-639,990),(1089,-198,-570)),0,1,22⟩
/-- Rotation entry 119 in the panel certificates modulo 83. -/
def e83_119 : Entry := ⟨((-81,-558,1110),(-450,1050,495),(1158,369,270)),0,1,27⟩
/-- Rotation entry 120 in the panel certificates modulo 83. -/
def e83_120 : Entry := ⟨((630,-510,-945),(-1071,-378,-510),(78,-1071,630)),0,1,39⟩
/-- Rotation entry 121 in the panel certificates modulo 83. -/
def e83_121 : Entry := ⟨((-810,-705,630),(-774,18,-975),(543,-1026,-450)),0,1,42⟩
/-- Rotation entry 122 in the panel certificates modulo 83. -/
def e83_122 : Entry := ⟨((30,-810,-945),(-1242,-81,30),(81,-942,810)),0,1,47⟩
/-- Rotation entry 123 in the panel certificates modulo 83. -/
def e83_123 : Entry := ⟨((-945,-630,510),(30,-810,-945),(810,-705,630)),0,0,47⟩
/-- Rotation entry 124 in the panel certificates modulo 83. -/
def e83_124 : Entry := ⟨((-395,-920,740),(-1060,620,205),(520,565,980)),2,0,1⟩
/-- Rotation entry 125 in the panel certificates modulo 83. -/
def e83_125 : Entry := ⟨((980,-205,-740),(-520,-1060,-395),(565,-620,920)),2,0,13⟩
/-- Rotation entry 126 in the panel certificates modulo 83. -/
def e83_126 : Entry := ⟨((115,-380,-1180),(-1220,-245,-40),(220,-1160,395)),2,0,59⟩
/-- Rotation entry 127 in the panel certificates modulo 83. -/
def e83_127 : Entry := ⟨((-245,-1160,380),(40,-395,-1180),(-1220,220,-115)),2,0,74⟩
/-- Rotation entry 128 in the panel certificates modulo 83. -/
def e83_128 : Entry := ⟨((-126,-1218,225),(657,126,1050),(-1050,225,630)),0,1,20⟩
/-- Rotation entry 129 in the panel certificates modulo 83. -/
def e83_129 : Entry := ⟨((-558,-1110,81),(-1050,495,-450),(369,-270,-1158)),0,2,5⟩
/-- Rotation entry 130 in the panel certificates modulo 83. -/
def e83_130 : Entry := ⟨((234,-975,-738),(-450,630,-975),(-1137,-450,234)),0,2,20⟩
/-- Rotation entry 131 in the panel certificates modulo 83. -/
def e83_131 : Entry := ⟨((81,-1110,558),(1158,270,369),(-450,495,1050)),0,2,24⟩
/-- Rotation entry 132 in the panel certificates modulo 83. -/
def e83_132 : Entry := ⟨((-234,-450,-1137),(-975,-630,450),(738,-975,234)),0,2,27⟩
/-- Rotation entry 133 in the panel certificates modulo 83. -/
def e83_133 : Entry := ⟨((-810,-945,-30),(81,-30,-1242),(942,-810,81)),0,2,39⟩
/-- Rotation entry 134 in the panel certificates modulo 83. -/
def e83_134 : Entry := ⟨((945,-630,510),(666,1050,63),(-462,225,1134)),0,2,42⟩
/-- Rotation entry 135 in the panel certificates modulo 83. -/
def e83_135 : Entry := ⟨((630,225,-1050),(-1050,-126,-657),(225,-1218,-126)),0,6,22⟩
/-- Rotation entry 136 in the panel certificates modulo 83. -/
def e83_136 : Entry := ⟨((-630,-1050,225),(-945,666,462),(-510,63,-1134)),0,6,24⟩
/-- Rotation entry 137 in the panel certificates modulo 83. -/
def e83_137 : Entry := ⟨((1050,-126,-657),(225,1218,126),(-630,225,-1050)),0,6,27⟩
/-- Rotation entry 138 in the panel certificates modulo 83. -/
def e83_138 : Entry := ⟨((1050,63,666),(225,1134,-462),(-630,510,945)),0,6,39⟩
/-- Rotation entry 139 in the panel certificates modulo 83. -/
def e83_139 : Entry := ⟨((270,-927,786),(30,810,945),(1215,186,-198)),0,6,42⟩
/-- Rotation entry 140 in the panel certificates modulo 83. -/
def e83_140 : Entry := ⟨((-323,-1064,560),(-560,-380,-1045),(-1064,523,380)),2,1,24⟩
/-- Rotation entry 141 in the panel certificates modulo 83. -/
def e83_141 : Entry := ⟨((1220,77,-236),(140,764,973),(-205,980,-740)),2,6,5⟩
/-- Rotation entry 142 in the panel certificates modulo 83. -/
def e83_142 : Entry := ⟨((-630,-225,1050),(-450,-1050,-495),(975,-630,450)),0,0,22⟩
/-- Rotation entry 143 in the panel certificates modulo 83. -/
def e83_143 : Entry := ⟨((30,-270,-1215),(1215,270,-30),(270,-1185,270)),0,0,35⟩
/-- Rotation entry 144 in the panel certificates modulo 83. -/
def e83_144 : Entry := ⟨((1075,100,620),(500,-880,-725),(-380,-875,800)),2,0,45⟩
/-- Rotation entry 145 in the panel certificates modulo 83. -/
def e83_145 : Entry := ⟨((1075,-620,-100),(-500,-725,-880),(380,800,-875)),2,0,50⟩
/-- Rotation entry 146 in the panel certificates modulo 83. -/
def e83_146 : Entry := ⟨((954,-378,-705),(-753,-54,-990),(270,1185,-270)),0,1,30⟩
/-- Rotation entry 147 in the panel certificates modulo 83. -/
def e83_147 : Entry := ⟨((1134,-513,-30),(495,1110,-270),(138,234,1215)),0,1,72⟩
/-- Rotation entry 148 in the panel certificates modulo 83. -/
def e83_148 : Entry := ⟨((990,495,570),(207,726,-990),(726,-882,-495)),0,1,77⟩
/-- Rotation entry 149 in the panel certificates modulo 83. -/
def e83_149 : Entry := ⟨((-30,-270,-1215),(1134,495,-138),(513,-1110,234)),0,2,30⟩
/-- Rotation entry 150 in the panel certificates modulo 83. -/
def e83_150 : Entry := ⟨((-513,-1110,-234),(-30,270,-1215),(1134,-495,-138)),0,2,36⟩
/-- Rotation entry 151 in the panel certificates modulo 83. -/
def e83_151 : Entry := ⟨((639,-1050,-198),(402,450,-1089),(-990,-495,-570)),0,2,77⟩
/-- Rotation entry 152 in the panel certificates modulo 83. -/
def e83_152 : Entry := ⟨((30,270,1215),(-945,-786,198),(810,-927,186)),0,6,30⟩
/-- Rotation entry 153 in the panel certificates modulo 83. -/
def e83_153 : Entry := ⟨((270,-1185,-270),(-705,-378,954),(990,54,753)),0,6,36⟩
/-- Rotation entry 154 in the panel certificates modulo 83. -/
def e83_154 : Entry := ⟨((810,-591,738),(630,1062,159),(-705,270,990)),0,6,77⟩
/-- Rotation entry 155 in the panel certificates modulo 83. -/
def e83_155 : Entry := ⟨((-140,-764,-973),(-205,980,-740),(1220,77,-236)),2,6,5⟩
/-- Rotation entry 156 in the panel certificates modulo 83. -/
def e83_156 : Entry := ⟨((1205,56,-308),(-280,-355,-1160),(140,-1192,331)),2,6,20⟩
/-- Rotation entry 157 in the panel certificates modulo 83. -/
def e83_157 : Entry := ⟨((-830,-415,830),(-166,1162,415),(913,-166,830)),4,1,0⟩
/-- Rotation entry 158 in the panel certificates modulo 83. -/
def e83_158 : Entry := ⟨((-913,-830,166),(-166,415,1162),(830,-830,415)),4,2,0⟩
/-- Rotation entry 159 in the panel certificates modulo 83. -/
def e83_159 : Entry := ⟨((630,-225,1050),(975,630,-450),(-450,1050,495)),0,0,27⟩
/-- Rotation entry 160 in the panel certificates modulo 83. -/
def e83_160 : Entry := ⟨((-810,-30,945),(705,810,630),(630,-945,510)),0,0,37⟩
/-- Rotation entry 161 in the panel certificates modulo 83. -/
def e83_161 : Entry := ⟨((-630,-810,-705),(945,-30,-810),(510,-945,630)),0,0,54⟩
/-- Rotation entry 162 in the panel certificates modulo 83. -/
def e83_162 : Entry := ⟨((235,80,1220),(320,1195,-140),(1180,-340,-205)),4,0,13⟩
/-- Rotation entry 163 in the panel certificates modulo 83. -/
def e83_163 : Entry := ⟨((880,-445,-760),(835,80,920),(-280,-1160,355)),4,0,17⟩
/-- Rotation entry 164 in the panel certificates modulo 83. -/
def e83_164 : Entry := ⟨((220,-640,-1045),(1165,-220,380),(-380,-1045,560)),4,0,20⟩
/-- Rotation entry 165 in the panel certificates modulo 83. -/
def e83_165 : Entry := ⟨((205,-1180,-340),(-1220,-235,80),(-140,320,-1195)),4,0,24⟩
/-- Rotation entry 166 in the panel certificates modulo 83. -/
def e83_166 : Entry := ⟨((-565,-980,520),(620,205,1060),(920,-740,-395)),4,0,32⟩
/-- Rotation entry 167 in the panel certificates modulo 83. -/
def e83_167 : Entry := ⟨((140,-1220,205),(-1195,-80,340),(320,235,1180)),4,0,39⟩
/-- Rotation entry 168 in the panel certificates modulo 83. -/
def e83_168 : Entry := ⟨((80,-1160,445),(920,355,760),(-835,280,880)),4,0,42⟩
/-- Rotation entry 169 in the panel certificates modulo 83. -/
def e83_169 : Entry := ⟨((-760,-920,355),(-880,835,280),(445,80,1160)),4,0,45⟩
/-- Rotation entry 170 in the panel certificates modulo 83. -/
def e83_170 : Entry := ⟨((-80,-1195,-340),(-1220,140,-205),(235,320,-1180)),4,0,50⟩
/-- Rotation entry 171 in the panel certificates modulo 83. -/
def e83_171 : Entry := ⟨((760,-355,920),(880,-280,-835),(445,1160,80)),4,0,55⟩
/-- Rotation entry 172 in the panel certificates modulo 83. -/
def e83_172 : Entry := ⟨((715,-280,980),(-980,140,755),(280,1205,140)),4,0,75⟩
/-- Rotation entry 173 in the panel certificates modulo 83. -/
def e83_173 : Entry := ⟨((1075,500,380),(-100,880,-875),(620,-725,-800)),4,0,79⟩
/-- Rotation entry 174 in the panel certificates modulo 83. -/
def e83_174 : Entry := ⟨((1137,-234,-450),(450,975,630),(-234,738,-975)),0,1,17⟩
/-- Rotation entry 175 in the panel certificates modulo 83. -/
def e83_175 : Entry := ⟨((-63,-510,-1134),(-666,-945,462),(1050,-630,225)),0,2,17⟩
/-- Rotation entry 176 in the panel certificates modulo 83. -/
def e83_176 : Entry := ⟨((450,-495,-1050),(-1158,-270,-369),(81,-1110,558)),0,2,24⟩
/-- Rotation entry 177 in the panel certificates modulo 83. -/
def e83_177 : Entry := ⟨((462,-666,945),(225,1050,630),(1134,63,-510)),0,4,5⟩
/-- Rotation entry 178 in the panel certificates modulo 83. -/
def e83_178 : Entry := ⟨((225,-1050,630),(126,657,1050),(1218,126,-225)),0,4,11⟩
/-- Rotation entry 179 in the panel certificates modulo 83. -/
def e83_179 : Entry := ⟨((543,-774,810),(-1026,18,705),(-450,-975,-630)),0,4,17⟩
/-- Rotation entry 180 in the panel certificates modulo 83. -/
def e83_180 : Entry := ⟨((-450,-975,630),(-543,774,810),(1026,-18,705)),0,4,18⟩
/-- Rotation entry 181 in the panel certificates modulo 83. -/
def e83_181 : Entry := ⟨((1050,-225,-630),(666,462,945),(63,-1134,510)),0,4,20⟩
/-- Rotation entry 182 in the panel certificates modulo 83. -/
def e83_182 : Entry := ⟨((975,-450,630),(-774,-543,810),(-18,-1026,-705)),0,4,24⟩
/-- Rotation entry 183 in the panel certificates modulo 83. -/
def e83_183 : Entry := ⟨((1089,198,-570),(-402,-639,-990),(450,-1050,495)),0,4,28⟩
/-- Rotation entry 184 in the panel certificates modulo 83. -/
def e83_184 : Entry := ⟨((1215,-270,30),(-186,-927,-810),(-198,-786,945)),0,4,30⟩
/-- Rotation entry 185 in the panel certificates modulo 83. -/
def e83_185 : Entry := ⟨((753,-54,990),(-270,1185,270),(-954,-378,705)),0,4,36⟩
/-- Rotation entry 186 in the panel certificates modulo 83. -/
def e83_186 : Entry := ⟨((186,-198,1215),(-927,786,270),(810,945,30)),0,4,39⟩
/-- Rotation entry 187 in the panel certificates modulo 83. -/
def e83_187 : Entry := ⟨((-81,-942,810),(-1242,81,-30),(30,810,945)),0,4,42⟩
/-- Rotation entry 188 in the panel certificates modulo 83. -/
def e83_188 : Entry := ⟨((-570,-990,495),(-198,639,1050),(1089,-402,450)),0,4,70⟩
/-- Rotation entry 189 in the panel certificates modulo 83. -/
def e83_189 : Entry := ⟨((159,-1062,-630),(738,591,-810),(-990,270,-705)),0,4,72⟩
/-- Rotation entry 190 in the panel certificates modulo 83. -/
def e83_190 : Entry := ⟨((1158,81,450),(369,558,-1050),(-270,1110,495)),0,4,74⟩
/-- Rotation entry 191 in the panel certificates modulo 83. -/
def e83_191 : Entry := ⟨((630,-450,-975),(-810,543,-774),(-705,-1026,18)),0,6,11⟩
/-- Rotation entry 192 in the panel certificates modulo 83. -/
def e83_192 : Entry := ⟨((-495,-450,1050),(-570,1089,198),(990,402,639)),0,6,17⟩
/-- Rotation entry 193 in the panel certificates modulo 83. -/
def e83_193 : Entry := ⟨((495,450,1050),(1110,81,-558),(270,-1158,369)),0,6,18⟩
/-- Rotation entry 194 in the panel certificates modulo 83. -/
def e83_194 : Entry := ⟨((945,-462,666),(-630,225,1050),(510,1134,63)),0,6,28⟩
/-- Rotation entry 195 in the panel certificates modulo 83. -/
def e83_195 : Entry := ⟨((495,-726,-882),(570,990,-495),(-990,207,-726)),0,6,70⟩
/-- Rotation entry 196 in the panel certificates modulo 83. -/
def e83_196 : Entry := ⟨((990,726,207),(-570,495,990),(495,-882,726)),0,6,72⟩
/-- Rotation entry 197 in the panel certificates modulo 83. -/
def e83_197 : Entry := ⟨((270,-1110,-495),(30,513,-1134),(1215,234,138)),0,6,74⟩
/-- Rotation entry 198 in the panel certificates modulo 83. -/
def e83_198 : Entry := ⟨((880,-35,-880),(868,-176,875),(-149,-1232,-100)),2,1,36⟩
/-- Rotation entry 199 in the panel certificates modulo 83. -/
def e83_199 : Entry := ⟨((830,415,830),(830,-830,-415),(-415,-830,830)),3,0,0⟩
/-- Rotation entry 200 in the panel certificates modulo 83. -/
def e83_200 : Entry := ⟨((0,0,1245),(-996,747,0),(747,996,0)),0,1,0⟩
/-- Rotation entry 201 in the panel certificates modulo 83. -/
def e83_201 : Entry := ⟨((-166,-1162,415),(830,-415,-830),(-913,-166,-830)),2,4,0⟩
/-- Rotation entry 202 in the panel certificates modulo 83. -/
def e83_202 : Entry := ⟨((-1050,-495,-450),(630,-450,-975),(225,-1050,630)),0,0,11⟩
/-- Rotation entry 203 in the panel certificates modulo 83. -/
def e83_203 : Entry := ⟨((-450,-975,630),(495,450,1050),(-1050,630,225)),0,0,18⟩
/-- Rotation entry 204 in the panel certificates modulo 83. -/
def e83_204 : Entry := ⟨((30,-1215,270),(-270,-270,-1185),(1215,-30,-270)),0,0,31⟩
/-- Rotation entry 205 in the panel certificates modulo 83. -/
def e83_205 : Entry := ⟨((945,-30,810),(510,-945,-630),(-630,-810,705)),0,0,44⟩
/-- Rotation entry 206 in the panel certificates modulo 83. -/
def e83_206 : Entry := ⟨((-945,-30,810),(-510,-945,-630),(630,-810,705)),0,0,45⟩
/-- Rotation entry 207 in the panel certificates modulo 83. -/
def e83_207 : Entry := ⟨((30,-810,945),(945,630,510),(-810,705,630)),0,0,49⟩
/-- Rotation entry 208 in the panel certificates modulo 83. -/
def e83_208 : Entry := ⟨((630,-945,-510),(810,30,945),(-705,-810,630)),0,0,59⟩
/-- Rotation entry 209 in the panel certificates modulo 83. -/
def e83_209 : Entry := ⟨((270,-705,990),(-1110,270,495),(495,990,570)),0,0,63⟩
/-- Rotation entry 210 in the panel certificates modulo 83. -/
def e83_210 : Entry := ⟨((-740,-980,-205),(-920,565,620),(-395,520,-1060)),2,0,25⟩
/-- Rotation entry 211 in the panel certificates modulo 83. -/
def e83_211 : Entry := ⟨((80,-1195,340),(-1220,-140,-205),(-235,320,1180)),2,0,41⟩
/-- Rotation entry 212 in the panel certificates modulo 83. -/
def e83_212 : Entry := ⟨((1160,-220,-395),(-245,-1220,-40),(380,-115,1180)),2,0,42⟩
/-- Rotation entry 213 in the panel certificates modulo 83. -/
def e83_213 : Entry := ⟨((205,-1220,140),(-340,80,1195),(-1180,-235,-320)),2,0,52⟩
/-- Rotation entry 214 in the panel certificates modulo 83. -/
def e83_214 : Entry := ⟨((445,-880,-760),(-1160,-280,-355),(-80,-835,920)),4,0,25⟩
/-- Rotation entry 215 in the panel certificates modulo 83. -/
def e83_215 : Entry := ⟨((500,-725,880),(-380,800,875),(-1075,-620,100)),4,0,41⟩
/-- Rotation entry 216 in the panel certificates modulo 83. -/
def e83_216 : Entry := ⟨((80,-1160,445),(835,-280,-880),(-920,-355,-760)),4,0,42⟩
/-- Rotation entry 217 in the panel certificates modulo 83. -/
def e83_217 : Entry := ⟨((-920,-760,-355),(-835,880,280),(-80,-445,1160)),4,0,52⟩
/-- Rotation entry 218 in the panel certificates modulo 83. -/
def e83_218 : Entry := ⟨((320,-1085,520),(605,-320,-1040),(1040,520,445)),4,0,74⟩
/-- Rotation entry 219 in the panel certificates modulo 83. -/
def e83_219 : Entry := ⟨((1050,-630,225),(-63,-510,-1134),(666,945,-462)),0,2,17⟩
/-- Rotation entry 220 in the panel certificates modulo 83. -/
def e83_220 : Entry := ⟨((-1089,-450,-402),(570,-495,-990),(198,-1050,639)),0,2,72⟩
/-- Rotation entry 221 in the panel certificates modulo 83. -/
def e83_221 : Entry := ⟨((-1158,-81,450),(369,558,1050),(270,-1110,495)),0,4,77⟩
/-- Rotation entry 222 in the panel certificates modulo 83. -/
def e83_222 : Entry := ⟨((-570,-990,495),(495,-726,-882),(990,-207,726)),0,6,70⟩
/-- Rotation entry 223 in the panel certificates modulo 83. -/
def e83_223 : Entry := ⟨((990,726,207),(570,-495,-990),(495,-882,726)),0,6,72⟩
/-- Rotation entry 224 in the panel certificates modulo 83. -/
def e83_224 : Entry := ⟨((1215,-234,-138),(-30,513,-1134),(270,1110,495)),0,6,79⟩
/-- Rotation entry 225 in the panel certificates modulo 83. -/
def e83_225 : Entry := ⟨((630,-810,705),(945,30,-810),(-510,-945,-630)),0,0,45⟩
/-- Rotation entry 226 in the panel certificates modulo 83. -/
def e83_226 : Entry := ⟨((954,-378,-705),(270,1185,-270),(-753,-54,-990)),0,1,30⟩
/-- Rotation entry 227 in the panel certificates modulo 83. -/
def e83_227 : Entry := ⟨((-207,-726,990),(990,495,570),(-726,882,495)),0,1,77⟩
/-- Rotation entry 228 in the panel certificates modulo 83. -/
def e83_228 : Entry := ⟨((-872,-821,-340),(-835,920,-80),(-304,-172,1195)),2,1,20⟩
/-- Rotation entry 229 in the panel certificates modulo 83. -/
def e83_229 : Entry := ⟨((-1185,-270,-270),(-270,-30,1215),(270,-1215,30)),0,0,1⟩
/-- Rotation entry 230 in the panel certificates modulo 83. -/
def e83_230 : Entry := ⟨((-270,-705,990),(1110,270,495),(-495,990,570)),0,0,66⟩
/-- Rotation entry 231 in the panel certificates modulo 83. -/
def e83_231 : Entry := ⟨((-640,-880,-605),(-605,880,-640),(-880,35,880)),2,0,36⟩
/-- Rotation entry 232 in the panel certificates modulo 83. -/
def e83_232 : Entry := ⟨((-810,-705,630),(-774,18,-975),(-543,1026,450)),0,1,42⟩
/-- Rotation entry 233 in the panel certificates modulo 83. -/
def e83_233 : Entry := ⟨((1040,-676,-107),(-445,-520,-1040),(520,907,-676)),2,6,72⟩
/-- Rotation entry 234 in the panel certificates modulo 83. -/
def e83_234 : Entry := ⟨((1050,-495,450),(-225,-1050,-630),(-630,-450,975)),0,0,5⟩
/-- Rotation entry 235 in the panel certificates modulo 83. -/
def e83_235 : Entry := ⟨((-630,-975,450),(225,-630,-1050),(-1050,450,-495)),0,0,10⟩
/-- Rotation entry 236 in the panel certificates modulo 83. -/
def e83_236 : Entry := ⟨((-510,-630,945),(-630,-705,-810),(-945,810,30)),0,0,41⟩
/-- Rotation entry 237 in the panel certificates modulo 83. -/
def e83_237 : Entry := ⟨((945,-630,510),(-30,-810,-945),(-810,-705,630)),0,0,42⟩
/-- Rotation entry 238 in the panel certificates modulo 83. -/
def e83_238 : Entry := ⟨((-810,-945,30),(-705,630,810),(630,-510,945)),0,0,57⟩
/-- Rotation entry 239 in the panel certificates modulo 83. -/
def e83_239 : Entry := ⟨((280,355,1160),(-835,920,-80),(-880,-760,445)),2,0,20⟩
/-- Rotation entry 240 in the panel certificates modulo 83. -/
def e83_240 : Entry := ⟨((115,-1220,-220),(1180,40,395),(380,245,-1160)),2,0,70⟩
/-- Rotation entry 241 in the panel certificates modulo 83. -/
def e83_241 : Entry := ⟨((225,-630,-1050),(1050,-450,495),(-630,-975,450)),0,0,10⟩
/-- Rotation entry 242 in the panel certificates modulo 83. -/
def e83_242 : Entry := ⟨((-945,-510,630),(-810,630,-705),(30,945,810)),0,0,52⟩
/-- Rotation entry 243 in the panel certificates modulo 83. -/
def e83_243 : Entry := ⟨((-630,-450,975),(-975,-234,-738),(-450,1137,234)),0,6,5⟩
/-- Rotation entry 244 in the panel certificates modulo 83. -/
def e83_244 : Entry := ⟨((-630,-225,1050),(-975,630,-450),(450,1050,495)),0,0,22⟩
/-- Rotation entry 245 in the panel certificates modulo 83. -/
def e83_245 : Entry := ⟨((510,-630,945),(630,-705,-810),(945,810,30)),0,0,48⟩
/-- Rotation entry 246 in the panel certificates modulo 83. -/
def e83_246 : Entry := ⟨((1075,-620,-100),(380,800,-875),(-500,-725,-880)),2,0,50⟩
/-- Rotation entry 247 in the panel certificates modulo 83. -/
def e83_247 : Entry := ⟨((-705,270,990),(630,1062,159),(810,-591,738)),0,6,77⟩
/-- Rotation entry 248 in the panel certificates modulo 83. -/
def e83_248 : Entry := ⟨((-270,-705,-990),(-495,990,-570),(-1110,-270,495)),0,0,83⟩
/-- Rotation entry 249 in the panel certificates modulo 83. -/
def e83_249 : Entry := ⟨((510,-945,-630),(945,-30,810),(630,810,-705)),0,0,44⟩
/-- Rotation entry 250 in the panel certificates modulo 83. -/
def e83_250 : Entry := ⟨((-620,-725,800),(1075,-500,380),(-100,-880,-875)),2,0,77⟩
/-- Rotation entry 251 in the panel certificates modulo 83. -/
def e83_251 : Entry := ⟨((-975,-234,-738),(-630,-450,975),(450,-1137,-234)),0,6,5⟩
/-- Rotation entry 252 in the panel certificates modulo 83. -/
def e83_252 : Entry := ⟨((-830,415,830),(-830,-830,-415),(415,-830,830)),2,0,0⟩
/-- Rotation entry 253 in the panel certificates modulo 83. -/
def e83_253 : Entry := ⟨((0,0,1245),(996,747,0),(-747,996,0)),0,4,0⟩
/-- Rotation entry 254 in the panel certificates modulo 83. -/
def e83_254 : Entry := ⟨((0,-747,996),(0,-996,-747),(-1245,0,0)),0,6,0⟩
/-- Rotation entry 255 in the panel certificates modulo 83. -/
def e83_255 : Entry := ⟨((945,630,510),(810,-705,-630),(30,-810,945)),0,0,49⟩
/-- Rotation entry 256 in the panel certificates modulo 83. -/
def e83_256 : Entry := ⟨((990,570,495),(-705,990,270),(-270,-495,1110)),0,0,75⟩
/-- Rotation entry 257 in the panel certificates modulo 83. -/
def e83_257 : Entry := ⟨((640,-880,605),(-605,-880,-640),(880,35,-880)),4,0,30⟩
/-- Rotation entry 258 in the panel certificates modulo 83. -/
def e83_258 : Entry := ⟨((-565,-980,520),(620,205,1060),(-920,740,395)),4,0,32⟩
/-- Rotation entry 259 in the panel certificates modulo 83. -/
def e83_259 : Entry := ⟨((-620,-1060,-205),(-920,395,740),(-565,520,-980)),4,0,35⟩
/-- Rotation entry 260 in the panel certificates modulo 83. -/
def e83_260 : Entry := ⟨((1050,225,630),(-495,1050,450),(450,630,-975)),0,0,13⟩
/-- Rotation entry 261 in the panel certificates modulo 83. -/
def e83_261 : Entry := ⟨((-620,-1060,-205),(-920,395,740),(565,-520,980)),4,0,35⟩
/-- Rotation entry 262 in the panel certificates modulo 83. -/
def e83_262 : Entry := ⟨((1040,-605,-320),(445,1040,-520),(520,320,1085)),4,0,71⟩
/-- Rotation entry 263 in the panel certificates modulo 83. -/
def e83_263 : Entry := ⟨((378,-954,-705),(54,753,-990),(1185,270,270)),0,4,1⟩
/-- Rotation entry 264 in the panel certificates modulo 83. -/
def e83_264 : Entry := ⟨((-270,-30,1215),(-1110,513,-234),(-495,-1134,-138)),0,6,1⟩
/-- Rotation entry 265 in the panel certificates modulo 83. -/
def e83_265 : Entry := ⟨((990,54,753),(705,378,-954),(-270,1185,270)),0,6,36⟩
/-- Rotation entry 266 in the panel certificates modulo 83. -/
def e83_266 : Entry := ⟨((-225,-1050,-630),(1050,-495,450),(-630,-450,975)),0,0,5⟩
/-- Rotation entry 267 in the panel certificates modulo 83. -/
def e83_267 : Entry := ⟨((270,-705,-990),(-1110,270,-495),(-495,-990,570)),0,0,82⟩
/-- Rotation entry 268 in the panel certificates modulo 83. -/
def e83_268 : Entry := ⟨((-835,-920,-80),(-280,355,-1160),(880,-760,-445)),4,0,14⟩
/-- Rotation entry 269 in the panel certificates modulo 83. -/
def e83_269 : Entry := ⟨((-520,-395,1060),(-565,-920,-620),(980,-740,205)),4,0,16⟩
/-- Rotation entry 270 in the panel certificates modulo 83. -/
def e83_270 : Entry := ⟨((-380,-1180,-115),(-245,-40,1220),(1160,-395,220)),4,0,46⟩
/-- Rotation entry 271 in the panel certificates modulo 83. -/
def e83_271 : Entry := ⟨((-245,380,1160),(-1220,-115,-220),(40,-1180,395)),4,0,78⟩
/-- Rotation entry 272 in the panel certificates modulo 83. -/
def e83_272 : Entry := ⟨((-570,-198,1089),(-990,639,-402),(495,1050,450)),0,6,20⟩
/-- Rotation entry 273 in the panel certificates modulo 83. -/
def e83_273 : Entry := ⟨((-705,-954,-378),(990,-753,54),(-270,-270,1185)),0,6,32⟩
/-- Rotation entry 274 in the panel certificates modulo 83. -/
def e83_274 : Entry := ⟨((630,-975,450),(-225,-630,-1050),(1050,450,-495)),0,0,7⟩
/-- Rotation entry 275 in the panel certificates modulo 83. -/
def e83_275 : Entry := ⟨((270,-990,705),(495,-570,-990),(-1110,-495,-270)),0,0,84⟩
/-- Rotation entry 276 in the panel certificates modulo 83. -/
def e83_276 : Entry := ⟨((-395,-1060,-520),(-740,-205,980),(920,-620,565)),4,0,21⟩
/-- Rotation entry 277 in the panel certificates modulo 83. -/
def e83_277 : Entry := ⟨((740,-980,205),(-395,-520,-1060),(-920,-565,620)),4,0,23⟩
/-- Rotation entry 278 in the panel certificates modulo 83. -/
def e83_278 : Entry := ⟨((-740,395,920),(-980,-520,-565),(205,-1060,620)),4,0,29⟩
/-- Rotation entry 279 in the panel certificates modulo 83. -/
def e83_279 : Entry := ⟨((-640,-605,880),(-880,880,-35),(605,640,880)),4,0,33⟩
/-- Rotation entry 280 in the panel certificates modulo 83. -/
def e83_280 : Entry := ⟨((-620,-1075,-100),(-725,500,-880),(-800,380,875)),4,0,38⟩
/-- Rotation entry 281 in the panel certificates modulo 83. -/
def e83_281 : Entry := ⟨((-280,-1205,-140),(-715,280,-980),(980,-140,-755)),4,0,75⟩
/-- Rotation entry 282 in the panel certificates modulo 83. -/
def e83_282 : Entry := ⟨((-378,705,954),(1185,270,270),(54,-990,753)),0,3,1⟩
/-- Rotation entry 283 in the panel certificates modulo 83. -/
def e83_283 : Entry := ⟨((-378,-705,954),(54,990,753),(-1185,270,-270)),0,3,3⟩
/-- Rotation entry 284 in the panel certificates modulo 83. -/
def e83_284 : Entry := ⟨((-975,-630,-450),(-738,975,234),(-234,-450,1137)),0,3,28⟩
/-- Rotation entry 285 in the panel certificates modulo 83. -/
def e83_285 : Entry := ⟨((1215,-270,30),(234,1110,513),(-138,-495,1134)),0,3,30⟩
/-- Rotation entry 286 in the panel certificates modulo 83. -/
def e83_286 : Entry := ⟨((753,-990,-54),(954,705,378),(270,270,-1185)),0,3,32⟩
/-- Rotation entry 287 in the panel certificates modulo 83. -/
def e83_287 : Entry := ⟨((1215,270,30),(138,-495,-1134),(234,-1110,513)),0,3,36⟩
/-- Rotation entry 288 in the panel certificates modulo 83. -/
def e83_288 : Entry := ⟨((705,-630,810),(1026,450,-543),(18,-975,-774)),0,3,39⟩
/-- Rotation entry 289 in the panel certificates modulo 83. -/
def e83_289 : Entry := ⟨((543,-450,1026),(774,975,18),(810,-630,-705)),0,3,46⟩
/-- Rotation entry 290 in the panel certificates modulo 83. -/
def e83_290 : Entry := ⟨((1089,-450,-402),(-570,-495,-990),(-198,-1050,639)),0,3,69⟩
/-- Rotation entry 291 in the panel certificates modulo 83. -/
def e83_291 : Entry := ⟨((990,-705,-270),(-738,-810,-591),(-159,-630,1062)),0,3,70⟩
/-- Rotation entry 292 in the panel certificates modulo 83. -/
def e83_292 : Entry := ⟨((-753,-270,954),(54,1185,378),(-990,270,-705)),0,3,72⟩
/-- Rotation entry 293 in the panel certificates modulo 83. -/
def e83_293 : Entry := ⟨((-639,-1050,-198),(-402,450,-1089),(990,-495,-570)),0,3,76⟩
/-- Rotation entry 294 in the panel certificates modulo 83. -/
def e83_294 : Entry := ⟨((-378,-1185,54),(705,-270,-990),(-954,270,-753)),0,3,77⟩
/-- Rotation entry 295 in the panel certificates modulo 83. -/
def e83_295 : Entry := ⟨((378,-1185,-54),(954,270,753),(705,270,-990)),0,3,79⟩
/-- Rotation entry 296 in the panel certificates modulo 83. -/
def e83_296 : Entry := ⟨((-270,-786,-927),(-1215,198,186),(-30,-945,810)),0,6,46⟩
/-- Rotation entry 297 in the panel certificates modulo 83. -/
def e83_297 : Entry := ⟨((705,270,990),(-630,1062,159),(-810,-591,738)),0,6,76⟩
/-- Rotation entry 298 in the panel certificates modulo 83. -/
def e83_298 : Entry := ⟨((-270,-1110,-495),(-30,513,-1134),(-1215,234,138)),0,6,79⟩
/-- Rotation entry 299 in the panel certificates modulo 83. -/
def e83_299 : Entry := ⟨((1165,-220,380),(404,115,-1172),(-172,-1220,-179)),4,3,20⟩
/-- Rotation entry 300 in the panel certificates modulo 83. -/
def e83_300 : Entry := ⟨((1160,157,424),(395,-920,-740),(-220,-824,907)),4,6,3⟩
/-- Rotation entry 301 in the panel certificates modulo 83. -/
def e83_301 : Entry := ⟨((-1220,107,224),(-245,-700,-1000),(40,-1024,707)),4,6,36⟩
/-- Rotation entry 302 in the panel certificates modulo 83. -/
def e83_302 : Entry := ⟨((340,-544,1067),(80,1117,544),(1195,80,-340)),4,6,39⟩
/-- Rotation entry 303 in the panel certificates modulo 83. -/
def e83_303 : Entry := ⟨((-1180,-269,292),(-380,500,-1075),(115,-1108,-556)),4,6,69⟩
/-- Rotation entry 304 in the panel certificates modulo 83. -/
def e83_304 : Entry := ⟨((-875,-448,764),(-800,-61,-952),(-380,1160,245)),4,6,72⟩
/-- Rotation entry 305 in the panel certificates modulo 83. -/
def e83_305 : Entry := ⟨((-270,-30,1215),(-1185,-270,-270),(-270,1215,-30)),0,0,1⟩
/-- Rotation entry 306 in the panel certificates modulo 83. -/
def e83_306 : Entry := ⟨((-270,-1215,-30),(1185,-270,270),(-270,30,1215)),0,0,3⟩
/-- Rotation entry 307 in the panel certificates modulo 83. -/
def e83_307 : Entry := ⟨((270,-30,1215),(1185,-270,-270),(270,1215,-30)),0,0,4⟩
/-- Rotation entry 308 in the panel certificates modulo 83. -/
def e83_308 : Entry := ⟨((-1220,-235,80),(-205,1180,340),(140,-320,1195)),4,0,24⟩
/-- Rotation entry 309 in the panel certificates modulo 83. -/
def e83_309 : Entry := ⟨((-920,395,740),(-620,-1060,-205),(565,-520,980)),4,0,35⟩
/-- Rotation entry 310 in the panel certificates modulo 83. -/
def e83_310 : Entry := ⟨((-380,-1180,-115),(1160,-395,220),(-245,-40,1220)),4,0,46⟩
/-- Rotation entry 311 in the panel certificates modulo 83. -/
def e83_311 : Entry := ⟨((-715,-980,280),(980,-755,-140),(280,140,1205)),4,0,77⟩
/-- Rotation entry 312 in the panel certificates modulo 83. -/
def e83_312 : Entry := ⟨((-140,-280,1205),(-755,980,140),(-980,-715,-280)),4,0,82⟩
/-- Rotation entry 313 in the panel certificates modulo 83. -/
def e83_313 : Entry := ⟨((-500,-1075,380),(-725,620,800),(-880,100,-875)),4,0,83⟩
/-- Rotation entry 314 in the panel certificates modulo 83. -/
def e83_314 : Entry := ⟨((1050,-630,225),(126,-225,-1218),(-657,-1050,126)),0,3,17⟩
/-- Rotation entry 315 in the panel certificates modulo 83. -/
def e83_315 : Entry := ⟨((-666,-945,-462),(1050,-630,-225),(-63,-510,1134)),0,3,18⟩
/-- Rotation entry 316 in the panel certificates modulo 83. -/
def e83_316 : Entry := ⟨((630,-1050,-225),(-225,126,-1218),(-1050,-657,126)),0,6,26⟩
/-- Rotation entry 317 in the panel certificates modulo 83. -/
def e83_317 : Entry := ⟨((-630,225,1050),(945,-462,666),(-510,-1134,-63)),0,6,28⟩
/-- Rotation entry 318 in the panel certificates modulo 83. -/
def e83_318 : Entry := ⟨((913,-830,166),(166,415,1162),(-830,-830,415)),1,3,0⟩
/-- Rotation entry 319 in the panel certificates modulo 83. -/
def e83_319 : Entry := ⟨((-630,510,945),(-705,630,-810),(-810,-945,-30)),0,0,39⟩
/-- Rotation entry 320 in the panel certificates modulo 83. -/
def e83_320 : Entry := ⟨((-30,-945,810),(810,-630,-705),(945,510,630)),0,0,46⟩
/-- Rotation entry 321 in the panel certificates modulo 83. -/
def e83_321 : Entry := ⟨((-945,630,510),(-810,-705,-630),(-30,-810,945)),0,0,56⟩
/-- Rotation entry 322 in the panel certificates modulo 83. -/
def e83_322 : Entry := ⟨((-705,270,990),(-270,1110,-495),(-990,-495,-570)),0,0,77⟩
/-- Rotation entry 323 in the panel certificates modulo 83. -/
def e83_323 : Entry := ⟨((-1110,495,270),(495,570,990),(-270,-990,705)),0,0,81⟩
/-- Rotation entry 324 in the panel certificates modulo 83. -/
def e83_324 : Entry := ⟨((520,-395,1060),(565,-920,-620),(-980,-740,205)),1,0,17⟩
/-- Rotation entry 325 in the panel certificates modulo 83. -/
def e83_325 : Entry := ⟨((835,-920,-80),(280,355,-1160),(-880,-760,-445)),1,0,19⟩
/-- Rotation entry 326 in the panel certificates modulo 83. -/
def e83_326 : Entry := ⟨((-235,80,1220),(-320,1195,-140),(-1180,-340,-205)),1,0,20⟩
/-- Rotation entry 327 in the panel certificates modulo 83. -/
def e83_327 : Entry := ⟨((-445,-880,-760),(1160,-280,-355),(80,-835,920)),1,0,24⟩
/-- Rotation entry 328 in the panel certificates modulo 83. -/
def e83_328 : Entry := ⟨((1220,-235,80),(205,1180,340),(-140,-320,1195)),1,0,25⟩
/-- Rotation entry 329 in the panel certificates modulo 83. -/
def e83_329 : Entry := ⟨((-740,-980,205),(395,-520,-1060),(920,-565,620)),1,0,26⟩
/-- Rotation entry 330 in the panel certificates modulo 83. -/
def e83_330 : Entry := ⟨((395,-1060,-520),(740,-205,980),(-920,-620,565)),1,0,28⟩
/-- Rotation entry 331 in the panel certificates modulo 83. -/
def e83_331 : Entry := ⟨((920,395,740),(620,-1060,-205),(-565,-520,980)),1,0,30⟩
/-- Rotation entry 332 in the panel certificates modulo 83. -/
def e83_332 : Entry := ⟨((640,-605,880),(880,880,-35),(-605,640,880)),1,0,32⟩
/-- Rotation entry 333 in the panel certificates modulo 83. -/
def e83_333 : Entry := ⟨((-640,-880,605),(605,-880,-640),(-880,35,-880)),1,0,35⟩
/-- Rotation entry 334 in the panel certificates modulo 83. -/
def e83_334 : Entry := ⟨((740,395,920),(980,-520,-565),(-205,-1060,620)),1,0,36⟩
/-- Rotation entry 335 in the panel certificates modulo 83. -/
def e83_335 : Entry := ⟨((-140,-1220,205),(1195,-80,340),(-320,235,1180)),1,0,38⟩
/-- Rotation entry 336 in the panel certificates modulo 83. -/
def e83_336 : Entry := ⟨((380,-1180,-115),(-1160,-395,220),(245,-40,1220)),1,0,43⟩
/-- Rotation entry 337 in the panel certificates modulo 83. -/
def e83_337 : Entry := ⟨((-760,-355,920),(-880,-280,-835),(-445,1160,80)),1,0,50⟩
/-- Rotation entry 338 in the panel certificates modulo 83. -/
def e83_338 : Entry := ⟨((80,-1195,-340),(1220,140,-205),(-235,320,-1180)),1,0,55⟩
/-- Rotation entry 339 in the panel certificates modulo 83. -/
def e83_339 : Entry := ⟨((-1040,-605,-320),(-445,1040,-520),(-520,320,1085)),1,0,70⟩
/-- Rotation entry 340 in the panel certificates modulo 83. -/
def e83_340 : Entry := ⟨((245,380,1160),(1220,-115,-220),(-40,-1180,395)),1,0,75⟩
/-- Rotation entry 341 in the panel certificates modulo 83. -/
def e83_341 : Entry := ⟨((715,-980,280),(-980,-755,-140),(-280,140,1205)),1,0,76⟩
/-- Rotation entry 342 in the panel certificates modulo 83. -/
def e83_342 : Entry := ⟨((-715,-280,980),(980,140,755),(-280,1205,140)),1,0,78⟩
/-- Rotation entry 343 in the panel certificates modulo 83. -/
def e83_343 : Entry := ⟨((-320,-1085,520),(-605,-320,-1040),(-1040,520,445)),1,0,79⟩
/-- Rotation entry 344 in the panel certificates modulo 83. -/
def e83_344 : Entry := ⟨((500,-1075,380),(725,620,800),(880,100,-875)),1,0,82⟩
/-- Rotation entry 345 in the panel certificates modulo 83. -/
def e83_345 : Entry := ⟨((140,-280,1205),(755,980,140),(980,-715,-280)),1,0,83⟩
/-- Rotation entry 346 in the panel certificates modulo 83. -/
def e83_346 : Entry := ⟨((666,-945,-462),(-1050,-630,-225),(63,-510,1134)),0,2,15⟩
/-- Rotation entry 347 in the panel certificates modulo 83. -/
def e83_347 : Entry := ⟨((-1050,-630,225),(-126,-225,-1218),(657,-1050,126)),0,2,16⟩
/-- Rotation entry 348 in the panel certificates modulo 83. -/
def e83_348 : Entry := ⟨((975,-630,-450),(738,975,234),(234,-450,1137)),0,2,21⟩
/-- Rotation entry 349 in the panel certificates modulo 83. -/
def e83_349 : Entry := ⟨((-1215,270,30),(-138,-495,-1134),(-234,-1110,513)),0,2,29⟩
/-- Rotation entry 350 in the panel certificates modulo 83. -/
def e83_350 : Entry := ⟨((-753,-990,-54),(-954,705,378),(-270,270,-1185)),0,2,33⟩
/-- Rotation entry 351 in the panel certificates modulo 83. -/
def e83_351 : Entry := ⟨((753,-270,954),(-54,1185,378),(990,270,-705)),0,2,69⟩
/-- Rotation entry 352 in the panel certificates modulo 83. -/
def e83_352 : Entry := ⟨((-990,-705,-270),(738,-810,-591),(159,-630,1062)),0,2,71⟩
/-- Rotation entry 353 in the panel certificates modulo 83. -/
def e83_353 : Entry := ⟨((-378,-1185,-54),(-954,270,753),(-705,270,-990)),0,2,74⟩
/-- Rotation entry 354 in the panel certificates modulo 83. -/
def e83_354 : Entry := ⟨((570,-198,1089),(990,639,-402),(-495,1050,450)),0,6,13⟩
/-- Rotation entry 355 in the panel certificates modulo 83. -/
def e83_355 : Entry := ⟨((-495,450,1050),(-1110,81,-558),(-270,-1158,369)),0,6,15⟩
/-- Rotation entry 356 in the panel certificates modulo 83. -/
def e83_356 : Entry := ⟨((495,-450,1050),(570,1089,198),(-990,402,639)),0,6,16⟩
/-- Rotation entry 357 in the panel certificates modulo 83. -/
def e83_357 : Entry := ⟨((630,225,1050),(-945,-462,666),(510,-1134,-63)),0,6,21⟩
/-- Rotation entry 358 in the panel certificates modulo 83. -/
def e83_358 : Entry := ⟨((-630,-1050,-225),(225,126,-1218),(1050,-657,126)),0,6,23⟩
/-- Rotation entry 359 in the panel certificates modulo 83. -/
def e83_359 : Entry := ⟨((705,-954,-378),(-990,-753,54),(270,-270,1185)),0,6,33⟩
/-- Rotation entry 360 in the panel certificates modulo 83. -/
def e83_360 : Entry := ⟨((570,-990,495),(-495,-726,-882),(-990,-207,726)),0,6,71⟩
/-- Rotation entry 361 in the panel certificates modulo 83. -/
def e83_361 : Entry := ⟨((-1165,-220,380),(-404,115,-1172),(172,-1220,-179)),1,2,13⟩
/-- Rotation entry 362 in the panel certificates modulo 83. -/
def e83_362 : Entry := ⟨((1220,107,224),(245,-700,-1000),(-40,-1024,707)),1,6,29⟩
/-- Rotation entry 363 in the panel certificates modulo 83. -/
def e83_363 : Entry := ⟨((875,-448,764),(800,-61,-952),(380,1160,245)),1,6,69⟩
/-- Rotation entry 364 in the panel certificates modulo 83. -/
def e83_364 : Entry := ⟨((-630,-1050,-225),(975,-450,-630),(-450,495,-1050)),0,0,23⟩
/-- Rotation entry 365 in the panel certificates modulo 83. -/
def e83_365 : Entry := ⟨((-880,-445,-760),(-835,80,920),(280,-1160,355)),1,0,16⟩
/-- Rotation entry 366 in the panel certificates modulo 83. -/
def e83_366 : Entry := ⟨((620,-1060,-205),(920,395,740),(-565,-520,980)),1,0,30⟩
/-- Rotation entry 367 in the panel certificates modulo 83. -/
def e83_367 : Entry := ⟨((620,-1075,-100),(725,500,-880),(800,380,875)),1,0,39⟩
/-- Rotation entry 368 in the panel certificates modulo 83. -/
def e83_368 : Entry := ⟨((280,-1205,-140),(715,280,-980),(-980,-140,-755)),1,0,78⟩
/-- Rotation entry 369 in the panel certificates modulo 83. -/
def e83_369 : Entry := ⟨((378,-705,954),(-54,990,753),(1185,270,-270)),0,2,2⟩
/-- Rotation entry 370 in the panel certificates modulo 83. -/
def e83_370 : Entry := ⟨((378,705,954),(-1185,270,270),(-54,-990,753)),0,2,4⟩
/-- Rotation entry 371 in the panel certificates modulo 83. -/
def e83_371 : Entry := ⟨((-1215,-270,30),(-234,1110,513),(138,-495,1134)),0,2,35⟩
/-- Rotation entry 372 in the panel certificates modulo 83. -/
def e83_372 : Entry := ⟨((-705,-630,810),(-1026,450,-543),(-18,-975,-774)),0,2,38⟩
/-- Rotation entry 373 in the panel certificates modulo 83. -/
def e83_373 : Entry := ⟨((-543,-450,1026),(-774,975,18),(-810,-630,-705)),0,2,43⟩
/-- Rotation entry 374 in the panel certificates modulo 83. -/
def e83_374 : Entry := ⟨((378,-1185,54),(-705,-270,-990),(954,270,-753)),0,2,76⟩
/-- Rotation entry 375 in the panel certificates modulo 83. -/
def e83_375 : Entry := ⟨((270,-30,1215),(1110,513,-234),(495,-1134,-138)),0,6,4⟩
/-- Rotation entry 376 in the panel certificates modulo 83. -/
def e83_376 : Entry := ⟨((630,-1050,225),(945,666,462),(510,63,-1134)),0,6,25⟩
/-- Rotation entry 377 in the panel certificates modulo 83. -/
def e83_377 : Entry := ⟨((-30,270,1215),(945,-786,198),(-810,-927,186)),0,6,35⟩
/-- Rotation entry 378 in the panel certificates modulo 83. -/
def e83_378 : Entry := ⟨((270,-786,-927),(1215,198,186),(30,-945,810)),0,6,43⟩
/-- Rotation entry 379 in the panel certificates modulo 83. -/
def e83_379 : Entry := ⟨((-1160,157,424),(-395,-920,-740),(220,-824,907)),1,6,2⟩
/-- Rotation entry 380 in the panel certificates modulo 83. -/
def e83_380 : Entry := ⟨((-340,-544,1067),(-80,1117,544),(-1195,80,-340)),1,6,38⟩
/-- Rotation entry 381 in the panel certificates modulo 83. -/
def e83_381 : Entry := ⟨((1180,-269,292),(380,500,-1075),(-115,-1108,-556)),1,6,72⟩
/-- Rotation entry 382 in the panel certificates modulo 83. -/
def e83_382 : Entry := ⟨((0,-1245,0),(747,0,996),(-996,0,747)),0,2,0⟩
/-- Rotation entry 383 in the panel certificates modulo 83. -/
def e83_383 : Entry := ⟨((270,-1215,-30),(270,30,1215),(-1185,-270,270)),0,0,2⟩
/-- Rotation entry 384 in the panel certificates modulo 83. -/
def e83_384 : Entry := ⟨((-1185,270,270),(270,1215,-30),(270,-30,1215)),0,0,4⟩
/-- Rotation entry 385 in the panel certificates modulo 83. -/
def e83_385 : Entry := ⟨((-975,-450,-630),(630,-1050,-225),(-450,-495,1050)),0,0,26⟩
/-- Rotation entry 386 in the panel certificates modulo 83. -/
def e83_386 : Entry := ⟨((-975,-630,-450),(-450,1050,-495),(630,-225,-1050)),0,0,28⟩
/-- Rotation entry 387 in the panel certificates modulo 83. -/
def e83_387 : Entry := ⟨((-1215,30,-270),(270,270,-1185),(30,-1215,-270)),0,0,32⟩
/-- Rotation entry 388 in the panel certificates modulo 83. -/
def e83_388 : Entry := ⟨((-1215,-270,-30),(-30,270,-1215),(-270,1185,270)),0,0,36⟩
/-- Rotation entry 389 in the panel certificates modulo 83. -/
def e83_389 : Entry := ⟨((-990,570,495),(705,990,270),(270,-495,1110)),0,0,78⟩
/-- Rotation entry 390 in the panel certificates modulo 83. -/
def e83_390 : Entry := ⟨((-205,-1180,-340),(1220,-235,80),(140,320,-1195)),1,0,25⟩
/-- Rotation entry 391 in the panel certificates modulo 83. -/
def e83_391 : Entry := ⟨((380,-1180,-115),(245,-40,1220),(-1160,-395,220)),1,0,43⟩
/-- Rotation entry 392 in the panel certificates modulo 83. -/
def e83_392 : Entry := ⟨((-945,-462,666),(630,225,1050),(-510,1134,63)),0,6,21⟩
/-- Rotation entry 393 in the panel certificates modulo 83. -/
def e83_393 : Entry := ⟨((-990,54,753),(-705,378,-954),(270,1185,270)),0,6,29⟩
/-- Rotation entry 394 in the panel certificates modulo 83. -/
def e83_394 : Entry := ⟨((-990,726,207),(570,495,990),(-495,-882,726)),0,6,69⟩
/-- Rotation entry 395 in the panel certificates modulo 83. -/
def e83_395 : Entry := ⟨((-1050,-495,450),(225,-1050,-630),(630,-450,975)),0,0,12⟩
/-- Rotation entry 396 in the panel certificates modulo 83. -/
def e83_396 : Entry := ⟨((-810,-630,-705),(-30,945,-810),(945,-510,-630)),0,0,43⟩
/-- Rotation entry 397 in the panel certificates modulo 83. -/
def e83_397 : Entry := ⟨((-990,-570,-495),(270,495,-1110),(-705,990,270)),0,0,75⟩
/-- Rotation entry 398 in the panel certificates modulo 83. -/
def e83_398 : Entry := ⟨((-220,-640,-1045),(-1165,-220,380),(380,-1045,560)),1,0,13⟩
/-- Rotation entry 399 in the panel certificates modulo 83. -/
def e83_399 : Entry := ⟨((565,-980,520),(-620,205,1060),(920,740,395)),1,0,33⟩
/-- Rotation entry 400 in the panel certificates modulo 83. -/
def e83_400 : Entry := ⟨((-378,-954,-705),(-54,753,-990),(-1185,270,270)),0,1,4⟩
/-- Rotation entry 401 in the panel certificates modulo 83. -/
def e83_401 : Entry := ⟨((-1089,198,-570),(402,-639,-990),(-450,-1050,495)),0,1,21⟩
/-- Rotation entry 402 in the panel certificates modulo 83. -/
def e83_402 : Entry := ⟨((-753,-54,990),(270,1185,270),(954,-378,705)),0,1,29⟩
/-- Rotation entry 403 in the panel certificates modulo 83. -/
def e83_403 : Entry := ⟨((-159,-1062,-630),(-738,591,-810),(990,270,-705)),0,1,69⟩
/-- Rotation entry 404 in the panel certificates modulo 83. -/
def e83_404 : Entry := ⟨((570,-990,495),(198,639,1050),(-1089,-402,450)),0,1,71⟩
/-- Rotation entry 405 in the panel certificates modulo 83. -/
def e83_405 : Entry := ⟨((-990,-495,570),(207,726,990),(726,-882,495)),0,1,74⟩
/-- Rotation entry 406 in the panel certificates modulo 83. -/
def e83_406 : Entry := ⟨((-990,726,207),(-570,-495,-990),(-495,-882,726)),0,6,69⟩
/-- Rotation entry 407 in the panel certificates modulo 83. -/
def e83_407 : Entry := ⟨((-1050,225,630),(495,1050,450),(-450,630,-975)),0,0,20⟩
/-- Rotation entry 408 in the panel certificates modulo 83. -/
def e83_408 : Entry := ⟨((-495,-270,-1110),(-990,705,270),(-570,-990,495)),0,0,70⟩
/-- Rotation entry 409 in the panel certificates modulo 83. -/
def e83_409 : Entry := ⟨((565,-980,520),(-620,205,1060),(-920,-740,-395)),1,0,33⟩
/-- Rotation entry 410 in the panel certificates modulo 83. -/
def e83_410 : Entry := ⟨((920,-760,-355),(835,880,280),(80,-445,1160)),1,0,53⟩
/-- Rotation entry 411 in the panel certificates modulo 83. -/
def e83_411 : Entry := ⟨((-510,-630,945),(630,705,810),(-945,810,30)),0,0,41⟩
/-- Rotation entry 412 in the panel certificates modulo 83. -/
def e83_412 : Entry := ⟨((-270,-1185,-270),(705,-378,954),(-990,54,753)),0,6,29⟩
/-- Rotation entry 413 in the panel certificates modulo 83. -/
def e83_413 : Entry := ⟨((-1215,-234,-138),(30,513,-1134),(-270,1110,495)),0,6,74⟩
/-- Rotation entry 414 in the panel certificates modulo 83. -/
def e83_414 : Entry := ⟨((-225,-630,-1050),(630,-975,450),(-1050,-450,495)),0,0,7⟩
/-- Rotation entry 415 in the panel certificates modulo 83. -/
def e83_415 : Entry := ⟨((-975,450,-630),(-450,495,1050),(-630,-1050,225)),0,0,24⟩
/-- Rotation entry 416 in the panel certificates modulo 83. -/
def e83_416 : Entry := ⟨((630,-225,1050),(450,-1050,-495),(-975,-630,450)),0,0,27⟩
/-- Rotation entry 417 in the panel certificates modulo 83. -/
def e83_417 : Entry := ⟨((630,-705,-810),(510,-630,945),(-945,-810,-30)),0,0,48⟩
/-- Rotation entry 418 in the panel certificates modulo 83. -/
def e83_418 : Entry := ⟨((-810,-630,705),(945,-510,630),(30,-945,-810)),0,0,53⟩
/-- Rotation entry 419 in the panel certificates modulo 83. -/
def e83_419 : Entry := ⟨((-510,-630,-945),(-945,810,-30),(630,705,-810)),0,0,55⟩
/-- Rotation entry 420 in the panel certificates modulo 83. -/
def e83_420 : Entry := ⟨((-810,-705,-630),(-945,630,510),(30,810,-945)),0,0,56⟩
/-- Rotation entry 421 in the panel certificates modulo 83. -/
def e83_421 : Entry := ⟨((-705,-630,-810),(630,510,-945),(-810,945,-30)),0,0,60⟩
/-- Rotation entry 422 in the panel certificates modulo 83. -/
def e83_422 : Entry := ⟨((-1110,270,495),(270,-705,990),(-495,-990,-570)),0,0,63⟩
/-- Rotation entry 423 in the panel certificates modulo 83. -/
def e83_423 : Entry := ⟨((-980,-205,-740),(520,-1060,-395),(-565,-620,920)),3,0,20⟩
/-- Rotation entry 424 in the panel certificates modulo 83. -/
def e83_424 : Entry := ⟨((-1160,-355,280),(-80,920,835),(445,-760,880)),3,0,21⟩
/-- Rotation entry 425 in the panel certificates modulo 83. -/
def e83_425 : Entry := ⟨((640,-880,-605),(605,880,-640),(880,35,880)),3,0,29⟩
/-- Rotation entry 426 in the panel certificates modulo 83. -/
def e83_426 : Entry := ⟨((-245,-1000,700),(700,-700,-755),(1000,245,700)),3,0,33⟩
/-- Rotation entry 427 in the panel certificates modulo 83. -/
def e83_427 : Entry := ⟨((-1180,115,380),(395,220,1160),(-40,-1220,245)),3,0,50⟩
/-- Rotation entry 428 in the panel certificates modulo 83. -/
def e83_428 : Entry := ⟨((-1180,40,395),(380,-245,1160),(-115,-1220,-220)),3,0,71⟩
/-- Rotation entry 429 in the panel certificates modulo 83. -/
def e83_429 : Entry := ⟨((980,-755,140),(-280,-140,1205),(-715,-980,-280)),3,0,74⟩
/-- Rotation entry 430 in the panel certificates modulo 83. -/
def e83_430 : Entry := ⟨((-320,-520,-1085),(1040,445,-520),(605,-1040,320)),3,0,78⟩
/-- Rotation entry 431 in the panel certificates modulo 83. -/
def e83_431 : Entry := ⟨((245,-1160,380),(-40,-395,-1180),(1220,220,-115)),3,0,79⟩
/-- Rotation entry 432 in the panel certificates modulo 83. -/
def e83_432 : Entry := ⟨((-462,-666,945),(-225,1050,630),(-1134,63,-510)),0,1,12⟩
/-- Rotation entry 433 in the panel certificates modulo 83. -/
def e83_433 : Entry := ⟨((-1050,-225,-630),(-666,462,945),(-63,-1134,510)),0,1,13⟩
/-- Rotation entry 434 in the panel certificates modulo 83. -/
def e83_434 : Entry := ⟨((-975,-450,630),(774,-543,810),(18,-1026,-705)),0,1,25⟩
/-- Rotation entry 435 in the panel certificates modulo 83. -/
def e83_435 : Entry := ⟨((-186,-198,1215),(927,786,270),(-810,945,30)),0,1,38⟩
/-- Rotation entry 436 in the panel certificates modulo 83. -/
def e83_436 : Entry := ⟨((81,-942,810),(1242,81,-30),(-30,810,945)),0,1,47⟩
/-- Rotation entry 437 in the panel certificates modulo 83. -/
def e83_437 : Entry := ⟨((558,-1110,81),(1050,495,-450),(-369,-270,-1158)),0,3,12⟩
/-- Rotation entry 438 in the panel certificates modulo 83. -/
def e83_438 : Entry := ⟨((-234,-975,-738),(450,630,-975),(1137,-450,234)),0,3,13⟩
/-- Rotation entry 439 in the panel certificates modulo 83. -/
def e83_439 : Entry := ⟨((-81,-1110,558),(-1158,270,369),(450,495,1050)),0,3,25⟩
/-- Rotation entry 440 in the panel certificates modulo 83. -/
def e83_440 : Entry := ⟨((810,-945,-30),(-81,-30,-1242),(-942,-810,81)),0,3,38⟩
/-- Rotation entry 441 in the panel certificates modulo 83. -/
def e83_441 : Entry := ⟨((-945,-630,510),(-666,1050,63),(462,225,1134)),0,3,47⟩
/-- Rotation entry 442 in the panel certificates modulo 83. -/
def e83_442 : Entry := ⟨((-126,-657,1050),(1218,126,225),(-225,1050,630)),0,4,12⟩
/-- Rotation entry 443 in the panel certificates modulo 83. -/
def e83_443 : Entry := ⟨((126,-1218,225),(-657,126,1050),(1050,225,630)),0,4,13⟩
/-- Rotation entry 444 in the panel certificates modulo 83. -/
def e83_444 : Entry := ⟨((-630,-510,-945),(1071,-378,-510),(-78,-1071,630)),0,4,38⟩
/-- Rotation entry 445 in the panel certificates modulo 83. -/
def e83_445 : Entry := ⟨((810,-705,630),(774,18,-975),(-543,-1026,-450)),0,4,47⟩
/-- Rotation entry 446 in the panel certificates modulo 83. -/
def e83_446 : Entry := ⟨((-1134,-513,-30),(-495,1110,-270),(-138,234,1215)),0,4,69⟩
/-- Rotation entry 447 in the panel certificates modulo 83. -/
def e83_447 : Entry := ⟨((207,-726,990),(-990,495,570),(726,882,495)),0,4,76⟩
/-- Rotation entry 448 in the panel certificates modulo 83. -/
def e83_448 : Entry := ⟨((-270,-927,786),(-30,810,945),(-1215,186,-198)),0,6,47⟩
/-- Rotation entry 449 in the panel certificates modulo 83. -/
def e83_449 : Entry := ⟨((-810,-591,738),(-630,1062,159),(705,270,990)),0,6,76⟩
/-- Rotation entry 450 in the panel certificates modulo 83. -/
def e83_450 : Entry := ⟨((140,-764,-973),(205,980,-740),(-1220,77,-236)),3,6,12⟩
/-- Rotation entry 451 in the panel certificates modulo 83. -/
def e83_451 : Entry := ⟨((-1205,56,-308),(280,-355,-1160),(-140,-1192,331)),3,6,13⟩
/-- Rotation entry 452 in the panel certificates modulo 83. -/
def e83_452 : Entry := ⟨((-1040,-676,-107),(445,-520,-1040),(-520,907,-676)),3,6,69⟩
/-- Rotation entry 453 in the panel certificates modulo 83. -/
def e83_453 : Entry := ⟨((-1215,-30,-270),(30,1215,-270),(270,-270,-1185)),0,0,34⟩
/-- Rotation entry 454 in the panel certificates modulo 83. -/
def e83_454 : Entry := ⟨((-1050,63,666),(-225,1134,-462),(630,510,945)),0,6,38⟩
/-- Rotation entry 455 in the panel certificates modulo 83. -/
def e83_455 : Entry := ⟨((-945,-30,-810),(510,945,-630),(630,-810,-705)),0,0,51⟩
/-- Rotation entry 456 in the panel certificates modulo 83. -/
def e83_456 : Entry := ⟨((620,-725,800),(-1075,-500,380),(100,-880,-875)),3,0,76⟩
/-- Rotation entry 457 in the panel certificates modulo 83. -/
def e83_457 : Entry := ⟨((-996,747,0),(0,0,1245),(-747,-996,0)),0,1,0⟩
/-- Rotation entry 458 in the panel certificates modulo 83. -/
def e83_458 : Entry := ⟨((-510,-945,-630),(-945,-30,810),(-630,810,-705)),0,0,45⟩
/-- Rotation entry 459 in the panel certificates modulo 83. -/
def e83_459 : Entry := ⟨((-270,-705,990),(495,-990,-570),(-1110,-270,-495)),0,0,66⟩
/-- Rotation entry 460 in the panel certificates modulo 83. -/
def e83_460 : Entry := ⟨((975,-234,-738),(630,-450,975),(-450,-1137,-234)),0,6,12⟩
/-- Rotation entry 461 in the panel certificates modulo 83. -/
def e83_461 : Entry := ⟨((-1075,-500,380),(620,-725,800),(-100,880,875)),3,0,76⟩
/-- Rotation entry 462 in the panel certificates modulo 83. -/
def e83_462 : Entry := ⟨((234,-450,-1137),(975,-630,450),(-738,-975,234)),0,3,22⟩
/-- Rotation entry 463 in the panel certificates modulo 83. -/
def e83_463 : Entry := ⟨((81,-558,1110),(450,1050,495),(-1158,369,270)),0,4,22⟩
/-- Rotation entry 464 in the panel certificates modulo 83. -/
def e83_464 : Entry := ⟨((-1050,-126,-657),(-225,1218,126),(630,225,-1050)),0,6,22⟩
/-- Rotation entry 465 in the panel certificates modulo 83. -/
def e83_465 : Entry := ⟨((-810,30,-945),(-705,810,630),(-630,-945,510)),0,0,40⟩
/-- Rotation entry 466 in the panel certificates modulo 83. -/
def e83_466 : Entry := ⟨((-810,30,945),(630,945,510),(-705,810,-630)),0,0,58⟩
/-- Rotation entry 467 in the panel certificates modulo 83. -/
def e83_467 : Entry := ⟨((395,-920,740),(1060,620,205),(-520,565,980)),3,0,4⟩
/-- Rotation entry 468 in the panel certificates modulo 83. -/
def e83_468 : Entry := ⟨((-990,495,570),(-207,726,-990),(-726,-882,-495)),0,4,76⟩
/-- Rotation entry 469 in the panel certificates modulo 83. -/
def e83_469 : Entry := ⟨((166,-1162,415),(-830,-415,-830),(913,-166,-830)),3,1,0⟩
/-- Rotation entry 470 in the panel certificates modulo 83. -/
def e83_470 : Entry := ⟨((-280,355,1160),(835,920,-80),(880,-760,445)),3,0,13⟩
/-- Rotation entry 471 in the panel certificates modulo 83. -/
def e83_471 : Entry := ⟨((740,-980,-205),(920,565,620),(395,520,-1060)),3,0,24⟩
/-- Rotation entry 472 in the panel certificates modulo 83. -/
def e83_472 : Entry := ⟨((-1075,-620,-100),(-380,800,-875),(500,-725,-880)),3,0,55⟩
/-- Rotation entry 473 in the panel certificates modulo 83. -/
def e83_473 : Entry := ⟨((-115,-1220,-220),(-1180,40,395),(-380,245,-1160)),3,0,71⟩
/-- Rotation entry 474 in the panel certificates modulo 83. -/
def e83_474 : Entry := ⟨((-1075,-620,-100),(500,-725,-880),(-380,800,-875)),3,0,55⟩
/-- Rotation entry 475 in the panel certificates modulo 83. -/
def e83_475 : Entry := ⟨((630,-450,975),(975,-234,-738),(450,1137,234)),0,6,12⟩
/-- Rotation entry 476 in the panel certificates modulo 83. -/
def e83_476 : Entry := ⟨((30,-270,-1215),(-1134,495,-138),(-513,-1110,234)),0,3,35⟩
/-- Rotation entry 477 in the panel certificates modulo 83. -/
def e83_477 : Entry := ⟨((-205,-1220,140),(340,80,1195),(1180,-235,-320)),3,0,53⟩
/-- Rotation entry 478 in the panel certificates modulo 83. -/
def e83_478 : Entry := ⟨((513,-1110,-234),(30,270,-1215),(-1134,-495,-138)),0,3,29⟩
/-- Rotation entry 479 in the panel certificates modulo 83. -/
def e83_479 : Entry := ⟨((-1215,-270,30),(186,-927,-810),(198,-786,945)),0,1,35⟩
/-- Rotation entry 480 in the panel certificates modulo 83. -/
def e83_480 : Entry := ⟨((872,-821,-340),(835,920,-80),(304,-172,1195)),3,4,13⟩
/-- Rotation entry 481 in the panel certificates modulo 83. -/
def e83_481 : Entry := ⟨((323,-1064,560),(560,-380,-1045),(1064,523,380)),3,4,25⟩
/-- Rotation entry 482 in the panel certificates modulo 83. -/
def e83_482 : Entry := ⟨((-954,-378,-705),(-270,1185,-270),(753,-54,-990)),0,4,35⟩
/-- Rotation entry 483 in the panel certificates modulo 83. -/
def e83_483 : Entry := ⟨((-80,-1160,445),(-835,-280,-880),(920,-355,-760)),1,0,47⟩
/-- Rotation entry 484 in the panel certificates modulo 83. -/
def e83_484 : Entry := ⟨((-500,-725,880),(380,800,875),(1075,-620,100)),1,0,48⟩
/-- Rotation entry 485 in the panel certificates modulo 83. -/
def e83_485 : Entry := ⟨((-1160,-220,-395),(245,-1220,-40),(-380,-115,1180)),3,0,47⟩
/-- Rotation entry 486 in the panel certificates modulo 83. -/
def e83_486 : Entry := ⟨((-80,-1195,340),(1220,-140,-205),(235,320,1180)),3,0,48⟩
/-- Rotation entry 487 in the panel certificates modulo 83. -/
def e83_487 : Entry := ⟨((-1050,-630,225),(63,-510,-1134),(-666,945,-462)),0,3,16⟩
/-- Rotation entry 488 in the panel certificates modulo 83. -/
def e83_488 : Entry := ⟨((-450,-495,-1050),(1158,-270,-369),(-81,-1110,558)),0,3,25⟩
/-- Rotation entry 489 in the panel certificates modulo 83. -/
def e83_489 : Entry := ⟨((830,-415,830),(166,1162,415),(-913,-166,830)),1,4,0⟩
/-- Rotation entry 490 in the panel certificates modulo 83. -/
def e83_490 : Entry := ⟨((760,-920,355),(880,835,280),(-445,80,1160)),1,0,44⟩
/-- Rotation entry 491 in the panel certificates modulo 83. -/
def e83_491 : Entry := ⟨((-80,-1160,445),(-920,355,760),(835,280,880)),1,0,47⟩
/-- Rotation entry 492 in the panel certificates modulo 83. -/
def e83_492 : Entry := ⟨((-1075,500,380),(100,880,-875),(-620,-725,-800)),1,0,74⟩
/-- Rotation entry 493 in the panel certificates modulo 83. -/
def e83_493 : Entry := ⟨((-920,-835,-80),(355,-280,-1160),(760,-880,445)),3,0,6⟩
/-- Rotation entry 494 in the panel certificates modulo 83. -/
def e83_494 : Entry := ⟨((-565,-920,620),(520,395,1060),(980,-740,-205)),3,0,15⟩
/-- Rotation entry 495 in the panel certificates modulo 83. -/
def e83_495 : Entry := ⟨((-1075,100,620),(-500,-880,-725),(380,-875,800)),3,0,44⟩
/-- Rotation entry 496 in the panel certificates modulo 83. -/
def e83_496 : Entry := ⟨((-225,-1050,630),(-126,657,1050),(-1218,126,-225)),0,1,6⟩
/-- Rotation entry 497 in the panel certificates modulo 83. -/
def e83_497 : Entry := ⟨((450,-975,630),(543,774,810),(-1026,-18,705)),0,1,15⟩
/-- Rotation entry 498 in the panel certificates modulo 83. -/
def e83_498 : Entry := ⟨((-543,-774,810),(1026,18,705),(450,-975,-630)),0,1,16⟩
/-- Rotation entry 499 in the panel certificates modulo 83. -/
def e83_499 : Entry := ⟨((-270,-1110,495),(1158,-81,450),(369,-558,-1050)),0,1,76⟩
/-- Rotation entry 500 in the panel certificates modulo 83. -/
def e83_500 : Entry := ⟨((63,-510,-1134),(666,-945,462),(-1050,-630,225)),0,3,16⟩
/-- Rotation entry 501 in the panel certificates modulo 83. -/
def e83_501 : Entry := ⟨((-1137,-234,-450),(-450,975,630),(234,738,-975)),0,4,16⟩
/-- Rotation entry 502 in the panel certificates modulo 83. -/
def e83_502 : Entry := ⟨((-954,-378,-705),(753,-54,-990),(-270,1185,-270)),0,4,35⟩
/-- Rotation entry 503 in the panel certificates modulo 83. -/
def e83_503 : Entry := ⟨((-990,495,570),(207,-726,990),(-726,-882,-495)),0,4,76⟩
/-- Rotation entry 504 in the panel certificates modulo 83. -/
def e83_504 : Entry := ⟨((-630,-450,-975),(810,543,-774),(705,-1026,18)),0,6,6⟩
/-- Rotation entry 505 in the panel certificates modulo 83. -/
def e83_505 : Entry := ⟨((-495,-726,-882),(-570,990,-495),(990,207,-726)),0,6,71⟩
/-- Rotation entry 506 in the panel certificates modulo 83. -/
def e83_506 : Entry := ⟨((-880,-35,-880),(-868,-176,875),(149,-1232,-100)),3,4,29⟩
/-- Rotation entry 507 in the panel certificates modulo 83. -/
def e83_507 : Entry := ⟨((-270,-1185,-270),(-30,-270,1215),(1215,-270,-30)),0,0,29⟩
/-- Rotation entry 508 in the panel certificates modulo 83. -/
def e83_508 : Entry := ⟨((-1215,270,-30),(270,1185,-270),(-30,-270,-1215)),0,0,30⟩
/-- Rotation entry 509 in the panel certificates modulo 83. -/
def e83_509 : Entry := ⟨((380,-875,800),(1075,-100,-620),(-500,-880,-725)),3,0,44⟩
/-- Rotation entry 510 in the panel certificates modulo 83. -/
def e83_510 : Entry := ⟨((-115,-380,-1180),(1220,-245,-40),(-220,-1160,395)),3,0,58⟩
/-- Rotation entry 511 in the panel certificates modulo 83. -/
def e83_511 : Entry := ⟨((-630,225,-1050),(1050,-126,-657),(-225,-1218,-126)),0,6,27⟩
/-- Rotation entry 512 in the panel certificates modulo 83. -/
def e83_512 : Entry := ⟨((-1220,77,-236),(-140,764,973),(205,980,-740)),3,6,12⟩
/-- Rotation entry 513 in the panel certificates modulo 83. -/
def e83_513 : Entry := ⟨((-996,0,-747),(0,1245,0),(747,0,-996)),0,3,0⟩
/-- Rotation entry 514 in the panel certificates modulo 83. -/
def e83_514 : Entry := ⟨((-40,-395,-1180),(245,-1160,380),(-1220,-220,115)),3,0,79⟩
/-- Rotation entry 515 in the panel certificates modulo 83. -/
def e83_515 : Entry := ⟨((450,-1050,-495),(-402,-639,990),(-1089,-198,-570)),0,4,27⟩
/-- Rotation entry 516 in the panel certificates modulo 83. -/
def e83_516 : Entry := ⟨((-30,-810,-945),(1242,-81,30),(-81,-942,810)),0,4,42⟩
/-- Rotation entry 517 in the panel certificates modulo 83. -/
def e83_517 : Entry := ⟨((-830,166,913),(-830,415,-830),(415,1162,166)),1,5,0⟩
/-- Rotation entry 518 in the panel certificates modulo 83. -/
def e83_518 : Entry := ⟨((830,166,913),(830,415,-830),(-415,1162,166)),4,5,0⟩
/-- Rotation entry 519 in the panel certificates modulo 83. -/
def e83_519 : Entry := ⟨((270,30,1215),(270,-1215,-30),(1185,270,-270)),0,0,2⟩
/-- Rotation entry 520 in the panel certificates modulo 83. -/
def e83_520 : Entry := ⟨((-270,30,1215),(-270,-1215,-30),(-1185,270,-270)),0,0,3⟩
/-- Rotation entry 521 in the panel certificates modulo 83. -/
def e83_521 : Entry := ⟨((630,450,975),(225,1050,-630),(-1050,495,450)),0,0,6⟩
/-- Rotation entry 522 in the panel certificates modulo 83. -/
def e83_522 : Entry := ⟨((-630,975,450),(-1050,-450,-495),(-225,-630,1050)),0,0,8⟩
/-- Rotation entry 523 in the panel certificates modulo 83. -/
def e83_523 : Entry := ⟨((630,975,450),(1050,-450,-495),(225,-630,1050)),0,0,9⟩
/-- Rotation entry 524 in the panel certificates modulo 83. -/
def e83_524 : Entry := ⟨((-630,450,975),(-225,1050,-630),(1050,495,450)),0,0,11⟩
/-- Rotation entry 525 in the panel certificates modulo 83. -/
def e83_525 : Entry := ⟨((-450,-630,975),(495,-1050,-450),(1050,225,630)),0,0,13⟩
/-- Rotation entry 526 in the panel certificates modulo 83. -/
def e83_526 : Entry := ⟨((450,630,975),(495,-1050,450),(1050,225,-630)),0,0,14⟩
/-- Rotation entry 527 in the panel certificates modulo 83. -/
def e83_527 : Entry := ⟨((-495,450,1050),(450,-975,630),(-1050,-630,-225)),0,0,15⟩
/-- Rotation entry 528 in the panel certificates modulo 83. -/
def e83_528 : Entry := ⟨((1050,630,-225),(-495,450,-1050),(-450,975,630)),0,0,16⟩
/-- Rotation entry 529 in the panel certificates modulo 83. -/
def e83_529 : Entry := ⟨((-1050,630,-225),(495,450,-1050),(450,975,630)),0,0,17⟩
/-- Rotation entry 530 in the panel certificates modulo 83. -/
def e83_530 : Entry := ⟨((495,450,1050),(-450,-975,630),(1050,-630,-225)),0,0,18⟩
/-- Rotation entry 531 in the panel certificates modulo 83. -/
def e83_531 : Entry := ⟨((-450,630,975),(-495,-1050,450),(-1050,225,-630)),0,0,19⟩
/-- Rotation entry 532 in the panel certificates modulo 83. -/
def e83_532 : Entry := ⟨((450,-630,975),(-495,-1050,-450),(-1050,225,630)),0,0,20⟩
/-- Rotation entry 533 in the panel certificates modulo 83. -/
def e83_533 : Entry := ⟨((450,1050,-495),(975,-630,-450),(630,225,1050)),0,0,21⟩
/-- Rotation entry 534 in the panel certificates modulo 83. -/
def e83_534 : Entry := ⟨((630,1050,225),(-450,495,-1050),(-975,450,630)),0,0,23⟩
/-- Rotation entry 535 in the panel certificates modulo 83. -/
def e83_535 : Entry := ⟨((-450,495,1050),(-975,450,-630),(630,1050,-225)),0,0,24⟩
/-- Rotation entry 536 in the panel certificates modulo 83. -/
def e83_536 : Entry := ⟨((450,495,1050),(975,450,-630),(-630,1050,-225)),0,0,25⟩
/-- Rotation entry 537 in the panel certificates modulo 83. -/
def e83_537 : Entry := ⟨((-630,1050,225),(450,495,-1050),(975,450,630)),0,0,26⟩
/-- Rotation entry 538 in the panel certificates modulo 83. -/
def e83_538 : Entry := ⟨((-450,1050,-495),(-975,-630,-450),(-630,225,1050)),0,0,28⟩
/-- Rotation entry 539 in the panel certificates modulo 83. -/
def e83_539 : Entry := ⟨((-30,-270,1215),(-270,-1185,-270),(-1215,270,30)),0,0,29⟩
/-- Rotation entry 540 in the panel certificates modulo 83. -/
def e83_540 : Entry := ⟨((270,1185,-270),(-1215,270,-30),(30,270,1215)),0,0,30⟩
/-- Rotation entry 541 in the panel certificates modulo 83. -/
def e83_541 : Entry := ⟨((-30,1215,-270),(1215,-30,-270),(270,270,1185)),0,0,31⟩
/-- Rotation entry 542 in the panel certificates modulo 83. -/
def e83_542 : Entry := ⟨((-30,1215,270),(270,270,-1185),(1215,-30,270)),0,0,32⟩
/-- Rotation entry 543 in the panel certificates modulo 83. -/
def e83_543 : Entry := ⟨((30,1215,270),(-270,270,-1185),(-1215,-30,270)),0,0,33⟩
/-- Rotation entry 544 in the panel certificates modulo 83. -/
def e83_544 : Entry := ⟨((30,1215,-270),(-1215,-30,-270),(-270,270,1185)),0,0,34⟩
/-- Rotation entry 545 in the panel certificates modulo 83. -/
def e83_545 : Entry := ⟨((-270,1185,-270),(1215,270,-30),(-30,270,1215)),0,0,35⟩
/-- Rotation entry 546 in the panel certificates modulo 83. -/
def e83_546 : Entry := ⟨((30,-270,1215),(270,-1185,-270),(1215,270,30)),0,0,36⟩
/-- Rotation entry 547 in the panel certificates modulo 83. -/
def e83_547 : Entry := ⟨((705,810,630),(810,30,-945),(-630,945,-510)),0,0,37⟩
/-- Rotation entry 548 in the panel certificates modulo 83. -/
def e83_548 : Entry := ⟨((810,945,30),(-705,630,-810),(630,-510,-945)),0,0,39⟩
/-- Rotation entry 549 in the panel certificates modulo 83. -/
def e83_549 : Entry := ⟨((-705,810,630),(-810,30,-945),(630,945,-510)),0,0,40⟩
/-- Rotation entry 550 in the panel certificates modulo 83. -/
def e83_550 : Entry := ⟨((630,705,810),(-510,-630,945),(945,-810,-30)),0,0,41⟩
/-- Rotation entry 551 in the panel certificates modulo 83. -/
def e83_551 : Entry := ⟨((810,705,-630),(-945,630,-510),(30,810,945)),0,0,42⟩
/-- Rotation entry 552 in the panel certificates modulo 83. -/
def e83_552 : Entry := ⟨((-810,705,-630),(945,630,-510),(-30,810,945)),0,0,47⟩
/-- Rotation entry 553 in the panel certificates modulo 83. -/
def e83_553 : Entry := ⟨((-630,705,810),(510,-630,945),(-945,-810,-30)),0,0,48⟩
/-- Rotation entry 554 in the panel certificates modulo 83. -/
def e83_554 : Entry := ⟨((945,810,-30),(510,-630,-945),(630,-705,810)),0,0,50⟩
/-- Rotation entry 555 in the panel certificates modulo 83. -/
def e83_555 : Entry := ⟨((510,945,-630),(-945,-30,-810),(-630,810,705)),0,0,51⟩
/-- Rotation entry 556 in the panel certificates modulo 83. -/
def e83_556 : Entry := ⟨((-510,945,-630),(945,-30,-810),(630,810,705)),0,0,54⟩
/-- Rotation entry 557 in the panel certificates modulo 83. -/
def e83_557 : Entry := ⟨((-705,630,810),(-810,-945,30),(-630,510,-945)),0,0,57⟩
/-- Rotation entry 558 in the panel certificates modulo 83. -/
def e83_558 : Entry := ⟨((-810,30,945),(-630,-945,-510),(-705,810,-630)),0,0,58⟩
/-- Rotation entry 559 in the panel certificates modulo 83. -/
def e83_559 : Entry := ⟨((810,30,945),(630,-945,-510),(705,810,-630)),0,0,59⟩
/-- Rotation entry 560 in the panel certificates modulo 83. -/
def e83_560 : Entry := ⟨((705,630,810),(810,-945,30),(630,510,-945)),0,0,60⟩
/-- Rotation entry 561 in the panel certificates modulo 83. -/
def e83_561 : Entry := ⟨((1110,-495,270),(495,570,-990),(270,990,705)),0,0,62⟩
/-- Rotation entry 562 in the panel certificates modulo 83. -/
def e83_562 : Entry := ⟨((570,990,495),(-990,705,-270),(-495,-270,1110)),0,0,64⟩
/-- Rotation entry 563 in the panel certificates modulo 83. -/
def e83_563 : Entry := ⟨((-570,990,495),(990,705,-270),(495,-270,1110)),0,0,65⟩
/-- Rotation entry 564 in the panel certificates modulo 83. -/
def e83_564 : Entry := ⟨((-990,-270,705),(495,-1110,270),(570,495,990)),0,0,69⟩
/-- Rotation entry 565 in the panel certificates modulo 83. -/
def e83_565 : Entry := ⟨((-990,705,270),(-495,-270,-1110),(570,990,-495)),0,0,70⟩
/-- Rotation entry 566 in the panel certificates modulo 83. -/
def e83_566 : Entry := ⟨((990,705,270),(495,-270,-1110),(-570,990,-495)),0,0,71⟩
/-- Rotation entry 567 in the panel certificates modulo 83. -/
def e83_567 : Entry := ⟨((990,-270,705),(-495,-1110,270),(-570,495,990)),0,0,72⟩
/-- Rotation entry 568 in the panel certificates modulo 83. -/
def e83_568 : Entry := ⟨((990,570,-495),(705,-990,270),(270,495,1110)),0,0,73⟩
/-- Rotation entry 569 in the panel certificates modulo 83. -/
def e83_569 : Entry := ⟨((-270,1110,495),(-705,270,-990),(-990,-495,570)),0,0,74⟩
/-- Rotation entry 570 in the panel certificates modulo 83. -/
def e83_570 : Entry := ⟨((270,1110,495),(705,270,-990),(990,-495,570)),0,0,79⟩
/-- Rotation entry 571 in the panel certificates modulo 83. -/
def e83_571 : Entry := ⟨((640,1045,220),(1045,-560,-380),(220,-380,1165)),1,0,7⟩
/-- Rotation entry 572 in the panel certificates modulo 83. -/
def e83_572 : Entry := ⟨((760,880,445),(355,280,-1160),(-920,835,-80)),1,0,12⟩
/-- Rotation entry 573 in the panel certificates modulo 83. -/
def e83_573 : Entry := ⟨((245,-40,1220),(380,-1180,-115),(1160,395,-220)),1,0,43⟩
/-- Rotation entry 574 in the panel certificates modulo 83. -/
def e83_574 : Entry := ⟨((-205,1220,140),(-340,80,-1195),(-1180,-235,320)),1,0,46⟩
/-- Rotation entry 575 in the panel certificates modulo 83. -/
def e83_575 : Entry := ⟨((-445,-520,1040),(520,-1085,-320),(1040,320,605)),1,0,61⟩
/-- Rotation entry 576 in the panel certificates modulo 83. -/
def e83_576 : Entry := ⟨((-280,980,-715),(1205,140,-280),(140,755,980)),1,0,68⟩
/-- Rotation entry 577 in the panel certificates modulo 83. -/
def e83_577 : Entry := ⟨((245,1160,380),(-1220,220,115),(40,-395,1180)),1,0,77⟩
/-- Rotation entry 578 in the panel certificates modulo 83. -/
def e83_578 : Entry := ⟨((-1075,380,500),(-100,875,-880),(620,800,725)),1,0,80⟩
/-- Rotation entry 579 in the panel certificates modulo 83. -/
def e83_579 : Entry := ⟨((725,620,800),(500,-1075,380),(-880,-100,875)),1,0,82⟩
/-- Rotation entry 580 in the panel certificates modulo 83. -/
def e83_580 : Entry := ⟨((920,835,-80),(-760,880,445),(355,-280,1160)),4,0,5⟩
/-- Rotation entry 581 in the panel certificates modulo 83. -/
def e83_581 : Entry := ⟨((-640,1045,220),(-1045,-560,-380),(-220,-380,1165)),4,0,10⟩
/-- Rotation entry 582 in the panel certificates modulo 83. -/
def e83_582 : Entry := ⟨((205,1220,140),(340,80,-1195),(1180,-235,320)),4,0,43⟩
/-- Rotation entry 583 in the panel certificates modulo 83. -/
def e83_583 : Entry := ⟨((-245,-40,1220),(-380,-1180,-115),(-1160,395,-220)),4,0,46⟩
/-- Rotation entry 584 in the panel certificates modulo 83. -/
def e83_584 : Entry := ⟨((280,980,-715),(-1205,140,-280),(-140,755,980)),4,0,61⟩
/-- Rotation entry 585 in the panel certificates modulo 83. -/
def e83_585 : Entry := ⟨((980,280,715),(755,-140,-980),(140,-1205,280)),4,0,67⟩
/-- Rotation entry 586 in the panel certificates modulo 83. -/
def e83_586 : Entry := ⟨((445,-520,1040),(-520,-1085,-320),(-1040,320,605)),4,0,68⟩
/-- Rotation entry 587 in the panel certificates modulo 83. -/
def e83_587 : Entry := ⟨((-980,755,140),(-280,-140,-1205),(715,980,-280)),4,0,77⟩
/-- Rotation entry 588 in the panel certificates modulo 83. -/
def e83_588 : Entry := ⟨((1040,445,520),(605,-1040,-320),(320,520,-1085)),4,0,80⟩
/-- Rotation entry 589 in the panel certificates modulo 83. -/
def e83_589 : Entry := ⟨((-755,980,140),(-140,-280,1205),(980,715,280)),4,0,82⟩
/-- Rotation entry 590 in the panel certificates modulo 83. -/
def e83_590 : Entry := ⟨((-725,620,800),(-500,-1075,380),(880,-100,875)),4,0,83⟩
/-- Rotation entry 591 in the panel certificates modulo 83. -/
def e83_591 : Entry := ⟨((-630,975,-450),(705,-18,-1026),(810,774,543)),0,6,7⟩
/-- Rotation entry 592 in the panel certificates modulo 83. -/
def e83_592 : Entry := ⟨((630,975,-450),(-705,-18,-1026),(-810,774,543)),0,6,10⟩
/-- Rotation entry 593 in the panel certificates modulo 83. -/
def e83_593 : Entry := ⟨((810,942,-81),(-30,-81,-1242),(945,-810,30)),0,6,55⟩
/-- Rotation entry 594 in the panel certificates modulo 83. -/
def e83_594 : Entry := ⟨((495,570,990),(450,-1089,402),(1050,198,-639)),0,6,81⟩
/-- Rotation entry 595 in the panel certificates modulo 83. -/
def e83_595 : Entry := ⟨((-495,990,-570),(-1050,-639,-198),(-450,402,1089)),0,6,83⟩
/-- Rotation entry 596 in the panel certificates modulo 83. -/
def e83_596 : Entry := ⟨((-495,570,990),(-450,-1089,402),(-1050,198,-639)),0,6,84⟩
/-- Rotation entry 597 in the panel certificates modulo 83. -/
def e83_597 : Entry := ⟨((1050,-450,495),(225,-630,-1050),(630,975,-450)),0,0,10⟩
/-- Rotation entry 598 in the panel certificates modulo 83. -/
def e83_598 : Entry := ⟨((1050,630,225),(-450,975,-630),(-495,450,1050)),0,0,15⟩
/-- Rotation entry 599 in the panel certificates modulo 83. -/
def e83_599 : Entry := ⟨((1050,630,-225),(450,-975,-630),(495,-450,1050)),0,0,16⟩
/-- Rotation entry 600 in the panel certificates modulo 83. -/
def e83_600 : Entry := ⟨((495,1050,450),(-1050,225,630),(450,-630,975)),0,0,20⟩
/-- Rotation entry 601 in the panel certificates modulo 83. -/
def e83_601 : Entry := ⟨((975,630,450),(-450,1050,-495),(630,-225,-1050)),0,0,28⟩
/-- Rotation entry 602 in the panel certificates modulo 83. -/
def e83_602 : Entry := ⟨((945,810,-30),(-510,630,945),(630,-705,810)),0,0,50⟩
/-- Rotation entry 603 in the panel certificates modulo 83. -/
def e83_603 : Entry := ⟨((510,630,945),(-945,810,-30),(630,705,-810)),0,0,55⟩
/-- Rotation entry 604 in the panel certificates modulo 83. -/
def e83_604 : Entry := ⟨((630,945,510),(-810,30,945),(705,-810,630)),0,0,58⟩
/-- Rotation entry 605 in the panel certificates modulo 83. -/
def e83_605 : Entry := ⟨((570,-495,990),(-495,-1110,-270),(990,-270,-705)),0,0,61⟩
/-- Rotation entry 606 in the panel certificates modulo 83. -/
def e83_606 : Entry := ⟨((-570,-495,990),(495,-1110,-270),(-990,-270,-705)),0,0,68⟩
/-- Rotation entry 607 in the panel certificates modulo 83. -/
def e83_607 : Entry := ⟨((495,-1110,270),(-990,-270,705),(570,495,990)),0,0,69⟩
/-- Rotation entry 608 in the panel certificates modulo 83. -/
def e83_608 : Entry := ⟨((990,-270,705),(-495,-1110,270),(570,-495,-990)),0,0,72⟩
/-- Rotation entry 609 in the panel certificates modulo 83. -/
def e83_609 : Entry := ⟨((-270,1110,495),(990,495,-570),(705,-270,990)),0,0,74⟩
/-- Rotation entry 610 in the panel certificates modulo 83. -/
def e83_610 : Entry := ⟨((990,-570,495),(270,-495,-1110),(-705,-990,270)),0,0,80⟩
/-- Rotation entry 611 in the panel certificates modulo 83. -/
def e83_611 : Entry := ⟨((495,570,990),(-1110,495,270),(270,990,-705)),0,0,81⟩
/-- Rotation entry 612 in the panel certificates modulo 83. -/
def e83_612 : Entry := ⟨((-320,-140,1195),(235,-1220,-80),(-1180,-205,-340)),1,0,18⟩
/-- Rotation entry 613 in the panel certificates modulo 83. -/
def e83_613 : Entry := ⟨((1045,640,220),(380,-220,-1165),(560,-1045,380)),1,0,21⟩
/-- Rotation entry 614 in the panel certificates modulo 83. -/
def e83_614 : Entry := ⟨((-700,-700,755),(245,-1000,-700),(-1000,245,-700)),1,0,31⟩
/-- Rotation entry 615 in the panel certificates modulo 83. -/
def e83_615 : Entry := ⟨((-40,245,1220),(395,1160,-220),(-1180,380,-115)),1,0,54⟩
/-- Rotation entry 616 in the panel certificates modulo 83. -/
def e83_616 : Entry := ⟨((-355,-760,920),(-1160,445,-80),(280,880,835)),1,0,57⟩
/-- Rotation entry 617 in the panel certificates modulo 83. -/
def e83_617 : Entry := ⟨((-880,-100,875),(500,-1075,380),(725,620,800)),1,0,82⟩
/-- Rotation entry 618 in the panel certificates modulo 83. -/
def e83_618 : Entry := ⟨((-543,-810,774),(-1026,705,18),(-450,-630,-975)),0,3,14⟩
/-- Rotation entry 619 in the panel certificates modulo 83. -/
def e83_619 : Entry := ⟨((402,990,639),(1089,-570,198),(-450,-495,1050)),0,3,26⟩
/-- Rotation entry 620 in the panel certificates modulo 83. -/
def e83_620 : Entry := ⟨((-270,270,1185),(-753,-990,54),(954,-705,378)),0,3,34⟩
/-- Rotation entry 621 in the panel certificates modulo 83. -/
def e83_621 : Entry := ⟨((810,-30,945),(-186,1215,198),(927,270,-786)),0,3,40⟩
/-- Rotation entry 622 in the panel certificates modulo 83. -/
def e83_622 : Entry := ⟨((-510,-945,630),(-1071,630,78),(378,510,1071)),0,3,51⟩
/-- Rotation entry 623 in the panel certificates modulo 83. -/
def e83_623 : Entry := ⟨((-882,495,726),(726,990,207),(495,-570,990)),0,3,67⟩
/-- Rotation entry 624 in the panel certificates modulo 83. -/
def e83_624 : Entry := ⟨((-207,990,726),(-726,495,-882),(-990,-570,495)),0,3,73⟩
/-- Rotation entry 625 in the panel certificates modulo 83. -/
def e83_625 : Entry := ⟨((270,705,990),(591,810,-738),(-1062,630,-159)),0,3,83⟩
/-- Rotation entry 626 in the panel certificates modulo 83. -/
def e83_626 : Entry := ⟨((1004,-340,653),(620,-205,-1060),(-397,-1180,-4)),1,3,33⟩
/-- Rotation entry 627 in the panel certificates modulo 83. -/
def e83_627 : Entry := ⟨((990,705,270),(495,-270,-1110),(570,-990,495)),0,0,71⟩
/-- Rotation entry 628 in the panel certificates modulo 83. -/
def e83_628 : Entry := ⟨((-395,1060,520),(920,620,-565),(740,-205,980)),1,0,28⟩
/-- Rotation entry 629 in the panel certificates modulo 83. -/
def e83_629 : Entry := ⟨((-234,-975,738),(-450,-630,-975),(1137,-450,-234)),0,2,14⟩
/-- Rotation entry 630 in the panel certificates modulo 83. -/
def e83_630 : Entry := ⟨((657,1050,126),(-1050,630,225),(126,-225,1218)),0,2,18⟩
/-- Rotation entry 631 in the panel certificates modulo 83. -/
def e83_631 : Entry := ⟨((1215,-30,270),(198,945,-786),(-186,810,927)),0,2,32⟩
/-- Rotation entry 632 in the panel certificates modulo 83. -/
def e83_632 : Entry := ⟨((945,30,810),(198,-1215,-186),(-786,-270,927)),0,2,51⟩
/-- Rotation entry 633 in the panel certificates modulo 83. -/
def e83_633 : Entry := ⟨((558,-1050,369),(-81,-450,-1158),(-1110,-495,270)),0,2,67⟩
/-- Rotation entry 634 in the panel certificates modulo 83. -/
def e83_634 : Entry := ⟨((495,270,1110),(-1134,-30,513),(138,-1215,234)),0,2,70⟩
/-- Rotation entry 635 in the panel certificates modulo 83. -/
def e83_635 : Entry := ⟨((-270,705,990),(-591,810,-738),(1062,630,-159)),0,2,82⟩
/-- Rotation entry 636 in the panel certificates modulo 83. -/
def e83_636 : Entry := ⟨((364,715,952),(1048,280,-611),(-565,980,-520)),1,2,33⟩
/-- Rotation entry 637 in the panel certificates modulo 83. -/
def e83_637 : Entry := ⟨((1012,-725,16),(640,880,-605),(-341,-500,-1088)),1,2,35⟩
/-- Rotation entry 638 in the panel certificates modulo 83. -/
def e83_638 : Entry := ⟨((-784,-835,488),(-875,880,100),(412,280,1141)),1,2,72⟩
/-- Rotation entry 639 in the panel certificates modulo 83. -/
def e83_639 : Entry := ⟨((-495,-1110,270),(990,-270,705),(-570,495,990)),0,0,72⟩
/-- Rotation entry 640 in the panel certificates modulo 83. -/
def e83_640 : Entry := ⟨((-990,-570,495),(-270,-495,-1110),(705,-990,270)),0,0,73⟩
/-- Rotation entry 641 in the panel certificates modulo 83. -/
def e83_641 : Entry := ⟨((-835,80,920),(-880,-445,-760),(-280,1160,-355)),1,0,16⟩
/-- Rotation entry 642 in the panel certificates modulo 83. -/
def e83_642 : Entry := ⟨((1045,220,640),(-380,1165,220),(560,380,-1045)),1,0,23⟩
/-- Rotation entry 643 in the panel certificates modulo 83. -/
def e83_643 : Entry := ⟨((-620,-565,920),(205,980,740),(-1060,520,-395)),4,0,11⟩
/-- Rotation entry 644 in the panel certificates modulo 83. -/
def e83_644 : Entry := ⟨((835,80,920),(880,-445,-760),(280,1160,-355)),4,0,17⟩
/-- Rotation entry 645 in the panel certificates modulo 83. -/
def e83_645 : Entry := ⟨((-220,640,1045),(380,1045,-560),(1165,-220,380)),4,0,20⟩
/-- Rotation entry 646 in the panel certificates modulo 83. -/
def e83_646 : Entry := ⟨((-1220,-235,80),(205,-1180,-340),(140,-320,1195)),4,0,24⟩
/-- Rotation entry 647 in the panel certificates modulo 83. -/
def e83_647 : Entry := ⟨((1220,-140,205),(235,320,-1180),(-80,-1195,-340)),4,0,50⟩
/-- Rotation entry 648 in the panel certificates modulo 83. -/
def e83_648 : Entry := ⟨((-500,-880,725),(-380,875,800),(-1075,100,-620)),4,0,54⟩
/-- Rotation entry 649 in the panel certificates modulo 83. -/
def e83_649 : Entry := ⟨((657,-1050,-126),(126,225,-1218),(1050,630,225)),0,3,15⟩
/-- Rotation entry 650 in the panel certificates modulo 83. -/
def e83_650 : Entry := ⟨((18,-705,1026),(774,810,543),(975,-630,-450)),0,3,21⟩
/-- Rotation entry 651 in the panel certificates modulo 83. -/
def e83_651 : Entry := ⟨((975,630,450),(-738,975,234),(-234,-450,1137)),0,3,28⟩
/-- Rotation entry 652 in the panel certificates modulo 83. -/
def e83_652 : Entry := ⟨((-270,-270,1185),(-954,-705,-378),(753,-990,-54)),0,3,32⟩
/-- Rotation entry 653 in the panel certificates modulo 83. -/
def e83_653 : Entry := ⟨((954,270,753),(378,-1185,-54),(-705,-270,990)),0,3,79⟩
/-- Rotation entry 654 in the panel certificates modulo 83. -/
def e83_654 : Entry := ⟨((560,-380,1045),(931,800,-208),(608,-875,-644)),4,3,26⟩
/-- Rotation entry 655 in the panel certificates modulo 83. -/
def e83_655 : Entry := ⟨((-450,1050,-495),(975,630,450),(-630,225,1050)),0,0,28⟩
/-- Rotation entry 656 in the panel certificates modulo 83. -/
def e83_656 : Entry := ⟨((-810,945,30),(705,630,-810),(-630,-510,-945)),0,0,38⟩
/-- Rotation entry 657 in the panel certificates modulo 83. -/
def e83_657 : Entry := ⟨((-945,810,-30),(-510,-630,-945),(-630,-705,810)),0,0,55⟩
/-- Rotation entry 658 in the panel certificates modulo 83. -/
def e83_658 : Entry := ⟨((-1110,-495,270),(-495,570,-990),(-270,990,705)),0,0,67⟩
/-- Rotation entry 659 in the panel certificates modulo 83. -/
def e83_659 : Entry := ⟨((-990,570,-495),(-705,-990,270),(-270,495,1110)),0,0,80⟩
/-- Rotation entry 660 in the panel certificates modulo 83. -/
def e83_660 : Entry := ⟨((-920,835,-80),(760,880,445),(-355,-280,1160)),1,0,12⟩
/-- Rotation entry 661 in the panel certificates modulo 83. -/
def e83_661 : Entry := ⟨((-980,280,715),(-755,-140,-980),(-140,-1205,280)),1,0,62⟩
/-- Rotation entry 662 in the panel certificates modulo 83. -/
def e83_662 : Entry := ⟨((-1040,445,520),(-605,-1040,-320),(-320,520,-1085)),1,0,73⟩
/-- Rotation entry 663 in the panel certificates modulo 83. -/
def e83_663 : Entry := ⟨((980,755,140),(280,-140,-1205),(-715,980,-280)),1,0,76⟩
/-- Rotation entry 664 in the panel certificates modulo 83. -/
def e83_664 : Entry := ⟨((755,980,140),(140,-280,1205),(-980,715,280)),1,0,83⟩
/-- Rotation entry 665 in the panel certificates modulo 83. -/
def e83_665 : Entry := ⟨((-760,880,445),(-355,280,-1160),(920,835,-80)),4,0,5⟩
/-- Rotation entry 666 in the panel certificates modulo 83. -/
def e83_666 : Entry := ⟨((1075,380,500),(100,875,-880),(-620,800,725)),4,0,73⟩
/-- Rotation entry 667 in the panel certificates modulo 83. -/
def e83_667 : Entry := ⟨((-245,1160,380),(1220,220,115),(-40,-395,1180)),4,0,76⟩
/-- Rotation entry 668 in the panel certificates modulo 83. -/
def e83_668 : Entry := ⟨((-810,942,-81),(30,-81,-1242),(-945,-810,30)),0,6,50⟩
/-- Rotation entry 669 in the panel certificates modulo 83. -/
def e83_669 : Entry := ⟨((495,990,-570),(1050,-639,-198),(450,402,1089)),0,6,82⟩
/-- Rotation entry 670 in the panel certificates modulo 83. -/
def e83_670 : Entry := ⟨((-1050,-450,495),(-225,-630,-1050),(-630,975,-450)),0,0,7⟩
/-- Rotation entry 671 in the panel certificates modulo 83. -/
def e83_671 : Entry := ⟨((-495,1050,450),(1050,225,630),(-450,-630,975)),0,0,13⟩
/-- Rotation entry 672 in the panel certificates modulo 83. -/
def e83_672 : Entry := ⟨((-1050,630,225),(450,975,-630),(495,450,1050)),0,0,18⟩
/-- Rotation entry 673 in the panel certificates modulo 83. -/
def e83_673 : Entry := ⟨((-510,630,945),(945,810,-30),(-630,705,-810)),0,0,50⟩
/-- Rotation entry 674 in the panel certificates modulo 83. -/
def e83_674 : Entry := ⟨((-630,945,510),(810,30,945),(-705,-810,630)),0,0,59⟩
/-- Rotation entry 675 in the panel certificates modulo 83. -/
def e83_675 : Entry := ⟨((-990,705,270),(-495,-270,-1110),(-570,-990,495)),0,0,70⟩
/-- Rotation entry 676 in the panel certificates modulo 83. -/
def e83_676 : Entry := ⟨((270,1110,495),(-990,495,-570),(-705,-270,990)),0,0,79⟩
/-- Rotation entry 677 in the panel certificates modulo 83. -/
def e83_677 : Entry := ⟨((-495,570,990),(1110,495,270),(-270,990,-705)),0,0,84⟩
/-- Rotation entry 678 in the panel certificates modulo 83. -/
def e83_678 : Entry := ⟨((320,-140,1195),(-235,-1220,-80),(1180,-205,-340)),4,0,15⟩
/-- Rotation entry 679 in the panel certificates modulo 83. -/
def e83_679 : Entry := ⟨((395,1060,520),(-920,620,-565),(-740,-205,980)),4,0,21⟩
/-- Rotation entry 680 in the panel certificates modulo 83. -/
def e83_680 : Entry := ⟨((-1045,220,640),(380,1165,220),(-560,380,-1045)),4,0,26⟩
/-- Rotation entry 681 in the panel certificates modulo 83. -/
def e83_681 : Entry := ⟨((-1045,640,220),(-380,-220,-1165),(-560,-1045,380)),4,0,28⟩
/-- Rotation entry 682 in the panel certificates modulo 83. -/
def e83_682 : Entry := ⟨((40,245,1220),(-395,1160,-220),(1180,380,-115)),4,0,51⟩
/-- Rotation entry 683 in the panel certificates modulo 83. -/
def e83_683 : Entry := ⟨((543,-810,774),(1026,705,18),(450,-630,-975)),0,2,19⟩
/-- Rotation entry 684 in the panel certificates modulo 83. -/
def e83_684 : Entry := ⟨((510,-945,630),(1071,630,78),(-378,510,1071)),0,2,54⟩
/-- Rotation entry 685 in the panel certificates modulo 83. -/
def e83_685 : Entry := ⟨((882,495,726),(-726,990,207),(-495,-570,990)),0,2,62⟩
/-- Rotation entry 686 in the panel certificates modulo 83. -/
def e83_686 : Entry := ⟨((-1050,630,-225),(-450,-975,-630),(-495,-450,1050)),0,0,17⟩
/-- Rotation entry 687 in the panel certificates modulo 83. -/
def e83_687 : Entry := ⟨((-975,630,450),(450,1050,-495),(-630,-225,-1050)),0,0,21⟩
/-- Rotation entry 688 in the panel certificates modulo 83. -/
def e83_688 : Entry := ⟨((-945,810,-30),(510,630,945),(-630,-705,810)),0,0,55⟩
/-- Rotation entry 689 in the panel certificates modulo 83. -/
def e83_689 : Entry := ⟨((-990,-270,705),(495,-1110,270),(-570,-495,-990)),0,0,69⟩
/-- Rotation entry 690 in the panel certificates modulo 83. -/
def e83_690 : Entry := ⟨((700,-700,755),(-245,-1000,-700),(1000,245,-700)),4,0,34⟩
/-- Rotation entry 691 in the panel certificates modulo 83. -/
def e83_691 : Entry := ⟨((-920,395,740),(-620,-1060,-205),(-565,520,-980)),4,0,35⟩
/-- Rotation entry 692 in the panel certificates modulo 83. -/
def e83_692 : Entry := ⟨((355,-760,920),(1160,445,-80),(-280,880,835)),4,0,60⟩
/-- Rotation entry 693 in the panel certificates modulo 83. -/
def e83_693 : Entry := ⟨((880,-100,875),(-500,-1075,380),(-725,620,800)),4,0,83⟩
/-- Rotation entry 694 in the panel certificates modulo 83. -/
def e83_694 : Entry := ⟨((-402,990,639),(-1089,-570,198),(450,-495,1050)),0,2,23⟩
/-- Rotation entry 695 in the panel certificates modulo 83. -/
def e83_695 : Entry := ⟨((270,270,1185),(753,-990,54),(-954,-705,378)),0,2,31⟩
/-- Rotation entry 696 in the panel certificates modulo 83. -/
def e83_696 : Entry := ⟨((-810,-30,945),(186,1215,198),(-927,270,-786)),0,2,37⟩
/-- Rotation entry 697 in the panel certificates modulo 83. -/
def e83_697 : Entry := ⟨((207,990,726),(726,495,-882),(990,-570,495)),0,2,80⟩
/-- Rotation entry 698 in the panel certificates modulo 83. -/
def e83_698 : Entry := ⟨((-1004,-340,653),(-620,-205,-1060),(397,-1180,-4)),4,2,32⟩
/-- Rotation entry 699 in the panel certificates modulo 83. -/
def e83_699 : Entry := ⟨((-657,1050,126),(1050,630,225),(-126,-225,1218)),0,3,15⟩
/-- Rotation entry 700 in the panel certificates modulo 83. -/
def e83_700 : Entry := ⟨((234,-975,738),(450,-630,-975),(-1137,-450,-234)),0,3,19⟩
/-- Rotation entry 701 in the panel certificates modulo 83. -/
def e83_701 : Entry := ⟨((-1215,-30,270),(-198,945,-786),(186,810,927)),0,3,33⟩
/-- Rotation entry 702 in the panel certificates modulo 83. -/
def e83_702 : Entry := ⟨((-945,30,810),(-198,-1215,-186),(786,-270,927)),0,3,54⟩
/-- Rotation entry 703 in the panel certificates modulo 83. -/
def e83_703 : Entry := ⟨((-558,-1050,369),(81,-450,-1158),(1110,-495,270)),0,3,62⟩
/-- Rotation entry 704 in the panel certificates modulo 83. -/
def e83_704 : Entry := ⟨((-495,270,1110),(1134,-30,513),(-138,-1215,234)),0,3,71⟩
/-- Rotation entry 705 in the panel certificates modulo 83. -/
def e83_705 : Entry := ⟨((-1012,-725,16),(-640,880,-605),(341,-500,-1088)),4,3,30⟩
/-- Rotation entry 706 in the panel certificates modulo 83. -/
def e83_706 : Entry := ⟨((-364,715,952),(-1048,280,-611),(565,980,-520)),4,3,32⟩
/-- Rotation entry 707 in the panel certificates modulo 83. -/
def e83_707 : Entry := ⟨((784,-835,488),(875,880,100),(-412,280,1141)),4,3,69⟩
/-- Rotation entry 708 in the panel certificates modulo 83. -/
def e83_708 : Entry := ⟨((620,-565,920),(-205,980,740),(1060,520,-395)),1,0,6⟩
/-- Rotation entry 709 in the panel certificates modulo 83. -/
def e83_709 : Entry := ⟨((220,640,1045),(-380,1045,-560),(-1165,-220,380)),1,0,13⟩
/-- Rotation entry 710 in the panel certificates modulo 83. -/
def e83_710 : Entry := ⟨((500,-880,725),(380,875,800),(-1075,-100,620)),1,0,51⟩
/-- Rotation entry 711 in the panel certificates modulo 83. -/
def e83_711 : Entry := ⟨((-1220,-140,205),(-235,320,-1180),(80,-1195,-340)),1,0,55⟩
/-- Rotation entry 712 in the panel certificates modulo 83. -/
def e83_712 : Entry := ⟨((-657,-1050,-126),(-126,225,-1218),(-1050,630,225)),0,2,18⟩
/-- Rotation entry 713 in the panel certificates modulo 83. -/
def e83_713 : Entry := ⟨((-975,630,450),(738,975,234),(234,-450,1137)),0,2,21⟩
/-- Rotation entry 714 in the panel certificates modulo 83. -/
def e83_714 : Entry := ⟨((-18,-705,1026),(-774,810,543),(975,630,450)),0,2,28⟩
/-- Rotation entry 715 in the panel certificates modulo 83. -/
def e83_715 : Entry := ⟨((270,-270,1185),(954,-705,-378),(-753,-990,-54)),0,2,33⟩
/-- Rotation entry 716 in the panel certificates modulo 83. -/
def e83_716 : Entry := ⟨((-954,270,753),(-378,-1185,-54),(705,-270,990)),0,2,74⟩
/-- Rotation entry 717 in the panel certificates modulo 83. -/
def e83_717 : Entry := ⟨((-560,-380,1045),(-931,800,-208),(-608,-875,-644)),1,2,23⟩
/-- Rotation entry 718 in the panel certificates modulo 83. -/
def e83_718 : Entry := ⟨((830,830,415),(-415,-166,1162),(830,-913,166)),2,5,0⟩
/-- Rotation entry 719 in the panel certificates modulo 83. -/
def e83_719 : Entry := ⟨((913,-166,-830),(-830,-415,-830),(166,-1162,415)),3,1,0⟩
/-- Rotation entry 720 in the panel certificates modulo 83. -/
def e83_720 : Entry := ⟨((913,-166,830),(166,-1162,-415),(830,415,-830)),4,1,0⟩
/-- Rotation entry 721 in the panel certificates modulo 83. -/
def e83_721 : Entry := ⟨((630,975,450),(225,-630,1050),(1050,-450,-495)),0,0,9⟩
/-- Rotation entry 722 in the panel certificates modulo 83. -/
def e83_722 : Entry := ⟨((630,-450,-975),(-1050,-495,-450),(-225,1050,-630)),0,0,11⟩
/-- Rotation entry 723 in the panel certificates modulo 83. -/
def e83_723 : Entry := ⟨((450,-630,-975),(-1050,225,-630),(495,1050,-450)),0,0,19⟩
/-- Rotation entry 724 in the panel certificates modulo 83. -/
def e83_724 : Entry := ⟨((630,1050,-225),(-450,495,1050),(975,-450,630)),0,0,24⟩
/-- Rotation entry 725 in the panel certificates modulo 83. -/
def e83_725 : Entry := ⟨((450,-1050,-495),(630,-225,1050),(975,630,-450)),0,0,27⟩
/-- Rotation entry 726 in the panel certificates modulo 83. -/
def e83_726 : Entry := ⟨((270,-270,-1185),(-30,-1215,270),(1215,30,270)),0,0,34⟩
/-- Rotation entry 727 in the panel certificates modulo 83. -/
def e83_727 : Entry := ⟨((705,630,-810),(-810,945,30),(630,510,945)),0,0,38⟩
/-- Rotation entry 728 in the panel certificates modulo 83. -/
def e83_728 : Entry := ⟨((945,630,-510),(-810,705,-630),(30,-810,-945)),0,0,47⟩
/-- Rotation entry 729 in the panel certificates modulo 83. -/
def e83_729 : Entry := ⟨((945,630,510),(30,-810,945),(810,-705,-630)),0,0,49⟩
/-- Rotation entry 730 in the panel certificates modulo 83. -/
def e83_730 : Entry := ⟨((945,-510,630),(-810,-630,705),(-30,945,810)),0,0,53⟩
/-- Rotation entry 731 in the panel certificates modulo 83. -/
def e83_731 : Entry := ⟨((630,510,-945),(-705,-630,-810),(810,-945,30)),0,0,60⟩
/-- Rotation entry 732 in the panel certificates modulo 83. -/
def e83_732 : Entry := ⟨((990,705,-270),(-570,990,495),(-495,270,-1110)),0,0,65⟩
/-- Rotation entry 733 in the panel certificates modulo 83. -/
def e83_733 : Entry := ⟨((495,-990,-570),(-270,-705,990),(1110,270,495)),0,0,66⟩
/-- Rotation entry 734 in the panel certificates modulo 83. -/
def e83_734 : Entry := ⟨((495,-1110,-270),(-570,-495,990),(990,270,705)),0,0,68⟩
/-- Rotation entry 735 in the panel certificates modulo 83. -/
def e83_735 : Entry := ⟨((990,495,-570),(-270,1110,495),(-705,270,-990)),0,0,74⟩
/-- Rotation entry 736 in the panel certificates modulo 83. -/
def e83_736 : Entry := ⟨((270,495,-1110),(-990,-570,-495),(705,-990,-270)),0,0,75⟩
/-- Rotation entry 737 in the panel certificates modulo 83. -/
def e83_737 : Entry := ⟨((1110,270,-495),(-270,-705,-990),(-495,990,-570)),0,0,83⟩
/-- Rotation entry 738 in the panel certificates modulo 83. -/
def e83_738 : Entry := ⟨((495,-570,-990),(270,-990,705),(1110,495,270)),0,0,84⟩
/-- Rotation entry 739 in the panel certificates modulo 83. -/
def e83_739 : Entry := ⟨((755,700,-700),(-700,1000,245),(700,245,1000)),3,0,3⟩
/-- Rotation entry 740 in the panel certificates modulo 83. -/
def e83_740 : Entry := ⟨((1060,620,205),(395,-920,740),(520,-565,-980)),3,0,4⟩
/-- Rotation entry 741 in the panel certificates modulo 83. -/
def e83_741 : Entry := ⟨((920,-80,-835),(-760,445,-880),(-355,-1160,-280)),3,0,8⟩
/-- Rotation entry 742 in the panel certificates modulo 83. -/
def e83_742 : Entry := ⟨((1180,-340,205),(-235,-80,1220),(-320,-1195,-140)),3,0,14⟩
/-- Rotation entry 743 in the panel certificates modulo 83. -/
def e83_743 : Entry := ⟨((1165,380,220),(-380,560,1045),(220,-1045,640)),3,0,17⟩
/-- Rotation entry 744 in the panel certificates modulo 83. -/
def e83_744 : Entry := ⟨((520,-1060,-395),(-565,-620,920),(980,205,740)),3,0,20⟩
/-- Rotation entry 745 in the panel certificates modulo 83. -/
def e83_745 : Entry := ⟨((740,-395,920),(-205,1060,620),(980,520,-565)),3,0,30⟩
/-- Rotation entry 746 in the panel certificates modulo 83. -/
def e83_746 : Entry := ⟨((980,565,-520),(-740,920,-395),(-205,-620,-1060)),3,0,32⟩
/-- Rotation entry 747 in the panel certificates modulo 83. -/
def e83_747 : Entry := ⟨((700,-700,-755),(-245,-1000,700),(-1000,-245,-700)),3,0,33⟩
/-- Rotation entry 748 in the panel certificates modulo 83. -/
def e83_748 : Entry := ⟨((920,-395,740),(-565,520,980),(620,1060,-205)),3,0,36⟩
/-- Rotation entry 749 in the panel certificates modulo 83. -/
def e83_749 : Entry := ⟨((-140,-205,-1220),(-320,-1180,235),(1195,-340,-80)),3,0,37⟩
/-- Rotation entry 750 in the panel certificates modulo 83. -/
def e83_750 : Entry := ⟨((725,880,500),(-620,-100,1075),(800,-875,380)),3,0,40⟩
/-- Rotation entry 751 in the panel certificates modulo 83. -/
def e83_751 : Entry := ⟨((100,-1075,-620),(-880,-500,725),(875,-380,800)),3,0,43⟩
/-- Rotation entry 752 in the panel certificates modulo 83. -/
def e83_752 : Entry := ⟨((500,-725,-880),(-1075,-620,-100),(380,-800,875)),3,0,55⟩
/-- Rotation entry 753 in the panel certificates modulo 83. -/
def e83_753 : Entry := ⟨((920,355,-760),(-835,280,-880),(80,-1160,-445)),3,0,56⟩
/-- Rotation entry 754 in the panel certificates modulo 83. -/
def e83_754 : Entry := ⟨((1160,-380,245),(-220,115,1220),(395,1180,-40)),3,0,67⟩
/-- Rotation entry 755 in the panel certificates modulo 83. -/
def e83_755 : Entry := ⟨((800,-620,725),(380,1075,500),(875,100,-880)),3,0,70⟩
/-- Rotation entry 756 in the panel certificates modulo 83. -/
def e83_756 : Entry := ⟨((1040,445,-520),(-320,-520,-1085),(-605,1040,-320)),3,0,78⟩
/-- Rotation entry 757 in the panel certificates modulo 83. -/
def e83_757 : Entry := ⟨((1220,115,-220),(-40,1180,395),(245,-380,1160)),3,0,80⟩
/-- Rotation entry 758 in the panel certificates modulo 83. -/
def e83_758 : Entry := ⟨((500,-380,-1075),(-880,-875,-100),(725,-800,620)),3,0,81⟩
/-- Rotation entry 759 in the panel certificates modulo 83. -/
def e83_759 : Entry := ⟨((1060,-205,620),(-520,-980,565),(395,-740,-920)),4,0,2⟩
/-- Rotation entry 760 in the panel certificates modulo 83. -/
def e83_760 : Entry := ⟨((880,-760,-445),(-280,355,-1160),(-835,-920,-80)),4,0,14⟩
/-- Rotation entry 761 in the panel certificates modulo 83. -/
def e83_761 : Entry := ⟨((620,205,1060),(-565,-980,520),(920,-740,-395)),4,0,32⟩
/-- Rotation entry 762 in the panel certificates modulo 83. -/
def e83_762 : Entry := ⟨((640,605,-880),(-880,880,-35),(605,640,880)),4,0,33⟩
/-- Rotation entry 763 in the panel certificates modulo 83. -/
def e83_763 : Entry := ⟨((1000,-700,245),(-700,-755,700),(-245,-700,-1000)),4,0,36⟩
/-- Rotation entry 764 in the panel certificates modulo 83. -/
def e83_764 : Entry := ⟨((1220,205,-140),(-235,1180,-320),(80,340,1195)),4,0,44⟩
/-- Rotation entry 765 in the panel certificates modulo 83. -/
def e83_765 : Entry := ⟨((760,920,-355),(445,80,1160),(880,-835,-280)),4,0,45⟩
/-- Rotation entry 766 in the panel certificates modulo 83. -/
def e83_766 : Entry := ⟨((875,100,880),(380,1075,-500),(800,-620,-725)),4,0,64⟩
/-- Rotation entry 767 in the panel certificates modulo 83. -/
def e83_767 : Entry := ⟨((980,280,715),(-755,140,980),(140,-1205,280)),4,0,67⟩
/-- Rotation entry 768 in the panel certificates modulo 83. -/
def e83_768 : Entry := ⟨((980,-755,-140),(-715,-980,280),(-280,-140,-1205)),4,0,77⟩
/-- Rotation entry 769 in the panel certificates modulo 83. -/
def e83_769 : Entry := ⟨((1185,-270,270),(54,990,753),(378,705,-954)),0,3,3⟩
/-- Rotation entry 770 in the panel certificates modulo 83. -/
def e83_770 : Entry := ⟨((786,-945,-198),(-270,30,-1215),(927,810,-186)),0,3,4⟩
/-- Rotation entry 771 in the panel certificates modulo 83. -/
def e83_771 : Entry := ⟨((126,-225,-1218),(657,1050,-126),(1050,-630,225)),0,3,17⟩
/-- Rotation entry 772 in the panel certificates modulo 83. -/
def e83_772 : Entry := ⟨((774,810,543),(18,-705,1026),(975,-630,-450)),0,3,21⟩
/-- Rotation entry 773 in the panel certificates modulo 83. -/
def e83_773 : Entry := ⟨((975,-630,450),(-234,450,1137),(738,975,-234)),0,3,22⟩
/-- Rotation entry 774 in the panel certificates modulo 83. -/
def e83_774 : Entry := ⟨((-78,-630,-1071),(-630,945,-510),(1071,510,-378)),0,3,37⟩
/-- Rotation entry 775 in the panel certificates modulo 83. -/
def e83_775 : Entry := ⟨((945,30,-810),(-786,-270,-927),(-198,1215,-186)),0,3,45⟩
/-- Rotation entry 776 in the panel certificates modulo 83. -/
def e83_776 : Entry := ⟨((159,630,-1062),(738,810,591),(990,-705,-270)),0,3,70⟩
/-- Rotation entry 777 in the panel certificates modulo 83. -/
def e83_777 : Entry := ⟨((1134,-30,513),(-495,270,1110),(138,1215,-234)),0,3,71⟩
/-- Rotation entry 778 in the panel certificates modulo 83. -/
def e83_778 : Entry := ⟨((705,-270,-990),(378,1185,-54),(954,-270,753)),0,3,77⟩
/-- Rotation entry 779 in the panel certificates modulo 83. -/
def e83_779 : Entry := ⟨((369,-1050,558),(-270,495,1110),(1158,450,81)),0,3,80⟩
/-- Rotation entry 780 in the panel certificates modulo 83. -/
def e83_780 : Entry := ⟨((726,-990,207),(-882,-495,726),(495,570,990)),0,3,81⟩
/-- Rotation entry 781 in the panel certificates modulo 83. -/
def e83_781 : Entry := ⟨((1110,-513,-234),(-270,-30,-1215),(-495,-1134,138)),0,5,2⟩
/-- Rotation entry 782 in the panel certificates modulo 83. -/
def e83_782 : Entry := ⟨((810,543,774),(-630,-450,975),(705,-1026,-18)),0,5,5⟩
/-- Rotation entry 783 in the panel certificates modulo 83. -/
def e83_783 : Entry := ⟨((630,-975,-450),(-705,18,-1026),(810,774,-543)),0,5,8⟩
/-- Rotation entry 784 in the panel certificates modulo 83. -/
def e83_784 : Entry := ⟨((810,81,-942),(-30,1242,81),(-945,30,-810)),0,5,44⟩
/-- Rotation entry 785 in the panel certificates modulo 83. -/
def e83_785 : Entry := ⟨((630,705,-810),(-975,-18,-774),(450,-1026,-543)),0,5,55⟩
/-- Rotation entry 786 in the panel certificates modulo 83. -/
def e83_786 : Entry := ⟨((1050,198,639),(-495,-570,990),(450,-1089,-402)),0,5,62⟩
/-- Rotation entry 787 in the panel certificates modulo 83. -/
def e83_787 : Entry := ⟨((570,990,495),(-495,726,-882),(990,-207,-726)),0,5,64⟩
/-- Rotation entry 788 in the panel certificates modulo 83. -/
def e83_788 : Entry := ⟨((810,-738,591),(-705,-990,-270),(630,-159,-1062)),0,5,78⟩
/-- Rotation entry 789 in the panel certificates modulo 83. -/
def e83_789 : Entry := ⟨((1108,500,-269),(115,380,1180),(556,-1075,292)),3,3,58⟩
/-- Rotation entry 790 in the panel certificates modulo 83. -/
def e83_790 : Entry := ⟨((821,-920,172),(-872,-835,-304),(340,80,-1195)),4,3,43⟩
/-- Rotation entry 791 in the panel certificates modulo 83. -/
def e83_791 : Entry := ⟨((544,80,-1117),(-340,1195,-80),(1067,340,544)),4,3,56⟩
/-- Rotation entry 792 in the panel certificates modulo 83. -/
def e83_792 : Entry := ⟨((268,-760,-949),(-725,-880,500),(976,-445,632)),4,3,58⟩
/-- Rotation entry 793 in the panel certificates modulo 83. -/
def e83_793 : Entry := ⟨((556,-115,-1108),(-1075,-380,-500),(292,-1180,269)),4,3,73⟩
/-- Rotation entry 794 in the panel certificates modulo 83. -/
def e83_794 : Entry := ⟨((830,166,-913),(-415,1162,-166),(-830,-415,-830)),3,6,0⟩
/-- Rotation entry 795 in the panel certificates modulo 83. -/
def e83_795 : Entry := ⟨((-913,-166,830),(-166,-1162,-415),(-830,415,-830)),1,4,0⟩
/-- Rotation entry 796 in the panel certificates modulo 83. -/
def e83_796 : Entry := ⟨((-913,-166,-830),(830,-415,-830),(-166,-1162,415)),2,4,0⟩
/-- Rotation entry 797 in the panel certificates modulo 83. -/
def e83_797 : Entry := ⟨((-830,830,415),(415,-166,1162),(-830,-913,166)),3,5,0⟩
/-- Rotation entry 798 in the panel certificates modulo 83. -/
def e83_798 : Entry := ⟨((-630,-450,-975),(1050,-495,-450),(225,1050,-630)),0,0,6⟩
/-- Rotation entry 799 in the panel certificates modulo 83. -/
def e83_799 : Entry := ⟨((-630,975,450),(-225,-630,1050),(-1050,-450,-495)),0,0,8⟩
/-- Rotation entry 800 in the panel certificates modulo 83. -/
def e83_800 : Entry := ⟨((-450,-630,-975),(1050,225,-630),(-495,1050,-450)),0,0,14⟩
/-- Rotation entry 801 in the panel certificates modulo 83. -/
def e83_801 : Entry := ⟨((-450,-1050,-495),(-630,-225,1050),(-975,630,-450)),0,0,22⟩
/-- Rotation entry 802 in the panel certificates modulo 83. -/
def e83_802 : Entry := ⟨((-630,1050,-225),(450,495,1050),(-975,-450,630)),0,0,25⟩
/-- Rotation entry 803 in the panel certificates modulo 83. -/
def e83_803 : Entry := ⟨((-270,-270,-1185),(30,-1215,270),(-1215,30,270)),0,0,31⟩
/-- Rotation entry 804 in the panel certificates modulo 83. -/
def e83_804 : Entry := ⟨((-705,630,-810),(810,945,30),(-630,510,945)),0,0,39⟩
/-- Rotation entry 805 in the panel certificates modulo 83. -/
def e83_805 : Entry := ⟨((-945,630,-510),(810,705,-630),(-30,-810,-945)),0,0,42⟩
/-- Rotation entry 806 in the panel certificates modulo 83. -/
def e83_806 : Entry := ⟨((-945,-510,630),(810,-630,705),(30,945,810)),0,0,52⟩
/-- Rotation entry 807 in the panel certificates modulo 83. -/
def e83_807 : Entry := ⟨((-945,630,510),(-30,-810,945),(-810,-705,-630)),0,0,56⟩
/-- Rotation entry 808 in the panel certificates modulo 83. -/
def e83_808 : Entry := ⟨((-630,510,-945),(705,-630,-810),(-810,-945,30)),0,0,57⟩
/-- Rotation entry 809 in the panel certificates modulo 83. -/
def e83_809 : Entry := ⟨((-495,-1110,-270),(570,-495,990),(-990,270,705)),0,0,61⟩
/-- Rotation entry 810 in the panel certificates modulo 83. -/
def e83_810 : Entry := ⟨((-495,-990,-570),(270,-705,990),(-1110,270,495)),0,0,63⟩
/-- Rotation entry 811 in the panel certificates modulo 83. -/
def e83_811 : Entry := ⟨((-990,705,-270),(570,990,495),(495,270,-1110)),0,0,64⟩
/-- Rotation entry 812 in the panel certificates modulo 83. -/
def e83_812 : Entry := ⟨((-270,495,-1110),(990,-570,-495),(-705,-990,-270)),0,0,78⟩
/-- Rotation entry 813 in the panel certificates modulo 83. -/
def e83_813 : Entry := ⟨((-990,495,-570),(270,1110,495),(705,270,-990)),0,0,79⟩
/-- Rotation entry 814 in the panel certificates modulo 83. -/
def e83_814 : Entry := ⟨((-495,-570,-990),(-270,-990,705),(-1110,495,270)),0,0,81⟩
/-- Rotation entry 815 in the panel certificates modulo 83. -/
def e83_815 : Entry := ⟨((-1110,270,-495),(270,-705,-990),(495,990,-570)),0,0,82⟩
/-- Rotation entry 816 in the panel certificates modulo 83. -/
def e83_816 : Entry := ⟨((-1060,-205,620),(520,-980,565),(-395,-740,-920)),1,0,3⟩
/-- Rotation entry 817 in the panel certificates modulo 83. -/
def e83_817 : Entry := ⟨((-880,-760,-445),(280,355,-1160),(835,-920,-80)),1,0,19⟩
/-- Rotation entry 818 in the panel certificates modulo 83. -/
def e83_818 : Entry := ⟨((-1000,-700,245),(700,-755,700),(245,-700,-1000)),1,0,29⟩
/-- Rotation entry 819 in the panel certificates modulo 83. -/
def e83_819 : Entry := ⟨((-640,605,-880),(880,880,-35),(-605,640,880)),1,0,32⟩
/-- Rotation entry 820 in the panel certificates modulo 83. -/
def e83_820 : Entry := ⟨((-620,205,1060),(565,-980,520),(-920,-740,-395)),1,0,33⟩
/-- Rotation entry 821 in the panel certificates modulo 83. -/
def e83_821 : Entry := ⟨((-760,920,-355),(-445,80,1160),(-880,-835,-280)),1,0,44⟩
/-- Rotation entry 822 in the panel certificates modulo 83. -/
def e83_822 : Entry := ⟨((-1220,205,-140),(235,1180,-320),(-80,340,1195)),1,0,45⟩
/-- Rotation entry 823 in the panel certificates modulo 83. -/
def e83_823 : Entry := ⟨((-980,280,715),(755,140,980),(-140,-1205,280)),1,0,62⟩
/-- Rotation entry 824 in the panel certificates modulo 83. -/
def e83_824 : Entry := ⟨((-875,100,880),(-380,1075,-500),(-800,-620,-725)),1,0,65⟩
/-- Rotation entry 825 in the panel certificates modulo 83. -/
def e83_825 : Entry := ⟨((-980,-755,-140),(715,-980,280),(280,-140,-1205)),1,0,76⟩
/-- Rotation entry 826 in the panel certificates modulo 83. -/
def e83_826 : Entry := ⟨((-1060,620,205),(-395,-920,740),(-520,-565,-980)),2,0,1⟩
/-- Rotation entry 827 in the panel certificates modulo 83. -/
def e83_827 : Entry := ⟨((-755,700,-700),(700,1000,245),(-700,245,1000)),2,0,2⟩
/-- Rotation entry 828 in the panel certificates modulo 83. -/
def e83_828 : Entry := ⟨((-920,-80,-835),(760,445,-880),(355,-1160,-280)),2,0,9⟩
/-- Rotation entry 829 in the panel certificates modulo 83. -/
def e83_829 : Entry := ⟨((-520,-1060,-395),(565,-620,920),(-980,205,740)),2,0,13⟩
/-- Rotation entry 830 in the panel certificates modulo 83. -/
def e83_830 : Entry := ⟨((-1165,380,220),(380,560,1045),(-220,-1045,640)),2,0,16⟩
/-- Rotation entry 831 in the panel certificates modulo 83. -/
def e83_831 : Entry := ⟨((-1180,-340,205),(235,-80,1220),(320,-1195,-140)),2,0,19⟩
/-- Rotation entry 832 in the panel certificates modulo 83. -/
def e83_832 : Entry := ⟨((-920,-395,740),(565,520,980),(-620,1060,-205)),2,0,29⟩
/-- Rotation entry 833 in the panel certificates modulo 83. -/
def e83_833 : Entry := ⟨((-700,-700,-755),(245,-1000,700),(1000,-245,-700)),2,0,32⟩
/-- Rotation entry 834 in the panel certificates modulo 83. -/
def e83_834 : Entry := ⟨((-980,565,-520),(740,920,-395),(205,-620,-1060)),2,0,33⟩
/-- Rotation entry 835 in the panel certificates modulo 83. -/
def e83_835 : Entry := ⟨((-740,-395,920),(205,1060,620),(-980,520,-565)),2,0,35⟩
/-- Rotation entry 836 in the panel certificates modulo 83. -/
def e83_836 : Entry := ⟨((-725,880,500),(620,-100,1075),(-800,-875,380)),2,0,37⟩
/-- Rotation entry 837 in the panel certificates modulo 83. -/
def e83_837 : Entry := ⟨((140,-205,-1220),(320,-1180,235),(-1195,-340,-80)),2,0,40⟩
/-- Rotation entry 838 in the panel certificates modulo 83. -/
def e83_838 : Entry := ⟨((-100,-1075,-620),(880,-500,725),(-875,-380,800)),2,0,46⟩
/-- Rotation entry 839 in the panel certificates modulo 83. -/
def e83_839 : Entry := ⟨((-920,355,-760),(835,280,-880),(-80,-1160,-445)),2,0,49⟩
/-- Rotation entry 840 in the panel certificates modulo 83. -/
def e83_840 : Entry := ⟨((-500,-725,-880),(1075,-620,-100),(-380,-800,875)),2,0,50⟩
/-- Rotation entry 841 in the panel certificates modulo 83. -/
def e83_841 : Entry := ⟨((-1160,-380,245),(220,115,1220),(-395,1180,-40)),2,0,62⟩
/-- Rotation entry 842 in the panel certificates modulo 83. -/
def e83_842 : Entry := ⟨((-800,-620,725),(-380,1075,500),(-875,100,-880)),2,0,71⟩
/-- Rotation entry 843 in the panel certificates modulo 83. -/
def e83_843 : Entry := ⟨((-1220,115,-220),(40,1180,395),(-245,-380,1160)),2,0,73⟩
/-- Rotation entry 844 in the panel certificates modulo 83. -/
def e83_844 : Entry := ⟨((-1040,445,-520),(320,-520,-1085),(605,1040,-320)),2,0,75⟩
/-- Rotation entry 845 in the panel certificates modulo 83. -/
def e83_845 : Entry := ⟨((-500,-380,-1075),(880,-875,-100),(-725,-800,620)),2,0,84⟩
/-- Rotation entry 846 in the panel certificates modulo 83. -/
def e83_846 : Entry := ⟨((-786,-945,-198),(270,30,-1215),(-927,810,-186)),0,2,1⟩
/-- Rotation entry 847 in the panel certificates modulo 83. -/
def e83_847 : Entry := ⟨((-1185,-270,270),(-54,990,753),(-378,705,-954)),0,2,2⟩
/-- Rotation entry 848 in the panel certificates modulo 83. -/
def e83_848 : Entry := ⟨((-126,-225,-1218),(-657,1050,-126),(-1050,-630,225)),0,2,16⟩
/-- Rotation entry 849 in the panel certificates modulo 83. -/
def e83_849 : Entry := ⟨((-975,-630,450),(234,450,1137),(-738,975,-234)),0,2,27⟩
/-- Rotation entry 850 in the panel certificates modulo 83. -/
def e83_850 : Entry := ⟨((-774,810,543),(-18,-705,1026),(-975,-630,-450)),0,2,28⟩
/-- Rotation entry 851 in the panel certificates modulo 83. -/
def e83_851 : Entry := ⟨((78,-630,-1071),(630,945,-510),(-1071,510,-378)),0,2,40⟩
/-- Rotation entry 852 in the panel certificates modulo 83. -/
def e83_852 : Entry := ⟨((-945,30,-810),(786,-270,-927),(198,1215,-186)),0,2,44⟩
/-- Rotation entry 853 in the panel certificates modulo 83. -/
def e83_853 : Entry := ⟨((-1134,-30,513),(495,270,1110),(-138,1215,-234)),0,2,70⟩
/-- Rotation entry 854 in the panel certificates modulo 83. -/
def e83_854 : Entry := ⟨((-159,630,-1062),(-738,810,591),(-990,-705,-270)),0,2,71⟩
/-- Rotation entry 855 in the panel certificates modulo 83. -/
def e83_855 : Entry := ⟨((-369,-1050,558),(270,495,1110),(-1158,450,81)),0,2,73⟩
/-- Rotation entry 856 in the panel certificates modulo 83. -/
def e83_856 : Entry := ⟨((-705,-270,-990),(-378,1185,-54),(-954,-270,753)),0,2,76⟩
/-- Rotation entry 857 in the panel certificates modulo 83. -/
def e83_857 : Entry := ⟨((-726,-990,207),(882,-495,726),(-495,570,990)),0,2,84⟩
/-- Rotation entry 858 in the panel certificates modulo 83. -/
def e83_858 : Entry := ⟨((-1110,-513,-234),(270,-30,-1215),(495,-1134,138)),0,5,3⟩
/-- Rotation entry 859 in the panel certificates modulo 83. -/
def e83_859 : Entry := ⟨((-630,-975,-450),(705,18,-1026),(-810,774,-543)),0,5,9⟩
/-- Rotation entry 860 in the panel certificates modulo 83. -/
def e83_860 : Entry := ⟨((-810,543,774),(630,-450,975),(-705,-1026,-18)),0,5,12⟩
/-- Rotation entry 861 in the panel certificates modulo 83. -/
def e83_861 : Entry := ⟨((-810,81,-942),(30,1242,81),(945,30,-810)),0,5,45⟩
/-- Rotation entry 862 in the panel certificates modulo 83. -/
def e83_862 : Entry := ⟨((-630,705,-810),(975,-18,-774),(-450,-1026,-543)),0,5,50⟩
/-- Rotation entry 863 in the panel certificates modulo 83. -/
def e83_863 : Entry := ⟨((-570,990,495),(495,726,-882),(-990,-207,-726)),0,5,65⟩
/-- Rotation entry 864 in the panel certificates modulo 83. -/
def e83_864 : Entry := ⟨((-1050,198,639),(495,-570,990),(-450,-1089,-402)),0,5,67⟩
/-- Rotation entry 865 in the panel certificates modulo 83. -/
def e83_865 : Entry := ⟨((-810,-738,591),(705,-990,-270),(-630,-159,-1062)),0,5,75⟩
/-- Rotation entry 866 in the panel certificates modulo 83. -/
def e83_866 : Entry := ⟨((-821,-920,172),(872,-835,-304),(-340,80,-1195)),1,2,46⟩
/-- Rotation entry 867 in the panel certificates modulo 83. -/
def e83_867 : Entry := ⟨((-544,80,-1117),(340,1195,-80),(-1067,340,544)),1,2,49⟩
/-- Rotation entry 868 in the panel certificates modulo 83. -/
def e83_868 : Entry := ⟨((-268,-760,-949),(725,-880,500),(-976,-445,632)),1,2,59⟩
/-- Rotation entry 869 in the panel certificates modulo 83. -/
def e83_869 : Entry := ⟨((-556,-115,-1108),(1075,-380,-500),(-292,-1180,269)),1,2,80⟩
/-- Rotation entry 870 in the panel certificates modulo 83. -/
def e83_870 : Entry := ⟨((-1108,500,-269),(-115,380,1180),(-556,-1075,292)),2,2,59⟩
/-- Rotation entry 871 in the panel certificates modulo 83. -/
def e83_871 : Entry := ⟨((-830,166,-913),(415,1162,-166),(830,-415,-830)),2,6,0⟩
/-- Rotation entry 872 in the panel certificates modulo 83. -/
def e83_872 : Entry := ⟨((80,-920,835),(-1160,-355,-280),(445,-760,-880)),4,0,22⟩
/-- Rotation entry 873 in the panel certificates modulo 83. -/
def e83_873 : Entry := ⟨((880,-280,-835),(760,-355,920),(-445,-1160,-80)),4,0,55⟩
/-- Rotation entry 874 in the panel certificates modulo 83. -/
def e83_874 : Entry := ⟨((-140,-205,1220),(320,1180,235),(1195,-340,80)),4,0,59⟩
/-- Rotation entry 875 in the panel certificates modulo 83. -/
def e83_875 : Entry := ⟨((1137,-234,450),(-234,738,975),(450,975,-630)),0,1,18⟩
/-- Rotation entry 876 in the panel certificates modulo 83. -/
def e83_876 : Entry := ⟨((-81,-558,-1110),(1158,369,-270),(450,-1050,495)),0,1,28⟩
/-- Rotation entry 877 in the panel certificates modulo 83. -/
def e83_877 : Entry := ⟨((-753,-954,-270),(54,-378,1185),(990,-705,-270)),0,1,70⟩
/-- Rotation entry 878 in the panel certificates modulo 83. -/
def e83_878 : Entry := ⟨((1050,495,450),(369,270,-1158),(558,-1110,-81)),0,2,11⟩
/-- Rotation entry 879 in the panel certificates modulo 83. -/
def e83_879 : Entry := ⟨((591,-270,-1062),(-738,-990,-159),(810,-705,630)),0,2,47⟩
/-- Rotation entry 880 in the panel certificates modulo 83. -/
def e83_880 : Entry := ⟨((1195,-80,-340),(320,-235,1180),(-140,-1220,-205)),2,0,60⟩
/-- Rotation entry 881 in the panel certificates modulo 83. -/
def e83_881 : Entry := ⟨((198,-786,945),(-186,927,810),(1215,270,-30)),0,1,35⟩
/-- Rotation entry 882 in the panel certificates modulo 83. -/
def e83_882 : Entry := ⟨((378,-1071,510),(-1071,-78,630),(-510,-630,-945)),0,1,55⟩
/-- Rotation entry 883 in the panel certificates modulo 83. -/
def e83_883 : Entry := ⟨((753,-54,-990),(-954,-378,-705),(270,-1185,270)),0,4,35⟩
/-- Rotation entry 884 in the panel certificates modulo 83. -/
def e83_884 : Entry := ⟨((945,-810,30),(786,927,270),(198,186,-1215)),0,4,55⟩
/-- Rotation entry 885 in the panel certificates modulo 83. -/
def e83_885 : Entry := ⟨((945,-786,198),(-30,270,1215),(810,927,-186)),0,6,35⟩
/-- Rotation entry 886 in the panel certificates modulo 83. -/
def e83_886 : Entry := ⟨((980,-715,280),(-140,280,1205),(-755,-980,140)),2,0,66⟩
/-- Rotation entry 887 in the panel certificates modulo 83. -/
def e83_887 : Entry := ⟨((640,-1045,-220),(-1045,-560,-380),(-220,-380,1165)),4,0,10⟩
/-- Rotation entry 888 in the panel certificates modulo 83. -/
def e83_888 : Entry := ⟨((-198,-1089,-570),(-1050,450,-495),(639,402,-990)),0,1,10⟩
/-- Rotation entry 889 in the panel certificates modulo 83. -/
def e83_889 : Entry := ⟨((-1134,-510,63),(-225,630,1050),(462,-945,666)),0,2,10⟩
/-- Rotation entry 890 in the panel certificates modulo 83. -/
def e83_890 : Entry := ⟨((270,-1110,-495),(369,558,-1050),(-1158,-81,-450)),0,4,74⟩
/-- Rotation entry 891 in the panel certificates modulo 83. -/
def e83_891 : Entry := ⟨((270,-1110,495),(-1158,-81,450),(-369,-558,-1050)),0,4,77⟩
/-- Rotation entry 892 in the panel certificates modulo 83. -/
def e83_892 : Entry := ⟨((990,-495,570),(207,-726,-990),(-726,-882,495)),0,4,79⟩
/-- Rotation entry 893 in the panel certificates modulo 83. -/
def e83_893 : Entry := ⟨((990,-495,-570),(270,1110,-495),(705,270,990)),0,0,76⟩
/-- Rotation entry 894 in the panel certificates modulo 83. -/
def e83_894 : Entry := ⟨((880,-875,-100),(-500,-380,-1075),(725,800,-620)),2,0,84⟩
/-- Rotation entry 895 in the panel certificates modulo 83. -/
def e83_895 : Entry := ⟨((-1096,-172,565),(355,760,920),(472,-971,620)),2,4,39⟩
/-- Rotation entry 896 in the panel certificates modulo 83. -/
def e83_896 : Entry := ⟨((380,-1045,-560),(220,640,-1045),(-1165,-220,-380)),2,0,14⟩
/-- Rotation entry 897 in the panel certificates modulo 83. -/
def e83_897 : Entry := ⟨((-220,-1045,640),(380,560,1045),(-1165,380,220)),2,0,16⟩
/-- Rotation entry 898 in the panel certificates modulo 83. -/
def e83_898 : Entry := ⟨((560,380,1045),(-380,1165,-220),(-1045,-220,640)),2,0,24⟩
/-- Rotation entry 899 in the panel certificates modulo 83. -/
def e83_899 : Entry := ⟨((-875,-380,800),(100,1075,620),(880,-500,725)),2,0,46⟩
/-- Rotation entry 900 in the panel certificates modulo 83. -/
def e83_900 : Entry := ⟨((1180,235,320),(340,-80,-1195),(205,-1220,140)),2,0,52⟩
/-- Rotation entry 901 in the panel certificates modulo 83. -/
def e83_901 : Entry := ⟨((-800,-620,725),(-875,100,-880),(-380,1075,500)),2,0,71⟩
/-- Rotation entry 902 in the panel certificates modulo 83. -/
def e83_902 : Entry := ⟨((100,-875,-880),(620,800,-725),(1075,-380,500)),2,0,78⟩
/-- Rotation entry 903 in the panel certificates modulo 83. -/
def e83_903 : Entry := ⟨((207,-990,726),(726,-495,-882),(-990,-570,-495)),0,2,75⟩
/-- Rotation entry 904 in the panel certificates modulo 83. -/
def e83_904 : Entry := ⟨((450,-1050,495),(-402,-639,-990),(1089,198,-570)),0,4,28⟩
/-- Rotation entry 905 in the panel certificates modulo 83. -/
def e83_905 : Entry := ⟨((30,-1215,-270),(-513,234,-1110),(-1134,-138,495)),0,4,32⟩
/-- Rotation entry 906 in the panel certificates modulo 83. -/
def e83_906 : Entry := ⟨((700,-1000,245),(755,700,700),(-700,-245,1000)),4,0,4⟩
/-- Rotation entry 907 in the panel certificates modulo 83. -/
def e83_907 : Entry := ⟨((-700,-1000,245),(-755,700,700),(700,-245,1000)),1,0,1⟩
/-- Rotation entry 908 in the panel certificates modulo 83. -/
def e83_908 : Entry := ⟨((220,-1045,640),(-380,560,1045),(1165,380,220)),3,0,17⟩
/-- Rotation entry 909 in the panel certificates modulo 83. -/
def e83_909 : Entry := ⟨((-380,-1045,-560),(-220,640,-1045),(1165,-220,-380)),3,0,19⟩
/-- Rotation entry 910 in the panel certificates modulo 83. -/
def e83_910 : Entry := ⟨((-560,380,1045),(380,1165,-220),(1045,-220,640)),3,0,25⟩
/-- Rotation entry 911 in the panel certificates modulo 83. -/
def e83_911 : Entry := ⟨((875,-380,800),(-100,1075,620),(-880,-500,725)),3,0,43⟩
/-- Rotation entry 912 in the panel certificates modulo 83. -/
def e83_912 : Entry := ⟨((-1180,235,320),(-340,-80,-1195),(-205,-1220,140)),3,0,53⟩
/-- Rotation entry 913 in the panel certificates modulo 83. -/
def e83_913 : Entry := ⟨((800,-620,725),(875,100,-880),(380,1075,500)),3,0,70⟩
/-- Rotation entry 914 in the panel certificates modulo 83. -/
def e83_914 : Entry := ⟨((-100,-875,-880),(-620,800,-725),(-1075,-380,500)),3,0,75⟩
/-- Rotation entry 915 in the panel certificates modulo 83. -/
def e83_915 : Entry := ⟨((-450,-1050,495),(402,-639,-990),(-1089,198,-570)),0,1,21⟩
/-- Rotation entry 916 in the panel certificates modulo 83. -/
def e83_916 : Entry := ⟨((-30,-1215,-270),(513,234,-1110),(1134,-138,495)),0,1,33⟩
/-- Rotation entry 917 in the panel certificates modulo 83. -/
def e83_917 : Entry := ⟨((-207,-990,726),(-726,-495,-882),(990,-570,-495)),0,3,78⟩
/-- Rotation entry 918 in the panel certificates modulo 83. -/
def e83_918 : Entry := ⟨((-945,-786,198),(30,270,1215),(-810,927,-186)),0,6,30⟩
/-- Rotation entry 919 in the panel certificates modulo 83. -/
def e83_919 : Entry := ⟨((-990,-495,-570),(-270,1110,-495),(-705,270,990)),0,0,77⟩
/-- Rotation entry 920 in the panel certificates modulo 83. -/
def e83_920 : Entry := ⟨((-980,-715,280),(140,280,1205),(755,-980,140)),3,0,63⟩
/-- Rotation entry 921 in the panel certificates modulo 83. -/
def e83_921 : Entry := ⟨((-880,-875,-100),(500,-380,-1075),(-725,800,-620)),3,0,81⟩
/-- Rotation entry 922 in the panel certificates modulo 83. -/
def e83_922 : Entry := ⟨((1096,-172,565),(-355,760,920),(-472,-971,620)),3,1,38⟩
/-- Rotation entry 923 in the panel certificates modulo 83. -/
def e83_923 : Entry := ⟨((-640,-1045,-220),(1045,-560,-380),(220,-380,1165)),1,0,7⟩
/-- Rotation entry 924 in the panel certificates modulo 83. -/
def e83_924 : Entry := ⟨((-945,-810,30),(-786,927,270),(-198,186,-1215)),0,1,50⟩
/-- Rotation entry 925 in the panel certificates modulo 83. -/
def e83_925 : Entry := ⟨((-270,-1110,-495),(-369,558,-1050),(1158,-81,-450)),0,1,79⟩
/-- Rotation entry 926 in the panel certificates modulo 83. -/
def e83_926 : Entry := ⟨((1134,-510,63),(225,630,1050),(-462,-945,666)),0,3,7⟩
/-- Rotation entry 927 in the panel certificates modulo 83. -/
def e83_927 : Entry := ⟨((198,-1089,-570),(1050,450,-495),(-639,402,-990)),0,4,7⟩
/-- Rotation entry 928 in the panel certificates modulo 83. -/
def e83_928 : Entry := ⟨((-1195,-80,-340),(-320,-235,1180),(140,-1220,-205)),3,0,57⟩
/-- Rotation entry 929 in the panel certificates modulo 83. -/
def e83_929 : Entry := ⟨((-753,-54,-990),(954,-378,-705),(-270,-1185,270)),0,1,30⟩
/-- Rotation entry 930 in the panel certificates modulo 83. -/
def e83_930 : Entry := ⟨((-1137,-234,450),(234,738,975),(-450,975,-630)),0,4,15⟩
/-- Rotation entry 931 in the panel certificates modulo 83. -/
def e83_931 : Entry := ⟨((81,-558,-1110),(-1158,369,-270),(-450,-1050,495)),0,4,21⟩
/-- Rotation entry 932 in the panel certificates modulo 83. -/
def e83_932 : Entry := ⟨((-198,-786,945),(186,927,810),(-1215,270,-30)),0,4,30⟩
/-- Rotation entry 933 in the panel certificates modulo 83. -/
def e83_933 : Entry := ⟨((-378,-1071,510),(1071,-78,630),(510,-630,-945)),0,4,50⟩
/-- Rotation entry 934 in the panel certificates modulo 83. -/
def e83_934 : Entry := ⟨((753,-954,-270),(-54,-378,1185),(-990,-705,-270)),0,4,71⟩
/-- Rotation entry 935 in the panel certificates modulo 83. -/
def e83_935 : Entry := ⟨((-80,-920,835),(1160,-355,-280),(-445,-760,-880)),1,0,27⟩
/-- Rotation entry 936 in the panel certificates modulo 83. -/
def e83_936 : Entry := ⟨((-880,-280,-835),(-760,-355,920),(445,-1160,-80)),1,0,50⟩
/-- Rotation entry 937 in the panel certificates modulo 83. -/
def e83_937 : Entry := ⟨((140,-205,1220),(-320,1180,235),(-1195,-340,80)),1,0,58⟩
/-- Rotation entry 938 in the panel certificates modulo 83. -/
def e83_938 : Entry := ⟨((-1050,495,450),(-369,270,-1158),(-558,-1110,-81)),0,3,6⟩
/-- Rotation entry 939 in the panel certificates modulo 83. -/
def e83_939 : Entry := ⟨((-591,-270,-1062),(738,-990,-159),(-810,-705,630)),0,3,42⟩
/-- Rotation entry 940 in the panel certificates modulo 83. -/
def e83_940 : Entry := ⟨((415,830,830),(-166,913,-830),(1162,-166,-415)),4,4,0⟩
/-- Rotation entry 941 in the panel certificates modulo 83. -/
def e83_941 : Entry := ⟨((-35,880,880),(-880,605,-640),(880,640,-605)),1,0,4⟩
/-- Rotation entry 942 in the panel certificates modulo 83. -/
def e83_942 : Entry := ⟨((100,-620,1075),(-875,-800,-380),(880,-725,-500)),1,0,42⟩
/-- Rotation entry 943 in the panel certificates modulo 83. -/
def e83_943 : Entry := ⟨((-450,630,975),(-1137,-450,-234),(234,-975,738)),0,3,19⟩
/-- Rotation entry 944 in the panel certificates modulo 83. -/
def e83_944 : Entry := ⟨((513,1110,-234),(-1134,495,-138),(-30,270,1215)),0,3,35⟩
/-- Rotation entry 945 in the panel certificates modulo 83. -/
def e83_945 : Entry := ⟨((-1062,270,591),(-159,990,-738),(630,705,810)),0,3,41⟩
/-- Rotation entry 946 in the panel certificates modulo 83. -/
def e83_946 : Entry := ⟨((990,270,705),(-54,1185,-378),(-753,270,954)),0,3,68⟩
/-- Rotation entry 947 in the panel certificates modulo 83. -/
def e83_947 : Entry := ⟨((738,810,591),(159,630,-1062),(-990,705,270)),0,3,70⟩
/-- Rotation entry 948 in the panel certificates modulo 83. -/
def e83_948 : Entry := ⟨((-558,1050,369),(-1110,-495,-270),(-81,-450,1158)),0,3,84⟩
/-- Rotation entry 949 in the panel certificates modulo 83. -/
def e83_949 : Entry := ⟨((-558,-81,1110),(-369,-1158,-270),(1050,-450,495)),0,4,10⟩
/-- Rotation entry 950 in the panel certificates modulo 83. -/
def e83_950 : Entry := ⟨((-126,1218,225),(-1050,-225,630),(657,-126,1050)),0,4,14⟩
/-- Rotation entry 951 in the panel certificates modulo 83. -/
def e83_951 : Entry := ⟨((-513,234,1110),(-1134,-138,-495),(30,-1215,270)),0,4,31⟩
/-- Rotation entry 952 in the panel certificates modulo 83. -/
def e83_952 : Entry := ⟨((234,513,1110),(1215,30,-270),(-138,1134,-495)),0,4,33⟩
/-- Rotation entry 953 in the panel certificates modulo 83. -/
def e83_953 : Entry := ⟨((81,1242,-30),(942,-81,-810),(810,-30,945)),0,4,40⟩
/-- Rotation entry 954 in the panel certificates modulo 83. -/
def e83_954 : Entry := ⟨((952,-611,520),(715,280,-980),(364,1048,565)),1,4,78⟩
/-- Rotation entry 955 in the panel certificates modulo 83. -/
def e83_955 : Entry := ⟨((100,-875,880),(488,-784,-835),(1141,412,280)),1,4,80⟩
/-- Rotation entry 956 in the panel certificates modulo 83. -/
def e83_956 : Entry := ⟨((340,205,1180),(1195,-140,-320),(80,1220,-235)),1,0,8⟩
/-- Rotation entry 957 in the panel certificates modulo 83. -/
def e83_957 : Entry := ⟨((1205,-280,140),(280,715,-980),(140,980,755)),1,0,71⟩
/-- Rotation entry 958 in the panel certificates modulo 83. -/
def e83_958 : Entry := ⟨((-954,705,378),(-753,-990,-54),(270,-270,1185)),0,2,33⟩
/-- Rotation entry 959 in the panel certificates modulo 83. -/
def e83_959 : Entry := ⟨((-415,830,830),(166,913,-830),(-1162,-166,-415)),1,1,0⟩
/-- Rotation entry 960 in the panel certificates modulo 83. -/
def e83_960 : Entry := ⟨((35,880,880),(880,605,-640),(-880,640,-605)),4,0,1⟩
/-- Rotation entry 961 in the panel certificates modulo 83. -/
def e83_961 : Entry := ⟨((-100,-620,1075),(875,-800,-380),(-880,-725,-500)),4,0,47⟩
/-- Rotation entry 962 in the panel certificates modulo 83. -/
def e83_962 : Entry := ⟨((558,-81,1110),(369,-1158,-270),(-1050,-450,495)),0,1,7⟩
/-- Rotation entry 963 in the panel certificates modulo 83. -/
def e83_963 : Entry := ⟨((126,1218,225),(1050,-225,630),(-657,-126,1050)),0,1,19⟩
/-- Rotation entry 964 in the panel certificates modulo 83. -/
def e83_964 : Entry := ⟨((738,234,975),(975,-450,-630),(234,1137,-450)),0,1,23⟩
/-- Rotation entry 965 in the panel certificates modulo 83. -/
def e83_965 : Entry := ⟨((-234,513,1110),(-1215,30,-270),(138,1134,-495)),0,1,32⟩
/-- Rotation entry 966 in the panel certificates modulo 83. -/
def e83_966 : Entry := ⟨((513,234,1110),(1134,-138,-495),(-30,-1215,270)),0,1,34⟩
/-- Rotation entry 967 in the panel certificates modulo 83. -/
def e83_967 : Entry := ⟨((-81,1242,-30),(-942,-81,-810),(-810,-30,945)),0,1,37⟩
/-- Rotation entry 968 in the panel certificates modulo 83. -/
def e83_968 : Entry := ⟨((-786,927,-270),(945,810,30),(-198,186,1215)),0,1,48⟩
/-- Rotation entry 969 in the panel certificates modulo 83. -/
def e83_969 : Entry := ⟨((198,639,1050),(-570,990,-495),(1089,402,-450)),0,1,71⟩
/-- Rotation entry 970 in the panel certificates modulo 83. -/
def e83_970 : Entry := ⟨((378,54,1185),(705,990,-270),(954,-753,-270)),0,1,80⟩
/-- Rotation entry 971 in the panel certificates modulo 83. -/
def e83_971 : Entry := ⟨((450,630,975),(1137,-450,-234),(-234,-975,738)),0,2,14⟩
/-- Rotation entry 972 in the panel certificates modulo 83. -/
def e83_972 : Entry := ⟨((-513,1110,-234),(1134,495,-138),(30,270,1215)),0,2,30⟩
/-- Rotation entry 973 in the panel certificates modulo 83. -/
def e83_973 : Entry := ⟨((-990,270,705),(54,1185,-378),(753,270,954)),0,2,61⟩
/-- Rotation entry 974 in the panel certificates modulo 83. -/
def e83_974 : Entry := ⟨((558,1050,369),(1110,-495,-270),(81,-450,1158)),0,2,81⟩
/-- Rotation entry 975 in the panel certificates modulo 83. -/
def e83_975 : Entry := ⟨((-100,-875,880),(-488,-784,-835),(-1141,412,280)),4,1,73⟩
/-- Rotation entry 976 in the panel certificates modulo 83. -/
def e83_976 : Entry := ⟨((-952,-611,520),(-715,280,-980),(-364,1048,565)),4,1,75⟩
/-- Rotation entry 977 in the panel certificates modulo 83. -/
def e83_977 : Entry := ⟨((-340,205,1180),(1195,140,320),(-80,1220,-235)),4,0,9⟩
/-- Rotation entry 978 in the panel certificates modulo 83. -/
def e83_978 : Entry := ⟨((-1205,-280,140),(-280,715,-980),(-140,980,755)),4,0,70⟩
/-- Rotation entry 979 in the panel certificates modulo 83. -/
def e83_979 : Entry := ⟨((1215,-30,270),(186,-810,-927),(-198,-945,786)),0,2,32⟩
/-- Rotation entry 980 in the panel certificates modulo 83. -/
def e83_980 : Entry := ⟨((0,1245,0),(0,0,1245),(1245,0,0)),0,0,0⟩
/-- Rotation entry 981 in the panel certificates modulo 83. -/
def e83_981 : Entry := ⟨((0,0,1245),(0,1245,0),(1245,0,0)),0,0,0⟩
/-- Rotation entry 982 in the panel certificates modulo 83. -/
def e83_982 : Entry := ⟨((415,-830,-830),(-830,415,-830),(-830,-830,415)),1,0,0⟩
/-- Rotation entry 983 in the panel certificates modulo 83. -/
def e83_983 : Entry := ⟨((830,830,415),(-830,415,830),(415,-830,830)),2,0,0⟩
/-- Rotation entry 984 in the panel certificates modulo 83. -/
def e83_984 : Entry := ⟨((830,415,830),(-830,830,415),(415,830,-830)),3,0,0⟩
/-- Rotation entry 985 in the panel certificates modulo 83. -/
def e83_985 : Entry := ⟨((830,415,-830),(-415,-830,-830),(-830,830,-415)),4,0,0⟩
/-- Rotation entry 986 in the panel certificates modulo 83. -/
def e83_986 : Entry := ⟨((-415,-830,-830),(830,415,-830),(830,-830,415)),4,0,0⟩
/-- Rotation entry 987 in the panel certificates modulo 83. -/
def e83_987 : Entry := ⟨((0,0,-1245),(747,996,0),(996,-747,0)),0,1,0⟩
/-- Rotation entry 988 in the panel certificates modulo 83. -/
def e83_988 : Entry := ⟨((0,-1245,0),(747,0,996),(996,0,-747)),0,2,0⟩
/-- Rotation entry 989 in the panel certificates modulo 83. -/
def e83_989 : Entry := ⟨((0,-1245,0),(-747,0,996),(-996,0,-747)),0,3,0⟩
/-- Rotation entry 990 in the panel certificates modulo 83. -/
def e83_990 : Entry := ⟨((0,0,-1245),(-747,996,0),(-996,-747,0)),0,4,0⟩
/-- Rotation entry 991 in the panel certificates modulo 83. -/
def e83_991 : Entry := ⟨((1245,0,0),(0,-996,747),(0,-747,-996)),0,5,0⟩
/-- Rotation entry 992 in the panel certificates modulo 83. -/
def e83_992 : Entry := ⟨((1245,0,0),(0,747,-996),(0,-996,-747)),0,6,0⟩
/-- Rotation entry 993 in the panel certificates modulo 83. -/
def e83_993 : Entry := ⟨((830,-830,415),(-415,-830,-830),(-830,-415,830)),4,0,0⟩
/-- Rotation entry 994 in the panel certificates modulo 83. -/
def e83_994 : Entry := ⟨((747,0,-996),(996,0,747),(0,1245,0)),0,3,0⟩
/-- Rotation entry 995 in the panel certificates modulo 83. -/
def e83_995 : Entry := ⟨((747,-996,0),(996,747,0),(0,0,1245)),0,4,0⟩
/-- Rotation entry 996 in the panel certificates modulo 83. -/
def e83_996 : Entry := ⟨((-415,-830,-830),(830,-830,415),(830,415,-830)),4,0,0⟩
/-- Rotation entry 997 in the panel certificates modulo 83. -/
def e83_997 : Entry := ⟨((830,-166,913),(-415,-1162,166),(830,-415,-830)),2,6,0⟩
/-- Rotation entry 998 in the panel certificates modulo 83. -/
def e83_998 : Entry := ⟨((1185,270,270),(270,-1215,30),(270,30,-1215)),0,0,1⟩
/-- Rotation entry 999 in the panel certificates modulo 83. -/
def e83_999 : Entry := ⟨((630,450,-975),(-1050,495,-450),(225,1050,630)),0,0,5⟩
/-- Rotation entry 1000 in the panel certificates modulo 83. -/
def e83_1000 : Entry := ⟨((225,630,-1050),(-630,975,450),(-1050,-450,-495)),0,0,8⟩
/-- Rotation entry 1001 in the panel certificates modulo 83. -/
def e83_1001 : Entry := ⟨((-225,630,-1050),(630,975,450),(1050,-450,-495)),0,0,9⟩
/-- Rotation entry 1002 in the panel certificates modulo 83. -/
def e83_1002 : Entry := ⟨((1050,-450,495),(-630,-975,450),(225,-630,-1050)),0,0,10⟩
/-- Rotation entry 1003 in the panel certificates modulo 83. -/
def e83_1003 : Entry := ⟨((1050,495,-450),(-630,450,-975),(225,-1050,-630)),0,0,12⟩
/-- Rotation entry 1004 in the panel certificates modulo 83. -/
def e83_1004 : Entry := ⟨((495,-1050,-450),(1050,225,630),(450,630,-975)),0,0,13⟩
/-- Rotation entry 1005 in the panel certificates modulo 83. -/
def e83_1005 : Entry := ⟨((495,-1050,450),(450,630,975),(1050,225,-630)),0,0,14⟩
/-- Rotation entry 1006 in the panel certificates modulo 83. -/
def e83_1006 : Entry := ⟨((1050,630,-225),(495,-450,1050),(450,-975,-630)),0,0,16⟩
/-- Rotation entry 1007 in the panel certificates modulo 83. -/
def e83_1007 : Entry := ⟨((495,450,-1050),(450,975,630),(1050,-630,225)),0,0,17⟩
/-- Rotation entry 1008 in the panel certificates modulo 83. -/
def e83_1008 : Entry := ⟨((1050,-225,630),(495,1050,-450),(450,-630,-975)),0,0,19⟩
/-- Rotation entry 1009 in the panel certificates modulo 83. -/
def e83_1009 : Entry := ⟨((975,-630,-450),(-450,-1050,495),(-630,-225,-1050)),0,0,21⟩
/-- Rotation entry 1010 in the panel certificates modulo 83. -/
def e83_1010 : Entry := ⟨((630,225,-1050),(-975,630,-450),(-450,-1050,-495)),0,0,22⟩
/-- Rotation entry 1011 in the panel certificates modulo 83. -/
def e83_1011 : Entry := ⟨((975,-450,-630),(-450,495,-1050),(-630,-1050,-225)),0,0,23⟩
/-- Rotation entry 1012 in the panel certificates modulo 83. -/
def e83_1012 : Entry := ⟨((630,1050,-225),(975,-450,630),(450,-495,-1050)),0,0,24⟩
/-- Rotation entry 1013 in the panel certificates modulo 83. -/
def e83_1013 : Entry := ⟨((630,-1050,225),(-975,-450,630),(-450,-495,-1050)),0,0,25⟩
/-- Rotation entry 1014 in the panel certificates modulo 83. -/
def e83_1014 : Entry := ⟨((450,495,-1050),(-975,-450,-630),(-630,1050,225)),0,0,26⟩
/-- Rotation entry 1015 in the panel certificates modulo 83. -/
def e83_1015 : Entry := ⟨((975,630,-450),(630,-225,1050),(-450,1050,495)),0,0,27⟩
/-- Rotation entry 1016 in the panel certificates modulo 83. -/
def e83_1016 : Entry := ⟨((30,270,-1215),(-1215,270,30),(270,1185,270)),0,0,29⟩
/-- Rotation entry 1017 in the panel certificates modulo 83. -/
def e83_1017 : Entry := ⟨((1215,-270,30),(270,1185,-270),(30,270,1215)),0,0,30⟩
/-- Rotation entry 1018 in the panel certificates modulo 83. -/
def e83_1018 : Entry := ⟨((1215,30,-270),(270,-270,1185),(30,1215,270)),0,0,33⟩
/-- Rotation entry 1019 in the panel certificates modulo 83. -/
def e83_1019 : Entry := ⟨((1215,30,270),(-30,-1215,270),(270,-270,-1185)),0,0,34⟩
/-- Rotation entry 1020 in the panel certificates modulo 83. -/
def e83_1020 : Entry := ⟨((-30,270,-1215),(-270,1185,270),(1215,270,30)),0,0,36⟩
/-- Rotation entry 1021 in the panel certificates modulo 83. -/
def e83_1021 : Entry := ⟨((705,810,630),(630,-945,510),(810,30,-945)),0,0,37⟩
/-- Rotation entry 1022 in the panel certificates modulo 83. -/
def e83_1022 : Entry := ⟨((705,630,-810),(-630,-510,-945),(-810,945,30)),0,0,38⟩
/-- Rotation entry 1023 in the panel certificates modulo 83. -/
def e83_1023 : Entry := ⟨((630,-510,-945),(-705,630,-810),(-810,-945,-30)),0,0,39⟩
/-- Rotation entry 1024 in the panel certificates modulo 83. -/
def e83_1024 : Entry := ⟨((945,-810,-30),(630,705,810),(-510,-630,945)),0,0,41⟩
/-- Rotation entry 1025 in the panel certificates modulo 83. -/
def e83_1025 : Entry := ⟨((810,705,-630),(30,810,945),(945,-630,510)),0,0,42⟩
/-- Rotation entry 1026 in the panel certificates modulo 83. -/
def e83_1026 : Entry := ⟨((945,-30,810),(-630,-810,705),(510,-945,-630)),0,0,44⟩
/-- Rotation entry 1027 in the panel certificates modulo 83. -/
def e83_1027 : Entry := ⟨((-510,-945,-630),(-630,810,-705),(945,30,-810)),0,0,45⟩
/-- Rotation entry 1028 in the panel certificates modulo 83. -/
def e83_1028 : Entry := ⟨((945,510,630),(-30,-945,810),(810,-630,-705)),0,0,46⟩
/-- Rotation entry 1029 in the panel certificates modulo 83. -/
def e83_1029 : Entry := ⟨((945,630,510),(-30,810,-945),(810,-705,-630)),0,0,49⟩
/-- Rotation entry 1030 in the panel certificates modulo 83. -/
def e83_1030 : Entry := ⟨((945,810,-30),(-630,705,-810),(510,-630,-945)),0,0,50⟩
/-- Rotation entry 1031 in the panel certificates modulo 83. -/
def e83_1031 : Entry := ⟨((510,945,-630),(-630,810,705),(-945,-30,-810)),0,0,51⟩
/-- Rotation entry 1032 in the panel certificates modulo 83. -/
def e83_1032 : Entry := ⟨((810,-630,705),(30,945,810),(945,510,-630)),0,0,52⟩
/-- Rotation entry 1033 in the panel certificates modulo 83. -/
def e83_1033 : Entry := ⟨((30,-945,-810),(945,-510,630),(810,630,-705)),0,0,53⟩
/-- Rotation entry 1034 in the panel certificates modulo 83. -/
def e83_1034 : Entry := ⟨((945,-30,-810),(630,810,705),(-510,945,-630)),0,0,54⟩
/-- Rotation entry 1035 in the panel certificates modulo 83. -/
def e83_1035 : Entry := ⟨((630,705,-810),(-945,810,-30),(510,630,945)),0,0,55⟩
/-- Rotation entry 1036 in the panel certificates modulo 83. -/
def e83_1036 : Entry := ⟨((30,810,-945),(-945,630,510),(810,705,630)),0,0,56⟩
/-- Rotation entry 1037 in the panel certificates modulo 83. -/
def e83_1037 : Entry := ⟨((630,-945,-510),(-705,-810,630),(-810,-30,-945)),0,0,59⟩
/-- Rotation entry 1038 in the panel certificates modulo 83. -/
def e83_1038 : Entry := ⟨((810,-945,30),(-630,-510,945),(-705,-630,-810)),0,0,60⟩
/-- Rotation entry 1039 in the panel certificates modulo 83. -/
def e83_1039 : Entry := ⟨((990,-270,-705),(-570,495,-990),(495,1110,270)),0,0,61⟩
/-- Rotation entry 1040 in the panel certificates modulo 83. -/
def e83_1040 : Entry := ⟨((-270,-990,-705),(-1110,495,-270),(495,570,-990)),0,0,62⟩
/-- Rotation entry 1041 in the panel certificates modulo 83. -/
def e83_1041 : Entry := ⟨((1110,-270,-495),(270,-705,990),(-495,-990,-570)),0,0,63⟩
/-- Rotation entry 1042 in the panel certificates modulo 83. -/
def e83_1042 : Entry := ⟨((570,-990,-495),(495,-270,1110),(990,705,-270)),0,0,65⟩
/-- Rotation entry 1043 in the panel certificates modulo 83. -/
def e83_1043 : Entry := ⟨((1110,270,495),(-495,990,570),(-270,-705,990)),0,0,66⟩
/-- Rotation entry 1044 in the panel certificates modulo 83. -/
def e83_1044 : Entry := ⟨((570,495,-990),(-990,-270,-705),(495,-1110,-270)),0,0,68⟩
/-- Rotation entry 1045 in the panel certificates modulo 83. -/
def e83_1045 : Entry := ⟨((990,-705,-270),(-570,-990,495),(495,270,1110)),0,0,70⟩
/-- Rotation entry 1046 in the panel certificates modulo 83. -/
def e83_1046 : Entry := ⟨((570,-990,495),(-990,-705,-270),(495,-270,-1110)),0,0,71⟩
/-- Rotation entry 1047 in the panel certificates modulo 83. -/
def e83_1047 : Entry := ⟨((705,-270,990),(-270,1110,495),(990,495,-570)),0,0,74⟩
/-- Rotation entry 1048 in the panel certificates modulo 83. -/
def e83_1048 : Entry := ⟨((705,-990,-270),(-270,-495,1110),(-990,-570,-495)),0,0,75⟩
/-- Rotation entry 1049 in the panel certificates modulo 83. -/
def e83_1049 : Entry := ⟨((705,-270,-990),(-270,1110,-495),(-990,-495,-570)),0,0,77⟩
/-- Rotation entry 1050 in the panel certificates modulo 83. -/
def e83_1050 : Entry := ⟨((705,990,-270),(-270,495,1110),(990,-570,495)),0,0,80⟩
/-- Rotation entry 1051 in the panel certificates modulo 83. -/
def e83_1051 : Entry := ⟨((1110,495,270),(-495,570,990),(-270,990,-705)),0,0,84⟩
/-- Rotation entry 1052 in the panel certificates modulo 83. -/
def e83_1052 : Entry := ⟨((1060,205,620),(-395,-740,920),(520,-980,-565)),2,0,4⟩
/-- Rotation entry 1053 in the panel certificates modulo 83. -/
def e83_1053 : Entry := ⟨((1045,-380,560),(-640,-220,1045),(220,1165,380)),2,0,6⟩
/-- Rotation entry 1054 in the panel certificates modulo 83. -/
def e83_1054 : Entry := ⟨((-80,-1220,-235),(-1195,140,-320),(340,205,-1180)),2,0,7⟩
/-- Rotation entry 1055 in the panel certificates modulo 83. -/
def e83_1055 : Entry := ⟨((835,-920,80),(280,355,1160),(880,760,-445)),2,0,20⟩
/-- Rotation entry 1056 in the panel certificates modulo 83. -/
def e83_1056 : Entry := ⟨((-80,-920,-835),(-445,-760,880),(1160,-355,280)),2,0,28⟩
/-- Rotation entry 1057 in the panel certificates modulo 83. -/
def e83_1057 : Entry := ⟨((880,880,35),(-605,640,-880),(640,-605,-880)),2,0,31⟩
/-- Rotation entry 1058 in the panel certificates modulo 83. -/
def e83_1058 : Entry := ⟨((1000,-245,-700),(-245,1000,-700),(700,700,755)),2,0,32⟩
/-- Rotation entry 1059 in the panel certificates modulo 83. -/
def e83_1059 : Entry := ⟨((980,-520,565),(-205,-1060,-620),(740,395,-920)),2,0,35⟩
/-- Rotation entry 1060 in the panel certificates modulo 83. -/
def e83_1060 : Entry := ⟨((140,-205,-1220),(-320,1180,-235),(1195,340,80)),2,0,40⟩
/-- Rotation entry 1061 in the panel certificates modulo 83. -/
def e83_1061 : Entry := ⟨((835,880,-280),(-920,760,-355),(-80,445,1160)),2,0,43⟩
/-- Rotation entry 1062 in the panel certificates modulo 83. -/
def e83_1062 : Entry := ⟨((620,-1075,100),(-800,-380,875),(725,500,880)),2,0,57⟩
/-- Rotation entry 1063 in the panel certificates modulo 83. -/
def e83_1063 : Entry := ⟨((355,-920,-760),(-280,-835,880),(1160,80,445)),2,0,58⟩
/-- Rotation entry 1064 in the panel certificates modulo 83. -/
def e83_1064 : Entry := ⟨((1040,605,-320),(-520,320,-1085),(-445,1040,520)),2,0,64⟩
/-- Rotation entry 1065 in the panel certificates modulo 83. -/
def e83_1065 : Entry := ⟨((140,755,-980),(-1205,-140,-280),(280,-980,-715)),2,0,69⟩
/-- Rotation entry 1066 in the panel certificates modulo 83. -/
def e83_1066 : Entry := ⟨((1220,-115,220),(-40,-1180,-395),(-245,-380,1160)),2,0,73⟩
/-- Rotation entry 1067 in the panel certificates modulo 83. -/
def e83_1067 : Entry := ⟨((605,320,-1040),(-1040,520,-445),(320,1085,520)),2,0,76⟩
/-- Rotation entry 1068 in the panel certificates modulo 83. -/
def e83_1068 : Entry := ⟨((1075,-380,500),(100,-875,-880),(620,800,-725)),2,0,78⟩
/-- Rotation entry 1069 in the panel certificates modulo 83. -/
def e83_1069 : Entry := ⟨((1160,245,-380),(395,-40,1180),(-220,1220,115)),2,0,82⟩
/-- Rotation entry 1070 in the panel certificates modulo 83. -/
def e83_1070 : Entry := ⟨((1085,320,520),(520,-1040,-445),(320,605,-1040)),2,0,83⟩
/-- Rotation entry 1071 in the panel certificates modulo 83. -/
def e83_1071 : Entry := ⟨((1060,620,205),(-395,920,-740),(520,-565,-980)),3,0,4⟩
/-- Rotation entry 1072 in the panel certificates modulo 83. -/
def e83_1072 : Entry := ⟨((760,-880,445),(-355,280,1160),(920,835,80)),3,0,6⟩
/-- Rotation entry 1073 in the panel certificates modulo 83. -/
def e83_1073 : Entry := ⟨((205,740,-980),(1060,395,520),(620,-920,-565)),3,0,7⟩
/-- Rotation entry 1074 in the panel certificates modulo 83. -/
def e83_1074 : Entry := ⟨((980,-740,-205),(520,395,1060),(565,920,-620)),3,0,15⟩
/-- Rotation entry 1075 in the panel certificates modulo 83. -/
def e83_1075 : Entry := ⟨((880,-445,760),(280,1160,355),(835,80,-920)),3,0,18⟩
/-- Rotation entry 1076 in the panel certificates modulo 83. -/
def e83_1076 : Entry := ⟨((920,-740,395),(-620,-205,1060),(-565,-980,-520)),3,0,31⟩
/-- Rotation entry 1077 in the panel certificates modulo 83. -/
def e83_1077 : Entry := ⟨((1000,-700,-245),(-245,-700,1000),(700,755,700)),3,0,35⟩
/-- Rotation entry 1078 in the panel certificates modulo 83. -/
def e83_1078 : Entry := ⟨((620,100,-1075),(-800,875,-380),(725,880,500)),3,0,40⟩
/-- Rotation entry 1079 in the panel certificates modulo 83. -/
def e83_1079 : Entry := ⟨((880,500,-725),(-875,380,-800),(100,-1075,-620)),3,0,43⟩
/-- Rotation entry 1080 in the panel certificates modulo 83. -/
def e83_1080 : Entry := ⟨((245,-1220,-40),(1160,220,395),(380,115,-1180)),3,0,47⟩
/-- Rotation entry 1081 in the panel certificates modulo 83. -/
def e83_1081 : Entry := ⟨((-235,-320,-1180),(80,1195,-340),(1220,-140,-205)),3,0,48⟩
/-- Rotation entry 1082 in the panel certificates modulo 83. -/
def e83_1082 : Entry := ⟨((140,-1220,-205),(-320,-235,1180),(1195,80,340)),3,0,57⟩
/-- Rotation entry 1083 in the panel certificates modulo 83. -/
def e83_1083 : Entry := ⟨((520,1085,-320),(-445,520,1040),(1040,-320,605)),3,0,69⟩
/-- Rotation entry 1084 in the panel certificates modulo 83. -/
def e83_1084 : Entry := ⟨((-280,-980,-715),(140,-755,980),(1205,-140,-280)),3,0,72⟩
/-- Rotation entry 1085 in the panel certificates modulo 83. -/
def e83_1085 : Entry := ⟨((378,705,-954),(-1185,270,-270),(54,990,753)),0,3,3⟩
/-- Rotation entry 1086 in the panel certificates modulo 83. -/
def e83_1086 : Entry := ⟨((198,570,-1089),(-639,990,402),(-1050,-495,-450)),0,3,11⟩
/-- Rotation entry 1087 in the panel certificates modulo 83. -/
def e83_1087 : Entry := ⟨((657,-1050,-126),(-126,-225,1218),(-1050,-630,-225)),0,3,15⟩
/-- Rotation entry 1088 in the panel certificates modulo 83. -/
def e83_1088 : Entry := ⟨((1050,-630,-225),(-666,-945,-462),(-63,-510,1134)),0,3,18⟩
/-- Rotation entry 1089 in the panel certificates modulo 83. -/
def e83_1089 : Entry := ⟨((543,-810,-774),(450,-630,975),(-1026,-705,18)),0,3,20⟩
/-- Rotation entry 1090 in the panel certificates modulo 83. -/
def e83_1090 : Entry := ⟨((234,450,-1137),(-975,-630,-450),(-738,975,234)),0,3,28⟩
/-- Rotation entry 1091 in the panel certificates modulo 83. -/
def e83_1091 : Entry := ⟨((270,270,-1185),(-954,-705,-378),(753,-990,-54)),0,3,32⟩
/-- Rotation entry 1092 in the panel certificates modulo 83. -/
def e83_1092 : Entry := ⟨((945,630,-510),(-462,-225,-1134),(666,-1050,-63)),0,3,47⟩
/-- Rotation entry 1093 in the panel certificates modulo 83. -/
def e83_1093 : Entry := ⟨((1071,-510,-378),(78,-630,1071),(-630,-945,-510)),0,3,58⟩
/-- Rotation entry 1094 in the panel certificates modulo 83. -/
def e83_1094 : Entry := ⟨((495,270,-1110),(-138,1215,234),(-1134,-30,-513)),0,3,64⟩
/-- Rotation entry 1095 in the panel certificates modulo 83. -/
def e83_1095 : Entry := ⟨((-54,-1185,-378),(-990,270,-705),(753,270,-954)),0,3,72⟩
/-- Rotation entry 1096 in the panel certificates modulo 83. -/
def e83_1096 : Entry := ⟨((639,1050,198),(-402,450,-1089),(990,-495,-570)),0,3,76⟩
/-- Rotation entry 1097 in the panel certificates modulo 83. -/
def e83_1097 : Entry := ⟨((990,-570,-495),(726,495,882),(-207,-990,726)),0,3,78⟩
/-- Rotation entry 1098 in the panel certificates modulo 83. -/
def e83_1098 : Entry := ⟨((954,270,753),(378,-1185,-54),(705,270,-990)),0,3,79⟩
/-- Rotation entry 1099 in the panel certificates modulo 83. -/
def e83_1099 : Entry := ⟨((-495,-570,-990),(-726,990,-207),(882,495,-726)),0,3,81⟩
/-- Rotation entry 1100 in the panel certificates modulo 83. -/
def e83_1100 : Entry := ⟨((591,810,-738),(-1062,630,-159),(-270,-705,-990)),0,3,83⟩
/-- Rotation entry 1101 in the panel certificates modulo 83. -/
def e83_1101 : Entry := ⟨((-270,-1215,-30),(495,-138,1134),(1110,-234,-513)),0,6,3⟩
/-- Rotation entry 1102 in the panel certificates modulo 83. -/
def e83_1102 : Entry := ⟨((570,198,-1089),(495,1050,450),(-990,639,-402)),0,6,20⟩
/-- Rotation entry 1103 in the panel certificates modulo 83. -/
def e83_1103 : Entry := ⟨((510,1134,63),(945,-462,666),(630,-225,-1050)),0,6,28⟩
/-- Rotation entry 1104 in the panel certificates modulo 83. -/
def e83_1104 : Entry := ⟨((990,-753,54),(-705,-954,-378),(-270,-270,1185)),0,6,32⟩
/-- Rotation entry 1105 in the panel certificates modulo 83. -/
def e83_1105 : Entry := ⟨((705,-810,630),(270,-591,-1062),(990,738,-159)),0,6,58⟩
/-- Rotation entry 1106 in the panel certificates modulo 83. -/
def e83_1106 : Entry := ⟨((495,270,-1110),(-1050,-369,-558),(-450,1158,81)),0,6,64⟩
/-- Rotation entry 1107 in the panel certificates modulo 83. -/
def e83_1107 : Entry := ⟨((1185,54,378),(-270,990,705),(270,753,-954)),0,6,67⟩
/-- Rotation entry 1108 in the panel certificates modulo 83. -/
def e83_1108 : Entry := ⟨((705,-990,270),(810,738,591),(630,159,-1062)),0,6,73⟩
/-- Rotation entry 1109 in the panel certificates modulo 83. -/
def e83_1109 : Entry := ⟨((630,-1062,-159),(-810,-591,738),(705,270,990)),0,6,76⟩
/-- Rotation entry 1110 in the panel certificates modulo 83. -/
def e83_1110 : Entry := ⟨((-270,495,-1110),(30,-1134,-513),(1215,138,-234)),0,6,78⟩
/-- Rotation entry 1111 in the panel certificates modulo 83. -/
def e83_1111 : Entry := ⟨((-30,513,-1134),(-1215,234,138),(270,1110,495)),0,6,79⟩
/-- Rotation entry 1112 in the panel certificates modulo 83. -/
def e83_1112 : Entry := ⟨((450,-1089,402),(495,570,990),(1050,198,-639)),0,6,81⟩
/-- Rotation entry 1113 in the panel certificates modulo 83. -/
def e83_1113 : Entry := ⟨((1050,-639,-198),(-450,-402,-1089),(-495,-990,570)),0,6,82⟩
/-- Rotation entry 1114 in the panel certificates modulo 83. -/
def e83_1114 : Entry := ⟨((450,-402,-1089),(-1050,-639,-198),(-495,990,-570)),0,6,83⟩
/-- Rotation entry 1115 in the panel certificates modulo 83. -/
def e83_1115 : Entry := ⟨((437,920,-716),(-884,760,437),(760,355,920)),2,3,48⟩
/-- Rotation entry 1116 in the panel certificates modulo 83. -/
def e83_1116 : Entry := ⟨((676,-1040,107),(-907,-520,676),(-520,-445,-1040)),2,3,67⟩
/-- Rotation entry 1117 in the panel certificates modulo 83. -/
def e83_1117 : Entry := ⟨((35,880,-880),(-1232,-100,-149),(176,-875,-868)),3,3,2⟩
/-- Rotation entry 1118 in the panel certificates modulo 83. -/
def e83_1118 : Entry := ⟨((448,875,-764),(61,800,952),(-1160,380,-245)),3,3,67⟩
/-- Rotation entry 1119 in the panel certificates modulo 83. -/
def e83_1119 : Entry := ⟨((556,-880,-683),(-320,605,-1040),(-1067,-640,-44)),3,3,82⟩
/-- Rotation entry 1120 in the panel certificates modulo 83. -/
def e83_1120 : Entry := ⟨((220,-1165,-380),(-115,-404,1172),(1220,172,179)),3,6,11⟩
/-- Rotation entry 1121 in the panel certificates modulo 83. -/
def e83_1121 : Entry := ⟨((996,747,0),(747,-996,0),(0,0,-1245)),0,4,0⟩
/-- Rotation entry 1122 in the panel certificates modulo 83. -/
def e83_1122 : Entry := ⟨((830,830,415),(-830,415,830),(-415,830,-830)),2,0,0⟩
/-- Rotation entry 1123 in the panel certificates modulo 83. -/
def e83_1123 : Entry := ⟨((0,747,-996),(-1245,0,0),(0,996,747)),0,6,0⟩
/-- Rotation entry 1124 in the panel certificates modulo 83. -/
def e83_1124 : Entry := ⟨((830,-830,-415),(913,830,166),(-166,415,-1162)),3,3,0⟩
/-- Rotation entry 1125 in the panel certificates modulo 83. -/
def e83_1125 : Entry := ⟨((415,-830,830),(-1162,-415,166),(166,-830,-913)),2,3,0⟩
/-- Rotation entry 1126 in the panel certificates modulo 83. -/
def e83_1126 : Entry := ⟨((630,-975,450),(-1050,-450,495),(225,630,1050)),0,0,7⟩
/-- Rotation entry 1127 in the panel certificates modulo 83. -/
def e83_1127 : Entry := ⟨((450,-975,630),(1050,630,225),(495,-450,-1050)),0,0,15⟩
/-- Rotation entry 1128 in the panel certificates modulo 83. -/
def e83_1128 : Entry := ⟨((975,-450,630),(-630,-1050,225),(-450,495,1050)),0,0,24⟩
/-- Rotation entry 1129 in the panel certificates modulo 83. -/
def e83_1129 : Entry := ⟨((1215,270,30),(-30,270,-1215),(270,-1185,-270)),0,0,36⟩
/-- Rotation entry 1130 in the panel certificates modulo 83. -/
def e83_1130 : Entry := ⟨((30,-945,810),(-810,-630,-705),(945,-510,-630)),0,0,43⟩
/-- Rotation entry 1131 in the panel certificates modulo 83. -/
def e83_1131 : Entry := ⟨((-30,-945,-810),(-945,-510,630),(-810,630,-705)),0,0,52⟩
/-- Rotation entry 1132 in the panel certificates modulo 83. -/
def e83_1132 : Entry := ⟨((30,810,-945),(-810,-705,-630),(945,-630,-510)),0,0,56⟩
/-- Rotation entry 1133 in the panel certificates modulo 83. -/
def e83_1133 : Entry := ⟨((-630,-945,-510),(705,-810,630),(810,-30,-945)),0,0,58⟩
/-- Rotation entry 1134 in the panel certificates modulo 83. -/
def e83_1134 : Entry := ⟨((570,-495,-990),(495,1110,-270),(990,-270,705)),0,0,72⟩
/-- Rotation entry 1135 in the panel certificates modulo 83. -/
def e83_1135 : Entry := ⟨((-705,-270,-990),(270,1110,-495),(990,-495,-570)),0,0,76⟩
/-- Rotation entry 1136 in the panel certificates modulo 83. -/
def e83_1136 : Entry := ⟨((-270,-705,-990),(-1110,-270,495),(495,-990,570)),0,0,83⟩
/-- Rotation entry 1137 in the panel certificates modulo 83. -/
def e83_1137 : Entry := ⟨((835,80,-920),(280,1160,355),(880,-445,760)),3,0,18⟩
/-- Rotation entry 1138 in the panel certificates modulo 83. -/
def e83_1138 : Entry := ⟨((980,565,-520),(-205,-620,-1060),(740,-920,395)),3,0,32⟩
/-- Rotation entry 1139 in the panel certificates modulo 83. -/
def e83_1139 : Entry := ⟨((280,-715,-980),(-140,980,-755),(-1205,-280,-140)),3,0,64⟩
/-- Rotation entry 1140 in the panel certificates modulo 83. -/
def e83_1140 : Entry := ⟨((1160,-380,245),(395,1180,-40),(-220,115,1220)),3,0,67⟩
/-- Rotation entry 1141 in the panel certificates modulo 83. -/
def e83_1141 : Entry := ⟨((605,-1040,320),(-1040,-445,520),(320,520,1085)),3,0,78⟩
/-- Rotation entry 1142 in the panel certificates modulo 83. -/
def e83_1142 : Entry := ⟨((726,-495,882),(-990,-570,495),(207,-990,-726)),0,3,73⟩
/-- Rotation entry 1143 in the panel certificates modulo 83. -/
def e83_1143 : Entry := ⟨((378,-1185,-54),(-954,-270,-753),(-705,-270,990)),0,3,79⟩
/-- Rotation entry 1144 in the panel certificates modulo 83. -/
def e83_1144 : Entry := ⟨((-270,30,-1215),(-1185,270,270),(270,1215,-30)),0,0,4⟩
/-- Rotation entry 1145 in the panel certificates modulo 83. -/
def e83_1145 : Entry := ⟨((-225,-630,-1050),(-1050,-450,495),(-630,975,-450)),0,0,7⟩
/-- Rotation entry 1146 in the panel certificates modulo 83. -/
def e83_1146 : Entry := ⟨((520,-1085,320),(-1040,-320,605),(-445,-520,-1040)),2,0,72⟩
/-- Rotation entry 1147 in the panel certificates modulo 83. -/
def e83_1147 : Entry := ⟨((-140,-1205,-280),(-755,-140,980),(980,-280,715)),2,0,81⟩
/-- Rotation entry 1148 in the panel certificates modulo 83. -/
def e83_1148 : Entry := ⟨((1205,-140,-280),(-140,755,-980),(280,980,715)),3,0,72⟩
/-- Rotation entry 1149 in the panel certificates modulo 83. -/
def e83_1149 : Entry := ⟨((-270,-30,-1215),(-927,810,186),(-786,-945,198)),0,3,2⟩
/-- Rotation entry 1150 in the panel certificates modulo 83. -/
def e83_1150 : Entry := ⟨((639,-990,-402),(1050,495,450),(-198,-570,1089)),0,3,11⟩
/-- Rotation entry 1151 in the panel certificates modulo 83. -/
def e83_1151 : Entry := ⟨((495,-570,990),(-726,-990,-207),(882,-495,-726)),0,3,67⟩
/-- Rotation entry 1152 in the panel certificates modulo 83. -/
def e83_1152 : Entry := ⟨((-225,-1050,630),(630,450,975),(1050,-495,-450)),0,0,6⟩
/-- Rotation entry 1153 in the panel certificates modulo 83. -/
def e83_1153 : Entry := ⟨((30,-810,-945),(945,630,-510),(810,-705,630)),0,0,47⟩
/-- Rotation entry 1154 in the panel certificates modulo 83. -/
def e83_1154 : Entry := ⟨((-705,-990,-270),(270,-495,1110),(990,-570,-495)),0,0,78⟩
/-- Rotation entry 1155 in the panel certificates modulo 83. -/
def e83_1155 : Entry := ⟨((640,-220,1045),(-1045,-380,560),(220,-1165,-380)),3,0,11⟩
/-- Rotation entry 1156 in the panel certificates modulo 83. -/
def e83_1156 : Entry := ⟨((-565,-980,-520),(-620,-205,1060),(920,-740,395)),3,0,31⟩
/-- Rotation entry 1157 in the panel certificates modulo 83. -/
def e83_1157 : Entry := ⟨((355,-760,-920),(-280,880,-835),(1160,445,80)),3,0,38⟩
/-- Rotation entry 1158 in the panel certificates modulo 83. -/
def e83_1158 : Entry := ⟨((760,920,355),(-880,835,-280),(445,80,-1160)),3,0,51⟩
/-- Rotation entry 1159 in the panel certificates modulo 83. -/
def e83_1159 : Entry := ⟨((500,-380,-1075),(880,875,100),(-725,800,-620)),3,0,81⟩
/-- Rotation entry 1160 in the panel certificates modulo 83. -/
def e83_1160 : Entry := ⟨((1185,-270,270),(378,705,-954),(-54,-990,-753)),0,3,3⟩
/-- Rotation entry 1161 in the panel certificates modulo 83. -/
def e83_1161 : Entry := ⟨((320,-605,1040),(-1067,-640,-44),(556,-880,-683)),3,3,82⟩
/-- Rotation entry 1162 in the panel certificates modulo 83. -/
def e83_1162 : Entry := ⟨((-225,-1050,-630),(-1050,495,-450),(-630,-450,975)),0,0,5⟩
/-- Rotation entry 1163 in the panel certificates modulo 83. -/
def e83_1163 : Entry := ⟨((-630,-510,-945),(705,630,-810),(810,-945,-30)),0,0,38⟩
/-- Rotation entry 1164 in the panel certificates modulo 83. -/
def e83_1164 : Entry := ⟨((927,-810,-186),(786,945,-198),(270,30,1215)),0,3,2⟩
/-- Rotation entry 1165 in the panel certificates modulo 83. -/
def e83_1165 : Entry := ⟨((830,913,-166),(-415,166,-1162),(830,-830,-415)),3,5,0⟩
/-- Rotation entry 1166 in the panel certificates modulo 83. -/
def e83_1166 : Entry := ⟨((1185,270,270),(270,30,-1215),(270,-1215,30)),0,0,1⟩
/-- Rotation entry 1167 in the panel certificates modulo 83. -/
def e83_1167 : Entry := ⟨((225,-1050,630),(-630,450,975),(-1050,-495,-450)),0,0,11⟩
/-- Rotation entry 1168 in the panel certificates modulo 83. -/
def e83_1168 : Entry := ⟨((495,-450,-1050),(1050,630,225),(450,-975,630)),0,0,15⟩
/-- Rotation entry 1169 in the panel certificates modulo 83. -/
def e83_1169 : Entry := ⟨((975,-450,630),(630,1050,-225),(-450,495,1050)),0,0,24⟩
/-- Rotation entry 1170 in the panel certificates modulo 83. -/
def e83_1170 : Entry := ⟨((630,-225,1050),(975,630,-450),(450,-1050,-495)),0,0,27⟩
/-- Rotation entry 1171 in the panel certificates modulo 83. -/
def e83_1171 : Entry := ⟨((450,-1050,495),(-975,-630,-450),(-630,225,1050)),0,0,28⟩
/-- Rotation entry 1172 in the panel certificates modulo 83. -/
def e83_1172 : Entry := ⟨((30,-1215,270),(-1215,30,270),(270,270,1185)),0,0,31⟩
/-- Rotation entry 1173 in the panel certificates modulo 83. -/
def e83_1173 : Entry := ⟨((-30,-1215,270),(-270,270,1185),(1215,30,270)),0,0,34⟩
/-- Rotation entry 1174 in the panel certificates modulo 83. -/
def e83_1174 : Entry := ⟨((630,-945,510),(705,810,630),(-810,-30,945)),0,0,37⟩
/-- Rotation entry 1175 in the panel certificates modulo 83. -/
def e83_1175 : Entry := ⟨((30,-945,810),(-945,510,630),(810,630,705)),0,0,43⟩
/-- Rotation entry 1176 in the panel certificates modulo 83. -/
def e83_1176 : Entry := ⟨((630,-810,705),(-945,-30,810),(510,945,630)),0,0,45⟩
/-- Rotation entry 1177 in the panel certificates modulo 83. -/
def e83_1177 : Entry := ⟨((510,-630,945),(-630,705,810),(-945,-810,-30)),0,0,48⟩
/-- Rotation entry 1178 in the panel certificates modulo 83. -/
def e83_1178 : Entry := ⟨((-510,-630,-945),(-630,-705,810),(945,-810,30)),0,0,55⟩
/-- Rotation entry 1179 in the panel certificates modulo 83. -/
def e83_1179 : Entry := ⟨((705,-810,630),(-630,-945,-510),(-810,30,945)),0,0,58⟩
/-- Rotation entry 1180 in the panel certificates modulo 83. -/
def e83_1180 : Entry := ⟨((705,630,810),(630,510,-945),(810,-945,30)),0,0,60⟩
/-- Rotation entry 1181 in the panel certificates modulo 83. -/
def e83_1181 : Entry := ⟨((990,-705,-270),(570,990,-495),(495,270,1110)),0,0,70⟩
/-- Rotation entry 1182 in the panel certificates modulo 83. -/
def e83_1182 : Entry := ⟨((1110,-495,-270),(270,990,-705),(-495,-570,-990)),0,0,81⟩
/-- Rotation entry 1183 in the panel certificates modulo 83. -/
def e83_1183 : Entry := ⟨((205,-980,740),(1060,520,395),(620,-565,-920)),2,0,5⟩
/-- Rotation entry 1184 in the panel certificates modulo 83. -/
def e83_1184 : Entry := ⟨((760,445,-880),(-355,1160,280),(920,80,835)),2,0,9⟩
/-- Rotation entry 1185 in the panel certificates modulo 83. -/
def e83_1185 : Entry := ⟨((980,-205,-740),(520,1060,395),(565,-620,920)),2,0,13⟩
/-- Rotation entry 1186 in the panel certificates modulo 83. -/
def e83_1186 : Entry := ⟨((880,760,-445),(280,355,1160),(835,-920,80)),2,0,20⟩
/-- Rotation entry 1187 in the panel certificates modulo 83. -/
def e83_1187 : Entry := ⟨((920,395,-740),(-620,1060,-205),(-565,-520,-980)),2,0,29⟩
/-- Rotation entry 1188 in the panel certificates modulo 83. -/
def e83_1188 : Entry := ⟨((-235,-1180,-320),(80,-340,1195),(1220,-205,-140)),2,0,51⟩
/-- Rotation entry 1189 in the panel certificates modulo 83. -/
def e83_1189 : Entry := ⟨((245,-40,-1220),(1160,395,220),(380,-1180,115)),2,0,53⟩
/-- Rotation entry 1190 in the panel certificates modulo 83. -/
def e83_1190 : Entry := ⟨((880,-725,500),(-875,-800,380),(100,-620,-1075)),2,0,56⟩
/-- Rotation entry 1191 in the panel certificates modulo 83. -/
def e83_1191 : Entry := ⟨((-280,-715,-980),(140,980,-755),(1205,-280,-140)),2,0,65⟩
/-- Rotation entry 1192 in the panel certificates modulo 83. -/
def e83_1192 : Entry := ⟨((-80,-235,-1220),(-1195,-320,140),(340,-1180,205)),3,0,5⟩
/-- Rotation entry 1193 in the panel certificates modulo 83. -/
def e83_1193 : Entry := ⟨((1045,560,-380),(-640,1045,-220),(220,380,1165)),3,0,9⟩
/-- Rotation entry 1194 in the panel certificates modulo 83. -/
def e83_1194 : Entry := ⟨((-80,-835,-920),(-445,880,-760),(1160,280,-355)),3,0,26⟩
/-- Rotation entry 1195 in the panel certificates modulo 83. -/
def e83_1195 : Entry := ⟨((880,35,880),(-605,-880,640),(640,-880,-605)),3,0,29⟩
/-- Rotation entry 1196 in the panel certificates modulo 83. -/
def e83_1196 : Entry := ⟨((835,-280,880),(-920,-355,760),(-80,1160,445)),3,0,56⟩
/-- Rotation entry 1197 in the panel certificates modulo 83. -/
def e83_1197 : Entry := ⟨((1085,520,320),(-520,445,1040),(320,-1040,605)),3,0,62⟩
/-- Rotation entry 1198 in the panel certificates modulo 83. -/
def e83_1198 : Entry := ⟨((1040,-320,605),(-520,-1085,320),(-445,520,1040)),3,0,69⟩
/-- Rotation entry 1199 in the panel certificates modulo 83. -/
def e83_1199 : Entry := ⟨((1075,500,-380),(100,-880,-875),(620,-725,800)),3,0,76⟩
/-- Rotation entry 1200 in the panel certificates modulo 83. -/
def e83_1200 : Entry := ⟨((1220,220,-115),(-40,-395,-1180),(-245,1160,-380)),3,0,79⟩
/-- Rotation entry 1201 in the panel certificates modulo 83. -/
def e83_1201 : Entry := ⟨((378,-954,705),(-1185,-270,270),(54,753,990)),0,4,2⟩
/-- Rotation entry 1202 in the panel certificates modulo 83. -/
def e83_1202 : Entry := ⟨((198,-1089,570),(-639,402,990),(-1050,-450,-495)),0,4,8⟩
/-- Rotation entry 1203 in the panel certificates modulo 83. -/
def e83_1203 : Entry := ⟨((657,-126,-1050),(-1050,-225,-630),(-126,1218,-225)),0,4,13⟩
/-- Rotation entry 1204 in the panel certificates modulo 83. -/
def e83_1204 : Entry := ⟨((543,-774,-810),(450,975,-630),(-1026,18,-705)),0,4,18⟩
/-- Rotation entry 1205 in the panel certificates modulo 83. -/
def e83_1205 : Entry := ⟨((1050,-225,-630),(-666,-462,-945),(-63,1134,-510)),0,4,20⟩
/-- Rotation entry 1206 in the panel certificates modulo 83. -/
def e83_1206 : Entry := ⟨((234,-1137,450),(-975,-450,-630),(-738,234,975)),0,4,26⟩
/-- Rotation entry 1207 in the panel certificates modulo 83. -/
def e83_1207 : Entry := ⟨((270,-1185,270),(-954,-378,-705),(753,-54,-990)),0,4,35⟩
/-- Rotation entry 1208 in the panel certificates modulo 83. -/
def e83_1208 : Entry := ⟨((1071,-378,-510),(78,1071,-630),(-630,-510,-945)),0,4,38⟩
/-- Rotation entry 1209 in the panel certificates modulo 83. -/
def e83_1209 : Entry := ⟨((945,-510,630),(-462,-1134,-225),(666,-63,-1050)),0,4,53⟩
/-- Rotation entry 1210 in the panel certificates modulo 83. -/
def e83_1210 : Entry := ⟨((591,-738,810),(-1062,-159,630),(-270,-990,-705)),0,4,62⟩
/-- Rotation entry 1211 in the panel certificates modulo 83. -/
def e83_1211 : Entry := ⟨((-495,-990,-570),(-726,-207,990),(882,-726,495)),0,4,63⟩
/-- Rotation entry 1212 in the panel certificates modulo 83. -/
def e83_1212 : Entry := ⟨((-54,-378,-1185),(-990,-705,270),(753,-954,270)),0,4,65⟩
/-- Rotation entry 1213 in the panel certificates modulo 83. -/
def e83_1213 : Entry := ⟨((495,-1110,270),(-138,234,1215),(-1134,-513,-30)),0,4,69⟩
/-- Rotation entry 1214 in the panel certificates modulo 83. -/
def e83_1214 : Entry := ⟨((954,753,270),(378,-54,-1185),(705,-990,270)),0,4,73⟩
/-- Rotation entry 1215 in the panel certificates modulo 83. -/
def e83_1215 : Entry := ⟨((990,-495,-570),(726,882,495),(-207,726,-990)),0,4,76⟩
/-- Rotation entry 1216 in the panel certificates modulo 83. -/
def e83_1216 : Entry := ⟨((639,198,1050),(-402,-1089,450),(990,-570,-495)),0,4,78⟩
/-- Rotation entry 1217 in the panel certificates modulo 83. -/
def e83_1217 : Entry := ⟨((-270,-30,-1215),(495,1134,-138),(1110,-513,-234)),0,5,2⟩
/-- Rotation entry 1218 in the panel certificates modulo 83. -/
def e83_1218 : Entry := ⟨((570,-1089,198),(495,450,1050),(-990,-402,639)),0,5,18⟩
/-- Rotation entry 1219 in the panel certificates modulo 83. -/
def e83_1219 : Entry := ⟨((510,63,1134),(945,666,-462),(630,-1050,-225)),0,5,26⟩
/-- Rotation entry 1220 in the panel certificates modulo 83. -/
def e83_1220 : Entry := ⟨((270,-1185,270),(-990,-54,753),(705,378,954)),0,5,35⟩
/-- Rotation entry 1221 in the panel certificates modulo 83. -/
def e83_1221 : Entry := ⟨((705,630,-810),(270,-1062,-591),(990,-159,738)),0,5,38⟩
/-- Rotation entry 1222 in the panel certificates modulo 83. -/
def e83_1222 : Entry := ⟨((450,-1089,-402),(-1050,-198,-639),(-495,-570,990)),0,5,62⟩
/-- Rotation entry 1223 in the panel certificates modulo 83. -/
def e83_1223 : Entry := ⟨((1050,-639,198),(-450,-402,1089),(495,990,570)),0,5,63⟩
/-- Rotation entry 1224 in the panel certificates modulo 83. -/
def e83_1224 : Entry := ⟨((1050,-198,-639),(-450,-1089,-402),(-495,570,-990)),0,5,67⟩
/-- Rotation entry 1225 in the panel certificates modulo 83. -/
def e83_1225 : Entry := ⟨((495,-1110,270),(-1050,-558,-369),(-450,81,1158)),0,5,69⟩
/-- Rotation entry 1226 in the panel certificates modulo 83. -/
def e83_1226 : Entry := ⟨((-30,-1134,513),(-1215,138,234),(270,495,1110)),0,5,73⟩
/-- Rotation entry 1227 in the panel certificates modulo 83. -/
def e83_1227 : Entry := ⟨((-270,-1110,495),(30,-513,-1134),(1215,-234,138)),0,5,76⟩
/-- Rotation entry 1228 in the panel certificates modulo 83. -/
def e83_1228 : Entry := ⟨((630,-159,-1062),(-810,738,-591),(705,990,270)),0,5,78⟩
/-- Rotation entry 1229 in the panel certificates modulo 83. -/
def e83_1229 : Entry := ⟨((705,270,-990),(810,591,738),(630,-1062,159)),0,5,79⟩
/-- Rotation entry 1230 in the panel certificates modulo 83. -/
def e83_1230 : Entry := ⟨((1185,378,54),(-270,705,990),(270,-954,753)),0,5,82⟩
/-- Rotation entry 1231 in the panel certificates modulo 83. -/
def e83_1231 : Entry := ⟨((35,-880,880),(-1232,-149,-100),(176,-868,-875)),2,4,3⟩
/-- Rotation entry 1232 in the panel certificates modulo 83. -/
def e83_1232 : Entry := ⟨((556,-683,-880),(-320,-1040,605),(-1067,-44,-640)),2,4,67⟩
/-- Rotation entry 1233 in the panel certificates modulo 83. -/
def e83_1233 : Entry := ⟨((448,-764,875),(61,952,800),(-1160,-245,380)),2,4,82⟩
/-- Rotation entry 1234 in the panel certificates modulo 83. -/
def e83_1234 : Entry := ⟨((1220,179,172),(-220,380,1165),(-115,1172,-404)),2,5,8⟩
/-- Rotation entry 1235 in the panel certificates modulo 83. -/
def e83_1235 : Entry := ⟨((437,-716,920),(-884,437,760),(760,920,355)),3,4,51⟩
/-- Rotation entry 1236 in the panel certificates modulo 83. -/
def e83_1236 : Entry := ⟨((676,107,-1040),(-907,676,-520),(-520,-1040,-445)),3,4,82⟩
/-- Rotation entry 1237 in the panel certificates modulo 83. -/
def e83_1237 : Entry := ⟨((415,830,-830),(-1162,166,-415),(166,-913,-830)),3,4,0⟩
/-- Rotation entry 1238 in the panel certificates modulo 83. -/
def e83_1238 : Entry := ⟨((450,630,-975),(1050,225,630),(495,-1050,-450)),0,0,13⟩
/-- Rotation entry 1239 in the panel certificates modulo 83. -/
def e83_1239 : Entry := ⟨((975,630,-450),(-630,225,-1050),(-450,1050,495)),0,0,27⟩
/-- Rotation entry 1240 in the panel certificates modulo 83. -/
def e83_1240 : Entry := ⟨((280,-980,-715),(-140,-755,980),(-1205,-140,-280)),2,0,69⟩
/-- Rotation entry 1241 in the panel certificates modulo 83. -/
def e83_1241 : Entry := ⟨((726,882,-495),(-990,495,-570),(207,-726,-990)),0,4,79⟩
/-- Rotation entry 1242 in the panel certificates modulo 83. -/
def e83_1242 : Entry := ⟨((640,1045,-220),(-1045,560,-380),(220,-380,-1165)),2,0,8⟩
/-- Rotation entry 1243 in the panel certificates modulo 83. -/
def e83_1243 : Entry := ⟨((-565,-520,-980),(-620,1060,-205),(920,395,-740)),2,0,29⟩
/-- Rotation entry 1244 in the panel certificates modulo 83. -/
def e83_1244 : Entry := ⟨((760,355,920),(-880,-280,835),(445,-1160,80)),2,0,48⟩
/-- Rotation entry 1245 in the panel certificates modulo 83. -/
def e83_1245 : Entry := ⟨((500,-1075,-380),(880,100,875),(-725,-620,800)),2,0,63⟩
/-- Rotation entry 1246 in the panel certificates modulo 83. -/
def e83_1246 : Entry := ⟨((1185,270,-270),(378,-954,705),(-54,-753,-990)),0,4,2⟩
/-- Rotation entry 1247 in the panel certificates modulo 83. -/
def e83_1247 : Entry := ⟨((927,-186,-810),(786,-198,945),(270,1215,30)),0,4,3⟩
/-- Rotation entry 1248 in the panel certificates modulo 83. -/
def e83_1248 : Entry := ⟨((-270,-1215,30),(-1185,270,270),(270,-30,1215)),0,0,4⟩
/-- Rotation entry 1249 in the panel certificates modulo 83. -/
def e83_1249 : Entry := ⟨((520,-320,1085),(-445,1040,520),(1040,605,-320)),2,0,64⟩
/-- Rotation entry 1250 in the panel certificates modulo 83. -/
def e83_1250 : Entry := ⟨((1205,-280,-140),(-140,-980,755),(280,715,980)),2,0,65⟩
/-- Rotation entry 1251 in the panel certificates modulo 83. -/
def e83_1251 : Entry := ⟨((-140,-280,-1205),(-755,980,-140),(980,715,-280)),3,0,63⟩
/-- Rotation entry 1252 in the panel certificates modulo 83. -/
def e83_1252 : Entry := ⟨((520,320,-1085),(-1040,605,-320),(-445,-1040,-520)),3,0,65⟩
/-- Rotation entry 1253 in the panel certificates modulo 83. -/
def e83_1253 : Entry := ⟨((-40,-395,-1180),(1220,220,-115),(245,-1160,380)),3,0,79⟩
/-- Rotation entry 1254 in the panel certificates modulo 83. -/
def e83_1254 : Entry := ⟨((-270,-1215,-30),(-927,186,810),(-786,198,-945)),0,4,3⟩
/-- Rotation entry 1255 in the panel certificates modulo 83. -/
def e83_1255 : Entry := ⟨((639,-402,-990),(1050,450,495),(-198,1089,-570)),0,4,8⟩
/-- Rotation entry 1256 in the panel certificates modulo 83. -/
def e83_1256 : Entry := ⟨((495,990,-570),(-726,-207,-990),(882,-726,-495)),0,4,82⟩
/-- Rotation entry 1257 in the panel certificates modulo 83. -/
def e83_1257 : Entry := ⟨((830,415,830),(-830,830,415),(-415,-830,830)),3,0,0⟩
/-- Rotation entry 1258 in the panel certificates modulo 83. -/
def e83_1258 : Entry := ⟨((0,-996,747),(-1245,0,0),(0,747,996)),0,5,0⟩
/-- Rotation entry 1259 in the panel certificates modulo 83. -/
def e83_1259 : Entry := ⟨((830,-415,-830),(913,166,830),(-166,-1162,415)),2,4,0⟩
/-- Rotation entry 1260 in the panel certificates modulo 83. -/
def e83_1260 : Entry := ⟨((0,1245,0),(0,0,1245),(-1245,0,0)),0,0,0⟩
/-- Rotation entry 1261 in the panel certificates modulo 83. -/
def e83_1261 : Entry := ⟨((0,0,1245),(0,1245,0),(-1245,0,0)),0,0,0⟩
/-- Rotation entry 1262 in the panel certificates modulo 83. -/
def e83_1262 : Entry := ⟨((-830,415,-830),(415,-830,-830),(830,830,-415)),1,0,0⟩
/-- Rotation entry 1263 in the panel certificates modulo 83. -/
def e83_1263 : Entry := ⟨((-830,415,830),(830,830,415),(415,-830,830)),2,0,0⟩
/-- Rotation entry 1264 in the panel certificates modulo 83. -/
def e83_1264 : Entry := ⟨((-830,830,415),(830,415,830),(415,830,-830)),3,0,0⟩
/-- Rotation entry 1265 in the panel certificates modulo 83. -/
def e83_1265 : Entry := ⟨((-830,415,830),(830,830,415),(-415,830,-830)),2,0,0⟩
/-- Rotation entry 1266 in the panel certificates modulo 83. -/
def e83_1266 : Entry := ⟨((-830,830,415),(830,415,830),(-415,-830,830)),3,0,0⟩
/-- Rotation entry 1267 in the panel certificates modulo 83. -/
def e83_1267 : Entry := ⟨((-1245,0,0),(0,-996,747),(0,-747,-996)),0,5,0⟩
/-- Rotation entry 1268 in the panel certificates modulo 83. -/
def e83_1268 : Entry := ⟨((-1245,0,0),(0,747,-996),(0,-996,-747)),0,6,0⟩
/-- Rotation entry 1269 in the panel certificates modulo 83. -/
def e83_1269 : Entry := ⟨((-830,-830,415),(415,-830,-830),(830,-415,830)),1,0,0⟩
/-- Rotation entry 1270 in the panel certificates modulo 83. -/
def e83_1270 : Entry := ⟨((-747,-996,0),(-996,747,0),(0,0,1245)),0,1,0⟩
/-- Rotation entry 1271 in the panel certificates modulo 83. -/
def e83_1271 : Entry := ⟨((-747,0,-996),(-996,0,747),(0,1245,0)),0,2,0⟩
/-- Rotation entry 1272 in the panel certificates modulo 83. -/
def e83_1272 : Entry := ⟨((415,-830,-830),(-830,-830,415),(-830,415,-830)),1,0,0⟩
/-- Rotation entry 1273 in the panel certificates modulo 83. -/
def e83_1273 : Entry := ⟨((-830,-166,913),(415,-1162,166),(-830,-415,-830)),3,6,0⟩
/-- Rotation entry 1274 in the panel certificates modulo 83. -/
def e83_1274 : Entry := ⟨((-1185,270,270),(-270,-1215,30),(-270,30,-1215)),0,0,4⟩
/-- Rotation entry 1275 in the panel certificates modulo 83. -/
def e83_1275 : Entry := ⟨((-1050,495,-450),(630,450,-975),(-225,-1050,-630)),0,0,5⟩
/-- Rotation entry 1276 in the panel certificates modulo 83. -/
def e83_1276 : Entry := ⟨((-1050,-450,495),(630,-975,450),(-225,-630,-1050)),0,0,7⟩
/-- Rotation entry 1277 in the panel certificates modulo 83. -/
def e83_1277 : Entry := ⟨((-630,450,-975),(1050,495,-450),(-225,1050,630)),0,0,12⟩
/-- Rotation entry 1278 in the panel certificates modulo 83. -/
def e83_1278 : Entry := ⟨((-1050,-225,630),(-495,1050,-450),(-450,-630,-975)),0,0,14⟩
/-- Rotation entry 1279 in the panel certificates modulo 83. -/
def e83_1279 : Entry := ⟨((-495,450,-1050),(-450,975,630),(-1050,-630,225)),0,0,16⟩
/-- Rotation entry 1280 in the panel certificates modulo 83. -/
def e83_1280 : Entry := ⟨((-1050,630,-225),(-495,-450,1050),(-450,-975,-630)),0,0,17⟩
/-- Rotation entry 1281 in the panel certificates modulo 83. -/
def e83_1281 : Entry := ⟨((-495,-1050,450),(-450,630,975),(-1050,225,-630)),0,0,19⟩
/-- Rotation entry 1282 in the panel certificates modulo 83. -/
def e83_1282 : Entry := ⟨((-495,-1050,-450),(-1050,225,630),(-450,630,-975)),0,0,20⟩
/-- Rotation entry 1283 in the panel certificates modulo 83. -/
def e83_1283 : Entry := ⟨((-975,630,-450),(-630,-225,1050),(450,1050,495)),0,0,22⟩
/-- Rotation entry 1284 in the panel certificates modulo 83. -/
def e83_1284 : Entry := ⟨((-450,495,-1050),(975,-450,-630),(630,1050,225)),0,0,23⟩
/-- Rotation entry 1285 in the panel certificates modulo 83. -/
def e83_1285 : Entry := ⟨((-630,-1050,225),(975,-450,630),(450,-495,-1050)),0,0,24⟩
/-- Rotation entry 1286 in the panel certificates modulo 83. -/
def e83_1286 : Entry := ⟨((-630,1050,-225),(-975,-450,630),(-450,-495,-1050)),0,0,25⟩
/-- Rotation entry 1287 in the panel certificates modulo 83. -/
def e83_1287 : Entry := ⟨((-975,-450,-630),(450,495,-1050),(630,-1050,-225)),0,0,26⟩
/-- Rotation entry 1288 in the panel certificates modulo 83. -/
def e83_1288 : Entry := ⟨((-630,225,-1050),(975,630,-450),(450,-1050,-495)),0,0,27⟩
/-- Rotation entry 1289 in the panel certificates modulo 83. -/
def e83_1289 : Entry := ⟨((-975,-630,-450),(450,-1050,495),(630,-225,-1050)),0,0,28⟩
/-- Rotation entry 1290 in the panel certificates modulo 83. -/
def e83_1290 : Entry := ⟨((30,270,-1215),(270,1185,270),(-1215,270,30)),0,0,29⟩
/-- Rotation entry 1291 in the panel certificates modulo 83. -/
def e83_1291 : Entry := ⟨((-1215,30,270),(30,-1215,270),(-270,-270,-1185)),0,0,31⟩
/-- Rotation entry 1292 in the panel certificates modulo 83. -/
def e83_1292 : Entry := ⟨((-1215,30,-270),(-270,-270,1185),(-30,1215,270)),0,0,32⟩
/-- Rotation entry 1293 in the panel certificates modulo 83. -/
def e83_1293 : Entry := ⟨((-1215,-270,30),(-270,1185,-270),(-30,270,1215)),0,0,35⟩
/-- Rotation entry 1294 in the panel certificates modulo 83. -/
def e83_1294 : Entry := ⟨((-30,270,-1215),(1215,270,30),(-270,1185,270)),0,0,36⟩
/-- Rotation entry 1295 in the panel certificates modulo 83. -/
def e83_1295 : Entry := ⟨((-705,630,-810),(630,-510,-945),(810,945,30)),0,0,39⟩
/-- Rotation entry 1296 in the panel certificates modulo 83. -/
def e83_1296 : Entry := ⟨((-705,810,630),(-630,-945,510),(-810,30,-945)),0,0,40⟩
/-- Rotation entry 1297 in the panel certificates modulo 83. -/
def e83_1297 : Entry := ⟨((-945,510,630),(30,-945,810),(-810,-630,-705)),0,0,43⟩
/-- Rotation entry 1298 in the panel certificates modulo 83. -/
def e83_1298 : Entry := ⟨((510,-945,-630),(630,810,-705),(-945,30,-810)),0,0,44⟩
/-- Rotation entry 1299 in the panel certificates modulo 83. -/
def e83_1299 : Entry := ⟨((-945,-30,810),(630,-810,705),(-510,-945,-630)),0,0,45⟩
/-- Rotation entry 1300 in the panel certificates modulo 83. -/
def e83_1300 : Entry := ⟨((-810,705,-630),(-30,810,945),(-945,-630,510)),0,0,47⟩
/-- Rotation entry 1301 in the panel certificates modulo 83. -/
def e83_1301 : Entry := ⟨((-945,-810,-30),(-630,705,810),(510,-630,945)),0,0,48⟩
/-- Rotation entry 1302 in the panel certificates modulo 83. -/
def e83_1302 : Entry := ⟨((-30,810,-945),(945,630,510),(-810,705,630)),0,0,49⟩
/-- Rotation entry 1303 in the panel certificates modulo 83. -/
def e83_1303 : Entry := ⟨((-630,705,-810),(945,810,-30),(-510,630,945)),0,0,50⟩
/-- Rotation entry 1304 in the panel certificates modulo 83. -/
def e83_1304 : Entry := ⟨((-945,-30,-810),(-630,810,705),(510,945,-630)),0,0,51⟩
/-- Rotation entry 1305 in the panel certificates modulo 83. -/
def e83_1305 : Entry := ⟨((-810,-630,705),(-30,945,810),(-945,510,-630)),0,0,53⟩
/-- Rotation entry 1306 in the panel certificates modulo 83. -/
def e83_1306 : Entry := ⟨((-510,945,-630),(630,810,705),(945,-30,-810)),0,0,54⟩
/-- Rotation entry 1307 in the panel certificates modulo 83. -/
def e83_1307 : Entry := ⟨((-945,810,-30),(630,705,-810),(-510,-630,-945)),0,0,55⟩
/-- Rotation entry 1308 in the panel certificates modulo 83. -/
def e83_1308 : Entry := ⟨((-945,630,510),(30,810,-945),(-810,-705,-630)),0,0,56⟩
/-- Rotation entry 1309 in the panel certificates modulo 83. -/
def e83_1309 : Entry := ⟨((-810,-945,30),(630,-510,945),(705,-630,-810)),0,0,57⟩
/-- Rotation entry 1310 in the panel certificates modulo 83. -/
def e83_1310 : Entry := ⟨((-570,495,-990),(990,-270,-705),(-495,-1110,-270)),0,0,61⟩
/-- Rotation entry 1311 in the panel certificates modulo 83. -/
def e83_1311 : Entry := ⟨((-1110,270,495),(495,990,570),(270,-705,990)),0,0,63⟩
/-- Rotation entry 1312 in the panel certificates modulo 83. -/
def e83_1312 : Entry := ⟨((-570,-990,-495),(-495,-270,1110),(-990,705,-270)),0,0,64⟩
/-- Rotation entry 1313 in the panel certificates modulo 83. -/
def e83_1313 : Entry := ⟨((-1110,-270,-495),(-270,-705,990),(495,-990,-570)),0,0,66⟩
/-- Rotation entry 1314 in the panel certificates modulo 83. -/
def e83_1314 : Entry := ⟨((270,-990,-705),(1110,495,-270),(-495,570,-990)),0,0,67⟩
/-- Rotation entry 1315 in the panel certificates modulo 83. -/
def e83_1315 : Entry := ⟨((-990,-270,-705),(570,495,-990),(-495,1110,270)),0,0,68⟩
/-- Rotation entry 1316 in the panel certificates modulo 83. -/
def e83_1316 : Entry := ⟨((-570,-990,495),(990,-705,-270),(-495,-270,-1110)),0,0,70⟩
/-- Rotation entry 1317 in the panel certificates modulo 83. -/
def e83_1317 : Entry := ⟨((-990,-705,-270),(570,-990,495),(-495,270,1110)),0,0,71⟩
/-- Rotation entry 1318 in the panel certificates modulo 83. -/
def e83_1318 : Entry := ⟨((-705,990,-270),(270,495,1110),(-990,-570,495)),0,0,73⟩
/-- Rotation entry 1319 in the panel certificates modulo 83. -/
def e83_1319 : Entry := ⟨((-705,-270,990),(270,1110,495),(-990,495,-570)),0,0,79⟩
/-- Rotation entry 1320 in the panel certificates modulo 83. -/
def e83_1320 : Entry := ⟨((-1110,495,270),(495,570,990),(270,990,-705)),0,0,81⟩
/-- Rotation entry 1321 in the panel certificates modulo 83. -/
def e83_1321 : Entry := ⟨((-1060,620,205),(395,920,-740),(-520,-565,-980)),2,0,1⟩
/-- Rotation entry 1322 in the panel certificates modulo 83. -/
def e83_1322 : Entry := ⟨((-205,740,-980),(-1060,395,520),(-620,-920,-565)),2,0,10⟩
/-- Rotation entry 1323 in the panel certificates modulo 83. -/
def e83_1323 : Entry := ⟨((-760,-880,445),(355,280,1160),(-920,835,80)),2,0,11⟩
/-- Rotation entry 1324 in the panel certificates modulo 83. -/
def e83_1324 : Entry := ⟨((-880,-445,760),(-280,1160,355),(-835,80,-920)),2,0,15⟩
/-- Rotation entry 1325 in the panel certificates modulo 83. -/
def e83_1325 : Entry := ⟨((-980,-740,-205),(-520,395,1060),(-565,920,-620)),2,0,18⟩
/-- Rotation entry 1326 in the panel certificates modulo 83. -/
def e83_1326 : Entry := ⟨((-1000,-700,-245),(245,-700,1000),(-700,755,700)),2,0,30⟩
/-- Rotation entry 1327 in the panel certificates modulo 83. -/
def e83_1327 : Entry := ⟨((-920,-740,395),(620,-205,1060),(565,-980,-520)),2,0,34⟩
/-- Rotation entry 1328 in the panel certificates modulo 83. -/
def e83_1328 : Entry := ⟨((-620,100,-1075),(800,875,-380),(-725,880,500)),2,0,37⟩
/-- Rotation entry 1329 in the panel certificates modulo 83. -/
def e83_1329 : Entry := ⟨((235,-320,-1180),(-80,1195,-340),(-1220,-140,-205)),2,0,41⟩
/-- Rotation entry 1330 in the panel certificates modulo 83. -/
def e83_1330 : Entry := ⟨((-245,-1220,-40),(-1160,220,395),(-380,115,-1180)),2,0,42⟩
/-- Rotation entry 1331 in the panel certificates modulo 83. -/
def e83_1331 : Entry := ⟨((-880,500,-725),(875,380,-800),(-100,-1075,-620)),2,0,46⟩
/-- Rotation entry 1332 in the panel certificates modulo 83. -/
def e83_1332 : Entry := ⟨((-140,-1220,-205),(320,-235,1180),(-1195,80,340)),2,0,60⟩
/-- Rotation entry 1333 in the panel certificates modulo 83. -/
def e83_1333 : Entry := ⟨((-520,1085,-320),(445,520,1040),(-1040,-320,605)),2,0,72⟩
/-- Rotation entry 1334 in the panel certificates modulo 83. -/
def e83_1334 : Entry := ⟨((-1060,205,620),(395,-740,920),(-520,-980,-565)),3,0,1⟩
/-- Rotation entry 1335 in the panel certificates modulo 83. -/
def e83_1335 : Entry := ⟨((80,-1220,-235),(1195,140,-320),(-340,205,-1180)),3,0,10⟩
/-- Rotation entry 1336 in the panel certificates modulo 83. -/
def e83_1336 : Entry := ⟨((-1045,-380,560),(640,-220,1045),(-220,1165,380)),3,0,11⟩
/-- Rotation entry 1337 in the panel certificates modulo 83. -/
def e83_1337 : Entry := ⟨((-835,-920,80),(-280,355,1160),(-880,760,-445)),3,0,13⟩
/-- Rotation entry 1338 in the panel certificates modulo 83. -/
def e83_1338 : Entry := ⟨((80,-920,-835),(445,-760,880),(-1160,-355,280)),3,0,21⟩
/-- Rotation entry 1339 in the panel certificates modulo 83. -/
def e83_1339 : Entry := ⟨((-980,-520,565),(205,-1060,-620),(-740,395,-920)),3,0,30⟩
/-- Rotation entry 1340 in the panel certificates modulo 83. -/
def e83_1340 : Entry := ⟨((-1000,-245,-700),(245,1000,-700),(-700,700,755)),3,0,33⟩
/-- Rotation entry 1341 in the panel certificates modulo 83. -/
def e83_1341 : Entry := ⟨((-880,880,35),(605,640,-880),(-640,-605,-880)),3,0,34⟩
/-- Rotation entry 1342 in the panel certificates modulo 83. -/
def e83_1342 : Entry := ⟨((-140,-205,-1220),(320,1180,-235),(-1195,340,80)),3,0,37⟩
/-- Rotation entry 1343 in the panel certificates modulo 83. -/
def e83_1343 : Entry := ⟨((-835,880,-280),(920,760,-355),(80,445,1160)),3,0,46⟩
/-- Rotation entry 1344 in the panel certificates modulo 83. -/
def e83_1344 : Entry := ⟨((-355,-920,-760),(280,-835,880),(-1160,80,445)),3,0,59⟩
/-- Rotation entry 1345 in the panel certificates modulo 83. -/
def e83_1345 : Entry := ⟨((-620,-1075,100),(800,-380,875),(-725,500,880)),3,0,60⟩
/-- Rotation entry 1346 in the panel certificates modulo 83. -/
def e83_1346 : Entry := ⟨((-1040,605,-320),(520,320,-1085),(445,1040,520)),3,0,65⟩
/-- Rotation entry 1347 in the panel certificates modulo 83. -/
def e83_1347 : Entry := ⟨((-140,755,-980),(1205,-140,-280),(-280,-980,-715)),3,0,72⟩
/-- Rotation entry 1348 in the panel certificates modulo 83. -/
def e83_1348 : Entry := ⟨((-1075,-380,500),(-100,-875,-880),(-620,800,-725)),3,0,75⟩
/-- Rotation entry 1349 in the panel certificates modulo 83. -/
def e83_1349 : Entry := ⟨((-605,320,-1040),(1040,520,-445),(-320,1085,520)),3,0,77⟩
/-- Rotation entry 1350 in the panel certificates modulo 83. -/
def e83_1350 : Entry := ⟨((-1220,-115,220),(40,-1180,-395),(245,-380,1160)),3,0,80⟩
/-- Rotation entry 1351 in the panel certificates modulo 83. -/
def e83_1351 : Entry := ⟨((-1085,320,520),(-520,-1040,-445),(-320,605,-1040)),3,0,82⟩
/-- Rotation entry 1352 in the panel certificates modulo 83. -/
def e83_1352 : Entry := ⟨((-1160,245,-380),(-395,-40,1180),(220,1220,115)),3,0,83⟩
/-- Rotation entry 1353 in the panel certificates modulo 83. -/
def e83_1353 : Entry := ⟨((-378,705,-954),(1185,270,-270),(-54,990,753)),0,2,2⟩
/-- Rotation entry 1354 in the panel certificates modulo 83. -/
def e83_1354 : Entry := ⟨((-198,570,-1089),(639,990,402),(1050,-495,-450)),0,2,6⟩
/-- Rotation entry 1355 in the panel certificates modulo 83. -/
def e83_1355 : Entry := ⟨((-543,-810,-774),(-450,-630,975),(1026,-705,18)),0,2,13⟩
/-- Rotation entry 1356 in the panel certificates modulo 83. -/
def e83_1356 : Entry := ⟨((-1050,-630,-225),(666,-945,-462),(63,-510,1134)),0,2,15⟩
/-- Rotation entry 1357 in the panel certificates modulo 83. -/
def e83_1357 : Entry := ⟨((-657,-1050,-126),(126,-225,1218),(1050,-630,-225)),0,2,18⟩
/-- Rotation entry 1358 in the panel certificates modulo 83. -/
def e83_1358 : Entry := ⟨((-234,450,-1137),(975,-630,-450),(738,975,234)),0,2,21⟩
/-- Rotation entry 1359 in the panel certificates modulo 83. -/
def e83_1359 : Entry := ⟨((-270,270,-1185),(954,-705,-378),(-753,-990,-54)),0,2,33⟩
/-- Rotation entry 1360 in the panel certificates modulo 83. -/
def e83_1360 : Entry := ⟨((-945,630,-510),(462,-225,-1134),(-666,-1050,-63)),0,2,42⟩
/-- Rotation entry 1361 in the panel certificates modulo 83. -/
def e83_1361 : Entry := ⟨((-1071,-510,-378),(-78,-630,1071),(630,-945,-510)),0,2,59⟩
/-- Rotation entry 1362 in the panel certificates modulo 83. -/
def e83_1362 : Entry := ⟨((-495,270,-1110),(138,1215,234),(1134,-30,-513)),0,2,65⟩
/-- Rotation entry 1363 in the panel certificates modulo 83. -/
def e83_1363 : Entry := ⟨((54,-1185,-378),(990,270,-705),(-753,270,-954)),0,2,69⟩
/-- Rotation entry 1364 in the panel certificates modulo 83. -/
def e83_1364 : Entry := ⟨((-954,270,753),(-378,-1185,-54),(-705,270,-990)),0,2,74⟩
/-- Rotation entry 1365 in the panel certificates modulo 83. -/
def e83_1365 : Entry := ⟨((-990,-570,-495),(-726,495,882),(207,-990,726)),0,2,75⟩
/-- Rotation entry 1366 in the panel certificates modulo 83. -/
def e83_1366 : Entry := ⟨((-639,1050,198),(402,450,-1089),(-990,-495,-570)),0,2,77⟩
/-- Rotation entry 1367 in the panel certificates modulo 83. -/
def e83_1367 : Entry := ⟨((-591,810,-738),(1062,630,-159),(270,-705,-990)),0,2,82⟩
/-- Rotation entry 1368 in the panel certificates modulo 83. -/
def e83_1368 : Entry := ⟨((495,-570,-990),(726,990,-207),(-882,495,-726)),0,2,84⟩
/-- Rotation entry 1369 in the panel certificates modulo 83. -/
def e83_1369 : Entry := ⟨((270,-1215,-30),(-495,-138,1134),(-1110,-234,-513)),0,6,2⟩
/-- Rotation entry 1370 in the panel certificates modulo 83. -/
def e83_1370 : Entry := ⟨((-570,198,-1089),(-495,1050,450),(990,639,-402)),0,6,13⟩
/-- Rotation entry 1371 in the panel certificates modulo 83. -/
def e83_1371 : Entry := ⟨((-510,1134,63),(-945,-462,666),(-630,-225,-1050)),0,6,21⟩
/-- Rotation entry 1372 in the panel certificates modulo 83. -/
def e83_1372 : Entry := ⟨((-990,-753,54),(705,-954,-378),(270,-270,1185)),0,6,33⟩
/-- Rotation entry 1373 in the panel certificates modulo 83. -/
def e83_1373 : Entry := ⟨((-705,-810,630),(-270,-591,-1062),(-990,738,-159)),0,6,59⟩
/-- Rotation entry 1374 in the panel certificates modulo 83. -/
def e83_1374 : Entry := ⟨((-1185,54,378),(270,990,705),(-270,753,-954)),0,6,62⟩
/-- Rotation entry 1375 in the panel certificates modulo 83. -/
def e83_1375 : Entry := ⟨((-495,270,-1110),(1050,-369,-558),(450,1158,81)),0,6,65⟩
/-- Rotation entry 1376 in the panel certificates modulo 83. -/
def e83_1376 : Entry := ⟨((30,513,-1134),(1215,234,138),(-270,1110,495)),0,6,74⟩
/-- Rotation entry 1377 in the panel certificates modulo 83. -/
def e83_1377 : Entry := ⟨((270,495,-1110),(-30,-1134,-513),(-1215,138,-234)),0,6,75⟩
/-- Rotation entry 1378 in the panel certificates modulo 83. -/
def e83_1378 : Entry := ⟨((-630,-1062,-159),(810,-591,738),(-705,270,990)),0,6,77⟩
/-- Rotation entry 1379 in the panel certificates modulo 83. -/
def e83_1379 : Entry := ⟨((-705,-990,270),(-810,738,591),(-630,159,-1062)),0,6,80⟩
/-- Rotation entry 1380 in the panel certificates modulo 83. -/
def e83_1380 : Entry := ⟨((-450,-402,-1089),(1050,-639,-198),(495,990,-570)),0,6,82⟩
/-- Rotation entry 1381 in the panel certificates modulo 83. -/
def e83_1381 : Entry := ⟨((-1050,-639,-198),(450,-402,-1089),(495,-990,570)),0,6,83⟩
/-- Rotation entry 1382 in the panel certificates modulo 83. -/
def e83_1382 : Entry := ⟨((-450,-1089,402),(-495,570,990),(-1050,198,-639)),0,6,84⟩
/-- Rotation entry 1383 in the panel certificates modulo 83. -/
def e83_1383 : Entry := ⟨((-35,880,-880),(1232,-100,-149),(-176,-875,-868)),2,2,3⟩
/-- Rotation entry 1384 in the panel certificates modulo 83. -/
def e83_1384 : Entry := ⟨((-448,875,-764),(-61,800,952),(1160,380,-245)),2,2,62⟩
/-- Rotation entry 1385 in the panel certificates modulo 83. -/
def e83_1385 : Entry := ⟨((-556,-880,-683),(320,605,-1040),(1067,-640,-44)),2,2,83⟩
/-- Rotation entry 1386 in the panel certificates modulo 83. -/
def e83_1386 : Entry := ⟨((-220,-1165,-380),(115,-404,1172),(-1220,172,179)),2,6,6⟩
/-- Rotation entry 1387 in the panel certificates modulo 83. -/
def e83_1387 : Entry := ⟨((-437,920,-716),(884,760,437),(-760,355,920)),3,2,41⟩
/-- Rotation entry 1388 in the panel certificates modulo 83. -/
def e83_1388 : Entry := ⟨((-676,-1040,107),(907,-520,676),(520,-445,-1040)),3,2,62⟩
/-- Rotation entry 1389 in the panel certificates modulo 83. -/
def e83_1389 : Entry := ⟨((-996,747,0),(-747,-996,0),(0,0,-1245)),0,1,0⟩
/-- Rotation entry 1390 in the panel certificates modulo 83. -/
def e83_1390 : Entry := ⟨((0,747,-996),(1245,0,0),(0,996,747)),0,6,0⟩
/-- Rotation entry 1391 in the panel certificates modulo 83. -/
def e83_1391 : Entry := ⟨((-830,-830,-415),(-913,830,166),(166,415,-1162)),2,2,0⟩
/-- Rotation entry 1392 in the panel certificates modulo 83. -/
def e83_1392 : Entry := ⟨((-415,-830,830),(1162,-415,166),(-166,-830,-913)),3,2,0⟩
/-- Rotation entry 1393 in the panel certificates modulo 83. -/
def e83_1393 : Entry := ⟨((-630,-975,450),(1050,-450,495),(-225,630,1050)),0,0,10⟩
/-- Rotation entry 1394 in the panel certificates modulo 83. -/
def e83_1394 : Entry := ⟨((-450,-975,630),(-1050,630,225),(-495,-450,-1050)),0,0,18⟩
/-- Rotation entry 1395 in the panel certificates modulo 83. -/
def e83_1395 : Entry := ⟨((-975,-450,630),(630,-1050,225),(450,495,1050)),0,0,25⟩
/-- Rotation entry 1396 in the panel certificates modulo 83. -/
def e83_1396 : Entry := ⟨((-1215,270,30),(30,270,-1215),(-270,-1185,-270)),0,0,29⟩
/-- Rotation entry 1397 in the panel certificates modulo 83. -/
def e83_1397 : Entry := ⟨((-30,-945,810),(810,-630,-705),(-945,-510,-630)),0,0,46⟩
/-- Rotation entry 1398 in the panel certificates modulo 83. -/
def e83_1398 : Entry := ⟨((-30,810,-945),(810,-705,-630),(-945,-630,-510)),0,0,49⟩
/-- Rotation entry 1399 in the panel certificates modulo 83. -/
def e83_1399 : Entry := ⟨((-570,-495,-990),(-495,1110,-270),(-990,-270,705)),0,0,69⟩
/-- Rotation entry 1400 in the panel certificates modulo 83. -/
def e83_1400 : Entry := ⟨((270,-705,-990),(1110,-270,495),(-495,-990,570)),0,0,82⟩
/-- Rotation entry 1401 in the panel certificates modulo 83. -/
def e83_1401 : Entry := ⟨((-835,80,-920),(-280,1160,355),(-880,-445,760)),2,0,15⟩
/-- Rotation entry 1402 in the panel certificates modulo 83. -/
def e83_1402 : Entry := ⟨((-980,565,-520),(205,-620,-1060),(-740,-920,395)),2,0,33⟩
/-- Rotation entry 1403 in the panel certificates modulo 83. -/
def e83_1403 : Entry := ⟨((-1160,-380,245),(-395,1180,-40),(220,115,1220)),2,0,62⟩
/-- Rotation entry 1404 in the panel certificates modulo 83. -/
def e83_1404 : Entry := ⟨((-605,-1040,320),(1040,-445,520),(-320,520,1085)),2,0,75⟩
/-- Rotation entry 1405 in the panel certificates modulo 83. -/
def e83_1405 : Entry := ⟨((-378,-1185,-54),(954,-270,-753),(705,-270,990)),0,2,74⟩
/-- Rotation entry 1406 in the panel certificates modulo 83. -/
def e83_1406 : Entry := ⟨((-726,-495,882),(990,-570,495),(-207,-990,-726)),0,2,80⟩
/-- Rotation entry 1407 in the panel certificates modulo 83. -/
def e83_1407 : Entry := ⟨((270,30,-1215),(1185,270,270),(-270,1215,-30)),0,0,1⟩
/-- Rotation entry 1408 in the panel certificates modulo 83. -/
def e83_1408 : Entry := ⟨((225,-630,-1050),(1050,-450,495),(630,975,-450)),0,0,10⟩
/-- Rotation entry 1409 in the panel certificates modulo 83. -/
def e83_1409 : Entry := ⟨((-1205,-140,-280),(140,755,-980),(-280,980,715)),2,0,69⟩
/-- Rotation entry 1410 in the panel certificates modulo 83. -/
def e83_1410 : Entry := ⟨((-520,-1085,320),(1040,-320,605),(445,-520,-1040)),3,0,69⟩
/-- Rotation entry 1411 in the panel certificates modulo 83. -/
def e83_1411 : Entry := ⟨((140,-1205,-280),(755,-140,980),(-980,-280,715)),3,0,84⟩
/-- Rotation entry 1412 in the panel certificates modulo 83. -/
def e83_1412 : Entry := ⟨((270,-30,-1215),(927,810,186),(786,-945,198)),0,2,3⟩
/-- Rotation entry 1413 in the panel certificates modulo 83. -/
def e83_1413 : Entry := ⟨((-639,-990,-402),(-1050,495,450),(198,-570,1089)),0,2,6⟩
/-- Rotation entry 1414 in the panel certificates modulo 83. -/
def e83_1414 : Entry := ⟨((-495,-570,990),(726,-990,-207),(-882,-495,-726)),0,2,62⟩
/-- Rotation entry 1415 in the panel certificates modulo 83. -/
def e83_1415 : Entry := ⟨((-30,-810,-945),(-945,630,-510),(-810,-705,630)),0,0,42⟩
/-- Rotation entry 1416 in the panel certificates modulo 83. -/
def e83_1416 : Entry := ⟨((-640,-220,1045),(1045,-380,560),(-220,-1165,-380)),2,0,6⟩
/-- Rotation entry 1417 in the panel certificates modulo 83. -/
def e83_1417 : Entry := ⟨((565,-980,-520),(620,-205,1060),(-920,-740,395)),2,0,34⟩
/-- Rotation entry 1418 in the panel certificates modulo 83. -/
def e83_1418 : Entry := ⟨((-355,-760,-920),(280,880,-835),(-1160,445,80)),2,0,39⟩
/-- Rotation entry 1419 in the panel certificates modulo 83. -/
def e83_1419 : Entry := ⟨((-760,920,355),(880,835,-280),(-445,80,-1160)),2,0,54⟩
/-- Rotation entry 1420 in the panel certificates modulo 83. -/
def e83_1420 : Entry := ⟨((-500,-380,-1075),(-880,875,100),(725,800,-620)),2,0,84⟩
/-- Rotation entry 1421 in the panel certificates modulo 83. -/
def e83_1421 : Entry := ⟨((-1185,-270,270),(-378,705,-954),(54,-990,-753)),0,2,2⟩
/-- Rotation entry 1422 in the panel certificates modulo 83. -/
def e83_1422 : Entry := ⟨((-320,-605,1040),(1067,-640,-44),(-556,-880,-683)),2,2,83⟩
/-- Rotation entry 1423 in the panel certificates modulo 83. -/
def e83_1423 : Entry := ⟨((225,-1050,-630),(1050,495,-450),(630,-450,975)),0,0,12⟩
/-- Rotation entry 1424 in the panel certificates modulo 83. -/
def e83_1424 : Entry := ⟨((-927,-810,-186),(-786,945,-198),(-270,30,1215)),0,2,3⟩
/-- Rotation entry 1425 in the panel certificates modulo 83. -/
def e83_1425 : Entry := ⟨((-830,913,-166),(415,166,-1162),(-830,-830,-415)),2,5,0⟩
/-- Rotation entry 1426 in the panel certificates modulo 83. -/
def e83_1426 : Entry := ⟨((-1185,270,270),(-270,30,-1215),(-270,-1215,30)),0,0,4⟩
/-- Rotation entry 1427 in the panel certificates modulo 83. -/
def e83_1427 : Entry := ⟨((-495,-450,-1050),(-1050,630,225),(-450,-975,630)),0,0,18⟩
/-- Rotation entry 1428 in the panel certificates modulo 83. -/
def e83_1428 : Entry := ⟨((-450,-1050,495),(975,-630,-450),(630,225,1050)),0,0,21⟩
/-- Rotation entry 1429 in the panel certificates modulo 83. -/
def e83_1429 : Entry := ⟨((-630,-225,1050),(-975,630,-450),(-450,-1050,-495)),0,0,22⟩
/-- Rotation entry 1430 in the panel certificates modulo 83. -/
def e83_1430 : Entry := ⟨((-975,-450,630),(-630,1050,-225),(450,495,1050)),0,0,25⟩
/-- Rotation entry 1431 in the panel certificates modulo 83. -/
def e83_1431 : Entry := ⟨((30,-1215,270),(270,270,1185),(-1215,30,270)),0,0,31⟩
/-- Rotation entry 1432 in the panel certificates modulo 83. -/
def e83_1432 : Entry := ⟨((-30,-1215,270),(1215,30,270),(-270,270,1185)),0,0,34⟩
/-- Rotation entry 1433 in the panel certificates modulo 83. -/
def e83_1433 : Entry := ⟨((-630,-945,510),(-705,810,630),(810,-30,945)),0,0,40⟩
/-- Rotation entry 1434 in the panel certificates modulo 83. -/
def e83_1434 : Entry := ⟨((-510,-630,945),(630,705,810),(945,-810,-30)),0,0,41⟩
/-- Rotation entry 1435 in the panel certificates modulo 83. -/
def e83_1435 : Entry := ⟨((-630,-810,705),(945,-30,810),(-510,945,630)),0,0,44⟩
/-- Rotation entry 1436 in the panel certificates modulo 83. -/
def e83_1436 : Entry := ⟨((-30,-945,810),(945,510,630),(-810,630,705)),0,0,46⟩
/-- Rotation entry 1437 in the panel certificates modulo 83. -/
def e83_1437 : Entry := ⟨((510,-630,-945),(630,-705,810),(-945,-810,30)),0,0,50⟩
/-- Rotation entry 1438 in the panel certificates modulo 83. -/
def e83_1438 : Entry := ⟨((-705,630,810),(-630,510,-945),(-810,-945,30)),0,0,57⟩
/-- Rotation entry 1439 in the panel certificates modulo 83. -/
def e83_1439 : Entry := ⟨((-705,-810,630),(630,-945,-510),(810,30,945)),0,0,59⟩
/-- Rotation entry 1440 in the panel certificates modulo 83. -/
def e83_1440 : Entry := ⟨((-990,-705,-270),(-570,990,-495),(-495,270,1110)),0,0,71⟩
/-- Rotation entry 1441 in the panel certificates modulo 83. -/
def e83_1441 : Entry := ⟨((-1110,-495,-270),(-270,990,-705),(495,-570,-990)),0,0,84⟩
/-- Rotation entry 1442 in the panel certificates modulo 83. -/
def e83_1442 : Entry := ⟨((-1045,560,-380),(640,1045,-220),(-220,380,1165)),2,0,8⟩
/-- Rotation entry 1443 in the panel certificates modulo 83. -/
def e83_1443 : Entry := ⟨((80,-235,-1220),(1195,-320,140),(-340,-1180,205)),2,0,12⟩
/-- Rotation entry 1444 in the panel certificates modulo 83. -/
def e83_1444 : Entry := ⟨((80,-835,-920),(445,880,-760),(-1160,280,-355)),2,0,23⟩
/-- Rotation entry 1445 in the panel certificates modulo 83. -/
def e83_1445 : Entry := ⟨((-880,35,880),(605,-880,640),(-640,-880,-605)),2,0,36⟩
/-- Rotation entry 1446 in the panel certificates modulo 83. -/
def e83_1446 : Entry := ⟨((-835,-280,880),(920,-355,760),(80,1160,445)),2,0,49⟩
/-- Rotation entry 1447 in the panel certificates modulo 83. -/
def e83_1447 : Entry := ⟨((-1085,520,320),(520,445,1040),(-320,-1040,605)),2,0,67⟩
/-- Rotation entry 1448 in the panel certificates modulo 83. -/
def e83_1448 : Entry := ⟨((-1040,-320,605),(520,-1085,320),(445,520,1040)),2,0,72⟩
/-- Rotation entry 1449 in the panel certificates modulo 83. -/
def e83_1449 : Entry := ⟨((-1220,220,-115),(40,-395,-1180),(245,1160,-380)),2,0,74⟩
/-- Rotation entry 1450 in the panel certificates modulo 83. -/
def e83_1450 : Entry := ⟨((-1075,500,-380),(-100,-880,-875),(-620,-725,800)),2,0,77⟩
/-- Rotation entry 1451 in the panel certificates modulo 83. -/
def e83_1451 : Entry := ⟨((-760,445,-880),(355,1160,280),(-920,80,835)),3,0,8⟩
/-- Rotation entry 1452 in the panel certificates modulo 83. -/
def e83_1452 : Entry := ⟨((-205,-980,740),(-1060,520,395),(-620,-565,-920)),3,0,12⟩
/-- Rotation entry 1453 in the panel certificates modulo 83. -/
def e83_1453 : Entry := ⟨((-880,760,-445),(-280,355,1160),(-835,-920,80)),3,0,13⟩
/-- Rotation entry 1454 in the panel certificates modulo 83. -/
def e83_1454 : Entry := ⟨((-980,-205,-740),(-520,1060,395),(-565,-620,920)),3,0,20⟩
/-- Rotation entry 1455 in the panel certificates modulo 83. -/
def e83_1455 : Entry := ⟨((-920,395,-740),(620,1060,-205),(565,-520,-980)),3,0,36⟩
/-- Rotation entry 1456 in the panel certificates modulo 83. -/
def e83_1456 : Entry := ⟨((-880,-725,500),(875,-800,380),(-100,-620,-1075)),3,0,49⟩
/-- Rotation entry 1457 in the panel certificates modulo 83. -/
def e83_1457 : Entry := ⟨((-245,-40,-1220),(-1160,395,220),(-380,-1180,115)),3,0,52⟩
/-- Rotation entry 1458 in the panel certificates modulo 83. -/
def e83_1458 : Entry := ⟨((235,-1180,-320),(-80,-340,1195),(-1220,-205,-140)),3,0,54⟩
/-- Rotation entry 1459 in the panel certificates modulo 83. -/
def e83_1459 : Entry := ⟨((-378,-954,705),(1185,-270,270),(-54,753,990)),0,1,3⟩
/-- Rotation entry 1460 in the panel certificates modulo 83. -/
def e83_1460 : Entry := ⟨((-198,-1089,570),(639,402,990),(1050,-450,-495)),0,1,9⟩
/-- Rotation entry 1461 in the panel certificates modulo 83. -/
def e83_1461 : Entry := ⟨((-1050,-225,-630),(666,-462,-945),(63,1134,-510)),0,1,13⟩
/-- Rotation entry 1462 in the panel certificates modulo 83. -/
def e83_1462 : Entry := ⟨((-543,-774,-810),(-450,975,-630),(1026,18,-705)),0,1,15⟩
/-- Rotation entry 1463 in the panel certificates modulo 83. -/
def e83_1463 : Entry := ⟨((-657,-126,-1050),(1050,-225,-630),(126,1218,-225)),0,1,20⟩
/-- Rotation entry 1464 in the panel certificates modulo 83. -/
def e83_1464 : Entry := ⟨((-234,-1137,450),(975,-450,-630),(738,234,975)),0,1,23⟩
/-- Rotation entry 1465 in the panel certificates modulo 83. -/
def e83_1465 : Entry := ⟨((-270,-1185,270),(954,-378,-705),(-753,-54,-990)),0,1,30⟩
/-- Rotation entry 1466 in the panel certificates modulo 83. -/
def e83_1466 : Entry := ⟨((-1071,-378,-510),(-78,1071,-630),(630,-510,-945)),0,1,39⟩
/-- Rotation entry 1467 in the panel certificates modulo 83. -/
def e83_1467 : Entry := ⟨((-945,-510,630),(462,-1134,-225),(-666,-63,-1050)),0,1,52⟩
/-- Rotation entry 1468 in the panel certificates modulo 83. -/
def e83_1468 : Entry := ⟨((54,-378,-1185),(990,-705,270),(-753,-954,270)),0,1,64⟩
/-- Rotation entry 1469 in the panel certificates modulo 83. -/
def e83_1469 : Entry := ⟨((495,-990,-570),(726,-207,990),(-882,-726,495)),0,1,66⟩
/-- Rotation entry 1470 in the panel certificates modulo 83. -/
def e83_1470 : Entry := ⟨((-591,-738,810),(1062,-159,630),(270,-990,-705)),0,1,67⟩
/-- Rotation entry 1471 in the panel certificates modulo 83. -/
def e83_1471 : Entry := ⟨((-495,-1110,270),(138,234,1215),(1134,-513,-30)),0,1,72⟩
/-- Rotation entry 1472 in the panel certificates modulo 83. -/
def e83_1472 : Entry := ⟨((-639,198,1050),(402,-1089,450),(-990,-570,-495)),0,1,75⟩
/-- Rotation entry 1473 in the panel certificates modulo 83. -/
def e83_1473 : Entry := ⟨((-990,-495,-570),(-726,882,495),(207,726,-990)),0,1,77⟩
/-- Rotation entry 1474 in the panel certificates modulo 83. -/
def e83_1474 : Entry := ⟨((-954,753,270),(-378,-54,-1185),(-705,-990,270)),0,1,80⟩
/-- Rotation entry 1475 in the panel certificates modulo 83. -/
def e83_1475 : Entry := ⟨((270,-30,-1215),(-495,1134,-138),(-1110,-513,-234)),0,5,3⟩
/-- Rotation entry 1476 in the panel certificates modulo 83. -/
def e83_1476 : Entry := ⟨((-570,-1089,198),(-495,450,1050),(990,-402,639)),0,5,15⟩
/-- Rotation entry 1477 in the panel certificates modulo 83. -/
def e83_1477 : Entry := ⟨((-510,63,1134),(-945,666,-462),(-630,-1050,-225)),0,5,23⟩
/-- Rotation entry 1478 in the panel certificates modulo 83. -/
def e83_1478 : Entry := ⟨((-270,-1185,270),(990,-54,753),(-705,378,954)),0,5,30⟩
/-- Rotation entry 1479 in the panel certificates modulo 83. -/
def e83_1479 : Entry := ⟨((-705,630,-810),(-270,-1062,-591),(-990,-159,738)),0,5,39⟩
/-- Rotation entry 1480 in the panel certificates modulo 83. -/
def e83_1480 : Entry := ⟨((-1050,-198,-639),(450,-1089,-402),(495,570,-990)),0,5,62⟩
/-- Rotation entry 1481 in the panel certificates modulo 83. -/
def e83_1481 : Entry := ⟨((-1050,-639,198),(450,-402,1089),(-495,990,570)),0,5,66⟩
/-- Rotation entry 1482 in the panel certificates modulo 83. -/
def e83_1482 : Entry := ⟨((-450,-1089,-402),(1050,-198,-639),(495,-570,990)),0,5,67⟩
/-- Rotation entry 1483 in the panel certificates modulo 83. -/
def e83_1483 : Entry := ⟨((-495,-1110,270),(1050,-558,-369),(450,81,1158)),0,5,72⟩
/-- Rotation entry 1484 in the panel certificates modulo 83. -/
def e83_1484 : Entry := ⟨((-705,270,-990),(-810,591,738),(-630,-1062,159)),0,5,74⟩
/-- Rotation entry 1485 in the panel certificates modulo 83. -/
def e83_1485 : Entry := ⟨((-630,-159,-1062),(810,738,-591),(-705,990,270)),0,5,75⟩
/-- Rotation entry 1486 in the panel certificates modulo 83. -/
def e83_1486 : Entry := ⟨((270,-1110,495),(-30,-513,-1134),(-1215,-234,138)),0,5,77⟩
/-- Rotation entry 1487 in the panel certificates modulo 83. -/
def e83_1487 : Entry := ⟨((30,-1134,513),(1215,138,234),(-270,495,1110)),0,5,80⟩
/-- Rotation entry 1488 in the panel certificates modulo 83. -/
def e83_1488 : Entry := ⟨((-1185,378,54),(270,705,990),(-270,-954,753)),0,5,83⟩
/-- Rotation entry 1489 in the panel certificates modulo 83. -/
def e83_1489 : Entry := ⟨((-437,-716,920),(884,437,760),(-760,920,355)),2,1,54⟩
/-- Rotation entry 1490 in the panel certificates modulo 83. -/
def e83_1490 : Entry := ⟨((-676,107,-1040),(907,676,-520),(520,-1040,-445)),2,1,83⟩
/-- Rotation entry 1491 in the panel certificates modulo 83. -/
def e83_1491 : Entry := ⟨((-35,-880,880),(1232,-149,-100),(-176,-868,-875)),3,1,2⟩
/-- Rotation entry 1492 in the panel certificates modulo 83. -/
def e83_1492 : Entry := ⟨((-556,-683,-880),(320,-1040,605),(1067,-44,-640)),3,1,62⟩
/-- Rotation entry 1493 in the panel certificates modulo 83. -/
def e83_1493 : Entry := ⟨((-448,-764,875),(-61,952,800),(1160,-245,380)),3,1,83⟩
/-- Rotation entry 1494 in the panel certificates modulo 83. -/
def e83_1494 : Entry := ⟨((-1220,179,172),(220,380,1165),(115,1172,-404)),3,5,9⟩
/-- Rotation entry 1495 in the panel certificates modulo 83. -/
def e83_1495 : Entry := ⟨((-415,830,-830),(1162,166,-415),(-166,-913,-830)),2,1,0⟩
/-- Rotation entry 1496 in the panel certificates modulo 83. -/
def e83_1496 : Entry := ⟨((-450,630,-975),(-1050,225,630),(-495,-1050,-450)),0,0,20⟩
/-- Rotation entry 1497 in the panel certificates modulo 83. -/
def e83_1497 : Entry := ⟨((-975,630,-450),(630,225,-1050),(450,1050,495)),0,0,22⟩
/-- Rotation entry 1498 in the panel certificates modulo 83. -/
def e83_1498 : Entry := ⟨((-726,882,-495),(990,495,-570),(-207,-726,-990)),0,1,74⟩
/-- Rotation entry 1499 in the panel certificates modulo 83. -/
def e83_1499 : Entry := ⟨((-640,1045,-220),(1045,560,-380),(-220,-380,-1165)),3,0,9⟩
/-- Rotation entry 1500 in the panel certificates modulo 83. -/
def e83_1500 : Entry := ⟨((565,-520,-980),(620,1060,-205),(-920,395,-740)),3,0,36⟩
/-- Rotation entry 1501 in the panel certificates modulo 83. -/
def e83_1501 : Entry := ⟨((-760,355,920),(880,-280,835),(-445,-1160,80)),3,0,41⟩
/-- Rotation entry 1502 in the panel certificates modulo 83. -/
def e83_1502 : Entry := ⟨((-500,-1075,-380),(-880,100,875),(725,-620,800)),3,0,66⟩
/-- Rotation entry 1503 in the panel certificates modulo 83. -/
def e83_1503 : Entry := ⟨((-1185,270,-270),(-378,-954,705),(54,-753,-990)),0,1,3⟩
/-- Rotation entry 1504 in the panel certificates modulo 83. -/
def e83_1504 : Entry := ⟨((-927,-186,-810),(-786,-198,945),(-270,1215,30)),0,1,2⟩
/-- Rotation entry 1505 in the panel certificates modulo 83. -/
def e83_1505 : Entry := ⟨((270,-1215,30),(1185,270,270),(-270,-30,1215)),0,0,1⟩
/-- Rotation entry 1506 in the panel certificates modulo 83. -/
def e83_1506 : Entry := ⟨((-520,320,-1085),(1040,605,-320),(445,-1040,-520)),2,0,64⟩
/-- Rotation entry 1507 in the panel certificates modulo 83. -/
def e83_1507 : Entry := ⟨((140,-280,-1205),(755,980,-140),(-980,715,-280)),2,0,66⟩
/-- Rotation entry 1508 in the panel certificates modulo 83. -/
def e83_1508 : Entry := ⟨((40,-395,-1180),(-1220,220,-115),(-245,-1160,380)),2,0,74⟩
/-- Rotation entry 1509 in the panel certificates modulo 83. -/
def e83_1509 : Entry := ⟨((-1205,-280,-140),(140,-980,755),(-280,715,980)),3,0,64⟩
/-- Rotation entry 1510 in the panel certificates modulo 83. -/
def e83_1510 : Entry := ⟨((-520,-320,1085),(445,1040,520),(-1040,605,-320)),3,0,65⟩
/-- Rotation entry 1511 in the panel certificates modulo 83. -/
def e83_1511 : Entry := ⟨((270,-1215,-30),(927,186,810),(786,198,-945)),0,1,2⟩
/-- Rotation entry 1512 in the panel certificates modulo 83. -/
def e83_1512 : Entry := ⟨((-639,-402,-990),(-1050,450,495),(198,1089,-570)),0,1,9⟩
/-- Rotation entry 1513 in the panel certificates modulo 83. -/
def e83_1513 : Entry := ⟨((-495,990,-570),(726,-207,-990),(-882,-726,-495)),0,1,83⟩
/-- Rotation entry 1514 in the panel certificates modulo 83. -/
def e83_1514 : Entry := ⟨((0,-996,747),(1245,0,0),(0,747,996)),0,5,0⟩
/-- Rotation entry 1515 in the panel certificates modulo 83. -/
def e83_1515 : Entry := ⟨((-830,-415,-830),(-913,166,830),(166,-1162,415)),3,1,0⟩
/-- Rotation entry 1516 in the panel certificates modulo 83. -/
def e83_1516 : Entry := ⟨((747,996,0),(0,0,-1245),(-996,747,0)),0,1,0⟩
/-- Rotation entry 1517 in the panel certificates modulo 83. -/
def e83_1517 : Entry := ⟨((747,0,996),(0,-1245,0),(-996,0,747)),0,2,0⟩
/-- Rotation entry 1518 in the panel certificates modulo 83. -/
def e83_1518 : Entry := ⟨((996,0,747),(747,0,-996),(0,-1245,0)),0,3,0⟩
/-- Rotation entry 1519 in the panel certificates modulo 83. -/
def e83_1519 : Entry := ⟨((-747,996,0),(0,0,-1245),(996,747,0)),0,4,0⟩
/-- Rotation entry 1520 in the panel certificates modulo 83. -/
def e83_1520 : Entry := ⟨((415,-166,1162),(830,-830,-415),(830,913,-166)),3,5,0⟩
/-- Rotation entry 1521 in the panel certificates modulo 83. -/
def e83_1521 : Entry := ⟨((830,166,913),(415,-1162,-166),(830,415,-830)),4,5,0⟩
/-- Rotation entry 1522 in the panel certificates modulo 83. -/
def e83_1522 : Entry := ⟨((630,450,975),(-225,-1050,630),(-1050,495,450)),0,0,6⟩
/-- Rotation entry 1523 in the panel certificates modulo 83. -/
def e83_1523 : Entry := ⟨((-630,975,450),(225,630,-1050),(1050,450,495)),0,0,8⟩
/-- Rotation entry 1524 in the panel certificates modulo 83. -/
def e83_1524 : Entry := ⟨((630,975,450),(-225,630,-1050),(-1050,450,495)),0,0,9⟩
/-- Rotation entry 1525 in the panel certificates modulo 83. -/
def e83_1525 : Entry := ⟨((1050,495,450),(630,-450,-975),(225,-1050,630)),0,0,11⟩
/-- Rotation entry 1526 in the panel certificates modulo 83. -/
def e83_1526 : Entry := ⟨((1050,495,-450),(225,-1050,-630),(-630,450,-975)),0,0,12⟩
/-- Rotation entry 1527 in the panel certificates modulo 83. -/
def e83_1527 : Entry := ⟨((1050,225,630),(495,-1050,-450),(-450,-630,975)),0,0,13⟩
/-- Rotation entry 1528 in the panel certificates modulo 83. -/
def e83_1528 : Entry := ⟨((-495,1050,-450),(-1050,-225,630),(450,630,975)),0,0,14⟩
/-- Rotation entry 1529 in the panel certificates modulo 83. -/
def e83_1529 : Entry := ⟨((1050,630,225),(495,-450,-1050),(-450,975,-630)),0,0,15⟩
/-- Rotation entry 1530 in the panel certificates modulo 83. -/
def e83_1530 : Entry := ⟨((495,-450,1050),(1050,630,-225),(-450,975,630)),0,0,16⟩
/-- Rotation entry 1531 in the panel certificates modulo 83. -/
def e83_1531 : Entry := ⟨((-495,-450,1050),(-1050,630,-225),(450,975,630)),0,0,17⟩
/-- Rotation entry 1532 in the panel certificates modulo 83. -/
def e83_1532 : Entry := ⟨((-1050,630,225),(-450,-975,630),(495,450,1050)),0,0,18⟩
/-- Rotation entry 1533 in the panel certificates modulo 83. -/
def e83_1533 : Entry := ⟨((495,1050,-450),(1050,-225,630),(-450,630,975)),0,0,19⟩
/-- Rotation entry 1534 in the panel certificates modulo 83. -/
def e83_1534 : Entry := ⟨((-1050,225,630),(-450,630,-975),(495,1050,450)),0,0,20⟩
/-- Rotation entry 1535 in the panel certificates modulo 83. -/
def e83_1535 : Entry := ⟨((-450,1050,-495),(-630,225,1050),(975,630,450)),0,0,28⟩
/-- Rotation entry 1536 in the panel certificates modulo 83. -/
def e83_1536 : Entry := ⟨((270,1185,270),(30,270,-1215),(1215,-270,-30)),0,0,29⟩
/-- Rotation entry 1537 in the panel certificates modulo 83. -/
def e83_1537 : Entry := ⟨((270,1185,-270),(1215,-270,30),(30,270,1215)),0,0,30⟩
/-- Rotation entry 1538 in the panel certificates modulo 83. -/
def e83_1538 : Entry := ⟨((270,270,1185),(30,-1215,270),(1215,-30,-270)),0,0,31⟩
/-- Rotation entry 1539 in the panel certificates modulo 83. -/
def e83_1539 : Entry := ⟨((-270,-270,1185),(-1215,30,-270),(-30,1215,270)),0,0,32⟩
/-- Rotation entry 1540 in the panel certificates modulo 83. -/
def e83_1540 : Entry := ⟨((-270,1185,-270),(-1215,-270,30),(-30,270,1215)),0,0,35⟩
/-- Rotation entry 1541 in the panel certificates modulo 83. -/
def e83_1541 : Entry := ⟨((810,945,30),(630,-510,-945),(-705,630,-810)),0,0,39⟩
/-- Rotation entry 1542 in the panel certificates modulo 83. -/
def e83_1542 : Entry := ⟨((630,705,810),(945,-810,-30),(510,630,-945)),0,0,41⟩
/-- Rotation entry 1543 in the panel certificates modulo 83. -/
def e83_1543 : Entry := ⟨((945,630,-510),(30,-810,-945),(-810,705,-630)),0,0,47⟩
/-- Rotation entry 1544 in the panel certificates modulo 83. -/
def e83_1544 : Entry := ⟨((-630,705,810),(-945,-810,-30),(-510,630,-945)),0,0,48⟩
/-- Rotation entry 1545 in the panel certificates modulo 83. -/
def e83_1545 : Entry := ⟨((-630,810,705),(-945,-30,-810),(-510,-945,630)),0,0,51⟩
/-- Rotation entry 1546 in the panel certificates modulo 83. -/
def e83_1546 : Entry := ⟨((30,945,810),(810,-630,705),(-945,-510,630)),0,0,52⟩
/-- Rotation entry 1547 in the panel certificates modulo 83. -/
def e83_1547 : Entry := ⟨((-30,945,810),(-810,-630,705),(945,-510,630)),0,0,53⟩
/-- Rotation entry 1548 in the panel certificates modulo 83. -/
def e83_1548 : Entry := ⟨((630,810,705),(945,-30,-810),(510,-945,630)),0,0,54⟩
/-- Rotation entry 1549 in the panel certificates modulo 83. -/
def e83_1549 : Entry := ⟨((630,-510,945),(-810,-945,30),(-705,630,810)),0,0,57⟩
/-- Rotation entry 1550 in the panel certificates modulo 83. -/
def e83_1550 : Entry := ⟨((810,30,945),(630,-945,-510),(-705,-810,630)),0,0,59⟩
/-- Rotation entry 1551 in the panel certificates modulo 83. -/
def e83_1551 : Entry := ⟨((495,570,-990),(1110,-495,270),(270,990,705)),0,0,62⟩
/-- Rotation entry 1552 in the panel certificates modulo 83. -/
def e83_1552 : Entry := ⟨((495,990,570),(-1110,270,495),(-270,705,-990)),0,0,63⟩
/-- Rotation entry 1553 in the panel certificates modulo 83. -/
def e83_1553 : Entry := ⟨((570,990,495),(-495,-270,1110),(-990,705,-270)),0,0,64⟩
/-- Rotation entry 1554 in the panel certificates modulo 83. -/
def e83_1554 : Entry := ⟨((495,-270,1110),(570,-990,-495),(-990,-705,270)),0,0,65⟩
/-- Rotation entry 1555 in the panel certificates modulo 83. -/
def e83_1555 : Entry := ⟨((1110,495,-270),(270,-990,-705),(495,-570,990)),0,0,67⟩
/-- Rotation entry 1556 in the panel certificates modulo 83. -/
def e83_1556 : Entry := ⟨((-495,1110,-270),(-570,-495,-990),(990,270,-705)),0,0,69⟩
/-- Rotation entry 1557 in the panel certificates modulo 83. -/
def e83_1557 : Entry := ⟨((570,990,-495),(990,-705,-270),(-495,-270,-1110)),0,0,70⟩
/-- Rotation entry 1558 in the panel certificates modulo 83. -/
def e83_1558 : Entry := ⟨((495,1110,-270),(570,-495,-990),(-990,270,-705)),0,0,72⟩
/-- Rotation entry 1559 in the panel certificates modulo 83. -/
def e83_1559 : Entry := ⟨((270,495,1110),(-705,990,-270),(990,570,-495)),0,0,73⟩
/-- Rotation entry 1560 in the panel certificates modulo 83. -/
def e83_1560 : Entry := ⟨((-270,-495,1110),(705,-990,-270),(990,570,495)),0,0,75⟩
/-- Rotation entry 1561 in the panel certificates modulo 83. -/
def e83_1561 : Entry := ⟨((705,270,990),(-990,495,570),(270,1110,-495)),0,0,76⟩
/-- Rotation entry 1562 in the panel certificates modulo 83. -/
def e83_1562 : Entry := ⟨((-270,1110,-495),(705,-270,-990),(990,495,570)),0,0,77⟩
/-- Rotation entry 1563 in the panel certificates modulo 83. -/
def e83_1563 : Entry := ⟨((705,270,-990),(990,-495,570),(270,1110,495)),0,0,79⟩
/-- Rotation entry 1564 in the panel certificates modulo 83. -/
def e83_1564 : Entry := ⟨((495,570,990),(-1110,495,270),(-270,-990,705)),0,0,81⟩
/-- Rotation entry 1565 in the panel certificates modulo 83. -/
def e83_1565 : Entry := ⟨((1110,-270,495),(270,-705,-990),(495,990,-570)),0,0,82⟩
/-- Rotation entry 1566 in the panel certificates modulo 83. -/
def e83_1566 : Entry := ⟨((-270,990,-705),(-1110,-495,-270),(-495,570,990)),0,0,84⟩
/-- Rotation entry 1567 in the panel certificates modulo 83. -/
def e83_1567 : Entry := ⟨((880,-605,640),(880,640,-605),(-35,880,880)),1,0,4⟩
/-- Rotation entry 1568 in the panel certificates modulo 83. -/
def e83_1568 : Entry := ⟨((920,80,-835),(355,-1160,280),(760,445,880)),1,0,10⟩
/-- Rotation entry 1569 in the panel certificates modulo 83. -/
def e83_1569 : Entry := ⟨((-560,1045,-380),(-380,220,1165),(1045,640,220)),1,0,21⟩
/-- Rotation entry 1570 in the panel certificates modulo 83. -/
def e83_1570 : Entry := ⟨((-380,1165,220),(-560,-380,1045),(-1045,-220,-640)),1,0,23⟩
/-- Rotation entry 1571 in the panel certificates modulo 83. -/
def e83_1571 : Entry := ⟨((245,-40,1220),(-1160,-395,220),(-380,1180,115)),1,0,43⟩
/-- Rotation entry 1572 in the panel certificates modulo 83. -/
def e83_1572 : Entry := ⟨((1195,340,-80),(-140,205,-1220),(-320,1180,235)),1,0,58⟩
/-- Rotation entry 1573 in the panel certificates modulo 83. -/
def e83_1573 : Entry := ⟨((1040,320,605),(-445,-520,1040),(520,-1085,-320)),1,0,61⟩
/-- Rotation entry 1574 in the panel certificates modulo 83. -/
def e83_1574 : Entry := ⟨((1205,140,-280),(-280,980,-715),(140,755,980)),1,0,68⟩
/-- Rotation entry 1575 in the panel certificates modulo 83. -/
def e83_1575 : Entry := ⟨((1205,-280,140),(-280,-715,980),(140,980,755)),1,0,71⟩
/-- Rotation entry 1576 in the panel certificates modulo 83. -/
def e83_1576 : Entry := ⟨((755,980,140),(980,-715,-280),(140,-280,1205)),1,0,83⟩
/-- Rotation entry 1577 in the panel certificates modulo 83. -/
def e83_1577 : Entry := ⟨((-205,740,-980),(-1060,395,520),(620,920,565)),2,0,10⟩
/-- Rotation entry 1578 in the panel certificates modulo 83. -/
def e83_1578 : Entry := ⟨((-140,1195,320),(205,340,-1180),(-1220,-80,-235)),2,0,21⟩
/-- Rotation entry 1579 in the panel certificates modulo 83. -/
def e83_1579 : Entry := ⟨((445,880,-760),(80,-835,-920),(1160,-280,355)),2,0,23⟩
/-- Rotation entry 1580 in the panel certificates modulo 83. -/
def e83_1580 : Entry := ⟨((140,320,1195),(-205,-1180,340),(1220,-235,-80)),2,0,26⟩
/-- Rotation entry 1581 in the panel certificates modulo 83. -/
def e83_1581 : Entry := ⟨((800,725,-620),(-380,-500,-1075),(-875,880,-100)),2,0,61⟩
/-- Rotation entry 1582 in the panel certificates modulo 83. -/
def e83_1582 : Entry := ⟨((755,980,-140),(140,-280,-1205),(980,-715,280)),2,0,66⟩
/-- Rotation entry 1583 in the panel certificates modulo 83. -/
def e83_1583 : Entry := ⟨((800,620,-725),(875,-100,880),(-380,1075,500)),2,0,71⟩
/-- Rotation entry 1584 in the panel certificates modulo 83. -/
def e83_1584 : Entry := ⟨((1220,-220,115),(245,1160,-380),(-40,395,1180)),2,0,74⟩
/-- Rotation entry 1585 in the panel certificates modulo 83. -/
def e83_1585 : Entry := ⟨((495,1134,-138),(-270,-30,-1215),(-1110,513,234)),0,5,2⟩
/-- Rotation entry 1586 in the panel certificates modulo 83. -/
def e83_1586 : Entry := ⟨((-495,1134,-138),(270,-30,-1215),(1110,513,234)),0,5,3⟩
/-- Rotation entry 1587 in the panel certificates modulo 83. -/
def e83_1587 : Entry := ⟨((-630,975,-450),(-450,234,1137),(975,738,234)),0,5,7⟩
/-- Rotation entry 1588 in the panel certificates modulo 83. -/
def e83_1588 : Entry := ⟨((-630,1050,225),(-945,-666,462),(510,63,1134)),0,5,26⟩
/-- Rotation entry 1589 in the panel certificates modulo 83. -/
def e83_1589 : Entry := ⟨((-630,-78,1071),(945,-630,510),(510,1071,378)),0,5,42⟩
/-- Rotation entry 1590 in the panel certificates modulo 83. -/
def e83_1590 : Entry := ⟨((-225,-462,1134),(-1050,666,63),(630,945,510)),0,5,58⟩
/-- Rotation entry 1591 in the panel certificates modulo 83. -/
def e83_1591 : Entry := ⟨((-495,990,570),(-450,402,-1089),(1050,639,-198)),0,5,66⟩
/-- Rotation entry 1592 in the panel certificates modulo 83. -/
def e83_1592 : Entry := ⟨((495,882,726),(-990,726,-207),(-570,-495,990)),0,5,68⟩
/-- Rotation entry 1593 in the panel certificates modulo 83. -/
def e83_1593 : Entry := ⟨((705,-270,990),(-630,-1062,159),(810,-591,-738)),0,5,74⟩
/-- Rotation entry 1594 in the panel certificates modulo 83. -/
def e83_1594 : Entry := ⟨((-630,159,1062),(-810,738,-591),(705,990,270)),0,5,78⟩
/-- Rotation entry 1595 in the panel certificates modulo 83. -/
def e83_1595 : Entry := ⟨((1215,138,234),(30,-1134,513),(270,-495,-1110)),0,5,80⟩
/-- Rotation entry 1596 in the panel certificates modulo 83. -/
def e83_1596 : Entry := ⟨((-747,0,996),(0,-1245,0),(996,0,747)),0,3,0⟩
/-- Rotation entry 1597 in the panel certificates modulo 83. -/
def e83_1597 : Entry := ⟨((-415,-166,1162),(-830,-830,-415),(-830,913,-166)),2,5,0⟩
/-- Rotation entry 1598 in the panel certificates modulo 83. -/
def e83_1598 : Entry := ⟨((415,1162,-166),(830,-415,-830),(830,-166,913)),2,6,0⟩
/-- Rotation entry 1599 in the panel certificates modulo 83. -/
def e83_1599 : Entry := ⟨((-415,1162,-166),(-830,-415,-830),(-830,-166,913)),3,6,0⟩
/-- Rotation entry 1600 in the panel certificates modulo 83. -/
def e83_1600 : Entry := ⟨((830,913,166),(415,-166,-1162),(830,-830,415)),4,6,0⟩
/-- Rotation entry 1601 in the panel certificates modulo 83. -/
def e83_1601 : Entry := ⟨((1050,-450,495),(225,-630,-1050),(-630,-975,450)),0,0,10⟩
/-- Rotation entry 1602 in the panel certificates modulo 83. -/
def e83_1602 : Entry := ⟨((-450,-495,1050),(-630,1050,225),(975,450,630)),0,0,26⟩
/-- Rotation entry 1603 in the panel certificates modulo 83. -/
def e83_1603 : Entry := ⟨((945,-510,630),(30,-945,-810),(-810,-630,705)),0,0,53⟩
/-- Rotation entry 1604 in the panel certificates modulo 83. -/
def e83_1604 : Entry := ⟨((705,990,270),(-990,570,495),(270,-495,1110)),0,0,78⟩
/-- Rotation entry 1605 in the panel certificates modulo 83. -/
def e83_1605 : Entry := ⟨((270,1110,495),(-705,-270,990),(990,-495,570)),0,0,79⟩
/-- Rotation entry 1606 in the panel certificates modulo 83. -/
def e83_1606 : Entry := ⟨((495,-990,570),(1110,270,-495),(270,705,990)),0,0,83⟩
/-- Rotation entry 1607 in the panel certificates modulo 83. -/
def e83_1607 : Entry := ⟨((-140,1195,-320),(-205,-340,-1180),(1220,80,-235)),1,0,22⟩
/-- Rotation entry 1608 in the panel certificates modulo 83. -/
def e83_1608 : Entry := ⟨((-560,-380,1045),(-380,1165,220),(1045,220,640)),1,0,23⟩
/-- Rotation entry 1609 in the panel certificates modulo 83. -/
def e83_1609 : Entry := ⟨((-140,-320,1195),(-205,-1180,-340),(1220,-235,80)),1,0,25⟩
/-- Rotation entry 1610 in the panel certificates modulo 83. -/
def e83_1610 : Entry := ⟨((1195,-80,340),(-140,-1220,205),(-320,235,1180)),1,0,38⟩
/-- Rotation entry 1611 in the panel certificates modulo 83. -/
def e83_1611 : Entry := ⟨((1040,605,320),(-445,1040,-520),(520,-320,-1085)),1,0,70⟩
/-- Rotation entry 1612 in the panel certificates modulo 83. -/
def e83_1612 : Entry := ⟨((945,-630,510),(-510,-1071,-378),(-630,-78,1071)),0,5,42⟩
/-- Rotation entry 1613 in the panel certificates modulo 83. -/
def e83_1613 : Entry := ⟨((-495,-138,1134),(270,-1215,-30),(1110,234,513)),0,6,2⟩
/-- Rotation entry 1614 in the panel certificates modulo 83. -/
def e83_1614 : Entry := ⟨((495,-138,1134),(-270,-1215,-30),(-1110,234,513)),0,6,3⟩
/-- Rotation entry 1615 in the panel certificates modulo 83. -/
def e83_1615 : Entry := ⟨((1215,186,-198),(-30,-810,-945),(-270,927,-786)),0,6,42⟩
/-- Rotation entry 1616 in the panel certificates modulo 83. -/
def e83_1616 : Entry := ⟨((1215,234,138),(30,513,-1134),(270,-1110,-495)),0,6,74⟩
/-- Rotation entry 1617 in the panel certificates modulo 83. -/
def e83_1617 : Entry := ⟨((705,990,-270),(-630,159,-1062),(810,-738,-591)),0,6,80⟩
/-- Rotation entry 1618 in the panel certificates modulo 83. -/
def e83_1618 : Entry := ⟨((-495,570,990),(-450,-1089,402),(1050,-198,639)),0,6,84⟩
/-- Rotation entry 1619 in the panel certificates modulo 83. -/
def e83_1619 : Entry := ⟨((270,-495,1110),(-705,-990,-270),(-990,570,495)),0,0,78⟩
/-- Rotation entry 1620 in the panel certificates modulo 83. -/
def e83_1620 : Entry := ⟨((220,-380,1165),(-640,-1045,-220),(-1045,560,380)),1,0,7⟩
/-- Rotation entry 1621 in the panel certificates modulo 83. -/
def e83_1621 : Entry := ⟨((395,-520,1060),(-740,-980,-205),(920,-565,-620)),2,0,25⟩
/-- Rotation entry 1622 in the panel certificates modulo 83. -/
def e83_1622 : Entry := ⟨((115,220,1220),(1180,-395,-40),(-380,-1160,245)),2,0,68⟩
/-- Rotation entry 1623 in the panel certificates modulo 83. -/
def e83_1623 : Entry := ⟨((495,-726,882),(990,-207,-726),(570,990,495)),0,5,64⟩
/-- Rotation entry 1624 in the panel certificates modulo 83. -/
def e83_1624 : Entry := ⟨((-810,945,30),(-630,-510,-945),(705,630,-810)),0,0,38⟩
/-- Rotation entry 1625 in the panel certificates modulo 83. -/
def e83_1625 : Entry := ⟨((30,810,945),(810,705,-630),(-945,630,-510)),0,0,42⟩
/-- Rotation entry 1626 in the panel certificates modulo 83. -/
def e83_1626 : Entry := ⟨((-810,30,945),(-630,-945,-510),(705,-810,630)),0,0,58⟩
/-- Rotation entry 1627 in the panel certificates modulo 83. -/
def e83_1627 : Entry := ⟨((-495,-270,1110),(-570,-990,-495),(990,-705,270)),0,0,64⟩
/-- Rotation entry 1628 in the panel certificates modulo 83. -/
def e83_1628 : Entry := ⟨((-270,-705,990),(-1110,-270,-495),(-495,990,570)),0,0,66⟩
/-- Rotation entry 1629 in the panel certificates modulo 83. -/
def e83_1629 : Entry := ⟨((320,605,1040),(1085,320,-520),(520,-1040,445)),1,0,66⟩
/-- Rotation entry 1630 in the panel certificates modulo 83. -/
def e83_1630 : Entry := ⟨((605,1040,320),(-1040,445,520),(-320,520,-1085)),1,0,73⟩
/-- Rotation entry 1631 in the panel certificates modulo 83. -/
def e83_1631 : Entry := ⟨((630,975,-450),(975,-738,-234),(-450,-234,-1137)),0,5,10⟩
/-- Rotation entry 1632 in the panel certificates modulo 83. -/
def e83_1632 : Entry := ⟨((605,320,1040),(-1040,520,445),(-320,-1085,520)),1,0,79⟩
/-- Rotation entry 1633 in the panel certificates modulo 83. -/
def e83_1633 : Entry := ⟨((830,830,-415),(913,-830,166),(166,415,1162)),1,3,0⟩
/-- Rotation entry 1634 in the panel certificates modulo 83. -/
def e83_1634 : Entry := ⟨((-830,415,-830),(-830,166,913),(415,1162,166)),1,5,0⟩
/-- Rotation entry 1635 in the panel certificates modulo 83. -/
def e83_1635 : Entry := ⟨((913,830,166),(830,-830,-415),(166,-415,1162)),3,3,0⟩
/-- Rotation entry 1636 in the panel certificates modulo 83. -/
def e83_1636 : Entry := ⟨((830,415,-830),(830,166,913),(-415,1162,166)),4,5,0⟩
/-- Rotation entry 1637 in the panel certificates modulo 83. -/
def e83_1637 : Entry := ⟨((-450,975,630),(-495,450,-1050),(1050,630,-225)),0,0,16⟩
/-- Rotation entry 1638 in the panel certificates modulo 83. -/
def e83_1638 : Entry := ⟨((-1050,630,225),(-495,-450,-1050),(450,975,-630)),0,0,18⟩
/-- Rotation entry 1639 in the panel certificates modulo 83. -/
def e83_1639 : Entry := ⟨((-270,1185,270),(-30,270,-1215),(-1215,-270,-30)),0,0,36⟩
/-- Rotation entry 1640 in the panel certificates modulo 83. -/
def e83_1640 : Entry := ⟨((630,810,-705),(510,-945,-630),(945,-30,810)),0,0,44⟩
/-- Rotation entry 1641 in the panel certificates modulo 83. -/
def e83_1641 : Entry := ⟨((990,-270,-705),(570,-495,990),(495,1110,270)),0,0,61⟩
/-- Rotation entry 1642 in the panel certificates modulo 83. -/
def e83_1642 : Entry := ⟨((-570,990,495),(495,-270,1110),(990,705,-270)),0,0,65⟩
/-- Rotation entry 1643 in the panel certificates modulo 83. -/
def e83_1643 : Entry := ⟨((990,570,-495),(705,-990,270),(-270,-495,-1110)),0,0,73⟩
/-- Rotation entry 1644 in the panel certificates modulo 83. -/
def e83_1644 : Entry := ⟨((-270,1110,495),(705,-270,990),(-990,-495,570)),0,0,74⟩
/-- Rotation entry 1645 in the panel certificates modulo 83. -/
def e83_1645 : Entry := ⟨((990,495,570),(-705,270,990),(270,-1110,495)),0,0,77⟩
/-- Rotation entry 1646 in the panel certificates modulo 83. -/
def e83_1646 : Entry := ⟨((-355,1160,280),(760,445,-880),(-920,-80,-835)),2,0,9⟩
/-- Rotation entry 1647 in the panel certificates modulo 83. -/
def e83_1647 : Entry := ⟨((620,-205,1060),(565,-980,-520),(920,740,-395)),2,0,34⟩
/-- Rotation entry 1648 in the panel certificates modulo 83. -/
def e83_1648 : Entry := ⟨((380,875,-800),(-1075,-100,-620),(500,-880,-725)),2,0,45⟩
/-- Rotation entry 1649 in the panel certificates modulo 83. -/
def e83_1649 : Entry := ⟨((-700,1000,-245),(-755,-700,-700),(-700,-245,1000)),4,0,4⟩
/-- Rotation entry 1650 in the panel certificates modulo 83. -/
def e83_1650 : Entry := ⟨((355,1160,-280),(-920,80,-835),(760,-445,-880)),4,0,7⟩
/-- Rotation entry 1651 in the panel certificates modulo 83. -/
def e83_1651 : Entry := ⟨((-340,205,1180),(80,-1220,235),(1195,140,320)),4,0,9⟩
/-- Rotation entry 1652 in the panel certificates modulo 83. -/
def e83_1652 : Entry := ⟨((-880,445,760),(-280,-1160,355),(835,80,920)),4,0,17⟩
/-- Rotation entry 1653 in the panel certificates modulo 83. -/
def e83_1653 : Entry := ⟨((-700,700,-755),(-1000,-245,700),(245,1000,700)),4,0,34⟩
/-- Rotation entry 1654 in the panel certificates modulo 83. -/
def e83_1654 : Entry := ⟨((920,355,760),(80,-1160,445),(-835,280,880)),4,0,42⟩
/-- Rotation entry 1655 in the panel certificates modulo 83. -/
def e83_1655 : Entry := ⟨((445,80,1160),(880,-835,-280),(760,920,-355)),4,0,45⟩
/-- Rotation entry 1656 in the panel certificates modulo 83. -/
def e83_1656 : Entry := ⟨((1160,220,-395),(-380,-115,-1180),(-245,1220,-40)),4,0,49⟩
/-- Rotation entry 1657 in the panel certificates modulo 83. -/
def e83_1657 : Entry := ⟨((-115,1180,-380),(-220,-395,-1160),(1220,40,-245)),4,0,57⟩
/-- Rotation entry 1658 in the panel certificates modulo 83. -/
def e83_1658 : Entry := ⟨((-280,880,835),(-355,760,-920),(-1160,-445,80)),4,0,60⟩
/-- Rotation entry 1659 in the panel certificates modulo 83. -/
def e83_1659 : Entry := ⟨((445,-520,1040),(-1040,320,605),(520,1085,320)),4,0,68⟩
/-- Rotation entry 1660 in the panel certificates modulo 83. -/
def e83_1660 : Entry := ⟨((445,1040,-520),(-1040,605,320),(520,320,1085)),4,0,71⟩
/-- Rotation entry 1661 in the panel certificates modulo 83. -/
def e83_1661 : Entry := ⟨((-40,1180,-395),(245,-380,-1160),(1220,115,220)),4,0,78⟩
/-- Rotation entry 1662 in the panel certificates modulo 83. -/
def e83_1662 : Entry := ⟨((880,-100,875),(725,-620,-800),(500,1075,-380)),4,0,83⟩
/-- Rotation entry 1663 in the panel certificates modulo 83. -/
def e83_1663 : Entry := ⟨((-927,810,186),(-270,-30,-1215),(786,945,-198)),0,3,2⟩
/-- Rotation entry 1664 in the panel certificates modulo 83. -/
def e83_1664 : Entry := ⟨((225,630,1050),(-462,-945,666),(1134,-510,63)),0,3,7⟩
/-- Rotation entry 1665 in the panel certificates modulo 83. -/
def e83_1665 : Entry := ⟨((-126,225,1218),(1050,-630,225),(657,1050,-126)),0,3,17⟩
/-- Rotation entry 1666 in the panel certificates modulo 83. -/
def e83_1666 : Entry := ⟨((-975,630,450),(18,-705,1026),(774,810,543)),0,3,21⟩
/-- Rotation entry 1667 in the panel certificates modulo 83. -/
def e83_1667 : Entry := ⟨((810,705,-630),(738,-990,-159),(591,270,1062)),0,3,42⟩
/-- Rotation entry 1668 in the panel certificates modulo 83. -/
def e83_1668 : Entry := ⟨((81,810,942),(-1242,30,81),(30,-945,810)),0,3,43⟩
/-- Rotation entry 1669 in the panel certificates modulo 83. -/
def e83_1669 : Entry := ⟨((591,-270,1062),(-810,705,630),(738,990,-159)),0,3,49⟩
/-- Rotation entry 1670 in the panel certificates modulo 83. -/
def e83_1670 : Entry := ⟨((630,945,510),(78,-630,1071),(-1071,510,378)),0,3,58⟩
/-- Rotation entry 1671 in the panel certificates modulo 83. -/
def e83_1671 : Entry := ⟨((18,975,-774),(-705,-630,-810),(1026,-450,-543)),0,3,60⟩
/-- Rotation entry 1672 in the panel certificates modulo 83. -/
def e83_1672 : Entry := ⟨((-234,1215,-138),(-1110,-270,-495),(-513,30,1134)),0,3,66⟩
/-- Rotation entry 1673 in the panel certificates modulo 83. -/
def e83_1673 : Entry := ⟨((990,270,705),(753,-270,-954),(54,-1185,378)),0,3,68⟩
/-- Rotation entry 1674 in the panel certificates modulo 83. -/
def e83_1674 : Entry := ⟨((1158,-450,81),(-270,-495,1110),(369,1050,558)),0,3,75⟩
/-- Rotation entry 1675 in the panel certificates modulo 83. -/
def e83_1675 : Entry := ⟨((726,495,882),(990,-570,-495),(207,990,-726)),0,3,78⟩
/-- Rotation entry 1676 in the panel certificates modulo 83. -/
def e83_1676 : Entry := ⟨((1158,450,81),(270,-495,-1110),(-369,1050,-558)),0,3,80⟩
/-- Rotation entry 1677 in the panel certificates modulo 83. -/
def e83_1677 : Entry := ⟨((-270,1158,369),(-495,-450,1050),(1110,81,558)),0,5,17⟩
/-- Rotation entry 1678 in the panel certificates modulo 83. -/
def e83_1678 : Entry := ⟨((630,945,510),(-225,-462,1134),(1050,-666,-63)),0,5,58⟩
/-- Rotation entry 1679 in the panel certificates modulo 83. -/
def e83_1679 : Entry := ⟨((1050,-63,666),(-630,-510,945),(-225,1134,462)),0,5,60⟩
/-- Rotation entry 1680 in the panel certificates modulo 83. -/
def e83_1680 : Entry := ⟨((630,159,1062),(810,738,-591),(-705,990,270)),0,5,75⟩
/-- Rotation entry 1681 in the panel certificates modulo 83. -/
def e83_1681 : Entry := ⟨((-620,472,971),(-920,355,-760),(565,1096,-172)),2,5,49⟩
/-- Rotation entry 1682 in the panel certificates modulo 83. -/
def e83_1682 : Entry := ⟨((-1050,450,495),(-630,-975,-450),(-225,630,-1050)),0,0,9⟩
/-- Rotation entry 1683 in the panel certificates modulo 83. -/
def e83_1683 : Entry := ⟨((-270,270,1185),(-30,-1215,270),(-1215,-30,-270)),0,0,34⟩
/-- Rotation entry 1684 in the panel certificates modulo 83. -/
def e83_1684 : Entry := ⟨((-945,630,-510),(-30,-810,-945),(810,705,-630)),0,0,42⟩
/-- Rotation entry 1685 in the panel certificates modulo 83. -/
def e83_1685 : Entry := ⟨((-630,810,-705),(-510,-945,-630),(-945,-30,810)),0,0,45⟩
/-- Rotation entry 1686 in the panel certificates modulo 83. -/
def e83_1686 : Entry := ⟨((-495,570,-990),(-1110,-495,270),(-270,990,705)),0,0,67⟩
/-- Rotation entry 1687 in the panel certificates modulo 83. -/
def e83_1687 : Entry := ⟨((-570,990,-495),(-990,-705,-270),(495,-270,-1110)),0,0,71⟩
/-- Rotation entry 1688 in the panel certificates modulo 83. -/
def e83_1688 : Entry := ⟨((-705,270,990),(990,495,570),(-270,1110,-495)),0,0,77⟩
/-- Rotation entry 1689 in the panel certificates modulo 83. -/
def e83_1689 : Entry := ⟨((-235,1220,-80),(1180,205,-340),(-320,-140,-1195)),2,0,17⟩
/-- Rotation entry 1690 in the panel certificates modulo 83. -/
def e83_1690 : Entry := ⟨((1220,245,40),(220,-1160,395),(-115,380,1180)),2,0,59⟩
/-- Rotation entry 1691 in the panel certificates modulo 83. -/
def e83_1691 : Entry := ⟨((-875,880,-100),(-800,-725,620),(-380,-500,-1075)),2,0,61⟩
/-- Rotation entry 1692 in the panel certificates modulo 83. -/
def e83_1692 : Entry := ⟨((725,620,-800),(500,-1075,-380),(880,100,875)),2,0,63⟩
/-- Rotation entry 1693 in the panel certificates modulo 83. -/
def e83_1693 : Entry := ⟨((810,945,-30),(81,-30,1242),(942,-810,-81)),0,3,57⟩
/-- Rotation entry 1694 in the panel certificates modulo 83. -/
def e83_1694 : Entry := ⟨((-630,975,-450),(-975,-738,-234),(450,-234,-1137)),0,5,7⟩
/-- Rotation entry 1695 in the panel certificates modulo 83. -/
def e83_1695 : Entry := ⟨((-1050,-63,666),(630,-510,945),(225,1134,462)),0,5,57⟩
/-- Rotation entry 1696 in the panel certificates modulo 83. -/
def e83_1696 : Entry := ⟨((-740,499,-868),(-980,-140,755),(205,1132,476)),2,5,80⟩
/-- Rotation entry 1697 in the panel certificates modulo 83. -/
def e83_1697 : Entry := ⟨((-913,830,166),(-830,-830,-415),(-166,-415,1162)),2,2,0⟩
/-- Rotation entry 1698 in the panel certificates modulo 83. -/
def e83_1698 : Entry := ⟨((-830,830,-415),(-913,-830,166),(-166,415,1162)),4,2,0⟩
/-- Rotation entry 1699 in the panel certificates modulo 83. -/
def e83_1699 : Entry := ⟨((-1050,495,450),(-630,-450,-975),(-225,-1050,630)),0,0,6⟩
/-- Rotation entry 1700 in the panel certificates modulo 83. -/
def e83_1700 : Entry := ⟨((1050,225,630),(450,630,-975),(-495,1050,450)),0,0,13⟩
/-- Rotation entry 1701 in the panel certificates modulo 83. -/
def e83_1701 : Entry := ⟨((450,975,630),(495,450,-1050),(-1050,630,-225)),0,0,17⟩
/-- Rotation entry 1702 in the panel certificates modulo 83. -/
def e83_1702 : Entry := ⟨((450,1050,-495),(630,225,1050),(-975,630,450)),0,0,21⟩
/-- Rotation entry 1703 in the panel certificates modulo 83. -/
def e83_1703 : Entry := ⟨((-705,270,-990),(-990,-495,570),(-270,1110,495)),0,0,74⟩
/-- Rotation entry 1704 in the panel certificates modulo 83. -/
def e83_1704 : Entry := ⟨((700,-245,1000),(755,-700,-700),(700,1000,-245)),1,0,1⟩
/-- Rotation entry 1705 in the panel certificates modulo 83. -/
def e83_1705 : Entry := ⟨((520,565,-980),(-395,-920,-740),(-1060,620,-205)),1,0,2⟩
/-- Rotation entry 1706 in the panel certificates modulo 83. -/
def e83_1706 : Entry := ⟨((880,640,-605),(880,-605,640),(-35,880,880)),1,0,4⟩
/-- Rotation entry 1707 in the panel certificates modulo 83. -/
def e83_1707 : Entry := ⟨((640,1045,220),(220,-380,1165),(1045,-560,-380)),1,0,7⟩
/-- Rotation entry 1708 in the panel certificates modulo 83. -/
def e83_1708 : Entry := ⟨((-355,1160,-280),(920,80,-835),(-760,-445,-880)),1,0,10⟩
/-- Rotation entry 1709 in the panel certificates modulo 83. -/
def e83_1709 : Entry := ⟨((-620,100,1075),(-725,880,-500),(800,875,380)),1,0,59⟩
/-- Rotation entry 1710 in the panel certificates modulo 83. -/
def e83_1710 : Entry := ⟨((1040,320,605),(520,-1085,-320),(-445,-520,1040)),1,0,61⟩
/-- Rotation entry 1711 in the panel certificates modulo 83. -/
def e83_1711 : Entry := ⟨((-220,1220,-115),(-395,40,1180),(-1160,-245,-380)),1,0,63⟩
/-- Rotation entry 1712 in the panel certificates modulo 83. -/
def e83_1712 : Entry := ⟨((-280,980,-715),(-140,-755,-980),(1205,140,-280)),1,0,68⟩
/-- Rotation entry 1713 in the panel certificates modulo 83. -/
def e83_1713 : Entry := ⟨((-320,520,-1085),(-1040,445,520),(605,1040,320)),1,0,73⟩
/-- Rotation entry 1714 in the panel certificates modulo 83. -/
def e83_1714 : Entry := ⟨((40,1180,-395),(-245,-380,-1160),(-1220,115,220)),1,0,75⟩
/-- Rotation entry 1715 in the panel certificates modulo 83. -/
def e83_1715 : Entry := ⟨((-1075,380,500),(-620,-800,-725),(-100,875,-880)),1,0,80⟩
/-- Rotation entry 1716 in the panel certificates modulo 83. -/
def e83_1716 : Entry := ⟨((-880,-100,875),(-725,-620,-800),(-500,1075,-380)),1,0,82⟩
/-- Rotation entry 1717 in the panel certificates modulo 83. -/
def e83_1717 : Entry := ⟨((395,920,-740),(1060,-620,-205),(520,565,980)),2,0,1⟩
/-- Rotation entry 1718 in the panel certificates modulo 83. -/
def e83_1718 : Entry := ⟨((-1180,395,40),(-380,-1160,245),(115,220,1220)),2,0,68⟩
/-- Rotation entry 1719 in the panel certificates modulo 83. -/
def e83_1719 : Entry := ⟨((-1220,115,-220),(-245,-380,1160),(40,1180,395)),2,0,73⟩
/-- Rotation entry 1720 in the panel certificates modulo 83. -/
def e83_1720 : Entry := ⟨((-980,-140,755),(-715,-280,-980),(-280,1205,-140)),2,0,80⟩
/-- Rotation entry 1721 in the panel certificates modulo 83. -/
def e83_1721 : Entry := ⟨((-395,920,-740),(-1060,-620,-205),(-520,565,980)),3,0,4⟩
/-- Rotation entry 1722 in the panel certificates modulo 83. -/
def e83_1722 : Entry := ⟨((205,740,-980),(1060,395,520),(-620,920,565)),3,0,7⟩
/-- Rotation entry 1723 in the panel certificates modulo 83. -/
def e83_1723 : Entry := ⟨((-140,1220,205),(-1195,-80,-340),(-320,-235,1180)),3,0,57⟩
/-- Rotation entry 1724 in the panel certificates modulo 83. -/
def e83_1724 : Entry := ⟨((-1220,245,40),(-220,-1160,395),(115,380,1180)),3,0,58⟩
/-- Rotation entry 1725 in the panel certificates modulo 83. -/
def e83_1725 : Entry := ⟨((1180,395,40),(380,-1160,245),(-115,220,1220)),3,0,61⟩
/-- Rotation entry 1726 in the panel certificates modulo 83. -/
def e83_1726 : Entry := ⟨((-755,980,-140),(-140,-280,-1205),(-980,-715,280)),3,0,63⟩
/-- Rotation entry 1727 in the panel certificates modulo 83. -/
def e83_1727 : Entry := ⟨((875,880,-100),(800,-725,620),(380,-500,-1075)),3,0,68⟩
/-- Rotation entry 1728 in the panel certificates modulo 83. -/
def e83_1728 : Entry := ⟨((980,-140,755),(715,-280,-980),(280,1205,-140)),3,0,73⟩
/-- Rotation entry 1729 in the panel certificates modulo 83. -/
def e83_1729 : Entry := ⟨((1220,115,-220),(245,-380,1160),(-40,1180,395)),3,0,80⟩
/-- Rotation entry 1730 in the panel certificates modulo 83. -/
def e83_1730 : Entry := ⟨((-880,640,-605),(-880,-605,640),(35,880,880)),4,0,1⟩
/-- Rotation entry 1731 in the panel certificates modulo 83. -/
def e83_1731 : Entry := ⟨((-520,565,-980),(395,-920,-740),(1060,620,-205)),4,0,3⟩
/-- Rotation entry 1732 in the panel certificates modulo 83. -/
def e83_1732 : Entry := ⟨((-640,1045,220),(-220,-380,1165),(-1045,-560,-380)),4,0,10⟩
/-- Rotation entry 1733 in the panel certificates modulo 83. -/
def e83_1733 : Entry := ⟨((620,100,1075),(725,880,-500),(-800,875,380)),4,0,58⟩
/-- Rotation entry 1734 in the panel certificates modulo 83. -/
def e83_1734 : Entry := ⟨((-1195,340,-80),(140,205,-1220),(320,1180,235)),4,0,59⟩
/-- Rotation entry 1735 in the panel certificates modulo 83. -/
def e83_1735 : Entry := ⟨((280,980,-715),(140,-755,-980),(-1205,140,-280)),4,0,61⟩
/-- Rotation entry 1736 in the panel certificates modulo 83. -/
def e83_1736 : Entry := ⟨((-320,605,1040),(-1085,320,-520),(-520,-1040,445)),4,0,63⟩
/-- Rotation entry 1737 in the panel certificates modulo 83. -/
def e83_1737 : Entry := ⟨((1075,380,500),(620,-800,-725),(100,875,-880)),4,0,73⟩
/-- Rotation entry 1738 in the panel certificates modulo 83. -/
def e83_1738 : Entry := ⟨((320,520,-1085),(1040,445,520),(-605,1040,320)),4,0,80⟩
/-- Rotation entry 1739 in the panel certificates modulo 83. -/
def e83_1739 : Entry := ⟨((-755,980,140),(-980,-715,-280),(-140,-280,1205)),4,0,82⟩
/-- Rotation entry 1740 in the panel certificates modulo 83. -/
def e83_1740 : Entry := ⟨((-378,705,-954),(-1185,-270,270),(-54,990,753)),0,2,2⟩
/-- Rotation entry 1741 in the panel certificates modulo 83. -/
def e83_1741 : Entry := ⟨((927,810,186),(270,-30,-1215),(-786,945,-198)),0,2,3⟩
/-- Rotation entry 1742 in the panel certificates modulo 83. -/
def e83_1742 : Entry := ⟨((-225,630,1050),(462,-945,666),(-1134,-510,63)),0,2,10⟩
/-- Rotation entry 1743 in the panel certificates modulo 83. -/
def e83_1743 : Entry := ⟨((-18,975,-774),(705,-630,-810),(-1026,-450,-543)),0,2,57⟩
/-- Rotation entry 1744 in the panel certificates modulo 83. -/
def e83_1744 : Entry := ⟨((-630,945,510),(-78,-630,1071),(1071,510,378)),0,2,59⟩
/-- Rotation entry 1745 in the panel certificates modulo 83. -/
def e83_1745 : Entry := ⟨((-726,495,882),(-990,-570,-495),(207,-990,726)),0,2,75⟩
/-- Rotation entry 1746 in the panel certificates modulo 83. -/
def e83_1746 : Entry := ⟨((1158,450,-81),(369,-1050,-558),(270,-495,1110)),0,2,78⟩
/-- Rotation entry 1747 in the panel certificates modulo 83. -/
def e83_1747 : Entry := ⟨((-469,980,-608),(-1108,-565,-56),(320,-520,-1085)),2,3,75⟩
/-- Rotation entry 1748 in the panel certificates modulo 83. -/
def e83_1748 : Entry := ⟨((-725,620,-800),(404,-725,-928),(928,800,-221)),3,2,66⟩
/-- Rotation entry 1749 in the panel certificates modulo 83. -/
def e83_1749 : Entry := ⟨((-208,1060,619),(-445,520,-1040),(-1144,-395,292)),4,3,68⟩
/-- Rotation entry 1750 in the panel certificates modulo 83. -/
def e83_1750 : Entry := ⟨((-30,810,945),(-810,705,-630),(945,630,-510)),0,0,47⟩
/-- Rotation entry 1751 in the panel certificates modulo 83. -/
def e83_1751 : Entry := ⟨((270,1110,-495),(-705,-270,-990),(-990,495,570)),0,0,76⟩
/-- Rotation entry 1752 in the panel certificates modulo 83. -/
def e83_1752 : Entry := ⟨((-830,166,913),(-415,-1162,-166),(-830,415,-830)),1,5,0⟩
/-- Rotation entry 1753 in the panel certificates modulo 83. -/
def e83_1753 : Entry := ⟨((630,1050,225),(450,-495,1050),(975,-450,-630)),0,0,23⟩
/-- Rotation entry 1754 in the panel certificates modulo 83. -/
def e83_1754 : Entry := ⟨((945,666,-462),(510,63,1134),(-630,1050,225)),0,5,26⟩
/-- Rotation entry 1755 in the panel certificates modulo 83. -/
def e83_1755 : Entry := ⟨((-630,1050,225),(-450,-495,1050),(-975,-450,-630)),0,0,26⟩
/-- Rotation entry 1756 in the panel certificates modulo 83. -/
def e83_1756 : Entry := ⟨((245,1160,-380),(1220,-220,115),(40,-395,-1180)),2,0,74⟩
/-- Rotation entry 1757 in the panel certificates modulo 83. -/
def e83_1757 : Entry := ⟨((-810,591,738),(-705,270,-990),(630,1062,-159)),0,5,74⟩
/-- Rotation entry 1758 in the panel certificates modulo 83. -/
def e83_1758 : Entry := ⟨((-640,44,1067),(-605,-1040,-320),(-880,683,-556)),1,5,73⟩
/-- Rotation entry 1759 in the panel certificates modulo 83. -/
def e83_1759 : Entry := ⟨((-630,450,975),(225,-1050,630),(1050,495,450)),0,0,11⟩
/-- Rotation entry 1760 in the panel certificates modulo 83. -/
def e83_1760 : Entry := ⟨((-1050,225,630),(-495,-1050,-450),(450,-630,975)),0,0,20⟩
/-- Rotation entry 1761 in the panel certificates modulo 83. -/
def e83_1761 : Entry := ⟨((270,-270,1185),(1215,30,-270),(30,1215,270)),0,0,33⟩
/-- Rotation entry 1762 in the panel certificates modulo 83. -/
def e83_1762 : Entry := ⟨((-1110,495,-270),(-270,-990,-705),(-495,-570,990)),0,0,62⟩
/-- Rotation entry 1763 in the panel certificates modulo 83. -/
def e83_1763 : Entry := ⟨((-495,990,570),(1110,270,495),(270,705,-990)),0,0,66⟩
/-- Rotation entry 1764 in the panel certificates modulo 83. -/
def e83_1764 : Entry := ⟨((270,990,-705),(1110,-495,-270),(495,570,990)),0,0,81⟩
/-- Rotation entry 1765 in the panel certificates modulo 83. -/
def e83_1765 : Entry := ⟨((-1110,-270,495),(-270,-705,-990),(-495,990,-570)),0,0,83⟩
/-- Rotation entry 1766 in the panel certificates modulo 83. -/
def e83_1766 : Entry := ⟨((-495,570,990),(1110,495,270),(270,-990,705)),0,0,84⟩
/-- Rotation entry 1767 in the panel certificates modulo 83. -/
def e83_1767 : Entry := ⟨((-880,-605,640),(-880,640,-605),(35,880,880)),4,0,1⟩
/-- Rotation entry 1768 in the panel certificates modulo 83. -/
def e83_1768 : Entry := ⟨((140,-320,1195),(205,-1180,-340),(-1220,-235,80)),4,0,24⟩
/-- Rotation entry 1769 in the panel certificates modulo 83. -/
def e83_1769 : Entry := ⟨((560,1045,-380),(380,220,1165),(-1045,640,220)),4,0,28⟩
/-- Rotation entry 1770 in the panel certificates modulo 83. -/
def e83_1770 : Entry := ⟨((-245,-40,1220),(1160,-395,220),(380,1180,115)),4,0,46⟩
/-- Rotation entry 1771 in the panel certificates modulo 83. -/
def e83_1771 : Entry := ⟨((-1205,140,-280),(280,980,-715),(-140,755,980)),4,0,61⟩
/-- Rotation entry 1772 in the panel certificates modulo 83. -/
def e83_1772 : Entry := ⟨((-1040,320,605),(445,-520,1040),(-520,-1085,-320)),4,0,68⟩
/-- Rotation entry 1773 in the panel certificates modulo 83. -/
def e83_1773 : Entry := ⟨((-1205,-280,140),(280,-715,980),(-140,980,755)),4,0,70⟩
/-- Rotation entry 1774 in the panel certificates modulo 83. -/
def e83_1774 : Entry := ⟨((630,-78,1071),(-945,-630,510),(-510,1071,378)),0,5,47⟩
/-- Rotation entry 1775 in the panel certificates modulo 83. -/
def e83_1775 : Entry := ⟨((-495,-726,882),(-990,-207,-726),(-570,990,495)),0,5,65⟩
/-- Rotation entry 1776 in the panel certificates modulo 83. -/
def e83_1776 : Entry := ⟨((-1215,138,234),(-30,-1134,513),(-270,-495,-1110)),0,5,73⟩
/-- Rotation entry 1777 in the panel certificates modulo 83. -/
def e83_1777 : Entry := ⟨((-705,-270,990),(630,-1062,159),(-810,-591,-738)),0,5,79⟩
/-- Rotation entry 1778 in the panel certificates modulo 83. -/
def e83_1778 : Entry := ⟨((640,44,1067),(605,-1040,-320),(880,683,-556)),4,5,80⟩
/-- Rotation entry 1779 in the panel certificates modulo 83. -/
def e83_1779 : Entry := ⟨((-1050,495,-450),(-225,-1050,-630),(630,450,-975)),0,0,5⟩
/-- Rotation entry 1780 in the panel certificates modulo 83. -/
def e83_1780 : Entry := ⟨((810,591,738),(705,270,-990),(-630,1062,-159)),0,5,79⟩
/-- Rotation entry 1781 in the panel certificates modulo 83. -/
def e83_1781 : Entry := ⟨((-630,-510,945),(810,-945,30),(705,630,810)),0,0,60⟩
/-- Rotation entry 1782 in the panel certificates modulo 83. -/
def e83_1782 : Entry := ⟨((-990,-270,-705),(-570,-495,990),(-495,1110,270)),0,0,68⟩
/-- Rotation entry 1783 in the panel certificates modulo 83. -/
def e83_1783 : Entry := ⟨((-990,495,570),(705,270,990),(-270,-1110,495)),0,0,76⟩
/-- Rotation entry 1784 in the panel certificates modulo 83. -/
def e83_1784 : Entry := ⟨((-270,495,1110),(705,990,-270),(-990,570,-495)),0,0,80⟩
/-- Rotation entry 1785 in the panel certificates modulo 83. -/
def e83_1785 : Entry := ⟨((140,1195,320),(-205,340,-1180),(1220,-80,-235)),3,0,28⟩
/-- Rotation entry 1786 in the panel certificates modulo 83. -/
def e83_1786 : Entry := ⟨((-800,620,-725),(-875,-100,880),(380,1075,500)),3,0,70⟩
/-- Rotation entry 1787 in the panel certificates modulo 83. -/
def e83_1787 : Entry := ⟨((-245,1160,-380),(-1220,-220,115),(-40,-395,-1180)),3,0,79⟩
/-- Rotation entry 1788 in the panel certificates modulo 83. -/
def e83_1788 : Entry := ⟨((-920,80,-835),(-355,-1160,280),(-760,445,880)),4,0,7⟩
/-- Rotation entry 1789 in the panel certificates modulo 83. -/
def e83_1789 : Entry := ⟨((630,975,-450),(450,234,1137),(-975,738,234)),0,5,10⟩
/-- Rotation entry 1790 in the panel certificates modulo 83. -/
def e83_1790 : Entry := ⟨((225,-462,1134),(1050,666,63),(-630,945,510)),0,5,59⟩
/-- Rotation entry 1791 in the panel certificates modulo 83. -/
def e83_1791 : Entry := ⟨((-495,882,726),(990,726,-207),(570,-495,990)),0,5,61⟩
/-- Rotation entry 1792 in the panel certificates modulo 83. -/
def e83_1792 : Entry := ⟨((495,990,570),(450,402,-1089),(-1050,639,-198)),0,5,63⟩
/-- Rotation entry 1793 in the panel certificates modulo 83. -/
def e83_1793 : Entry := ⟨((-220,-380,1165),(640,-1045,-220),(1045,560,380)),4,0,10⟩
/-- Rotation entry 1794 in the panel certificates modulo 83. -/
def e83_1794 : Entry := ⟨((-605,1040,320),(1040,445,520),(320,520,-1085)),4,0,80⟩
/-- Rotation entry 1795 in the panel certificates modulo 83. -/
def e83_1795 : Entry := ⟨((-945,666,-462),(-510,63,1134),(630,1050,225)),0,5,23⟩
/-- Rotation entry 1796 in the panel certificates modulo 83. -/
def e83_1796 : Entry := ⟨((450,-495,1050),(630,1050,225),(-975,450,630)),0,0,23⟩
/-- Rotation entry 1797 in the panel certificates modulo 83. -/
def e83_1797 : Entry := ⟨((-495,-990,570),(-1110,270,-495),(-270,705,990)),0,0,82⟩
/-- Rotation entry 1798 in the panel certificates modulo 83. -/
def e83_1798 : Entry := ⟨((380,1165,220),(560,-380,1045),(1045,-220,-640)),4,0,26⟩
/-- Rotation entry 1799 in the panel certificates modulo 83. -/
def e83_1799 : Entry := ⟨((270,-705,990),(1110,-270,-495),(495,990,570)),0,0,63⟩
/-- Rotation entry 1800 in the panel certificates modulo 83. -/
def e83_1800 : Entry := ⟨((-1040,605,320),(445,1040,-520),(-520,-320,-1085)),4,0,71⟩
/-- Rotation entry 1801 in the panel certificates modulo 83. -/
def e83_1801 : Entry := ⟨((-605,320,1040),(1040,520,445),(320,-1085,520)),4,0,74⟩
/-- Rotation entry 1802 in the panel certificates modulo 83. -/
def e83_1802 : Entry := ⟨((1050,450,495),(630,-975,-450),(225,630,-1050)),0,0,8⟩
/-- Rotation entry 1803 in the panel certificates modulo 83. -/
def e83_1803 : Entry := ⟨((700,1000,-245),(755,-700,-700),(700,-245,1000)),1,0,1⟩
/-- Rotation entry 1804 in the panel certificates modulo 83. -/
def e83_1804 : Entry := ⟨((115,1180,-380),(220,-395,-1160),(-1220,40,-245)),1,0,60⟩
/-- Rotation entry 1805 in the panel certificates modulo 83. -/
def e83_1805 : Entry := ⟨((140,1220,205),(1195,-80,-340),(320,-235,1180)),2,0,60⟩
/-- Rotation entry 1806 in the panel certificates modulo 83. -/
def e83_1806 : Entry := ⟨((-725,620,-800),(-500,-1075,-380),(-880,100,875)),3,0,66⟩
/-- Rotation entry 1807 in the panel certificates modulo 83. -/
def e83_1807 : Entry := ⟨((-700,-245,1000),(-755,-700,-700),(-700,1000,-245)),4,0,4⟩
/-- Rotation entry 1808 in the panel certificates modulo 83. -/
def e83_1808 : Entry := ⟨((220,1220,-115),(395,40,1180),(1160,-245,-380)),4,0,66⟩
/-- Rotation entry 1809 in the panel certificates modulo 83. -/
def e83_1809 : Entry := ⟨((-1040,320,605),(-520,-1085,-320),(445,-520,1040)),4,0,68⟩
/-- Rotation entry 1810 in the panel certificates modulo 83. -/
def e83_1810 : Entry := ⟨((-810,945,-30),(-81,-30,1242),(-942,-810,-81)),0,2,60⟩
/-- Rotation entry 1811 in the panel certificates modulo 83. -/
def e83_1811 : Entry := ⟨((234,1215,-138),(1110,-270,-495),(513,30,1134)),0,2,63⟩
/-- Rotation entry 1812 in the panel certificates modulo 83. -/
def e83_1812 : Entry := ⟨((-1158,450,-81),(-369,-1050,-558),(-270,-495,1110)),0,3,75⟩
/-- Rotation entry 1813 in the panel certificates modulo 83. -/
def e83_1813 : Entry := ⟨((208,1060,619),(445,520,-1040),(1144,-395,292)),1,2,61⟩
/-- Rotation entry 1814 in the panel certificates modulo 83. -/
def e83_1814 : Entry := ⟨((725,620,-800),(-404,-725,-928),(-928,800,-221)),2,3,63⟩
/-- Rotation entry 1815 in the panel certificates modulo 83. -/
def e83_1815 : Entry := ⟨((469,980,-608),(1108,-565,-56),(-320,-520,-1085)),3,2,78⟩
/-- Rotation entry 1816 in the panel certificates modulo 83. -/
def e83_1816 : Entry := ⟨((-990,570,-495),(-705,-990,270),(270,-495,-1110)),0,0,80⟩
/-- Rotation entry 1817 in the panel certificates modulo 83. -/
def e83_1817 : Entry := ⟨((235,1220,-80),(-1180,205,-340),(320,-140,-1195)),3,0,16⟩
/-- Rotation entry 1818 in the panel certificates modulo 83. -/
def e83_1818 : Entry := ⟨((-990,270,705),(-753,-270,-954),(-54,-1185,378)),0,2,61⟩
/-- Rotation entry 1819 in the panel certificates modulo 83. -/
def e83_1819 : Entry := ⟨((-1158,450,81),(-270,-495,-1110),(369,1050,-558)),0,2,73⟩
/-- Rotation entry 1820 in the panel certificates modulo 83. -/
def e83_1820 : Entry := ⟨((-630,945,510),(225,-462,1134),(-1050,-666,-63)),0,5,59⟩
/-- Rotation entry 1821 in the panel certificates modulo 83. -/
def e83_1821 : Entry := ⟨((740,499,-868),(980,-140,755),(-205,1132,476)),3,5,73⟩
/-- Rotation entry 1822 in the panel certificates modulo 83. -/
def e83_1822 : Entry := ⟨((340,205,1180),(-80,-1220,235),(-1195,140,320)),1,0,8⟩
/-- Rotation entry 1823 in the panel certificates modulo 83. -/
def e83_1823 : Entry := ⟨((880,445,760),(280,-1160,355),(-835,80,920)),1,0,16⟩
/-- Rotation entry 1824 in the panel certificates modulo 83. -/
def e83_1824 : Entry := ⟨((700,700,-755),(1000,-245,700),(-245,1000,700)),1,0,31⟩
/-- Rotation entry 1825 in the panel certificates modulo 83. -/
def e83_1825 : Entry := ⟨((-445,80,1160),(-880,-835,-280),(-760,920,-355)),1,0,44⟩
/-- Rotation entry 1826 in the panel certificates modulo 83. -/
def e83_1826 : Entry := ⟨((-920,355,760),(-80,-1160,445),(835,280,880)),1,0,47⟩
/-- Rotation entry 1827 in the panel certificates modulo 83. -/
def e83_1827 : Entry := ⟨((-1160,220,-395),(380,-115,-1180),(245,1220,-40)),1,0,56⟩
/-- Rotation entry 1828 in the panel certificates modulo 83. -/
def e83_1828 : Entry := ⟨((280,880,835),(355,760,-920),(1160,-445,80)),1,0,57⟩
/-- Rotation entry 1829 in the panel certificates modulo 83. -/
def e83_1829 : Entry := ⟨((-445,-520,1040),(1040,320,605),(-520,1085,320)),1,0,61⟩
/-- Rotation entry 1830 in the panel certificates modulo 83. -/
def e83_1830 : Entry := ⟨((-445,1040,-520),(1040,605,320),(-520,320,1085)),1,0,70⟩
/-- Rotation entry 1831 in the panel certificates modulo 83. -/
def e83_1831 : Entry := ⟨((355,1160,280),(-760,445,-880),(920,-80,-835)),3,0,8⟩
/-- Rotation entry 1832 in the panel certificates modulo 83. -/
def e83_1832 : Entry := ⟨((-620,-205,1060),(-565,-980,-520),(-920,740,-395)),3,0,31⟩
/-- Rotation entry 1833 in the panel certificates modulo 83. -/
def e83_1833 : Entry := ⟨((-380,875,-800),(1075,-100,-620),(-500,-880,-725)),3,0,44⟩
/-- Rotation entry 1834 in the panel certificates modulo 83. -/
def e83_1834 : Entry := ⟨((126,225,1218),(-1050,-630,225),(-657,1050,-126)),0,2,16⟩
/-- Rotation entry 1835 in the panel certificates modulo 83. -/
def e83_1835 : Entry := ⟨((975,630,450),(-18,-705,1026),(-774,810,543)),0,2,28⟩
/-- Rotation entry 1836 in the panel certificates modulo 83. -/
def e83_1836 : Entry := ⟨((-81,810,942),(1242,30,81),(-30,-945,810)),0,2,46⟩
/-- Rotation entry 1837 in the panel certificates modulo 83. -/
def e83_1837 : Entry := ⟨((-810,705,-630),(-738,-990,-159),(-591,270,1062)),0,2,47⟩
/-- Rotation entry 1838 in the panel certificates modulo 83. -/
def e83_1838 : Entry := ⟨((-591,-270,1062),(810,705,630),(-738,990,-159)),0,2,56⟩
/-- Rotation entry 1839 in the panel certificates modulo 83. -/
def e83_1839 : Entry := ⟨((-1158,-450,81),(270,-495,1110),(-369,1050,558)),0,2,78⟩
/-- Rotation entry 1840 in the panel certificates modulo 83. -/
def e83_1840 : Entry := ⟨((270,1158,369),(495,-450,1050),(-1110,81,558)),0,5,16⟩
/-- Rotation entry 1841 in the panel certificates modulo 83. -/
def e83_1841 : Entry := ⟨((620,472,971),(920,355,-760),(-565,1096,-172)),3,5,56⟩
/-- Rotation entry 1842 in the panel certificates modulo 83. -/
def e83_1842 : Entry := ⟨((1050,630,225),(450,-975,630),(-495,450,1050)),0,0,15⟩
/-- Rotation entry 1843 in the panel certificates modulo 83. -/
def e83_1843 : Entry := ⟨((-945,-510,630),(-30,-945,-810),(810,-630,705)),0,0,52⟩
/-- Rotation entry 1844 in the panel certificates modulo 83. -/
def e83_1844 : Entry := ⟨((-705,990,270),(990,570,495),(-270,-495,1110)),0,0,75⟩
/-- Rotation entry 1845 in the panel certificates modulo 83. -/
def e83_1845 : Entry := ⟨((-945,-630,510),(510,-1071,-378),(630,-78,1071)),0,5,47⟩
/-- Rotation entry 1846 in the panel certificates modulo 83. -/
def e83_1846 : Entry := ⟨((-920,80,-835),(355,1160,-280),(-760,445,880)),4,0,7⟩
/-- Rotation entry 1847 in the panel certificates modulo 83. -/
def e83_1847 : Entry := ⟨((-830,913,166),(-415,-166,-1162),(-830,-830,415)),1,6,0⟩
/-- Rotation entry 1848 in the panel certificates modulo 83. -/
def e83_1848 : Entry := ⟨((-1050,-450,495),(-225,-630,-1050),(630,-975,450)),0,0,7⟩
/-- Rotation entry 1849 in the panel certificates modulo 83. -/
def e83_1849 : Entry := ⟨((560,-380,1045),(380,1165,220),(-1045,220,640)),4,0,26⟩
/-- Rotation entry 1850 in the panel certificates modulo 83. -/
def e83_1850 : Entry := ⟨((-705,990,-270),(630,159,-1062),(-810,-738,-591)),0,6,73⟩
/-- Rotation entry 1851 in the panel certificates modulo 83. -/
def e83_1851 : Entry := ⟨((-395,-520,1060),(740,-980,-205),(-920,-565,-620)),3,0,24⟩
/-- Rotation entry 1852 in the panel certificates modulo 83. -/
def e83_1852 : Entry := ⟨((-445,880,-760),(-80,-835,-920),(-1160,-280,355)),3,0,26⟩
/-- Rotation entry 1853 in the panel certificates modulo 83. -/
def e83_1853 : Entry := ⟨((-115,220,1220),(-1180,-395,-40),(380,-1160,245)),3,0,61⟩
/-- Rotation entry 1854 in the panel certificates modulo 83. -/
def e83_1854 : Entry := ⟨((-800,725,-620),(380,-500,-1075),(875,880,-100)),3,0,68⟩
/-- Rotation entry 1855 in the panel certificates modulo 83. -/
def e83_1855 : Entry := ⟨((-1220,-220,115),(-245,1160,-380),(40,395,1180)),3,0,79⟩
/-- Rotation entry 1856 in the panel certificates modulo 83. -/
def e83_1856 : Entry := ⟨((140,1195,-320),(205,-340,-1180),(-1220,80,-235)),4,0,27⟩
/-- Rotation entry 1857 in the panel certificates modulo 83. -/
def e83_1857 : Entry := ⟨((-1195,-80,340),(140,-1220,205),(320,235,1180)),4,0,39⟩
/-- Rotation entry 1858 in the panel certificates modulo 83. -/
def e83_1858 : Entry := ⟨((-1215,186,-198),(30,-810,-945),(270,927,-786)),0,6,47⟩
/-- Rotation entry 1859 in the panel certificates modulo 83. -/
def e83_1859 : Entry := ⟨((-1215,234,138),(-30,513,-1134),(-270,-1110,-495)),0,6,79⟩
/-- Rotation entry 1860 in the panel certificates modulo 83. -/
def e83_1860 : Entry := ⟨((495,570,990),(450,-1089,402),(-1050,-198,639)),0,6,81⟩
/-- Rotation entry 1861 in the panel certificates modulo 83. -/
def e83_1861 : Entry := ⟨((-996,0,747),(-747,0,-996),(0,-1245,0)),0,2,0⟩
/-- Rotation entry 1862 in the panel certificates modulo 83. -/
def e83_1862 : Entry := ⟨((-140,320,1195),(205,-1180,340),(-1220,-235,-80)),3,0,23⟩
/-- Rotation entry 1863 in the panel certificates modulo 83. -/
def e83_1863 : Entry := ⟨((630,1050,225),(945,-666,462),(-510,63,1134)),0,5,23⟩
/-- Rotation entry 1864 in the panel certificates modulo 83. -/
def e83_1864 : Entry := ⟨((1162,-415,166),(415,830,-830),(166,830,913)),3,2,0⟩
/-- Rotation entry 1865 in the panel certificates modulo 83. -/
def e83_1865 : Entry := ⟨((-630,-975,-450),(-1050,450,495),(225,-630,1050)),0,0,9⟩
/-- Rotation entry 1866 in the panel certificates modulo 83. -/
def e83_1866 : Entry := ⟨((630,225,1050),(450,1050,-495),(975,-630,-450)),0,0,21⟩
/-- Rotation entry 1867 in the panel certificates modulo 83. -/
def e83_1867 : Entry := ⟨((-270,-270,1185),(-1215,30,-270),(30,-1215,-270)),0,0,32⟩
/-- Rotation entry 1868 in the panel certificates modulo 83. -/
def e83_1868 : Entry := ⟨((1215,30,-270),(270,-270,1185),(-30,-1215,-270)),0,0,33⟩
/-- Rotation entry 1869 in the panel certificates modulo 83. -/
def e83_1869 : Entry := ⟨((810,-705,-630),(-30,810,-945),(945,630,510)),0,0,49⟩
/-- Rotation entry 1870 in the panel certificates modulo 83. -/
def e83_1870 : Entry := ⟨((1110,-495,270),(495,570,-990),(-270,-990,-705)),0,0,62⟩
/-- Rotation entry 1871 in the panel certificates modulo 83. -/
def e83_1871 : Entry := ⟨((-495,-270,1110),(570,990,495),(990,-705,270)),0,0,64⟩
/-- Rotation entry 1872 in the panel certificates modulo 83. -/
def e83_1872 : Entry := ⟨((495,-270,1110),(-570,990,495),(-990,-705,270)),0,0,65⟩
/-- Rotation entry 1873 in the panel certificates modulo 83. -/
def e83_1873 : Entry := ⟨((-570,-495,990),(-990,-270,-705),(495,-1110,-270)),0,0,68⟩
/-- Rotation entry 1874 in the panel certificates modulo 83. -/
def e83_1874 : Entry := ⟨((705,-990,270),(990,570,-495),(270,495,1110)),0,0,73⟩
/-- Rotation entry 1875 in the panel certificates modulo 83. -/
def e83_1875 : Entry := ⟨((990,-495,570),(705,270,-990),(-270,-1110,-495)),0,0,79⟩
/-- Rotation entry 1876 in the panel certificates modulo 83. -/
def e83_1876 : Entry := ⟨((-640,-1045,220),(-1045,560,-380),(220,-380,-1165)),2,0,8⟩
/-- Rotation entry 1877 in the panel certificates modulo 83. -/
def e83_1877 : Entry := ⟨((1165,-380,-220),(380,560,1045),(-220,-1045,640)),2,0,16⟩
/-- Rotation entry 1878 in the panel certificates modulo 83. -/
def e83_1878 : Entry := ⟨((1180,205,-340),(-235,1220,-80),(320,140,1195)),2,0,17⟩
/-- Rotation entry 1879 in the panel certificates modulo 83. -/
def e83_1879 : Entry := ⟨((-205,-1180,340),(140,320,1195),(-1220,235,80)),2,0,26⟩
/-- Rotation entry 1880 in the panel certificates modulo 83. -/
def e83_1880 : Entry := ⟨((980,-520,565),(740,395,-920),(-205,-1060,-620)),2,0,35⟩
/-- Rotation entry 1881 in the panel certificates modulo 83. -/
def e83_1881 : Entry := ⟨((100,-620,-1075),(-880,725,-500),(-875,-800,380)),2,0,56⟩
/-- Rotation entry 1882 in the panel certificates modulo 83. -/
def e83_1882 : Entry := ⟨((-280,-835,880),(-1160,-80,-445),(355,-920,-760)),2,0,58⟩
/-- Rotation entry 1883 in the panel certificates modulo 83. -/
def e83_1883 : Entry := ⟨((500,-1075,-380),(725,620,-800),(-880,-100,-875)),2,0,63⟩
/-- Rotation entry 1884 in the panel certificates modulo 83. -/
def e83_1884 : Entry := ⟨((875,-100,880),(800,620,-725),(380,-1075,-500)),2,0,71⟩
/-- Rotation entry 1885 in the panel certificates modulo 83. -/
def e83_1885 : Entry := ⟨((1185,270,-270),(-378,705,-954),(54,-990,-753)),0,2,2⟩
/-- Rotation entry 1886 in the panel certificates modulo 83. -/
def e83_1886 : Entry := ⟨((462,-945,666),(-225,630,1050),(1134,510,-63)),0,2,10⟩
/-- Rotation entry 1887 in the panel certificates modulo 83. -/
def e83_1887 : Entry := ⟨((18,-705,-1026),(-774,-810,543),(975,-630,450)),0,2,22⟩
/-- Rotation entry 1888 in the panel certificates modulo 83. -/
def e83_1888 : Entry := ⟨((1242,30,81),(-81,810,942),(30,945,-810)),0,2,46⟩
/-- Rotation entry 1889 in the panel certificates modulo 83. -/
def e83_1889 : Entry := ⟨((510,-630,-945),(-1134,-225,-462),(-63,-1050,666)),0,2,50⟩
/-- Rotation entry 1890 in the panel certificates modulo 83. -/
def e83_1890 : Entry := ⟨((-78,-630,1071),(-630,945,510),(-1071,-510,-378)),0,2,59⟩
/-- Rotation entry 1891 in the panel certificates modulo 83. -/
def e83_1891 : Entry := ⟨((990,-570,495),(-726,-495,882),(207,990,726)),0,2,80⟩
/-- Rotation entry 1892 in the panel certificates modulo 83. -/
def e83_1892 : Entry := ⟨((157,-1160,-424),(-920,-395,740),(-824,220,-907)),2,2,29⟩
/-- Rotation entry 1893 in the panel certificates modulo 83. -/
def e83_1893 : Entry := ⟨((1136,-235,-452),(-445,80,-1160),(248,1220,-11)),2,2,54⟩
/-- Rotation entry 1894 in the panel certificates modulo 83. -/
def e83_1894 : Entry := ⟨((-619,-1060,208),(-1040,520,-445),(-292,395,1144)),2,2,76⟩
/-- Rotation entry 1895 in the panel certificates modulo 83. -/
def e83_1895 : Entry := ⟨((630,-975,-450),(1050,450,495),(-225,-630,1050)),0,0,8⟩
/-- Rotation entry 1896 in the panel certificates modulo 83. -/
def e83_1896 : Entry := ⟨((570,-495,990),(990,-270,-705),(-495,-1110,-270)),0,0,61⟩
/-- Rotation entry 1897 in the panel certificates modulo 83. -/
def e83_1897 : Entry := ⟨((-705,-990,270),(-990,570,-495),(-270,495,1110)),0,0,80⟩
/-- Rotation entry 1898 in the panel certificates modulo 83. -/
def e83_1898 : Entry := ⟨((1180,205,-340),(-320,-140,-1195),(235,-1220,80)),2,0,17⟩
/-- Rotation entry 1899 in the panel certificates modulo 83. -/
def e83_1899 : Entry := ⟨((1195,-80,-340),(140,1220,205),(-320,235,-1180)),2,0,60⟩
/-- Rotation entry 1900 in the panel certificates modulo 83. -/
def e83_1900 : Entry := ⟨((-605,-320,1040),(320,1085,520),(1040,-520,445)),2,0,76⟩
/-- Rotation entry 1901 in the panel certificates modulo 83. -/
def e83_1901 : Entry := ⟨((913,-830,-166),(-166,-415,1162),(830,830,415)),2,2,0⟩
/-- Rotation entry 1902 in the panel certificates modulo 83. -/
def e83_1902 : Entry := ⟨((415,-1162,166),(-830,-166,913),(830,415,830)),3,6,0⟩
/-- Rotation entry 1903 in the panel certificates modulo 83. -/
def e83_1903 : Entry := ⟨((-810,-705,-630),(30,810,-945),(-945,630,510)),0,0,56⟩
/-- Rotation entry 1904 in the panel certificates modulo 83. -/
def e83_1904 : Entry := ⟨((630,-945,-510),(810,30,945),(705,810,-630)),0,0,59⟩
/-- Rotation entry 1905 in the panel certificates modulo 83. -/
def e83_1905 : Entry := ⟨((-1110,-495,270),(-495,570,-990),(270,-990,-705)),0,0,67⟩
/-- Rotation entry 1906 in the panel certificates modulo 83. -/
def e83_1906 : Entry := ⟨((-990,-495,570),(-705,270,-990),(270,-1110,-495)),0,0,74⟩
/-- Rotation entry 1907 in the panel certificates modulo 83. -/
def e83_1907 : Entry := ⟨((245,-700,1000),(-1000,-700,-245),(700,-755,-700)),2,0,30⟩
/-- Rotation entry 1908 in the panel certificates modulo 83. -/
def e83_1908 : Entry := ⟨((605,-880,640),(-880,35,880),(-640,-880,-605)),2,0,36⟩
/-- Rotation entry 1909 in the panel certificates modulo 83. -/
def e83_1909 : Entry := ⟨((1220,-205,-140),(80,-340,1195),(-235,-1180,-320)),2,0,51⟩
/-- Rotation entry 1910 in the panel certificates modulo 83. -/
def e83_1910 : Entry := ⟨((-880,-835,280),(-445,80,-1160),(-760,920,355)),2,0,54⟩
/-- Rotation entry 1911 in the panel certificates modulo 83. -/
def e83_1911 : Entry := ⟨((620,-1075,100),(800,380,-875),(725,500,880)),2,0,57⟩
/-- Rotation entry 1912 in the panel certificates modulo 83. -/
def e83_1912 : Entry := ⟨((-620,-725,800),(100,880,875),(1075,-500,380)),2,0,77⟩
/-- Rotation entry 1913 in the panel certificates modulo 83. -/
def e83_1913 : Entry := ⟨((100,-875,-880),(1075,-380,500),(-620,-800,725)),2,0,78⟩
/-- Rotation entry 1914 in the panel certificates modulo 83. -/
def e83_1914 : Entry := ⟨((1110,234,513),(495,138,-1134),(270,-1215,-30)),0,6,2⟩
/-- Rotation entry 1915 in the panel certificates modulo 83. -/
def e83_1915 : Entry := ⟨((-945,-462,666),(-510,1134,63),(630,225,1050)),0,6,21⟩
/-- Rotation entry 1916 in the panel certificates modulo 83. -/
def e83_1916 : Entry := ⟨((945,-462,666),(510,1134,63),(-630,225,1050)),0,6,28⟩
/-- Rotation entry 1917 in the panel certificates modulo 83. -/
def e83_1917 : Entry := ⟨((-270,-1185,-270),(-705,378,-954),(-990,54,753)),0,6,29⟩
/-- Rotation entry 1918 in the panel certificates modulo 83. -/
def e83_1918 : Entry := ⟨((990,-159,-738),(705,630,810),(270,-1062,591)),0,6,60⟩
/-- Rotation entry 1919 in the panel certificates modulo 83. -/
def e83_1919 : Entry := ⟨((990,-726,-207),(495,882,-726),(570,495,990)),0,6,69⟩
/-- Rotation entry 1920 in the panel certificates modulo 83. -/
def e83_1920 : Entry := ⟨((-30,-1134,-513),(270,495,-1110),(1215,-138,234)),0,6,75⟩
/-- Rotation entry 1921 in the panel certificates modulo 83. -/
def e83_1921 : Entry := ⟨((-830,-830,-415),(-415,-166,1162),(830,-913,166)),2,5,0⟩
/-- Rotation entry 1922 in the panel certificates modulo 83. -/
def e83_1922 : Entry := ⟨((830,-830,-415),(415,-166,1162),(-830,-913,166)),3,5,0⟩
/-- Rotation entry 1923 in the panel certificates modulo 83. -/
def e83_1923 : Entry := ⟨((-913,-830,-166),(166,-415,1162),(-830,830,415)),3,3,0⟩
/-- Rotation entry 1924 in the panel certificates modulo 83. -/
def e83_1924 : Entry := ⟨((-415,-1162,166),(830,-166,913),(-830,415,830)),2,6,0⟩
/-- Rotation entry 1925 in the panel certificates modulo 83. -/
def e83_1925 : Entry := ⟨((-1215,30,-270),(-270,-270,1185),(30,-1215,-270)),0,0,32⟩
/-- Rotation entry 1926 in the panel certificates modulo 83. -/
def e83_1926 : Entry := ⟨((270,-270,1185),(1215,30,-270),(-30,-1215,-270)),0,0,33⟩
/-- Rotation entry 1927 in the panel certificates modulo 83. -/
def e83_1927 : Entry := ⟨((-630,-945,-510),(-810,30,945),(-705,810,-630)),0,0,58⟩
/-- Rotation entry 1928 in the panel certificates modulo 83. -/
def e83_1928 : Entry := ⟨((-605,-880,640),(880,35,880),(640,-880,-605)),3,0,29⟩
/-- Rotation entry 1929 in the panel certificates modulo 83. -/
def e83_1929 : Entry := ⟨((-980,-520,565),(-740,395,-920),(205,-1060,-620)),3,0,30⟩
/-- Rotation entry 1930 in the panel certificates modulo 83. -/
def e83_1930 : Entry := ⟨((-245,-700,1000),(1000,-700,-245),(-700,-755,-700)),3,0,35⟩
/-- Rotation entry 1931 in the panel certificates modulo 83. -/
def e83_1931 : Entry := ⟨((880,-835,280),(445,80,-1160),(760,920,355)),3,0,51⟩
/-- Rotation entry 1932 in the panel certificates modulo 83. -/
def e83_1932 : Entry := ⟨((-1220,-205,-140),(-80,-340,1195),(235,-1180,-320)),3,0,54⟩
/-- Rotation entry 1933 in the panel certificates modulo 83. -/
def e83_1933 : Entry := ⟨((280,-835,880),(1160,-80,-445),(-355,-920,-760)),3,0,59⟩
/-- Rotation entry 1934 in the panel certificates modulo 83. -/
def e83_1934 : Entry := ⟨((-620,-1075,100),(-800,380,-875),(-725,500,880)),3,0,60⟩
/-- Rotation entry 1935 in the panel certificates modulo 83. -/
def e83_1935 : Entry := ⟨((-100,-875,-880),(-1075,-380,500),(620,-800,725)),3,0,75⟩
/-- Rotation entry 1936 in the panel certificates modulo 83. -/
def e83_1936 : Entry := ⟨((620,-725,800),(-100,880,875),(-1075,-500,380)),3,0,76⟩
/-- Rotation entry 1937 in the panel certificates modulo 83. -/
def e83_1937 : Entry := ⟨((605,-320,1040),(-320,1085,520),(-1040,-520,445)),3,0,77⟩
/-- Rotation entry 1938 in the panel certificates modulo 83. -/
def e83_1938 : Entry := ⟨((-1110,234,513),(-495,138,-1134),(-270,-1215,-30)),0,6,3⟩
/-- Rotation entry 1939 in the panel certificates modulo 83. -/
def e83_1939 : Entry := ⟨((270,-1185,-270),(705,378,-954),(990,54,753)),0,6,36⟩
/-- Rotation entry 1940 in the panel certificates modulo 83. -/
def e83_1940 : Entry := ⟨((-990,-159,-738),(-705,630,810),(-270,-1062,591)),0,6,57⟩
/-- Rotation entry 1941 in the panel certificates modulo 83. -/
def e83_1941 : Entry := ⟨((-990,-726,-207),(-495,882,-726),(-570,495,990)),0,6,72⟩
/-- Rotation entry 1942 in the panel certificates modulo 83. -/
def e83_1942 : Entry := ⟨((30,-1134,-513),(-270,495,-1110),(-1215,-138,234)),0,6,78⟩
/-- Rotation entry 1943 in the panel certificates modulo 83. -/
def e83_1943 : Entry := ⟨((-1162,-415,166),(-415,830,-830),(-166,830,913)),2,3,0⟩
/-- Rotation entry 1944 in the panel certificates modulo 83. -/
def e83_1944 : Entry := ⟨((-630,225,1050),(-450,1050,-495),(-975,-630,-450)),0,0,28⟩
/-- Rotation entry 1945 in the panel certificates modulo 83. -/
def e83_1945 : Entry := ⟨((-1180,205,-340),(320,-140,-1195),(-235,-1220,80)),3,0,16⟩
/-- Rotation entry 1946 in the panel certificates modulo 83. -/
def e83_1946 : Entry := ⟨((-100,-620,-1075),(880,725,-500),(875,-800,380)),3,0,49⟩
/-- Rotation entry 1947 in the panel certificates modulo 83. -/
def e83_1947 : Entry := ⟨((-1195,-80,-340),(-140,1220,205),(320,235,-1180)),3,0,57⟩
/-- Rotation entry 1948 in the panel certificates modulo 83. -/
def e83_1948 : Entry := ⟨((-500,-1075,-380),(-725,620,-800),(880,-100,-875)),3,0,66⟩
/-- Rotation entry 1949 in the panel certificates modulo 83. -/
def e83_1949 : Entry := ⟨((-875,-100,880),(-800,620,-725),(-380,-1075,-500)),3,0,70⟩
/-- Rotation entry 1950 in the panel certificates modulo 83. -/
def e83_1950 : Entry := ⟨((-1185,270,-270),(378,705,-954),(-54,-990,-753)),0,3,3⟩
/-- Rotation entry 1951 in the panel certificates modulo 83. -/
def e83_1951 : Entry := ⟨((-18,-705,-1026),(774,-810,543),(-975,-630,450)),0,3,27⟩
/-- Rotation entry 1952 in the panel certificates modulo 83. -/
def e83_1952 : Entry := ⟨((-510,-630,-945),(1134,-225,-462),(63,-1050,666)),0,3,55⟩
/-- Rotation entry 1953 in the panel certificates modulo 83. -/
def e83_1953 : Entry := ⟨((78,-630,1071),(630,945,510),(1071,-510,-378)),0,3,58⟩
/-- Rotation entry 1954 in the panel certificates modulo 83. -/
def e83_1954 : Entry := ⟨((-157,-1160,-424),(920,-395,740),(824,220,-907)),3,3,36⟩
/-- Rotation entry 1955 in the panel certificates modulo 83. -/
def e83_1955 : Entry := ⟨((640,-1045,220),(1045,560,-380),(-220,-380,-1165)),3,0,9⟩
/-- Rotation entry 1956 in the panel certificates modulo 83. -/
def e83_1956 : Entry := ⟨((-1180,205,-340),(235,1220,-80),(-320,140,1195)),3,0,16⟩
/-- Rotation entry 1957 in the panel certificates modulo 83. -/
def e83_1957 : Entry := ⟨((-1165,-380,-220),(-380,560,1045),(220,-1045,640)),3,0,17⟩
/-- Rotation entry 1958 in the panel certificates modulo 83. -/
def e83_1958 : Entry := ⟨((205,-1180,340),(-140,320,1195),(1220,235,80)),3,0,23⟩
/-- Rotation entry 1959 in the panel certificates modulo 83. -/
def e83_1959 : Entry := ⟨((-462,-945,666),(225,630,1050),(-1134,510,-63)),0,3,7⟩
/-- Rotation entry 1960 in the panel certificates modulo 83. -/
def e83_1960 : Entry := ⟨((-1242,30,81),(81,810,942),(-30,945,-810)),0,3,43⟩
/-- Rotation entry 1961 in the panel certificates modulo 83. -/
def e83_1961 : Entry := ⟨((-990,-570,495),(726,-495,882),(207,-990,-726)),0,3,73⟩
/-- Rotation entry 1962 in the panel certificates modulo 83. -/
def e83_1962 : Entry := ⟨((-1136,-235,-452),(445,80,-1160),(-248,1220,-11)),3,3,51⟩
/-- Rotation entry 1963 in the panel certificates modulo 83. -/
def e83_1963 : Entry := ⟨((619,-1060,208),(1040,520,-445),(292,395,1144)),3,3,77⟩
/-- Rotation entry 1964 in the panel certificates modulo 83. -/
def e83_1964 : Entry := ⟨((570,495,990),(-495,1110,-270),(-990,-270,705)),0,0,69⟩
/-- Rotation entry 1965 in the panel certificates modulo 83. -/
def e83_1965 : Entry := ⟨((1215,-198,186),(-30,-945,-810),(-270,-786,927)),0,5,52⟩
/-- Rotation entry 1966 in the panel certificates modulo 83. -/
def e83_1966 : Entry := ⟨((945,510,-630),(-510,-378,-1071),(-630,1071,-78)),0,6,52⟩
/-- Rotation entry 1967 in the panel certificates modulo 83. -/
def e83_1967 : Entry := ⟨((220,1165,-380),(-640,-220,-1045),(-1045,380,560)),1,0,5⟩
/-- Rotation entry 1968 in the panel certificates modulo 83. -/
def e83_1968 : Entry := ⟨((445,-760,880),(80,-920,-835),(1160,355,-280)),3,0,21⟩
/-- Rotation entry 1969 in the panel certificates modulo 83. -/
def e83_1969 : Entry := ⟨((395,1060,-520),(-740,-205,-980),(920,-620,-565)),3,0,22⟩
/-- Rotation entry 1970 in the panel certificates modulo 83. -/
def e83_1970 : Entry := ⟨((800,-725,620),(875,880,-100),(-380,500,1075)),3,0,68⟩
/-- Rotation entry 1971 in the panel certificates modulo 83. -/
def e83_1971 : Entry := ⟨((800,-620,725),(-380,-1075,-500),(-875,-100,880)),3,0,70⟩
/-- Rotation entry 1972 in the panel certificates modulo 83. -/
def e83_1972 : Entry := ⟨((115,1220,220),(1180,-40,-395),(-380,245,-1160)),3,0,71⟩
/-- Rotation entry 1973 in the panel certificates modulo 83. -/
def e83_1973 : Entry := ⟨((755,-140,980),(140,-1205,-280),(980,280,-715)),3,0,84⟩
/-- Rotation entry 1974 in the panel certificates modulo 83. -/
def e83_1974 : Entry := ⟨((-630,-450,975),(-450,1137,234),(975,234,738)),0,6,5⟩
/-- Rotation entry 1975 in the panel certificates modulo 83. -/
def e83_1975 : Entry := ⟨((-225,1134,-462),(-1050,63,666),(630,510,945)),0,6,38⟩
/-- Rotation entry 1976 in the panel certificates modulo 83. -/
def e83_1976 : Entry := ⟨((920,-835,80),(355,280,-1160),(760,880,445)),1,0,12⟩
/-- Rotation entry 1977 in the panel certificates modulo 83. -/
def e83_1977 : Entry := ⟨((320,1040,605),(1085,-520,320),(520,445,-1040)),1,0,84⟩
/-- Rotation entry 1978 in the panel certificates modulo 83. -/
def e83_1978 : Entry := ⟨((630,-450,975),(975,-234,-738),(-450,-1137,-234)),0,6,12⟩
/-- Rotation entry 1979 in the panel certificates modulo 83. -/
def e83_1979 : Entry := ⟨((-380,220,1165),(-560,1045,-380),(-1045,-640,-220)),1,0,21⟩
/-- Rotation entry 1980 in the panel certificates modulo 83. -/
def e83_1980 : Entry := ⟨((245,1220,-40),(-1160,220,-395),(-380,115,1180)),1,0,56⟩
/-- Rotation entry 1981 in the panel certificates modulo 83. -/
def e83_1981 : Entry := ⟨((-630,1071,-78),(945,510,-630),(510,378,1071)),0,6,52⟩
/-- Rotation entry 1982 in the panel certificates modulo 83. -/
def e83_1982 : Entry := ⟨((495,882,-726),(990,-726,-207),(570,495,990)),0,6,69⟩
/-- Rotation entry 1983 in the panel certificates modulo 83. -/
def e83_1983 : Entry := ⟨((630,945,-510),(-810,30,-945),(-705,810,630)),0,0,40⟩
/-- Rotation entry 1984 in the panel certificates modulo 83. -/
def e83_1984 : Entry := ⟨((755,140,980),(980,-280,-715),(140,1205,-280)),1,0,62⟩
/-- Rotation entry 1985 in the panel certificates modulo 83. -/
def e83_1985 : Entry := ⟨((-205,-980,740),(-1060,520,395),(620,565,920)),3,0,12⟩
/-- Rotation entry 1986 in the panel certificates modulo 83. -/
def e83_1986 : Entry := ⟨((1085,520,320),(520,-445,-1040),(320,-1040,605)),3,0,62⟩
/-- Rotation entry 1987 in the panel certificates modulo 83. -/
def e83_1987 : Entry := ⟨((-630,225,1050),(-945,462,-666),(510,1134,63)),0,6,28⟩
/-- Rotation entry 1988 in the panel certificates modulo 83. -/
def e83_1988 : Entry := ⟨((495,726,882),(-990,-207,726),(-570,990,-495)),0,6,71⟩
/-- Rotation entry 1989 in the panel certificates modulo 83. -/
def e83_1989 : Entry := ⟨((-630,1062,159),(-810,-591,738),(705,270,990)),0,6,76⟩
/-- Rotation entry 1990 in the panel certificates modulo 83. -/
def e83_1990 : Entry := ⟨((-570,495,990),(495,1110,-270),(990,-270,705)),0,0,72⟩
/-- Rotation entry 1991 in the panel certificates modulo 83. -/
def e83_1991 : Entry := ⟨((245,-380,1160),(1220,115,-220),(40,-1180,-395)),3,0,80⟩
/-- Rotation entry 1992 in the panel certificates modulo 83. -/
def e83_1992 : Entry := ⟨((-355,-280,1160),(920,-835,80),(-760,-880,-445)),1,0,12⟩
/-- Rotation entry 1993 in the panel certificates modulo 83. -/
def e83_1993 : Entry := ⟨((-640,1067,44),(-605,-320,-1040),(-880,-556,683)),1,6,79⟩
/-- Rotation entry 1994 in the panel certificates modulo 83. -/
def e83_1994 : Entry := ⟨((-810,738,591),(-705,-990,270),(630,-159,1062)),0,6,80⟩
/-- Rotation entry 1995 in the panel certificates modulo 83. -/
def e83_1995 : Entry := ⟨((830,-415,830),(913,166,-830),(166,1162,415)),1,4,0⟩
/-- Rotation entry 1996 in the panel certificates modulo 83. -/
def e83_1996 : Entry := ⟨((-830,-830,415),(-830,913,166),(415,166,1162)),1,6,0⟩
/-- Rotation entry 1997 in the panel certificates modulo 83. -/
def e83_1997 : Entry := ⟨((913,166,830),(830,-415,-830),(166,1162,-415)),2,4,0⟩
/-- Rotation entry 1998 in the panel certificates modulo 83. -/
def e83_1998 : Entry := ⟨((-450,630,975),(-495,-1050,450),(1050,-225,630)),0,0,19⟩
/-- Rotation entry 1999 in the panel certificates modulo 83. -/
def e83_1999 : Entry := ⟨((630,-705,810),(510,-630,-945),(945,810,-30)),0,0,50⟩
/-- Rotation entry 2000 in the panel certificates modulo 83. -/
def e83_2000 : Entry := ⟨((-355,280,1160),(760,-880,445),(-920,-835,-80)),3,0,6⟩
/-- Rotation entry 2001 in the panel certificates modulo 83. -/
def e83_2001 : Entry := ⟨((620,1060,-205),(565,-520,-980),(920,-395,740)),3,0,36⟩
/-- Rotation entry 2002 in the panel certificates modulo 83. -/
def e83_2002 : Entry := ⟨((380,-800,875),(-1075,-620,-100),(500,-725,-880)),3,0,55⟩
/-- Rotation entry 2003 in the panel certificates modulo 83. -/
def e83_2003 : Entry := ⟨((355,-280,1160),(-920,-835,80),(760,-880,-445)),4,0,5⟩
/-- Rotation entry 2004 in the panel certificates modulo 83. -/
def e83_2004 : Entry := ⟨((-340,1180,205),(80,235,-1220),(1195,320,140)),4,0,6⟩
/-- Rotation entry 2005 in the panel certificates modulo 83. -/
def e83_2005 : Entry := ⟨((-880,760,445),(-280,355,-1160),(835,920,80)),4,0,14⟩
/-- Rotation entry 2006 in the panel certificates modulo 83. -/
def e83_2006 : Entry := ⟨((-700,-755,700),(-1000,700,-245),(245,700,1000)),4,0,36⟩
/-- Rotation entry 2007 in the panel certificates modulo 83. -/
def e83_2007 : Entry := ⟨((-280,835,880),(-355,-920,760),(-1160,80,-445)),4,0,37⟩
/-- Rotation entry 2008 in the panel certificates modulo 83. -/
def e83_2008 : Entry := ⟨((-115,-380,1180),(-1220,245,-40),(220,1160,395)),4,0,40⟩
/-- Rotation entry 2009 in the panel certificates modulo 83. -/
def e83_2009 : Entry := ⟨((1160,-395,220),(-380,-1180,-115),(-245,-40,1220)),4,0,46⟩
/-- Rotation entry 2010 in the panel certificates modulo 83. -/
def e83_2010 : Entry := ⟨((920,760,355),(80,445,-1160),(-835,880,280)),4,0,52⟩
/-- Rotation entry 2011 in the panel certificates modulo 83. -/
def e83_2011 : Entry := ⟨((445,1160,80),(-760,355,-920),(-880,280,835)),4,0,55⟩
/-- Rotation entry 2012 in the panel certificates modulo 83. -/
def e83_2012 : Entry := ⟨((880,875,-100),(725,-800,-620),(500,-380,1075)),4,0,62⟩
/-- Rotation entry 2013 in the panel certificates modulo 83. -/
def e83_2013 : Entry := ⟨((-40,-395,1180),(245,-1160,-380),(1220,220,115)),4,0,76⟩
/-- Rotation entry 2014 in the panel certificates modulo 83. -/
def e83_2014 : Entry := ⟨((378,-954,705),(1185,270,-270),(54,753,990)),0,4,2⟩
/-- Rotation entry 2015 in the panel certificates modulo 83. -/
def e83_2015 : Entry := ⟨((-927,186,810),(-270,-1215,-30),(786,-198,945)),0,4,3⟩
/-- Rotation entry 2016 in the panel certificates modulo 83. -/
def e83_2016 : Entry := ⟨((225,1050,630),(-1134,-63,510),(462,-666,945)),0,4,5⟩
/-- Rotation entry 2017 in the panel certificates modulo 83. -/
def e83_2017 : Entry := ⟨((-126,1218,225),(1050,225,-630),(657,-126,1050)),0,4,14⟩
/-- Rotation entry 2018 in the panel certificates modulo 83. -/
def e83_2018 : Entry := ⟨((-975,450,630),(18,1026,-705),(774,543,810)),0,4,23⟩
/-- Rotation entry 2019 in the panel certificates modulo 83. -/
def e83_2019 : Entry := ⟨((18,-774,975),(-705,-810,-630),(1026,-543,-450)),0,4,37⟩
/-- Rotation entry 2020 in the panel certificates modulo 83. -/
def e83_2020 : Entry := ⟨((630,510,945),(78,1071,-630),(-1071,378,510)),0,4,38⟩
/-- Rotation entry 2021 in the panel certificates modulo 83. -/
def e83_2021 : Entry := ⟨((591,1062,-270),(-810,630,705),(738,-159,990)),0,4,46⟩
/-- Rotation entry 2022 in the panel certificates modulo 83. -/
def e83_2022 : Entry := ⟨((-738,159,990),(-591,-1062,-270),(-810,630,-705)),0,4,52⟩
/-- Rotation entry 2023 in the panel certificates modulo 83. -/
def e83_2023 : Entry := ⟨((81,942,810),(-1242,81,30),(30,810,-945)),0,4,56⟩
/-- Rotation entry 2024 in the panel certificates modulo 83. -/
def e83_2024 : Entry := ⟨((990,705,270),(753,-954,-270),(54,378,-1185)),0,4,71⟩
/-- Rotation entry 2025 in the panel certificates modulo 83. -/
def e83_2025 : Entry := ⟨((1158,81,450),(270,-1110,-495),(-369,-558,1050)),0,4,74⟩
/-- Rotation entry 2026 in the panel certificates modulo 83. -/
def e83_2026 : Entry := ⟨((726,882,495),(990,-495,-570),(207,-726,990)),0,4,76⟩
/-- Rotation entry 2027 in the panel certificates modulo 83. -/
def e83_2027 : Entry := ⟨((1158,81,-450),(-270,1110,-495),(369,558,1050)),0,4,77⟩
/-- Rotation entry 2028 in the panel certificates modulo 83. -/
def e83_2028 : Entry := ⟨((1110,495,270),(-513,1134,30),(-234,-138,1215)),0,4,84⟩
/-- Rotation entry 2029 in the panel certificates modulo 83. -/
def e83_2029 : Entry := ⟨((-270,369,1158),(-495,1050,-450),(1110,558,81)),0,6,14⟩
/-- Rotation entry 2030 in the panel certificates modulo 83. -/
def e83_2030 : Entry := ⟨((1050,666,-63),(-630,945,-510),(-225,462,1134)),0,6,37⟩
/-- Rotation entry 2031 in the panel certificates modulo 83. -/
def e83_2031 : Entry := ⟨((630,510,945),(-225,1134,-462),(1050,-63,-666)),0,6,38⟩
/-- Rotation entry 2032 in the panel certificates modulo 83. -/
def e83_2032 : Entry := ⟨((810,-591,738),(-630,-1062,-159),(705,-270,-990)),0,6,77⟩
/-- Rotation entry 2033 in the panel certificates modulo 83. -/
def e83_2033 : Entry := ⟨((-620,-100,1075),(205,-1228,4),(-1060,-179,-628)),3,6,40⟩
/-- Rotation entry 2034 in the panel certificates modulo 83. -/
def e83_2034 : Entry := ⟨((-630,-705,810),(-510,-630,-945),(-945,810,-30)),0,0,55⟩
/-- Rotation entry 2035 in the panel certificates modulo 83. -/
def e83_2035 : Entry := ⟨((-235,-80,1220),(1180,-340,205),(-320,-1195,-140)),3,0,14⟩
/-- Rotation entry 2036 in the panel certificates modulo 83. -/
def e83_2036 : Entry := ⟨((1220,40,245),(220,395,-1160),(-115,1180,380)),3,0,39⟩
/-- Rotation entry 2037 in the panel certificates modulo 83. -/
def e83_2037 : Entry := ⟨((725,-800,620),(500,-380,-1075),(880,875,100)),3,0,81⟩
/-- Rotation entry 2038 in the panel certificates modulo 83. -/
def e83_2038 : Entry := ⟨((810,-30,945),(81,1242,-30),(942,-81,-810)),0,4,40⟩
/-- Rotation entry 2039 in the panel certificates modulo 83. -/
def e83_2039 : Entry := ⟨((-630,-450,975),(-975,-234,-738),(450,-1137,-234)),0,6,5⟩
/-- Rotation entry 2040 in the panel certificates modulo 83. -/
def e83_2040 : Entry := ⟨((-1050,666,-63),(630,945,-510),(225,462,1134)),0,6,40⟩
/-- Rotation entry 2041 in the panel certificates modulo 83. -/
def e83_2041 : Entry := ⟨((-740,-868,499),(-980,755,-140),(205,476,1132)),3,6,74⟩
/-- Rotation entry 2042 in the panel certificates modulo 83. -/
def e83_2042 : Entry := ⟨((-913,166,830),(-830,-415,-830),(-166,1162,-415)),3,1,0⟩
/-- Rotation entry 2043 in the panel certificates modulo 83. -/
def e83_2043 : Entry := ⟨((-830,-415,830),(-913,166,-830),(-166,1162,415)),4,1,0⟩
/-- Rotation entry 2044 in the panel certificates modulo 83. -/
def e83_2044 : Entry := ⟨((450,630,975),(495,-1050,450),(-1050,-225,630)),0,0,14⟩
/-- Rotation entry 2045 in the panel certificates modulo 83. -/
def e83_2045 : Entry := ⟨((520,-980,565),(-395,-740,-920),(-1060,-205,620)),1,0,3⟩
/-- Rotation entry 2046 in the panel certificates modulo 83. -/
def e83_2046 : Entry := ⟨((640,220,1045),(220,1165,-380),(1045,-380,-560)),1,0,5⟩
/-- Rotation entry 2047 in the panel certificates modulo 83. -/
def e83_2047 : Entry := ⟨((-620,1075,100),(-725,-500,880),(800,380,875)),1,0,39⟩
/-- Rotation entry 2048 in the panel certificates modulo 83. -/
def e83_2048 : Entry := ⟨((-880,875,-100),(-725,-800,-620),(-500,-380,1075)),1,0,67⟩
/-- Rotation entry 2049 in the panel certificates modulo 83. -/
def e83_2049 : Entry := ⟨((1040,605,320),(520,-320,-1085),(-445,1040,-520)),1,0,70⟩
/-- Rotation entry 2050 in the panel certificates modulo 83. -/
def e83_2050 : Entry := ⟨((-280,-715,980),(-140,-980,-755),(1205,-280,140)),1,0,71⟩
/-- Rotation entry 2051 in the panel certificates modulo 83. -/
def e83_2051 : Entry := ⟨((-1075,500,380),(-620,-725,-800),(-100,-880,875)),1,0,74⟩
/-- Rotation entry 2052 in the panel certificates modulo 83. -/
def e83_2052 : Entry := ⟨((40,-395,1180),(-245,-1160,-380),(-1220,220,115)),1,0,77⟩
/-- Rotation entry 2053 in the panel certificates modulo 83. -/
def e83_2053 : Entry := ⟨((-320,-1085,520),(-1040,520,445),(605,320,1040)),1,0,79⟩
/-- Rotation entry 2054 in the panel certificates modulo 83. -/
def e83_2054 : Entry := ⟨((-220,-115,1220),(-395,1180,40),(-1160,-380,-245)),1,0,81⟩
/-- Rotation entry 2055 in the panel certificates modulo 83. -/
def e83_2055 : Entry := ⟨((-395,-740,920),(-1060,-205,-620),(-520,980,565)),2,0,4⟩
/-- Rotation entry 2056 in the panel certificates modulo 83. -/
def e83_2056 : Entry := ⟨((205,-980,740),(1060,520,395),(-620,565,920)),2,0,5⟩
/-- Rotation entry 2057 in the panel certificates modulo 83. -/
def e83_2057 : Entry := ⟨((-1220,40,245),(-220,395,-1160),(115,1180,380)),2,0,38⟩
/-- Rotation entry 2058 in the panel certificates modulo 83. -/
def e83_2058 : Entry := ⟨((-140,205,1220),(-1195,-340,-80),(-320,1180,-235)),2,0,40⟩
/-- Rotation entry 2059 in the panel certificates modulo 83. -/
def e83_2059 : Entry := ⟨((-1085,520,320),(-520,-445,-1040),(-320,-1040,605)),2,0,67⟩
/-- Rotation entry 2060 in the panel certificates modulo 83. -/
def e83_2060 : Entry := ⟨((1180,40,395),(380,245,-1160),(-115,1220,220)),2,0,70⟩
/-- Rotation entry 2061 in the panel certificates modulo 83. -/
def e83_2061 : Entry := ⟨((980,755,-140),(715,-980,-280),(280,-140,1205)),2,0,79⟩
/-- Rotation entry 2062 in the panel certificates modulo 83. -/
def e83_2062 : Entry := ⟨((-755,-140,980),(-140,-1205,-280),(-980,280,-715)),2,0,81⟩
/-- Rotation entry 2063 in the panel certificates modulo 83. -/
def e83_2063 : Entry := ⟨((395,-740,920),(1060,-205,-620),(520,980,565)),3,0,1⟩
/-- Rotation entry 2064 in the panel certificates modulo 83. -/
def e83_2064 : Entry := ⟨((-1180,40,395),(-380,245,-1160),(115,1220,220)),3,0,71⟩
/-- Rotation entry 2065 in the panel certificates modulo 83. -/
def e83_2065 : Entry := ⟨((-980,755,-140),(-715,-980,-280),(-280,-140,1205)),3,0,74⟩
/-- Rotation entry 2066 in the panel certificates modulo 83. -/
def e83_2066 : Entry := ⟨((-520,-980,565),(395,-740,-920),(1060,-205,620)),4,0,2⟩
/-- Rotation entry 2067 in the panel certificates modulo 83. -/
def e83_2067 : Entry := ⟨((-640,220,1045),(-220,1165,-380),(-1045,-380,-560)),4,0,12⟩
/-- Rotation entry 2068 in the panel certificates modulo 83. -/
def e83_2068 : Entry := ⟨((620,1075,100),(725,-500,880),(-800,380,875)),4,0,38⟩
/-- Rotation entry 2069 in the panel certificates modulo 83. -/
def e83_2069 : Entry := ⟨((-755,140,980),(-980,-280,-715),(-140,1205,-280)),4,0,67⟩
/-- Rotation entry 2070 in the panel certificates modulo 83. -/
def e83_2070 : Entry := ⟨((280,-715,980),(140,-980,-755),(-1205,-280,140)),4,0,70⟩
/-- Rotation entry 2071 in the panel certificates modulo 83. -/
def e83_2071 : Entry := ⟨((320,-1085,520),(1040,520,445),(-605,320,1040)),4,0,74⟩
/-- Rotation entry 2072 in the panel certificates modulo 83. -/
def e83_2072 : Entry := ⟨((1075,500,380),(620,-725,-800),(100,-880,875)),4,0,79⟩
/-- Rotation entry 2073 in the panel certificates modulo 83. -/
def e83_2073 : Entry := ⟨((-320,1040,605),(-1085,-520,320),(-520,445,-1040)),4,0,81⟩
/-- Rotation entry 2074 in the panel certificates modulo 83. -/
def e83_2074 : Entry := ⟨((927,186,810),(270,-1215,-30),(-786,-198,945)),0,1,2⟩
/-- Rotation entry 2075 in the panel certificates modulo 83. -/
def e83_2075 : Entry := ⟨((-225,1050,630),(1134,-63,510),(-462,-666,945)),0,1,12⟩
/-- Rotation entry 2076 in the panel certificates modulo 83. -/
def e83_2076 : Entry := ⟨((-630,510,945),(-78,1071,-630),(1071,378,510)),0,1,39⟩
/-- Rotation entry 2077 in the panel certificates modulo 83. -/
def e83_2077 : Entry := ⟨((1026,543,450),(705,-810,-630),(18,774,-975)),0,1,40⟩
/-- Rotation entry 2078 in the panel certificates modulo 83. -/
def e83_2078 : Entry := ⟨((1158,-81,450),(369,-558,-1050),(270,1110,-495)),0,1,76⟩
/-- Rotation entry 2079 in the panel certificates modulo 83. -/
def e83_2079 : Entry := ⟨((-726,882,495),(-990,-495,-570),(207,726,-990)),0,1,77⟩
/-- Rotation entry 2080 in the panel certificates modulo 83. -/
def e83_2080 : Entry := ⟨((-725,-800,620),(404,-928,-725),(928,-221,800)),2,1,84⟩
/-- Rotation entry 2081 in the panel certificates modulo 83. -/
def e83_2081 : Entry := ⟨((-469,-608,980),(-1108,-56,-565),(320,-1085,-520)),3,4,77⟩
/-- Rotation entry 2082 in the panel certificates modulo 83. -/
def e83_2082 : Entry := ⟨((-208,619,1060),(-445,-1040,520),(-1144,292,-395)),4,4,71⟩
/-- Rotation entry 2083 in the panel certificates modulo 83. -/
def e83_2083 : Entry := ⟨((-220,1165,-380),(640,-220,-1045),(1045,380,560)),4,0,12⟩
/-- Rotation entry 2084 in the panel certificates modulo 83. -/
def e83_2084 : Entry := ⟨((-245,1220,-40),(1160,220,-395),(380,115,1180)),4,0,49⟩
/-- Rotation entry 2085 in the panel certificates modulo 83. -/
def e83_2085 : Entry := ⟨((630,1071,-78),(-945,510,-630),(-510,378,1071)),0,6,53⟩
/-- Rotation entry 2086 in the panel certificates modulo 83. -/
def e83_2086 : Entry := ⟨((380,220,1165),(560,1045,-380),(1045,-640,-220)),4,0,28⟩
/-- Rotation entry 2087 in the panel certificates modulo 83. -/
def e83_2087 : Entry := ⟨((-495,882,-726),(-990,-726,-207),(-570,495,990)),0,6,72⟩
/-- Rotation entry 2088 in the panel certificates modulo 83. -/
def e83_2088 : Entry := ⟨((640,1067,44),(605,-320,-1040),(880,-556,683)),4,6,74⟩
/-- Rotation entry 2089 in the panel certificates modulo 83. -/
def e83_2089 : Entry := ⟨((810,738,591),(705,-990,270),(-630,-159,1062)),0,6,73⟩
/-- Rotation entry 2090 in the panel certificates modulo 83. -/
def e83_2090 : Entry := ⟨((630,1062,159),(810,-591,738),(-705,270,990)),0,6,77⟩
/-- Rotation entry 2091 in the panel certificates modulo 83. -/
def e83_2091 : Entry := ⟨((-630,945,-510),(810,30,-945),(705,810,630)),0,0,37⟩
/-- Rotation entry 2092 in the panel certificates modulo 83. -/
def e83_2092 : Entry := ⟨((-800,-725,620),(-875,880,-100),(380,500,1075)),2,0,61⟩
/-- Rotation entry 2093 in the panel certificates modulo 83. -/
def e83_2093 : Entry := ⟨((-245,-380,1160),(-1220,115,-220),(-40,-1180,-395)),2,0,73⟩
/-- Rotation entry 2094 in the panel certificates modulo 83. -/
def e83_2094 : Entry := ⟨((-920,-835,80),(-355,280,-1160),(-760,880,445)),4,0,5⟩
/-- Rotation entry 2095 in the panel certificates modulo 83. -/
def e83_2095 : Entry := ⟨((630,-450,975),(450,1137,234),(-975,234,738)),0,6,12⟩
/-- Rotation entry 2096 in the panel certificates modulo 83. -/
def e83_2096 : Entry := ⟨((225,1134,-462),(1050,63,666),(-630,510,945)),0,6,39⟩
/-- Rotation entry 2097 in the panel certificates modulo 83. -/
def e83_2097 : Entry := ⟨((-495,726,882),(990,-207,726),(570,990,-495)),0,6,70⟩
/-- Rotation entry 2098 in the panel certificates modulo 83. -/
def e83_2098 : Entry := ⟨((115,-380,1180),(1220,245,-40),(-220,1160,395)),1,0,37⟩
/-- Rotation entry 2099 in the panel certificates modulo 83. -/
def e83_2099 : Entry := ⟨((-725,-800,620),(-500,-380,-1075),(-880,875,100)),2,0,84⟩
/-- Rotation entry 2100 in the panel certificates modulo 83. -/
def e83_2100 : Entry := ⟨((140,205,1220),(1195,-340,-80),(320,1180,-235)),3,0,37⟩
/-- Rotation entry 2101 in the panel certificates modulo 83. -/
def e83_2101 : Entry := ⟨((-1040,605,320),(-520,-320,-1085),(445,1040,-520)),4,0,71⟩
/-- Rotation entry 2102 in the panel certificates modulo 83. -/
def e83_2102 : Entry := ⟨((220,-115,1220),(395,1180,40),(1160,-380,-245)),4,0,84⟩
/-- Rotation entry 2103 in the panel certificates modulo 83. -/
def e83_2103 : Entry := ⟨((-810,-30,945),(-81,1242,-30),(-942,-81,-810)),0,1,37⟩
/-- Rotation entry 2104 in the panel certificates modulo 83. -/
def e83_2104 : Entry := ⟨((-1110,495,270),(513,1134,30),(234,-138,1215)),0,1,81⟩
/-- Rotation entry 2105 in the panel certificates modulo 83. -/
def e83_2105 : Entry := ⟨((-1026,543,450),(-705,-810,-630),(-18,774,-975)),0,4,37⟩
/-- Rotation entry 2106 in the panel certificates modulo 83. -/
def e83_2106 : Entry := ⟨((-1158,-81,450),(-369,-558,-1050),(-270,1110,-495)),0,4,77⟩
/-- Rotation entry 2107 in the panel certificates modulo 83. -/
def e83_2107 : Entry := ⟨((208,619,1060),(445,-1040,520),(1144,292,-395)),1,1,70⟩
/-- Rotation entry 2108 in the panel certificates modulo 83. -/
def e83_2108 : Entry := ⟨((469,-608,980),(1108,-56,-565),(-320,-1085,-520)),2,1,76⟩
/-- Rotation entry 2109 in the panel certificates modulo 83. -/
def e83_2109 : Entry := ⟨((725,-800,620),(-404,-928,-725),(-928,-221,800)),3,4,81⟩
/-- Rotation entry 2110 in the panel certificates modulo 83. -/
def e83_2110 : Entry := ⟨((830,-830,415),(830,913,166),(-415,166,1162)),4,6,0⟩
/-- Rotation entry 2111 in the panel certificates modulo 83. -/
def e83_2111 : Entry := ⟨((235,-80,1220),(-1180,-340,205),(320,-1195,-140)),2,0,19⟩
/-- Rotation entry 2112 in the panel certificates modulo 83. -/
def e83_2112 : Entry := ⟨((-990,705,270),(-753,-954,-270),(-54,378,-1185)),0,1,70⟩
/-- Rotation entry 2113 in the panel certificates modulo 83. -/
def e83_2113 : Entry := ⟨((-1158,81,450),(-270,-1110,-495),(369,-558,1050)),0,1,79⟩
/-- Rotation entry 2114 in the panel certificates modulo 83. -/
def e83_2114 : Entry := ⟨((-630,510,945),(225,1134,-462),(-1050,-63,-666)),0,6,39⟩
/-- Rotation entry 2115 in the panel certificates modulo 83. -/
def e83_2115 : Entry := ⟨((-810,-591,738),(630,-1062,-159),(-705,-270,-990)),0,6,76⟩
/-- Rotation entry 2116 in the panel certificates modulo 83. -/
def e83_2116 : Entry := ⟨((740,-868,499),(980,755,-140),(-205,476,1132)),2,6,79⟩
/-- Rotation entry 2117 in the panel certificates modulo 83. -/
def e83_2117 : Entry := ⟨((340,1180,205),(-80,235,-1220),(-1195,320,140)),1,0,11⟩
/-- Rotation entry 2118 in the panel certificates modulo 83. -/
def e83_2118 : Entry := ⟨((880,760,445),(280,355,-1160),(-835,920,80)),1,0,19⟩
/-- Rotation entry 2119 in the panel certificates modulo 83. -/
def e83_2119 : Entry := ⟨((700,-755,700),(1000,700,-245),(-245,700,1000)),1,0,29⟩
/-- Rotation entry 2120 in the panel certificates modulo 83. -/
def e83_2120 : Entry := ⟨((280,835,880),(355,-920,760),(1160,80,-445)),1,0,40⟩
/-- Rotation entry 2121 in the panel certificates modulo 83. -/
def e83_2121 : Entry := ⟨((-1160,-395,220),(380,-1180,-115),(245,-40,1220)),1,0,43⟩
/-- Rotation entry 2122 in the panel certificates modulo 83. -/
def e83_2122 : Entry := ⟨((-445,1160,80),(760,355,-920),(880,280,835)),1,0,50⟩
/-- Rotation entry 2123 in the panel certificates modulo 83. -/
def e83_2123 : Entry := ⟨((-920,760,355),(-80,445,-1160),(835,880,280)),1,0,53⟩
/-- Rotation entry 2124 in the panel certificates modulo 83. -/
def e83_2124 : Entry := ⟨((355,280,1160),(-760,-880,445),(920,-835,-80)),2,0,11⟩
/-- Rotation entry 2125 in the panel certificates modulo 83. -/
def e83_2125 : Entry := ⟨((-620,1060,-205),(-565,-520,-980),(-920,-395,740)),2,0,29⟩
/-- Rotation entry 2126 in the panel certificates modulo 83. -/
def e83_2126 : Entry := ⟨((-380,-800,875),(1075,-620,-100),(-500,-725,-880)),2,0,50⟩
/-- Rotation entry 2127 in the panel certificates modulo 83. -/
def e83_2127 : Entry := ⟨((126,1218,225),(-1050,225,-630),(-657,-126,1050)),0,1,19⟩
/-- Rotation entry 2128 in the panel certificates modulo 83. -/
def e83_2128 : Entry := ⟨((975,450,630),(-18,1026,-705),(-774,543,810)),0,1,26⟩
/-- Rotation entry 2129 in the panel certificates modulo 83. -/
def e83_2129 : Entry := ⟨((-18,-774,975),(705,-810,-630),(-1026,-543,-450)),0,1,40⟩
/-- Rotation entry 2130 in the panel certificates modulo 83. -/
def e83_2130 : Entry := ⟨((-591,1062,-270),(810,630,705),(-738,-159,990)),0,1,43⟩
/-- Rotation entry 2131 in the panel certificates modulo 83. -/
def e83_2131 : Entry := ⟨((-81,942,810),(1242,81,30),(-30,810,-945)),0,1,49⟩
/-- Rotation entry 2132 in the panel certificates modulo 83. -/
def e83_2132 : Entry := ⟨((738,159,990),(591,-1062,-270),(810,630,-705)),0,1,53⟩
/-- Rotation entry 2133 in the panel certificates modulo 83. -/
def e83_2133 : Entry := ⟨((-1158,81,-450),(270,1110,-495),(-369,558,1050)),0,1,76⟩
/-- Rotation entry 2134 in the panel certificates modulo 83. -/
def e83_2134 : Entry := ⟨((270,369,1158),(495,1050,-450),(-1110,558,81)),0,6,19⟩
/-- Rotation entry 2135 in the panel certificates modulo 83. -/
def e83_2135 : Entry := ⟨((620,-100,1075),(-205,-1228,4),(1060,-179,-628)),2,6,37⟩
/-- Rotation entry 2136 in the panel certificates modulo 83. -/
def e83_2136 : Entry := ⟨((-945,510,-630),(510,-378,-1071),(630,1071,-78)),0,6,53⟩
/-- Rotation entry 2137 in the panel certificates modulo 83. -/
def e83_2137 : Entry := ⟨((-920,-835,80),(355,-280,1160),(-760,880,445)),4,0,5⟩
/-- Rotation entry 2138 in the panel certificates modulo 83. -/
def e83_2138 : Entry := ⟨((-1215,-198,186),(30,-945,-810),(270,-786,927)),0,5,53⟩
/-- Rotation entry 2139 in the panel certificates modulo 83. -/
def e83_2139 : Entry := ⟨((-395,1060,-520),(740,-205,-980),(-920,-620,-565)),2,0,27⟩
/-- Rotation entry 2140 in the panel certificates modulo 83. -/
def e83_2140 : Entry := ⟨((-445,-760,880),(-80,-920,-835),(-1160,355,-280)),2,0,28⟩
/-- Rotation entry 2141 in the panel certificates modulo 83. -/
def e83_2141 : Entry := ⟨((-115,1220,220),(-1180,-40,-395),(380,245,-1160)),2,0,70⟩
/-- Rotation entry 2142 in the panel certificates modulo 83. -/
def e83_2142 : Entry := ⟨((-800,-620,725),(380,-1075,-500),(875,-100,880)),2,0,71⟩
/-- Rotation entry 2143 in the panel certificates modulo 83. -/
def e83_2143 : Entry := ⟨((630,225,1050),(945,462,-666),(-510,1134,63)),0,6,21⟩
/-- Rotation entry 2144 in the panel certificates modulo 83. -/
def e83_2144 : Entry := ⟨((1162,166,-415),(415,-830,830),(166,913,830)),2,1,0⟩
/-- Rotation entry 2145 in the panel certificates modulo 83. -/
def e83_2145 : Entry := ⟨((-630,-450,-975),(-1050,495,450),(225,1050,-630)),0,0,6⟩
/-- Rotation entry 2146 in the panel certificates modulo 83. -/
def e83_2146 : Entry := ⟨((1215,-270,30),(270,1185,-270),(-30,-270,-1215)),0,0,30⟩
/-- Rotation entry 2147 in the panel certificates modulo 83. -/
def e83_2147 : Entry := ⟨((-270,1185,-270),(-1215,-270,30),(30,-270,-1215)),0,0,35⟩
/-- Rotation entry 2148 in the panel certificates modulo 83. -/
def e83_2148 : Entry := ⟨((-810,30,-945),(630,945,-510),(705,-810,-630)),0,0,40⟩
/-- Rotation entry 2149 in the panel certificates modulo 83. -/
def e83_2149 : Entry := ⟨((810,-630,-705),(-30,-945,810),(945,510,630)),0,0,46⟩
/-- Rotation entry 2150 in the panel certificates modulo 83. -/
def e83_2150 : Entry := ⟨((-630,510,-945),(-705,630,810),(810,945,-30)),0,0,57⟩
/-- Rotation entry 2151 in the panel certificates modulo 83. -/
def e83_2151 : Entry := ⟨((630,510,-945),(705,630,810),(-810,945,-30)),0,0,60⟩
/-- Rotation entry 2152 in the panel certificates modulo 83. -/
def e83_2152 : Entry := ⟨((495,1110,-270),(-570,495,990),(-990,270,-705)),0,0,72⟩
/-- Rotation entry 2153 in the panel certificates modulo 83. -/
def e83_2153 : Entry := ⟨((990,570,495),(-705,990,270),(270,495,-1110)),0,0,75⟩
/-- Rotation entry 2154 in the panel certificates modulo 83. -/
def e83_2154 : Entry := ⟨((-640,220,-1045),(-1045,-380,560),(220,-1165,-380)),3,0,11⟩
/-- Rotation entry 2155 in the panel certificates modulo 83. -/
def e83_2155 : Entry := ⟨((1180,-340,205),(-235,-80,1220),(320,1195,140)),3,0,14⟩
/-- Rotation entry 2156 in the panel certificates modulo 83. -/
def e83_2156 : Entry := ⟨((1165,-220,-380),(380,1045,560),(-220,640,-1045)),3,0,19⟩
/-- Rotation entry 2157 in the panel certificates modulo 83. -/
def e83_2157 : Entry := ⟨((-205,340,-1180),(140,1195,320),(-1220,80,235)),3,0,28⟩
/-- Rotation entry 2158 in the panel certificates modulo 83. -/
def e83_2158 : Entry := ⟨((980,565,-520),(740,-920,395),(-205,-620,-1060)),3,0,32⟩
/-- Rotation entry 2159 in the panel certificates modulo 83. -/
def e83_2159 : Entry := ⟨((-280,880,-835),(-1160,-445,-80),(355,-760,-920)),3,0,38⟩
/-- Rotation entry 2160 in the panel certificates modulo 83. -/
def e83_2160 : Entry := ⟨((100,-1075,-620),(-880,-500,725),(-875,380,-800)),3,0,43⟩
/-- Rotation entry 2161 in the panel certificates modulo 83. -/
def e83_2161 : Entry := ⟨((500,-380,-1075),(725,-800,620),(-880,-875,-100)),3,0,81⟩
/-- Rotation entry 2162 in the panel certificates modulo 83. -/
def e83_2162 : Entry := ⟨((1185,-270,270),(-378,-954,705),(54,-753,-990)),0,1,3⟩
/-- Rotation entry 2163 in the panel certificates modulo 83. -/
def e83_2163 : Entry := ⟨((1134,-63,510),(-225,1050,630),(462,666,-945)),0,1,12⟩
/-- Rotation entry 2164 in the panel certificates modulo 83. -/
def e83_2164 : Entry := ⟨((18,-1026,-705),(-774,543,-810),(975,450,-630)),0,1,25⟩
/-- Rotation entry 2165 in the panel certificates modulo 83. -/
def e83_2165 : Entry := ⟨((-78,1071,-630),(-630,510,945),(-1071,-378,-510)),0,1,39⟩
/-- Rotation entry 2166 in the panel certificates modulo 83. -/
def e83_2166 : Entry := ⟨((510,-945,-630),(-1134,-462,-225),(-63,666,-1050)),0,1,44⟩
/-- Rotation entry 2167 in the panel certificates modulo 83. -/
def e83_2167 : Entry := ⟨((1242,81,30),(-81,942,810),(30,-810,945)),0,1,49⟩
/-- Rotation entry 2168 in the panel certificates modulo 83. -/
def e83_2168 : Entry := ⟨((495,-990,-570),(726,-207,990),(882,726,-495)),0,1,66⟩
/-- Rotation entry 2169 in the panel certificates modulo 83. -/
def e83_2169 : Entry := ⟨((990,495,-570),(-726,882,-495),(207,726,990)),0,1,74⟩
/-- Rotation entry 2170 in the panel certificates modulo 83. -/
def e83_2170 : Entry := ⟨((157,-424,-1160),(-920,740,-395),(-824,-907,220)),3,1,31⟩
/-- Rotation entry 2171 in the panel certificates modulo 83. -/
def e83_2171 : Entry := ⟨((1136,-452,-235),(-445,-1160,80),(248,-11,1220)),3,1,41⟩
/-- Rotation entry 2172 in the panel certificates modulo 83. -/
def e83_2172 : Entry := ⟨((-619,208,-1060),(-1040,-445,520),(-292,1144,395)),3,1,78⟩
/-- Rotation entry 2173 in the panel certificates modulo 83. -/
def e83_2173 : Entry := ⟨((630,-450,-975),(1050,495,450),(-225,1050,-630)),0,0,11⟩
/-- Rotation entry 2174 in the panel certificates modulo 83. -/
def e83_2174 : Entry := ⟨((1180,-340,205),(-320,-1195,-140),(235,80,-1220)),3,0,14⟩
/-- Rotation entry 2175 in the panel certificates modulo 83. -/
def e83_2175 : Entry := ⟨((1195,-340,-80),(140,205,1220),(-320,-1180,235)),3,0,37⟩
/-- Rotation entry 2176 in the panel certificates modulo 83. -/
def e83_2176 : Entry := ⟨((-605,1040,-320),(320,520,1085),(1040,445,-520)),3,0,78⟩
/-- Rotation entry 2177 in the panel certificates modulo 83. -/
def e83_2177 : Entry := ⟨((913,-166,-830),(-166,1162,-415),(830,415,830)),3,1,0⟩
/-- Rotation entry 2178 in the panel certificates modulo 83. -/
def e83_2178 : Entry := ⟨((415,166,-1162),(-830,913,-166),(830,830,415)),2,5,0⟩
/-- Rotation entry 2179 in the panel certificates modulo 83. -/
def e83_2179 : Entry := ⟨((630,-510,-945),(810,945,30),(705,-630,810)),0,0,39⟩
/-- Rotation entry 2180 in the panel certificates modulo 83. -/
def e83_2180 : Entry := ⟨((-810,-630,-705),(30,-945,810),(-945,510,630)),0,0,43⟩
/-- Rotation entry 2181 in the panel certificates modulo 83. -/
def e83_2181 : Entry := ⟨((245,1000,-700),(-1000,-245,-700),(700,-700,-755)),3,0,33⟩
/-- Rotation entry 2182 in the panel certificates modulo 83. -/
def e83_2182 : Entry := ⟨((605,640,-880),(-880,880,35),(-640,-605,-880)),3,0,34⟩
/-- Rotation entry 2183 in the panel certificates modulo 83. -/
def e83_2183 : Entry := ⟨((620,100,-1075),(800,-875,380),(725,880,500)),3,0,40⟩
/-- Rotation entry 2184 in the panel certificates modulo 83. -/
def e83_2184 : Entry := ⟨((-880,280,-835),(-445,-1160,80),(-760,355,920)),3,0,41⟩
/-- Rotation entry 2185 in the panel certificates modulo 83. -/
def e83_2185 : Entry := ⟨((1220,-140,-205),(80,1195,-340),(-235,-320,-1180)),3,0,48⟩
/-- Rotation entry 2186 in the panel certificates modulo 83. -/
def e83_2186 : Entry := ⟨((100,-880,-875),(1075,500,-380),(-620,725,-800)),3,0,76⟩
/-- Rotation entry 2187 in the panel certificates modulo 83. -/
def e83_2187 : Entry := ⟨((1110,513,234),(495,-1134,138),(270,-30,-1215)),0,5,3⟩
/-- Rotation entry 2188 in the panel certificates modulo 83. -/
def e83_2188 : Entry := ⟨((-270,-270,-1185),(-705,-954,378),(-990,753,54)),0,5,31⟩
/-- Rotation entry 2189 in the panel certificates modulo 83. -/
def e83_2189 : Entry := ⟨((990,-738,-159),(705,810,630),(270,591,-1062)),0,5,37⟩
/-- Rotation entry 2190 in the panel certificates modulo 83. -/
def e83_2190 : Entry := ⟨((990,-207,-726),(495,-726,882),(570,990,495)),0,5,64⟩
/-- Rotation entry 2191 in the panel certificates modulo 83. -/
def e83_2191 : Entry := ⟨((-30,-513,-1134),(270,-1110,495),(1215,234,-138)),0,5,77⟩
/-- Rotation entry 2192 in the panel certificates modulo 83. -/
def e83_2192 : Entry := ⟨((830,-415,-830),(415,1162,-166),(-830,166,-913)),2,6,0⟩
/-- Rotation entry 2193 in the panel certificates modulo 83. -/
def e83_2193 : Entry := ⟨((-830,-415,-830),(-415,1162,-166),(830,166,-913)),3,6,0⟩
/-- Rotation entry 2194 in the panel certificates modulo 83. -/
def e83_2194 : Entry := ⟨((-415,166,-1162),(830,913,-166),(-830,830,415)),3,5,0⟩
/-- Rotation entry 2195 in the panel certificates modulo 83. -/
def e83_2195 : Entry := ⟨((270,1185,-270),(1215,-270,30),(-30,-270,-1215)),0,0,30⟩
/-- Rotation entry 2196 in the panel certificates modulo 83. -/
def e83_2196 : Entry := ⟨((-1215,-270,30),(-270,1185,-270),(30,-270,-1215)),0,0,35⟩
/-- Rotation entry 2197 in the panel certificates modulo 83. -/
def e83_2197 : Entry := ⟨((-630,-510,-945),(-810,945,30),(-705,-630,810)),0,0,38⟩
/-- Rotation entry 2198 in the panel certificates modulo 83. -/
def e83_2198 : Entry := ⟨((-495,1110,-270),(570,495,990),(990,270,-705)),0,0,69⟩
/-- Rotation entry 2199 in the panel certificates modulo 83. -/
def e83_2199 : Entry := ⟨((-605,640,-880),(880,880,35),(640,-605,-880)),2,0,31⟩
/-- Rotation entry 2200 in the panel certificates modulo 83. -/
def e83_2200 : Entry := ⟨((-245,1000,-700),(1000,-245,-700),(-700,-700,-755)),2,0,32⟩
/-- Rotation entry 2201 in the panel certificates modulo 83. -/
def e83_2201 : Entry := ⟨((-980,565,-520),(-740,-920,395),(205,-620,-1060)),2,0,33⟩
/-- Rotation entry 2202 in the panel certificates modulo 83. -/
def e83_2202 : Entry := ⟨((-620,100,-1075),(-800,-875,380),(-725,880,500)),2,0,37⟩
/-- Rotation entry 2203 in the panel certificates modulo 83. -/
def e83_2203 : Entry := ⟨((280,880,-835),(1160,-445,-80),(-355,-760,-920)),2,0,39⟩
/-- Rotation entry 2204 in the panel certificates modulo 83. -/
def e83_2204 : Entry := ⟨((-1220,-140,-205),(-80,1195,-340),(235,-320,-1180)),2,0,41⟩
/-- Rotation entry 2205 in the panel certificates modulo 83. -/
def e83_2205 : Entry := ⟨((880,280,-835),(445,-1160,80),(760,355,920)),2,0,48⟩
/-- Rotation entry 2206 in the panel certificates modulo 83. -/
def e83_2206 : Entry := ⟨((605,1040,-320),(-320,520,1085),(-1040,445,-520)),2,0,75⟩
/-- Rotation entry 2207 in the panel certificates modulo 83. -/
def e83_2207 : Entry := ⟨((-100,-880,-875),(-1075,500,-380),(620,725,-800)),2,0,77⟩
/-- Rotation entry 2208 in the panel certificates modulo 83. -/
def e83_2208 : Entry := ⟨((-1110,513,234),(-495,-1134,138),(-270,-30,-1215)),0,5,2⟩
/-- Rotation entry 2209 in the panel certificates modulo 83. -/
def e83_2209 : Entry := ⟨((270,-270,-1185),(705,-954,378),(990,753,54)),0,5,34⟩
/-- Rotation entry 2210 in the panel certificates modulo 83. -/
def e83_2210 : Entry := ⟨((-990,-738,-159),(-705,810,630),(-270,591,-1062)),0,5,40⟩
/-- Rotation entry 2211 in the panel certificates modulo 83. -/
def e83_2211 : Entry := ⟨((-990,-207,-726),(-495,-726,882),(-570,990,495)),0,5,65⟩
/-- Rotation entry 2212 in the panel certificates modulo 83. -/
def e83_2212 : Entry := ⟨((30,-513,-1134),(-270,-1110,495),(-1215,234,-138)),0,5,76⟩
/-- Rotation entry 2213 in the panel certificates modulo 83. -/
def e83_2213 : Entry := ⟨((-1162,166,-415),(-415,-830,830),(-166,913,830)),3,4,0⟩
/-- Rotation entry 2214 in the panel certificates modulo 83. -/
def e83_2214 : Entry := ⟨((-913,-166,-830),(166,1162,-415),(-830,415,830)),2,4,0⟩
/-- Rotation entry 2215 in the panel certificates modulo 83. -/
def e83_2215 : Entry := ⟨((810,30,-945),(-630,945,-510),(-705,-810,-630)),0,0,37⟩
/-- Rotation entry 2216 in the panel certificates modulo 83. -/
def e83_2216 : Entry := ⟨((-990,570,495),(705,990,270),(-270,495,-1110)),0,0,78⟩
/-- Rotation entry 2217 in the panel certificates modulo 83. -/
def e83_2217 : Entry := ⟨((-1180,-340,205),(320,-1195,-140),(-235,80,-1220)),2,0,19⟩
/-- Rotation entry 2218 in the panel certificates modulo 83. -/
def e83_2218 : Entry := ⟨((-1195,-340,-80),(-140,205,1220),(320,-1180,235)),2,0,40⟩
/-- Rotation entry 2219 in the panel certificates modulo 83. -/
def e83_2219 : Entry := ⟨((-100,-1075,-620),(880,-500,725),(875,380,-800)),2,0,46⟩
/-- Rotation entry 2220 in the panel certificates modulo 83. -/
def e83_2220 : Entry := ⟨((-500,-380,-1075),(-725,-800,620),(880,-875,-100)),2,0,84⟩
/-- Rotation entry 2221 in the panel certificates modulo 83. -/
def e83_2221 : Entry := ⟨((-1185,-270,270),(378,-954,705),(-54,-753,-990)),0,4,2⟩
/-- Rotation entry 2222 in the panel certificates modulo 83. -/
def e83_2222 : Entry := ⟨((-18,-1026,-705),(774,543,-810),(-975,450,-630)),0,4,24⟩
/-- Rotation entry 2223 in the panel certificates modulo 83. -/
def e83_2223 : Entry := ⟨((78,1071,-630),(630,510,945),(1071,-378,-510)),0,4,38⟩
/-- Rotation entry 2224 in the panel certificates modulo 83. -/
def e83_2224 : Entry := ⟨((-510,-945,-630),(1134,-462,-225),(63,666,-1050)),0,4,45⟩
/-- Rotation entry 2225 in the panel certificates modulo 83. -/
def e83_2225 : Entry := ⟨((-495,-990,-570),(-726,-207,990),(-882,726,-495)),0,4,63⟩
/-- Rotation entry 2226 in the panel certificates modulo 83. -/
def e83_2226 : Entry := ⟨((-157,-424,-1160),(920,740,-395),(824,-907,220)),2,4,34⟩
/-- Rotation entry 2227 in the panel certificates modulo 83. -/
def e83_2227 : Entry := ⟨((640,220,-1045),(1045,-380,560),(-220,-1165,-380)),2,0,6⟩
/-- Rotation entry 2228 in the panel certificates modulo 83. -/
def e83_2228 : Entry := ⟨((-1165,-220,-380),(-380,1045,560),(220,640,-1045)),2,0,14⟩
/-- Rotation entry 2229 in the panel certificates modulo 83. -/
def e83_2229 : Entry := ⟨((-1180,-340,205),(235,-80,1220),(-320,1195,140)),2,0,19⟩
/-- Rotation entry 2230 in the panel certificates modulo 83. -/
def e83_2230 : Entry := ⟨((205,340,-1180),(-140,1195,320),(1220,80,235)),2,0,21⟩
/-- Rotation entry 2231 in the panel certificates modulo 83. -/
def e83_2231 : Entry := ⟨((-1134,-63,510),(225,1050,630),(-462,666,-945)),0,4,5⟩
/-- Rotation entry 2232 in the panel certificates modulo 83. -/
def e83_2232 : Entry := ⟨((-1242,81,30),(81,942,810),(-30,-810,945)),0,4,56⟩
/-- Rotation entry 2233 in the panel certificates modulo 83. -/
def e83_2233 : Entry := ⟨((-990,495,-570),(726,882,-495),(207,-726,-990)),0,4,79⟩
/-- Rotation entry 2234 in the panel certificates modulo 83. -/
def e83_2234 : Entry := ⟨((-1136,-452,-235),(445,-1160,80),(-248,-11,1220)),2,4,48⟩
/-- Rotation entry 2235 in the panel certificates modulo 83. -/
def e83_2235 : Entry := ⟨((619,208,-1060),(1040,-445,520),(292,1144,395)),2,4,75⟩
/-- Rotation entry 2236 in the panel certificates modulo 83. -/
def e83_2236 : Entry := ⟨((166,830,-913),(415,830,830),(1162,-415,-166)),4,3,0⟩
/-- Rotation entry 2237 in the panel certificates modulo 83. -/
def e83_2237 : Entry := ⟨((-166,-913,830),(-415,830,830),(-1162,-166,-415)),1,1,0⟩
/-- Rotation entry 2238 in the panel certificates modulo 83. -/
def e83_2238 : Entry := ⟨((340,1180,-205),(80,-235,-1220),(1195,-320,140)),2,0,12⟩
/-- Rotation entry 2239 in the panel certificates modulo 83. -/
def e83_2239 : Entry := ⟨((-445,1040,520),(520,-320,1085),(-1040,-605,320)),2,0,64⟩
/-- Rotation entry 2240 in the panel certificates modulo 83. -/
def e83_2240 : Entry := ⟨((1062,270,-591),(630,-705,810),(159,990,738)),0,3,50⟩
/-- Rotation entry 2241 in the panel certificates modulo 83. -/
def e83_2241 : Entry := ⟨((810,945,-30),(81,-30,1242),(-942,810,81)),0,3,57⟩
/-- Rotation entry 2242 in the panel certificates modulo 83. -/
def e83_2242 : Entry := ⟨((270,1215,-30),(-1110,234,-513),(495,-138,-1134)),0,5,4⟩
/-- Rotation entry 2243 in the panel certificates modulo 83. -/
def e83_2243 : Entry := ⟨((30,1242,81),(945,30,-810),(-810,81,-942)),0,5,45⟩
/-- Rotation entry 2244 in the panel certificates modulo 83. -/
def e83_2244 : Entry := ⟨((-340,1180,-205),(-80,-235,-1220),(-1195,-320,140)),3,0,5⟩
/-- Rotation entry 2245 in the panel certificates modulo 83. -/
def e83_2245 : Entry := ⟨((445,1040,520),(-520,-320,1085),(1040,-605,320)),3,0,65⟩
/-- Rotation entry 2246 in the panel certificates modulo 83. -/
def e83_2246 : Entry := ⟨((-1062,270,-591),(-630,-705,810),(-159,990,738)),0,2,55⟩
/-- Rotation entry 2247 in the panel certificates modulo 83. -/
def e83_2247 : Entry := ⟨((-810,945,-30),(-81,-30,1242),(942,810,81)),0,2,60⟩
/-- Rotation entry 2248 in the panel certificates modulo 83. -/
def e83_2248 : Entry := ⟨((-270,1215,-30),(1110,234,-513),(-495,-138,-1134)),0,5,1⟩
/-- Rotation entry 2249 in the panel certificates modulo 83. -/
def e83_2249 : Entry := ⟨((-30,1242,81),(-945,30,-810),(810,81,-942)),0,5,44⟩
/-- Rotation entry 2250 in the panel certificates modulo 83. -/
def e83_2250 : Entry := ⟨((-415,-830,830),(-1162,166,-415),(166,-913,-830)),3,4,0⟩
/-- Rotation entry 2251 in the panel certificates modulo 83. -/
def e83_2251 : Entry := ⟨((-220,-640,1045),(1165,220,380),(380,-1045,-560)),2,0,14⟩
/-- Rotation entry 2252 in the panel certificates modulo 83. -/
def e83_2252 : Entry := ⟨((220,-395,1160),(115,1180,380),(-1220,40,245)),2,0,38⟩
/-- Rotation entry 2253 in the panel certificates modulo 83. -/
def e83_2253 : Entry := ⟨((40,-1220,245),(-1180,-115,-380),(-395,220,1160)),2,0,55⟩
/-- Rotation entry 2254 in the panel certificates modulo 83. -/
def e83_2254 : Entry := ⟨((395,-40,1180),(1160,245,-380),(220,-1220,-115)),2,0,82⟩
/-- Rotation entry 2255 in the panel certificates modulo 83. -/
def e83_2255 : Entry := ⟨((-378,-954,705),(-1185,270,-270),(-54,753,990)),0,1,3⟩
/-- Rotation entry 2256 in the panel certificates modulo 83. -/
def e83_2256 : Entry := ⟨((1050,-225,-630),(-657,-126,-1050),(-126,-1218,225)),0,1,20⟩
/-- Rotation entry 2257 in the panel certificates modulo 83. -/
def e83_2257 : Entry := ⟨((402,-639,990),(450,1050,495),(-1089,198,570)),0,1,22⟩
/-- Rotation entry 2258 in the panel certificates modulo 83. -/
def e83_2258 : Entry := ⟨((975,450,630),(-18,1026,-705),(774,-543,-810)),0,1,26⟩
/-- Rotation entry 2259 in the panel certificates modulo 83. -/
def e83_2259 : Entry := ⟨((510,-945,630),(-63,666,1050),(-1134,-462,225)),0,1,54⟩
/-- Rotation entry 2260 in the panel certificates modulo 83. -/
def e83_2260 : Entry := ⟨((270,-990,-705),(591,738,-810),(1062,-159,630)),0,1,67⟩
/-- Rotation entry 2261 in the panel certificates modulo 83. -/
def e83_2261 : Entry := ⟨((738,-591,810),(990,270,-705),(159,1062,630)),0,1,69⟩
/-- Rotation entry 2262 in the panel certificates modulo 83. -/
def e83_2262 : Entry := ⟨((639,-198,-1050),(990,570,495),(402,-1089,450)),0,1,75⟩
/-- Rotation entry 2263 in the panel certificates modulo 83. -/
def e83_2263 : Entry := ⟨((-378,-54,1185),(705,990,270),(954,-753,270)),0,1,78⟩
/-- Rotation entry 2264 in the panel certificates modulo 83. -/
def e83_2264 : Entry := ⟨((954,-753,-270),(-378,-54,-1185),(-705,-990,270)),0,1,80⟩
/-- Rotation entry 2265 in the panel certificates modulo 83. -/
def e83_2265 : Entry := ⟨((1242,30,81),(30,945,-810),(-81,810,942)),0,2,46⟩
/-- Rotation entry 2266 in the panel certificates modulo 83. -/
def e83_2266 : Entry := ⟨((-81,-810,942),(-1242,30,-81),(-30,945,810)),0,2,53⟩
/-- Rotation entry 2267 in the panel certificates modulo 83. -/
def e83_2267 : Entry := ⟨((810,705,630),(591,270,-1062),(738,-990,159)),0,2,56⟩
/-- Rotation entry 2268 in the panel certificates modulo 83. -/
def e83_2268 : Entry := ⟨((705,-630,-810),(-18,975,-774),(1026,450,543)),0,2,57⟩
/-- Rotation entry 2269 in the panel certificates modulo 83. -/
def e83_2269 : Entry := ⟨((-54,-1185,378),(-753,-270,-954),(-990,270,705)),0,2,61⟩
/-- Rotation entry 2270 in the panel certificates modulo 83. -/
def e83_2270 : Entry := ⟨((495,-570,-990),(726,990,-207),(882,-495,726)),0,2,84⟩
/-- Rotation entry 2271 in the panel certificates modulo 83. -/
def e83_2271 : Entry := ⟨((1048,-611,-280),(565,520,980),(364,952,-715)),2,1,29⟩
/-- Rotation entry 2272 in the panel certificates modulo 83. -/
def e83_2272 : Entry := ⟨((415,-830,830),(1162,166,-415),(-166,-913,-830)),2,1,0⟩
/-- Rotation entry 2273 in the panel certificates modulo 83. -/
def e83_2273 : Entry := ⟨((220,-640,1045),(-1165,220,380),(-380,-1045,-560)),3,0,19⟩
/-- Rotation entry 2274 in the panel certificates modulo 83. -/
def e83_2274 : Entry := ⟨((-220,-395,1160),(-115,1180,380),(1220,40,245)),3,0,39⟩
/-- Rotation entry 2275 in the panel certificates modulo 83. -/
def e83_2275 : Entry := ⟨((-40,-1220,245),(1180,-115,-380),(395,220,1160)),3,0,50⟩
/-- Rotation entry 2276 in the panel certificates modulo 83. -/
def e83_2276 : Entry := ⟨((-395,-40,1180),(-1160,245,-380),(-220,-1220,-115)),3,0,83⟩
/-- Rotation entry 2277 in the panel certificates modulo 83. -/
def e83_2277 : Entry := ⟨((81,-1110,-558),(1158,270,-369),(450,-495,1050)),0,3,23⟩
/-- Rotation entry 2278 in the panel certificates modulo 83. -/
def e83_2278 : Entry := ⟨((-1242,30,81),(-30,945,-810),(81,810,942)),0,3,43⟩
/-- Rotation entry 2279 in the panel certificates modulo 83. -/
def e83_2279 : Entry := ⟨((-810,705,630),(591,-270,1062),(-738,-990,159)),0,3,49⟩
/-- Rotation entry 2280 in the panel certificates modulo 83. -/
def e83_2280 : Entry := ⟨((81,-810,942),(1242,30,-81),(30,945,810)),0,3,52⟩
/-- Rotation entry 2281 in the panel certificates modulo 83. -/
def e83_2281 : Entry := ⟨((-705,-630,-810),(18,975,-774),(-1026,450,543)),0,3,60⟩
/-- Rotation entry 2282 in the panel certificates modulo 83. -/
def e83_2282 : Entry := ⟨((81,-450,-1158),(1110,-495,270),(-558,-1050,369)),0,3,62⟩
/-- Rotation entry 2283 in the panel certificates modulo 83. -/
def e83_2283 : Entry := ⟨((54,-1185,378),(753,-270,-954),(990,270,705)),0,3,68⟩
/-- Rotation entry 2284 in the panel certificates modulo 83. -/
def e83_2284 : Entry := ⟨((-990,-570,495),(726,-495,882),(-207,990,726)),0,3,73⟩
/-- Rotation entry 2285 in the panel certificates modulo 83. -/
def e83_2285 : Entry := ⟨((-270,-495,1110),(1158,-450,81),(-369,-1050,-558)),0,3,75⟩
/-- Rotation entry 2286 in the panel certificates modulo 83. -/
def e83_2286 : Entry := ⟨((-495,-570,-990),(-726,990,-207),(-882,-495,726)),0,3,81⟩
/-- Rotation entry 2287 in the panel certificates modulo 83. -/
def e83_2287 : Entry := ⟨((-1050,-225,-630),(657,-126,-1050),(126,-1218,225)),0,4,13⟩
/-- Rotation entry 2288 in the panel certificates modulo 83. -/
def e83_2288 : Entry := ⟨((-510,-945,630),(63,666,1050),(1134,-462,225)),0,4,51⟩
/-- Rotation entry 2289 in the panel certificates modulo 83. -/
def e83_2289 : Entry := ⟨((-738,-591,810),(-990,270,-705),(-159,1062,630)),0,4,72⟩
/-- Rotation entry 2290 in the panel certificates modulo 83. -/
def e83_2290 : Entry := ⟨((-639,-198,-1050),(-990,570,495),(-402,-1089,450)),0,4,78⟩
/-- Rotation entry 2291 in the panel certificates modulo 83. -/
def e83_2291 : Entry := ⟨((340,-205,1180),(80,-1220,-235),(1195,140,-320)),3,0,10⟩
/-- Rotation entry 2292 in the panel certificates modulo 83. -/
def e83_2292 : Entry := ⟨((-445,520,1040),(520,1085,-320),(-1040,320,-605)),3,0,69⟩
/-- Rotation entry 2293 in the panel certificates modulo 83. -/
def e83_2293 : Entry := ⟨((810,-30,945),(81,1242,-30),(-942,81,810)),0,4,40⟩
/-- Rotation entry 2294 in the panel certificates modulo 83. -/
def e83_2294 : Entry := ⟨((1062,-591,270),(630,810,-705),(159,738,990)),0,4,44⟩
/-- Rotation entry 2295 in the panel certificates modulo 83. -/
def e83_2295 : Entry := ⟨((270,-30,1215),(-1110,-513,234),(495,-1134,-138)),0,6,4⟩
/-- Rotation entry 2296 in the panel certificates modulo 83. -/
def e83_2296 : Entry := ⟨((30,81,1242),(945,-810,30),(-810,-942,81)),0,6,55⟩
/-- Rotation entry 2297 in the panel certificates modulo 83. -/
def e83_2297 : Entry := ⟨((-340,-205,1180),(-80,-1220,-235),(-1195,140,-320)),2,0,7⟩
/-- Rotation entry 2298 in the panel certificates modulo 83. -/
def e83_2298 : Entry := ⟨((445,520,1040),(-520,1085,-320),(1040,320,-605)),2,0,72⟩
/-- Rotation entry 2299 in the panel certificates modulo 83. -/
def e83_2299 : Entry := ⟨((-810,-30,945),(-81,1242,-30),(942,81,810)),0,1,37⟩
/-- Rotation entry 2300 in the panel certificates modulo 83. -/
def e83_2300 : Entry := ⟨((-1062,-591,270),(-630,810,-705),(-159,738,990)),0,1,45⟩
/-- Rotation entry 2301 in the panel certificates modulo 83. -/
def e83_2301 : Entry := ⟨((-270,-30,1215),(1110,-513,234),(-495,-1134,-138)),0,6,1⟩
/-- Rotation entry 2302 in the panel certificates modulo 83. -/
def e83_2302 : Entry := ⟨((-30,81,1242),(-945,-810,30),(810,-942,81)),0,6,50⟩
/-- Rotation entry 2303 in the panel certificates modulo 83. -/
def e83_2303 : Entry := ⟨((-415,830,-830),(-1162,-415,166),(166,-830,-913)),2,3,0⟩
/-- Rotation entry 2304 in the panel certificates modulo 83. -/
def e83_2304 : Entry := ⟨((1110,270,-495),(495,-990,570),(-270,-705,-990)),0,0,83⟩
/-- Rotation entry 2305 in the panel certificates modulo 83. -/
def e83_2305 : Entry := ⟨((-220,1045,-640),(1165,380,220),(380,-560,-1045)),3,0,17⟩
/-- Rotation entry 2306 in the panel certificates modulo 83. -/
def e83_2306 : Entry := ⟨((40,245,-1220),(-1180,-380,-115),(-395,1160,220)),3,0,45⟩
/-- Rotation entry 2307 in the panel certificates modulo 83. -/
def e83_2307 : Entry := ⟨((220,1160,-395),(115,380,1180),(-1220,245,40)),3,0,58⟩
/-- Rotation entry 2308 in the panel certificates modulo 83. -/
def e83_2308 : Entry := ⟨((395,1180,-40),(1160,-380,245),(220,-115,-1220)),3,0,67⟩
/-- Rotation entry 2309 in the panel certificates modulo 83. -/
def e83_2309 : Entry := ⟨((-81,-558,-1110),(-1158,-369,270),(-450,1050,-495)),0,1,28⟩
/-- Rotation entry 2310 in the panel certificates modulo 83. -/
def e83_2310 : Entry := ⟨((705,-810,-630),(-18,-774,975),(1026,543,450)),0,1,40⟩
/-- Rotation entry 2311 in the panel certificates modulo 83. -/
def e83_2311 : Entry := ⟨((810,630,705),(-591,1062,-270),(738,159,-990)),0,1,43⟩
/-- Rotation entry 2312 in the panel certificates modulo 83. -/
def e83_2312 : Entry := ⟨((-81,942,-810),(-1242,-81,30),(-30,810,945)),0,1,47⟩
/-- Rotation entry 2313 in the panel certificates modulo 83. -/
def e83_2313 : Entry := ⟨((1242,81,30),(30,-810,945),(-81,942,810)),0,1,49⟩
/-- Rotation entry 2314 in the panel certificates modulo 83. -/
def e83_2314 : Entry := ⟨((-54,378,-1185),(-753,-954,-270),(-990,705,270)),0,1,70⟩
/-- Rotation entry 2315 in the panel certificates modulo 83. -/
def e83_2315 : Entry := ⟨((270,1110,-495),(-1158,81,-450),(369,-558,-1050)),0,1,76⟩
/-- Rotation entry 2316 in the panel certificates modulo 83. -/
def e83_2316 : Entry := ⟨((-81,-1158,-450),(-1110,270,-495),(558,369,-1050)),0,1,82⟩
/-- Rotation entry 2317 in the panel certificates modulo 83. -/
def e83_2317 : Entry := ⟨((1050,-630,-225),(-657,-1050,-126),(-126,225,-1218)),0,2,18⟩
/-- Rotation entry 2318 in the panel certificates modulo 83. -/
def e83_2318 : Entry := ⟨((510,630,-945),(-63,1050,666),(-1134,225,-462)),0,2,41⟩
/-- Rotation entry 2319 in the panel certificates modulo 83. -/
def e83_2319 : Entry := ⟨((738,810,-591),(990,-705,270),(159,630,1062)),0,2,64⟩
/-- Rotation entry 2320 in the panel certificates modulo 83. -/
def e83_2320 : Entry := ⟨((639,-1050,-198),(990,495,570),(402,450,-1089)),0,2,77⟩
/-- Rotation entry 2321 in the panel certificates modulo 83. -/
def e83_2321 : Entry := ⟨((415,830,-830),(1162,-415,166),(-166,-830,-913)),3,2,0⟩
/-- Rotation entry 2322 in the panel certificates modulo 83. -/
def e83_2322 : Entry := ⟨((-1110,270,-495),(-495,-990,570),(270,-705,-990)),0,0,82⟩
/-- Rotation entry 2323 in the panel certificates modulo 83. -/
def e83_2323 : Entry := ⟨((220,1045,-640),(-1165,380,220),(-380,-560,-1045)),2,0,16⟩
/-- Rotation entry 2324 in the panel certificates modulo 83. -/
def e83_2324 : Entry := ⟨((-40,245,-1220),(1180,-380,-115),(395,1160,220)),2,0,44⟩
/-- Rotation entry 2325 in the panel certificates modulo 83. -/
def e83_2325 : Entry := ⟨((-220,1160,-395),(-115,380,1180),(1220,245,40)),2,0,59⟩
/-- Rotation entry 2326 in the panel certificates modulo 83. -/
def e83_2326 : Entry := ⟨((-395,1180,-40),(-1160,-380,245),(-220,-115,-1220)),2,0,62⟩
/-- Rotation entry 2327 in the panel certificates modulo 83. -/
def e83_2327 : Entry := ⟨((378,705,-954),(1185,-270,270),(54,990,753)),0,3,3⟩
/-- Rotation entry 2328 in the panel certificates modulo 83. -/
def e83_2328 : Entry := ⟨((-1050,-630,-225),(657,-1050,-126),(126,225,-1218)),0,3,15⟩
/-- Rotation entry 2329 in the panel certificates modulo 83. -/
def e83_2329 : Entry := ⟨((-975,630,450),(18,-705,1026),(-774,-810,-543)),0,3,21⟩
/-- Rotation entry 2330 in the panel certificates modulo 83. -/
def e83_2330 : Entry := ⟨((450,-495,-1050),(1089,570,198),(-402,990,-639)),0,3,24⟩
/-- Rotation entry 2331 in the panel certificates modulo 83. -/
def e83_2331 : Entry := ⟨((-510,630,-945),(63,1050,666),(1134,225,-462)),0,3,48⟩
/-- Rotation entry 2332 in the panel certificates modulo 83. -/
def e83_2332 : Entry := ⟨((-738,810,-591),(-990,-705,270),(-159,630,1062)),0,3,65⟩
/-- Rotation entry 2333 in the panel certificates modulo 83. -/
def e83_2333 : Entry := ⟨((-639,-1050,-198),(-990,495,570),(-402,450,-1089)),0,3,76⟩
/-- Rotation entry 2334 in the panel certificates modulo 83. -/
def e83_2334 : Entry := ⟨((378,1185,-54),(-705,270,990),(-954,270,-753)),0,3,77⟩
/-- Rotation entry 2335 in the panel certificates modulo 83. -/
def e83_2335 : Entry := ⟨((-954,-270,-753),(378,-1185,-54),(705,270,-990)),0,3,79⟩
/-- Rotation entry 2336 in the panel certificates modulo 83. -/
def e83_2336 : Entry := ⟨((-270,-705,-990),(-591,-810,738),(-1062,630,-159)),0,3,83⟩
/-- Rotation entry 2337 in the panel certificates modulo 83. -/
def e83_2337 : Entry := ⟨((-705,-810,-630),(18,-774,975),(-1026,543,450)),0,4,37⟩
/-- Rotation entry 2338 in the panel certificates modulo 83. -/
def e83_2338 : Entry := ⟨((81,942,-810),(1242,-81,30),(30,810,945)),0,4,42⟩
/-- Rotation entry 2339 in the panel certificates modulo 83. -/
def e83_2339 : Entry := ⟨((-810,630,705),(-591,-1062,270),(-738,159,-990)),0,4,46⟩
/-- Rotation entry 2340 in the panel certificates modulo 83. -/
def e83_2340 : Entry := ⟨((-1242,81,30),(-30,-810,945),(81,942,810)),0,4,56⟩
/-- Rotation entry 2341 in the panel certificates modulo 83. -/
def e83_2341 : Entry := ⟨((54,378,-1185),(753,-954,-270),(990,705,270)),0,4,71⟩
/-- Rotation entry 2342 in the panel certificates modulo 83. -/
def e83_2342 : Entry := ⟨((-1048,-280,-611),(-565,980,520),(-364,-715,952)),2,3,34⟩
/-- Rotation entry 2343 in the panel certificates modulo 83. -/
def e83_2343 : Entry := ⟨((1245,0,0),(0,0,-1245),(0,-1245,0)),0,0,0⟩
/-- Rotation entry 2344 in the panel certificates modulo 83. -/
def e83_2344 : Entry := ⟨((830,830,-415),(415,-830,-830),(830,-415,830)),1,0,0⟩
/-- Rotation entry 2345 in the panel certificates modulo 83. -/
def e83_2345 : Entry := ⟨((415,-830,830),(-830,415,830),(830,830,415)),2,0,0⟩
/-- Rotation entry 2346 in the panel certificates modulo 83. -/
def e83_2346 : Entry := ⟨((830,-830,-415),(415,830,-830),(-830,-415,-830)),3,0,0⟩
/-- Rotation entry 2347 in the panel certificates modulo 83. -/
def e83_2347 : Entry := ⟨((996,-747,0),(0,0,1245),(-747,-996,0)),0,1,0⟩
/-- Rotation entry 2348 in the panel certificates modulo 83. -/
def e83_2348 : Entry := ⟨((747,0,996),(0,1245,0),(996,0,-747)),0,2,0⟩
/-- Rotation entry 2349 in the panel certificates modulo 83. -/
def e83_2349 : Entry := ⟨((996,0,747),(-747,0,996),(0,-1245,0)),0,3,0⟩
/-- Rotation entry 2350 in the panel certificates modulo 83. -/
def e83_2350 : Entry := ⟨((747,-996,0),(-996,-747,0),(0,0,1245)),0,4,0⟩
/-- Rotation entry 2351 in the panel certificates modulo 83. -/
def e83_2351 : Entry := ⟨((0,-747,-996),(0,996,-747),(1245,0,0)),0,5,0⟩
/-- Rotation entry 2352 in the panel certificates modulo 83. -/
def e83_2352 : Entry := ⟨((830,-830,415),(-415,166,1162),(830,913,166)),4,6,0⟩
/-- Rotation entry 2353 in the panel certificates modulo 83. -/
def e83_2353 : Entry := ⟨((830,166,-913),(415,-1162,166),(-830,-415,-830)),3,6,0⟩
/-- Rotation entry 2354 in the panel certificates modulo 83. -/
def e83_2354 : Entry := ⟨((0,-1245,0),(-1245,0,0),(0,0,-1245)),0,0,0⟩
/-- Rotation entry 2355 in the panel certificates modulo 83. -/
def e83_2355 : Entry := ⟨((830,830,-415),(-415,830,830),(830,-415,830)),1,0,0⟩
/-- Rotation entry 2356 in the panel certificates modulo 83. -/
def e83_2356 : Entry := ⟨((415,1162,-166),(-830,415,830),(830,-166,913)),2,6,0⟩
/-- Rotation entry 2357 in the panel certificates modulo 83. -/
def e83_2357 : Entry := ⟨((0,747,-996),(-1245,0,0),(0,-996,-747)),0,6,0⟩
/-- Rotation entry 2358 in the panel certificates modulo 83. -/
def e83_2358 : Entry := ⟨((1185,270,270),(-270,1215,-30),(270,30,-1215)),0,0,1⟩
/-- Rotation entry 2359 in the panel certificates modulo 83. -/
def e83_2359 : Entry := ⟨((1185,270,-270),(270,30,1215),(-270,1215,30)),0,0,2⟩
/-- Rotation entry 2360 in the panel certificates modulo 83. -/
def e83_2360 : Entry := ⟨((1185,-270,270),(-270,-1215,-30),(-270,30,1215)),0,0,3⟩
/-- Rotation entry 2361 in the panel certificates modulo 83. -/
def e83_2361 : Entry := ⟨((270,-30,1215),(270,1215,-30),(1185,-270,-270)),0,0,4⟩
/-- Rotation entry 2362 in the panel certificates modulo 83. -/
def e83_2362 : Entry := ⟨((-225,-1050,-630),(-1050,495,-450),(630,450,-975)),0,0,5⟩
/-- Rotation entry 2363 in the panel certificates modulo 83. -/
def e83_2363 : Entry := ⟨((1050,-495,-450),(630,450,975),(-225,-1050,630)),0,0,6⟩
/-- Rotation entry 2364 in the panel certificates modulo 83. -/
def e83_2364 : Entry := ⟨((630,-975,450),(225,630,1050),(1050,450,-495)),0,0,7⟩
/-- Rotation entry 2365 in the panel certificates modulo 83. -/
def e83_2365 : Entry := ⟨((1050,450,495),(225,630,-1050),(630,-975,-450)),0,0,8⟩
/-- Rotation entry 2366 in the panel certificates modulo 83. -/
def e83_2366 : Entry := ⟨((630,975,450),(-225,630,-1050),(1050,-450,-495)),0,0,9⟩
/-- Rotation entry 2367 in the panel certificates modulo 83. -/
def e83_2367 : Entry := ⟨((225,-630,-1050),(-1050,450,-495),(630,975,-450)),0,0,10⟩
/-- Rotation entry 2368 in the panel certificates modulo 83. -/
def e83_2368 : Entry := ⟨((1050,495,450),(-225,1050,-630),(630,-450,-975)),0,0,11⟩
/-- Rotation entry 2369 in the panel certificates modulo 83. -/
def e83_2369 : Entry := ⟨((225,-1050,-630),(630,-450,975),(1050,495,-450)),0,0,12⟩
/-- Rotation entry 2370 in the panel certificates modulo 83. -/
def e83_2370 : Entry := ⟨((450,630,-975),(-495,1050,450),(1050,225,630)),0,0,13⟩
/-- Rotation entry 2371 in the panel certificates modulo 83. -/
def e83_2371 : Entry := ⟨((495,-1050,450),(-1050,-225,630),(450,630,975)),0,0,14⟩
/-- Rotation entry 2372 in the panel certificates modulo 83. -/
def e83_2372 : Entry := ⟨((1050,630,225),(-495,450,1050),(450,-975,630)),0,0,15⟩
/-- Rotation entry 2373 in the panel certificates modulo 83. -/
def e83_2373 : Entry := ⟨((495,-450,1050),(-450,975,630),(1050,630,-225)),0,0,16⟩
/-- Rotation entry 2374 in the panel certificates modulo 83. -/
def e83_2374 : Entry := ⟨((1050,-630,225),(-450,-975,-630),(495,450,-1050)),0,0,17⟩
/-- Rotation entry 2375 in the panel certificates modulo 83. -/
def e83_2375 : Entry := ⟨((1050,-630,-225),(-495,-450,-1050),(-450,-975,630)),0,0,18⟩
/-- Rotation entry 2376 in the panel certificates modulo 83. -/
def e83_2376 : Entry := ⟨((450,-630,975),(495,1050,450),(1050,-225,-630)),0,0,20⟩
/-- Rotation entry 2377 in the panel certificates modulo 83. -/
def e83_2377 : Entry := ⟨((975,-630,-450),(-630,-225,-1050),(450,1050,-495)),0,0,21⟩
/-- Rotation entry 2378 in the panel certificates modulo 83. -/
def e83_2378 : Entry := ⟨((450,1050,495),(-630,-225,1050),(975,-630,450)),0,0,22⟩
/-- Rotation entry 2379 in the panel certificates modulo 83. -/
def e83_2379 : Entry := ⟨((975,-450,-630),(450,-495,1050),(-630,-1050,-225)),0,0,23⟩
/-- Rotation entry 2380 in the panel certificates modulo 83. -/
def e83_2380 : Entry := ⟨((450,-495,-1050),(630,1050,-225),(975,-450,630)),0,0,24⟩
/-- Rotation entry 2381 in the panel certificates modulo 83. -/
def e83_2381 : Entry := ⟨((975,450,630),(-450,-495,1050),(630,-1050,-225)),0,0,26⟩
/-- Rotation entry 2382 in the panel certificates modulo 83. -/
def e83_2382 : Entry := ⟨((450,-1050,-495),(-975,-630,450),(630,-225,1050)),0,0,27⟩
/-- Rotation entry 2383 in the panel certificates modulo 83. -/
def e83_2383 : Entry := ⟨((1215,-270,-30),(-30,-270,1215),(-270,-1185,-270)),0,0,29⟩
/-- Rotation entry 2384 in the panel certificates modulo 83. -/
def e83_2384 : Entry := ⟨((1215,-270,30),(-270,-1185,270),(-30,-270,-1215)),0,0,30⟩
/-- Rotation entry 2385 in the panel certificates modulo 83. -/
def e83_2385 : Entry := ⟨((-270,-270,-1185),(-30,1215,-270),(1215,-30,-270)),0,0,31⟩
/-- Rotation entry 2386 in the panel certificates modulo 83. -/
def e83_2386 : Entry := ⟨((1215,-30,270),(-270,-270,1185),(30,-1215,-270)),0,0,32⟩
/-- Rotation entry 2387 in the panel certificates modulo 83. -/
def e83_2387 : Entry := ⟨((30,1215,270),(-270,270,-1185),(1215,30,-270)),0,0,33⟩
/-- Rotation entry 2388 in the panel certificates modulo 83. -/
def e83_2388 : Entry := ⟨((270,-270,-1185),(-1215,-30,-270),(-30,-1215,270)),0,0,34⟩
/-- Rotation entry 2389 in the panel certificates modulo 83. -/
def e83_2389 : Entry := ⟨((270,-1185,-270),(-1215,-270,-30),(30,-270,1215)),0,0,36⟩
/-- Rotation entry 2390 in the panel certificates modulo 83. -/
def e83_2390 : Entry := ⟨((630,-945,510),(-705,-810,-630),(810,30,-945)),0,0,37⟩
/-- Rotation entry 2391 in the panel certificates modulo 83. -/
def e83_2391 : Entry := ⟨((705,630,-810),(-630,-510,-945),(810,-945,-30)),0,0,38⟩
/-- Rotation entry 2392 in the panel certificates modulo 83. -/
def e83_2392 : Entry := ⟨((705,-630,810),(810,945,30),(630,-510,-945)),0,0,39⟩
/-- Rotation entry 2393 in the panel certificates modulo 83. -/
def e83_2393 : Entry := ⟨((810,-30,945),(630,945,-510),(705,-810,-630)),0,0,40⟩
/-- Rotation entry 2394 in the panel certificates modulo 83. -/
def e83_2394 : Entry := ⟨((945,-810,-30),(-510,-630,945),(-630,-705,-810)),0,0,41⟩
/-- Rotation entry 2395 in the panel certificates modulo 83. -/
def e83_2395 : Entry := ⟨((945,-630,510),(30,810,945),(810,705,-630)),0,0,42⟩
/-- Rotation entry 2396 in the panel certificates modulo 83. -/
def e83_2396 : Entry := ⟨((810,630,705),(-945,510,630),(-30,945,-810)),0,0,43⟩
/-- Rotation entry 2397 in the panel certificates modulo 83. -/
def e83_2397 : Entry := ⟨((945,-30,810),(510,-945,-630),(630,810,-705)),0,0,44⟩
/-- Rotation entry 2398 in the panel certificates modulo 83. -/
def e83_2398 : Entry := ⟨((945,30,-810),(-630,810,-705),(-510,-945,-630)),0,0,45⟩
/-- Rotation entry 2399 in the panel certificates modulo 83. -/
def e83_2399 : Entry := ⟨((945,630,-510),(-810,705,-630),(-30,810,945)),0,0,47⟩
/-- Rotation entry 2400 in the panel certificates modulo 83. -/
def e83_2400 : Entry := ⟨((630,-705,-810),(-945,-810,-30),(-510,630,-945)),0,0,48⟩
/-- Rotation entry 2401 in the panel certificates modulo 83. -/
def e83_2401 : Entry := ⟨((810,-705,-630),(-945,-630,-510),(30,-810,945)),0,0,49⟩
/-- Rotation entry 2402 in the panel certificates modulo 83. -/
def e83_2402 : Entry := ⟨((630,-705,810),(-510,630,945),(945,810,-30)),0,0,50⟩
/-- Rotation entry 2403 in the panel certificates modulo 83. -/
def e83_2403 : Entry := ⟨((510,945,-630),(-630,810,705),(945,30,810)),0,0,51⟩
/-- Rotation entry 2404 in the panel certificates modulo 83. -/
def e83_2404 : Entry := ⟨((945,510,-630),(-30,-945,-810),(-810,630,-705)),0,0,52⟩
/-- Rotation entry 2405 in the panel certificates modulo 83. -/
def e83_2405 : Entry := ⟨((945,-510,630),(-810,-630,705),(30,-945,-810)),0,0,53⟩
/-- Rotation entry 2406 in the panel certificates modulo 83. -/
def e83_2406 : Entry := ⟨((510,630,945),(630,705,-810),(945,-810,30)),0,0,55⟩
/-- Rotation entry 2407 in the panel certificates modulo 83. -/
def e83_2407 : Entry := ⟨((705,-630,-810),(-810,-945,30),(630,-510,945)),0,0,57⟩
/-- Rotation entry 2408 in the panel certificates modulo 83. -/
def e83_2408 : Entry := ⟨((630,945,510),(705,-810,630),(810,-30,-945)),0,0,58⟩
/-- Rotation entry 2409 in the panel certificates modulo 83. -/
def e83_2409 : Entry := ⟨((810,30,945),(-705,-810,630),(-630,945,510)),0,0,59⟩
/-- Rotation entry 2410 in the panel certificates modulo 83. -/
def e83_2410 : Entry := ⟨((1110,-495,270),(-495,-570,990),(270,990,705)),0,0,62⟩
/-- Rotation entry 2411 in the panel certificates modulo 83. -/
def e83_2411 : Entry := ⟨((1110,-270,-495),(-270,705,-990),(-495,-990,-570)),0,0,63⟩
/-- Rotation entry 2412 in the panel certificates modulo 83. -/
def e83_2412 : Entry := ⟨((495,270,-1110),(-990,705,-270),(570,990,495)),0,0,64⟩
/-- Rotation entry 2413 in the panel certificates modulo 83. -/
def e83_2413 : Entry := ⟨((990,705,-270),(-495,270,-1110),(-570,990,495)),0,0,65⟩
/-- Rotation entry 2414 in the panel certificates modulo 83. -/
def e83_2414 : Entry := ⟨((495,-990,-570),(270,705,-990),(1110,270,495)),0,0,66⟩
/-- Rotation entry 2415 in the panel certificates modulo 83. -/
def e83_2415 : Entry := ⟨((270,-990,-705),(-1110,-495,270),(-495,570,-990)),0,0,67⟩
/-- Rotation entry 2416 in the panel certificates modulo 83. -/
def e83_2416 : Entry := ⟨((990,270,705),(-495,1110,270),(570,495,-990)),0,0,68⟩
/-- Rotation entry 2417 in the panel certificates modulo 83. -/
def e83_2417 : Entry := ⟨((570,495,990),(-495,1110,-270),(990,270,-705)),0,0,69⟩
/-- Rotation entry 2418 in the panel certificates modulo 83. -/
def e83_2418 : Entry := ⟨((495,-270,-1110),(-570,990,-495),(990,705,270)),0,0,71⟩
/-- Rotation entry 2419 in the panel certificates modulo 83. -/
def e83_2419 : Entry := ⟨((495,1110,-270),(570,-495,-990),(990,-270,705)),0,0,72⟩
/-- Rotation entry 2420 in the panel certificates modulo 83. -/
def e83_2420 : Entry := ⟨((705,-990,270),(270,495,1110),(-990,-570,495)),0,0,73⟩
/-- Rotation entry 2421 in the panel certificates modulo 83. -/
def e83_2421 : Entry := ⟨((270,-1110,495),(-990,-495,-570),(705,-270,-990)),0,0,77⟩
/-- Rotation entry 2422 in the panel certificates modulo 83. -/
def e83_2422 : Entry := ⟨((705,990,270),(270,-495,1110),(990,-570,-495)),0,0,78⟩
/-- Rotation entry 2423 in the panel certificates modulo 83. -/
def e83_2423 : Entry := ⟨((990,-570,495),(-705,-990,270),(-270,495,1110)),0,0,80⟩
/-- Rotation entry 2424 in the panel certificates modulo 83. -/
def e83_2424 : Entry := ⟨((1110,-270,495),(-270,705,990),(495,990,-570)),0,0,82⟩
/-- Rotation entry 2425 in the panel certificates modulo 83. -/
def e83_2425 : Entry := ⟨((270,705,990),(-495,990,-570),(1110,270,-495)),0,0,83⟩
/-- Rotation entry 2426 in the panel certificates modulo 83. -/
def e83_2426 : Entry := ⟨((495,-570,-990),(-270,990,-705),(1110,495,270)),0,0,84⟩
/-- Rotation entry 2427 in the panel certificates modulo 83. -/
def e83_2427 : Entry := ⟨((-380,-1045,-560),(220,-640,1045),(1165,-220,-380)),3,0,19⟩
/-- Rotation entry 2428 in the panel certificates modulo 83. -/
def e83_2428 : Entry := ⟨((560,-380,-1045),(-380,-1165,220),(1045,-220,640)),3,0,25⟩
/-- Rotation entry 2429 in the panel certificates modulo 83. -/
def e83_2429 : Entry := ⟨((-205,340,-1180),(140,1195,320),(1220,-80,-235)),3,0,28⟩
/-- Rotation entry 2430 in the panel certificates modulo 83. -/
def e83_2430 : Entry := ⟨((1000,-700,-245),(245,700,-1000),(-700,-755,-700)),3,0,35⟩
/-- Rotation entry 2431 in the panel certificates modulo 83. -/
def e83_2431 : Entry := ⟨((835,-280,880),(-80,1160,445),(-920,-355,760)),3,0,56⟩
/-- Rotation entry 2432 in the panel certificates modulo 83. -/
def e83_2432 : Entry := ⟨((725,-500,-880),(620,1075,-100),(-800,380,-875)),3,0,60⟩
/-- Rotation entry 2433 in the panel certificates modulo 83. -/
def e83_2433 : Entry := ⟨((380,1075,500),(800,-620,725),(875,100,-880)),3,0,70⟩
/-- Rotation entry 2434 in the panel certificates modulo 83. -/
def e83_2434 : Entry := ⟨((1075,380,-500),(-620,800,-725),(100,875,880)),3,0,75⟩
/-- Rotation entry 2435 in the panel certificates modulo 83. -/
def e83_2435 : Entry := ⟨((100,-880,-875),(-1075,-500,380),(620,-725,800)),3,0,76⟩
/-- Rotation entry 2436 in the panel certificates modulo 83. -/
def e83_2436 : Entry := ⟨((725,-800,620),(-880,-875,-100),(500,-380,-1075)),3,0,81⟩
/-- Rotation entry 2437 in the panel certificates modulo 83. -/
def e83_2437 : Entry := ⟨((-270,-786,-927),(30,945,-810),(1215,-198,-186)),0,6,46⟩
/-- Rotation entry 2438 in the panel certificates modulo 83. -/
def e83_2438 : Entry := ⟨((495,1110,270),(-450,-81,1158),(1050,-558,369)),0,6,61⟩
/-- Rotation entry 2439 in the panel certificates modulo 83. -/
def e83_2439 : Entry := ⟨((1215,234,138),(-270,1110,495),(30,513,-1134)),0,6,74⟩
/-- Rotation entry 2440 in the panel certificates modulo 83. -/
def e83_2440 : Entry := ⟨((30,-513,1134),(-270,-1110,-495),(1215,-234,-138)),0,6,79⟩
/-- Rotation entry 2441 in the panel certificates modulo 83. -/
def e83_2441 : Entry := ⟨((-495,-450,-1050),(450,975,-630),(1050,-630,-225)),0,0,18⟩
/-- Rotation entry 2442 in the panel certificates modulo 83. -/
def e83_2442 : Entry := ⟨((270,990,-705),(-1110,495,270),(495,570,990)),0,0,81⟩
/-- Rotation entry 2443 in the panel certificates modulo 83. -/
def e83_2443 : Entry := ⟨((395,40,-1180),(-220,-1220,-115),(-1160,245,-380)),3,0,83⟩
/-- Rotation entry 2444 in the panel certificates modulo 83. -/
def e83_2444 : Entry := ⟨((945,-786,198),(-810,-927,186),(-30,270,1215)),0,6,35⟩
/-- Rotation entry 2445 in the panel certificates modulo 83. -/
def e83_2445 : Entry := ⟨((945,-810,30),(-30,-81,-1242),(-810,-942,81)),0,6,55⟩
/-- Rotation entry 2446 in the panel certificates modulo 83. -/
def e83_2446 : Entry := ⟨((835,872,304),(-80,-340,1195),(-920,821,172)),3,6,54⟩
/-- Rotation entry 2447 in the panel certificates modulo 83. -/
def e83_2447 : Entry := ⟨((1245,0,0),(0,-996,-747),(0,747,-996)),0,6,0⟩
/-- Rotation entry 2448 in the panel certificates modulo 83. -/
def e83_2448 : Entry := ⟨((166,-830,-913),(-1162,-415,166),(415,-830,830)),2,3,0⟩
/-- Rotation entry 2449 in the panel certificates modulo 83. -/
def e83_2449 : Entry := ⟨((913,830,166),(166,-415,1162),(-830,830,415)),3,3,0⟩
/-- Rotation entry 2450 in the panel certificates modulo 83. -/
def e83_2450 : Entry := ⟨((166,830,-913),(415,830,830),(-1162,415,166)),4,3,0⟩
/-- Rotation entry 2451 in the panel certificates modulo 83. -/
def e83_2451 : Entry := ⟨((830,-415,-830),(830,830,415),(415,-830,830)),2,0,0⟩
/-- Rotation entry 2452 in the panel certificates modulo 83. -/
def e83_2452 : Entry := ⟨((-996,0,-747),(0,-1245,0),(747,0,-996)),0,3,0⟩
/-- Rotation entry 2453 in the panel certificates modulo 83. -/
def e83_2453 : Entry := ⟨((0,0,-1245),(-747,996,0),(996,747,0)),0,4,0⟩
/-- Rotation entry 2454 in the panel certificates modulo 83. -/
def e83_2454 : Entry := ⟨((415,830,830),(-166,-830,913),(1162,-415,-166)),4,3,0⟩
/-- Rotation entry 2455 in the panel certificates modulo 83. -/
def e83_2455 : Entry := ⟨((630,450,-975),(-1050,495,-450),(-225,-1050,-630)),0,0,5⟩
/-- Rotation entry 2456 in the panel certificates modulo 83. -/
def e83_2456 : Entry := ⟨((225,1050,-630),(-1050,495,450),(-630,-450,-975)),0,0,6⟩
/-- Rotation entry 2457 in the panel certificates modulo 83. -/
def e83_2457 : Entry := ⟨((-225,1050,-630),(-630,450,975),(1050,495,450)),0,0,11⟩
/-- Rotation entry 2458 in the panel certificates modulo 83. -/
def e83_2458 : Entry := ⟨((-450,975,-630),(-1050,-630,-225),(495,-450,-1050)),0,0,15⟩
/-- Rotation entry 2459 in the panel certificates modulo 83. -/
def e83_2459 : Entry := ⟨((-495,450,-1050),(-450,975,630),(1050,630,-225)),0,0,16⟩
/-- Rotation entry 2460 in the panel certificates modulo 83. -/
def e83_2460 : Entry := ⟨((450,975,-630),(-495,-450,-1050),(-1050,630,225)),0,0,18⟩
/-- Rotation entry 2461 in the panel certificates modulo 83. -/
def e83_2461 : Entry := ⟨((495,1050,-450),(-450,630,975),(-1050,225,-630)),0,0,19⟩
/-- Rotation entry 2462 in the panel certificates modulo 83. -/
def e83_2462 : Entry := ⟨((630,1050,-225),(-975,450,-630),(450,-495,-1050)),0,0,24⟩
/-- Rotation entry 2463 in the panel certificates modulo 83. -/
def e83_2463 : Entry := ⟨((-450,-495,-1050),(630,-1050,225),(975,450,-630)),0,0,25⟩
/-- Rotation entry 2464 in the panel certificates modulo 83. -/
def e83_2464 : Entry := ⟨((810,945,30),(705,-630,810),(-630,510,945)),0,0,39⟩
/-- Rotation entry 2465 in the panel certificates modulo 83. -/
def e83_2465 : Entry := ⟨((630,945,-510),(810,-30,945),(-705,810,630)),0,0,40⟩
/-- Rotation entry 2466 in the panel certificates modulo 83. -/
def e83_2466 : Entry := ⟨((-30,945,-810),(-945,510,630),(810,630,705)),0,0,43⟩
/-- Rotation entry 2467 in the panel certificates modulo 83. -/
def e83_2467 : Entry := ⟨((810,-630,-705),(945,510,630),(30,945,-810)),0,0,46⟩
/-- Rotation entry 2468 in the panel certificates modulo 83. -/
def e83_2468 : Entry := ⟨((810,630,-705),(-30,945,810),(-945,510,-630)),0,0,53⟩
/-- Rotation entry 2469 in the panel certificates modulo 83. -/
def e83_2469 : Entry := ⟨((630,705,-810),(510,630,945),(-945,810,-30)),0,0,55⟩
/-- Rotation entry 2470 in the panel certificates modulo 83. -/
def e83_2470 : Entry := ⟨((30,810,-945),(-945,630,510),(-810,-705,-630)),0,0,56⟩
/-- Rotation entry 2471 in the panel certificates modulo 83. -/
def e83_2471 : Entry := ⟨((495,1110,270),(-990,270,705),(-570,495,-990)),0,0,61⟩
/-- Rotation entry 2472 in the panel certificates modulo 83. -/
def e83_2472 : Entry := ⟨((270,705,-990),(495,-990,-570),(1110,270,495)),0,0,66⟩
/-- Rotation entry 2473 in the panel certificates modulo 83. -/
def e83_2473 : Entry := ⟨((990,495,-570),(270,-1110,-495),(705,-270,990)),0,0,74⟩
/-- Rotation entry 2474 in the panel certificates modulo 83. -/
def e83_2474 : Entry := ⟨((-495,990,-570),(270,705,990),(1110,270,-495)),0,0,83⟩
/-- Rotation entry 2475 in the panel certificates modulo 83. -/
def e83_2475 : Entry := ⟨((1060,205,620),(-520,980,565),(395,740,-920)),2,0,4⟩
/-- Rotation entry 2476 in the panel certificates modulo 83. -/
def e83_2476 : Entry := ⟨((220,640,-1045),(-380,1045,560),(1165,220,380)),2,0,14⟩
/-- Rotation entry 2477 in the panel certificates modulo 83. -/
def e83_2477 : Entry := ⟨((445,760,-880),(-80,-920,-835),(-1160,355,-280)),2,0,28⟩
/-- Rotation entry 2478 in the panel certificates modulo 83. -/
def e83_2478 : Entry := ⟨((880,-35,-880),(-640,-880,-605),(-605,880,-640)),2,0,36⟩
/-- Rotation entry 2479 in the panel certificates modulo 83. -/
def e83_2479 : Entry := ⟨((725,-880,-500),(-800,-875,380),(-620,100,-1075)),2,0,37⟩
/-- Rotation entry 2480 in the panel certificates modulo 83. -/
def e83_2480 : Entry := ⟨((760,-920,-355),(445,-80,1160),(880,835,-280)),2,0,54⟩
/-- Rotation entry 2481 in the panel certificates modulo 83. -/
def e83_2481 : Entry := ⟨((500,-1075,-380),(-880,-100,-875),(725,620,-800)),2,0,63⟩
/-- Rotation entry 2482 in the panel certificates modulo 83. -/
def e83_2482 : Entry := ⟨((320,1040,-605),(-1085,520,320),(-520,-445,-1040)),2,0,67⟩
/-- Rotation entry 2483 in the panel certificates modulo 83. -/
def e83_2483 : Entry := ⟨((-445,-520,-1040),(-520,1085,-320),(1040,320,-605)),2,0,72⟩
/-- Rotation entry 2484 in the panel certificates modulo 83. -/
def e83_2484 : Entry := ⟨((1220,-115,220),(-245,-380,1160),(-40,-1180,-395)),2,0,73⟩
/-- Rotation entry 2485 in the panel certificates modulo 83. -/
def e83_2485 : Entry := ⟨((605,1040,-320),(1040,-445,520),(320,-520,-1085)),2,0,75⟩
/-- Rotation entry 2486 in the panel certificates modulo 83. -/
def e83_2486 : Entry := ⟨((980,755,-140),(-715,980,280),(-280,140,-1205)),2,0,79⟩
/-- Rotation entry 2487 in the panel certificates modulo 83. -/
def e83_2487 : Entry := ⟨((-280,1205,-140),(-715,-280,-980),(980,140,-755)),2,0,80⟩
/-- Rotation entry 2488 in the panel certificates modulo 83. -/
def e83_2488 : Entry := ⟨((225,630,-1050),(126,1050,657),(1218,-225,126)),0,3,8⟩
/-- Rotation entry 2489 in the panel certificates modulo 83. -/
def e83_2489 : Entry := ⟨((-450,630,-975),(-543,810,774),(1026,705,-18)),0,3,20⟩
/-- Rotation entry 2490 in the panel certificates modulo 83. -/
def e83_2490 : Entry := ⟨((975,630,-450),(18,705,1026),(774,-810,543)),0,3,27⟩
/-- Rotation entry 2491 in the panel certificates modulo 83. -/
def e83_2491 : Entry := ⟨((1134,-495,138),(-30,270,1215),(513,1110,-234)),0,3,35⟩
/-- Rotation entry 2492 in the panel certificates modulo 83. -/
def e83_2492 : Entry := ⟨((159,990,738),(630,-705,810),(1062,270,-591)),0,3,50⟩
/-- Rotation entry 2493 in the panel certificates modulo 83. -/
def e83_2493 : Entry := ⟨((186,1215,-198),(-927,270,786),(810,30,945)),0,3,59⟩
/-- Rotation entry 2494 in the panel certificates modulo 83. -/
def e83_2494 : Entry := ⟨((18,975,-774),(-1026,450,543),(-705,-630,-810)),0,3,60⟩
/-- Rotation entry 2495 in the panel certificates modulo 83. -/
def e83_2495 : Entry := ⟨((990,-495,-570),(402,-450,1089),(-639,-1050,-198)),0,3,76⟩
/-- Rotation entry 2496 in the panel certificates modulo 83. -/
def e83_2496 : Entry := ⟨((705,-270,-990),(954,-270,753),(378,1185,-54)),0,3,77⟩
/-- Rotation entry 2497 in the panel certificates modulo 83. -/
def e83_2497 : Entry := ⟨((270,1215,-30),(270,-30,1215),(-1185,270,270)),0,0,4⟩
/-- Rotation entry 2498 in the panel certificates modulo 83. -/
def e83_2498 : Entry := ⟨((-630,-510,-945),(-810,945,30),(705,630,-810)),0,0,38⟩
/-- Rotation entry 2499 in the panel certificates modulo 83. -/
def e83_2499 : Entry := ⟨((945,510,630),(810,-630,-705),(30,945,-810)),0,0,46⟩
/-- Rotation entry 2500 in the panel certificates modulo 83. -/
def e83_2500 : Entry := ⟨((-810,630,-705),(-30,-945,-810),(945,510,-630)),0,0,52⟩
/-- Rotation entry 2501 in the panel certificates modulo 83. -/
def e83_2501 : Entry := ⟨((-495,270,-1110),(-990,-705,270),(570,-990,-495)),0,0,65⟩
/-- Rotation entry 2502 in the panel certificates modulo 83. -/
def e83_2502 : Entry := ⟨((705,270,-990),(990,-495,570),(-270,-1110,-495)),0,0,79⟩
/-- Rotation entry 2503 in the panel certificates modulo 83. -/
def e83_2503 : Entry := ⟨((-380,220,-1165),(-1045,-640,220),(560,-1045,-380)),2,0,22⟩
/-- Rotation entry 2504 in the panel certificates modulo 83. -/
def e83_2504 : Entry := ⟨((605,320,-1040),(320,1085,520),(-1040,520,-445)),2,0,76⟩
/-- Rotation entry 2505 in the panel certificates modulo 83. -/
def e83_2505 : Entry := ⟨((-715,-280,-980),(-280,1205,-140),(980,140,-755)),2,0,80⟩
/-- Rotation entry 2506 in the panel certificates modulo 83. -/
def e83_2506 : Entry := ⟨((-234,1215,-138),(1110,270,495),(513,-30,-1134)),0,3,66⟩
/-- Rotation entry 2507 in the panel certificates modulo 83. -/
def e83_2507 : Entry := ⟨((0,0,-1245),(1245,0,0),(0,1245,0)),0,0,0⟩
/-- Rotation entry 2508 in the panel certificates modulo 83. -/
def e83_2508 : Entry := ⟨((996,-747,0),(0,0,1245),(747,996,0)),0,1,0⟩
/-- Rotation entry 2509 in the panel certificates modulo 83. -/
def e83_2509 : Entry := ⟨((0,1245,0),(-996,0,747),(747,0,996)),0,2,0⟩
/-- Rotation entry 2510 in the panel certificates modulo 83. -/
def e83_2510 : Entry := ⟨((0,996,-747),(0,747,996),(-1245,0,0)),0,5,0⟩
/-- Rotation entry 2511 in the panel certificates modulo 83. -/
def e83_2511 : Entry := ⟨((-495,-450,-1050),(1050,-630,-225),(450,975,-630)),0,0,18⟩
/-- Rotation entry 2512 in the panel certificates modulo 83. -/
def e83_2512 : Entry := ⟨((-30,270,-1215),(270,-1185,-270),(-1215,-270,-30)),0,0,36⟩
/-- Rotation entry 2513 in the panel certificates modulo 83. -/
def e83_2513 : Entry := ⟨((-810,945,-30),(705,630,810),(630,510,-945)),0,0,60⟩
/-- Rotation entry 2514 in the panel certificates modulo 83. -/
def e83_2514 : Entry := ⟨((1195,-140,320),(-340,-205,1180),(80,1220,235)),2,0,7⟩
/-- Rotation entry 2515 in the panel certificates modulo 83. -/
def e83_2515 : Entry := ⟨((235,-320,-1180),(-80,1195,-340),(1220,140,205)),2,0,41⟩
/-- Rotation entry 2516 in the panel certificates modulo 83. -/
def e83_2516 : Entry := ⟨((1050,450,-495),(-225,-630,-1050),(-630,975,-450)),0,0,7⟩
/-- Rotation entry 2517 in the panel certificates modulo 83. -/
def e83_2517 : Entry := ⟨((495,1050,450),(450,-630,975),(-1050,225,630)),0,0,20⟩
/-- Rotation entry 2518 in the panel certificates modulo 83. -/
def e83_2518 : Entry := ⟨((945,-810,-30),(-510,-630,945),(630,705,810)),0,0,41⟩
/-- Rotation entry 2519 in the panel certificates modulo 83. -/
def e83_2519 : Entry := ⟨((495,990,570),(-1110,270,495),(270,-705,990)),0,0,63⟩
/-- Rotation entry 2520 in the panel certificates modulo 83. -/
def e83_2520 : Entry := ⟨((270,495,1110),(705,-990,270),(990,570,-495)),0,0,73⟩
/-- Rotation entry 2521 in the panel certificates modulo 83. -/
def e83_2521 : Entry := ⟨((605,1040,-320),(1040,-445,520),(-320,520,1085)),2,0,75⟩
/-- Rotation entry 2522 in the panel certificates modulo 83. -/
def e83_2522 : Entry := ⟨((320,1085,520),(-605,-320,1040),(1040,-520,445)),2,0,76⟩
/-- Rotation entry 2523 in the panel certificates modulo 83. -/
def e83_2523 : Entry := ⟨((159,-630,-1062),(738,-810,591),(990,705,-270)),0,3,65⟩
/-- Rotation entry 2524 in the panel certificates modulo 83. -/
def e83_2524 : Entry := ⟨((738,810,591),(-159,-630,1062),(-990,705,270)),0,3,70⟩
/-- Rotation entry 2525 in the panel certificates modulo 83. -/
def e83_2525 : Entry := ⟨((830,830,415),(-830,913,-166),(415,166,-1162)),2,5,0⟩
/-- Rotation entry 2526 in the panel certificates modulo 83. -/
def e83_2526 : Entry := ⟨((830,913,-166),(-830,830,415),(-415,166,-1162)),3,5,0⟩
/-- Rotation entry 2527 in the panel certificates modulo 83. -/
def e83_2527 : Entry := ⟨((830,415,-830),(-830,-166,-913),(-415,1162,166)),4,5,0⟩
/-- Rotation entry 2528 in the panel certificates modulo 83. -/
def e83_2528 : Entry := ⟨((-1245,0,0),(0,-1245,0),(0,0,1245)),0,0,0⟩
/-- Rotation entry 2529 in the panel certificates modulo 83. -/
def e83_2529 : Entry := ⟨((415,-830,-830),(830,830,-415),(-830,415,-830)),1,0,0⟩
/-- Rotation entry 2530 in the panel certificates modulo 83. -/
def e83_2530 : Entry := ⟨((-830,415,830),(415,-830,830),(-830,-830,-415)),2,0,0⟩
/-- Rotation entry 2531 in the panel certificates modulo 83. -/
def e83_2531 : Entry := ⟨((-830,830,-415),(-830,-415,830),(-415,-830,-830)),4,0,0⟩
/-- Rotation entry 2532 in the panel certificates modulo 83. -/
def e83_2532 : Entry := ⟨((-996,0,747),(0,1245,0),(-747,0,-996)),0,2,0⟩
/-- Rotation entry 2533 in the panel certificates modulo 83. -/
def e83_2533 : Entry := ⟨((-747,996,0),(0,0,-1245),(-996,-747,0)),0,4,0⟩
/-- Rotation entry 2534 in the panel certificates modulo 83. -/
def e83_2534 : Entry := ⟨((-1245,0,0),(0,747,-996),(0,996,747)),0,6,0⟩
/-- Rotation entry 2535 in the panel certificates modulo 83. -/
def e83_2535 : Entry := ⟨((-166,415,-1162),(830,-830,-415),(-913,-830,-166)),3,3,0⟩
/-- Rotation entry 2536 in the panel certificates modulo 83. -/
def e83_2536 : Entry := ⟨((-1185,-270,-270),(-270,1215,-30),(270,30,-1215)),0,0,1⟩
/-- Rotation entry 2537 in the panel certificates modulo 83. -/
def e83_2537 : Entry := ⟨((-1185,270,-270),(270,-30,-1215),(-270,-1215,-30)),0,0,3⟩
/-- Rotation entry 2538 in the panel certificates modulo 83. -/
def e83_2538 : Entry := ⟨((-1185,270,270),(270,-30,1215),(270,1215,-30)),0,0,4⟩
/-- Rotation entry 2539 in the panel certificates modulo 83. -/
def e83_2539 : Entry := ⟨((-1050,495,-450),(630,450,-975),(225,1050,630)),0,0,5⟩
/-- Rotation entry 2540 in the panel certificates modulo 83. -/
def e83_2540 : Entry := ⟨((-1050,495,450),(225,1050,-630),(630,450,975)),0,0,6⟩
/-- Rotation entry 2541 in the panel certificates modulo 83. -/
def e83_2541 : Entry := ⟨((-225,-630,-1050),(1050,450,-495),(630,-975,450)),0,0,7⟩
/-- Rotation entry 2542 in the panel certificates modulo 83. -/
def e83_2542 : Entry := ⟨((-225,-630,1050),(-630,975,450),(-1050,-450,-495)),0,0,8⟩
/-- Rotation entry 2543 in the panel certificates modulo 83. -/
def e83_2543 : Entry := ⟨((-225,630,-1050),(630,975,450),(-1050,450,495)),0,0,9⟩
/-- Rotation entry 2544 in the panel certificates modulo 83. -/
def e83_2544 : Entry := ⟨((-1050,450,-495),(225,-630,-1050),(-630,-975,450)),0,0,10⟩
/-- Rotation entry 2545 in the panel certificates modulo 83. -/
def e83_2545 : Entry := ⟨((-630,450,975),(-225,1050,-630),(-1050,-495,-450)),0,0,11⟩
/-- Rotation entry 2546 in the panel certificates modulo 83. -/
def e83_2546 : Entry := ⟨((-630,450,-975),(225,-1050,-630),(-1050,-495,450)),0,0,12⟩
/-- Rotation entry 2547 in the panel certificates modulo 83. -/
def e83_2547 : Entry := ⟨((-495,1050,450),(450,630,-975),(-1050,-225,-630)),0,0,13⟩
/-- Rotation entry 2548 in the panel certificates modulo 83. -/
def e83_2548 : Entry := ⟨((-1050,-225,630),(495,-1050,450),(450,630,975)),0,0,14⟩
/-- Rotation entry 2549 in the panel certificates modulo 83. -/
def e83_2549 : Entry := ⟨((-1050,-630,-225),(-450,975,-630),(-495,450,1050)),0,0,15⟩
/-- Rotation entry 2550 in the panel certificates modulo 83. -/
def e83_2550 : Entry := ⟨((-450,-975,-630),(1050,-630,225),(495,450,-1050)),0,0,17⟩
/-- Rotation entry 2551 in the panel certificates modulo 83. -/
def e83_2551 : Entry := ⟨((-1050,225,630),(450,-630,975),(495,1050,450)),0,0,20⟩
/-- Rotation entry 2552 in the panel certificates modulo 83. -/
def e83_2552 : Entry := ⟨((-630,-225,-1050),(975,-630,-450),(-450,-1050,495)),0,0,21⟩
/-- Rotation entry 2553 in the panel certificates modulo 83. -/
def e83_2553 : Entry := ⟨((-630,-225,1050),(450,1050,495),(-975,630,-450)),0,0,22⟩
/-- Rotation entry 2554 in the panel certificates modulo 83. -/
def e83_2554 : Entry := ⟨((-975,450,-630),(630,1050,-225),(-450,495,1050)),0,0,24⟩
/-- Rotation entry 2555 in the panel certificates modulo 83. -/
def e83_2555 : Entry := ⟨((-975,-450,630),(-630,1050,-225),(-450,-495,-1050)),0,0,25⟩
/-- Rotation entry 2556 in the panel certificates modulo 83. -/
def e83_2556 : Entry := ⟨((-450,-495,1050),(630,-1050,-225),(-975,-450,-630)),0,0,26⟩
/-- Rotation entry 2557 in the panel certificates modulo 83. -/
def e83_2557 : Entry := ⟨((-975,-630,450),(-450,1050,495),(-630,225,-1050)),0,0,27⟩
/-- Rotation entry 2558 in the panel certificates modulo 83. -/
def e83_2558 : Entry := ⟨((450,-1050,495),(-630,225,1050),(-975,-630,-450)),0,0,28⟩
/-- Rotation entry 2559 in the panel certificates modulo 83. -/
def e83_2559 : Entry := ⟨((-270,-1185,270),(1215,-270,30),(30,270,1215)),0,0,30⟩
/-- Rotation entry 2560 in the panel certificates modulo 83. -/
def e83_2560 : Entry := ⟨((30,-1215,270),(-270,-270,-1185),(-1215,30,270)),0,0,31⟩
/-- Rotation entry 2561 in the panel certificates modulo 83. -/
def e83_2561 : Entry := ⟨((-270,270,-1185),(30,1215,270),(-1215,-30,270)),0,0,33⟩
/-- Rotation entry 2562 in the panel certificates modulo 83. -/
def e83_2562 : Entry := ⟨((-1215,-30,-270),(270,-270,-1185),(30,1215,-270)),0,0,34⟩
/-- Rotation entry 2563 in the panel certificates modulo 83. -/
def e83_2563 : Entry := ⟨((270,-1185,270),(-30,270,1215),(-1215,-270,30)),0,0,35⟩
/-- Rotation entry 2564 in the panel certificates modulo 83. -/
def e83_2564 : Entry := ⟨((-705,-810,-630),(630,-945,510),(-810,-30,945)),0,0,37⟩
/-- Rotation entry 2565 in the panel certificates modulo 83. -/
def e83_2565 : Entry := ⟨((-630,-510,-945),(705,630,-810),(-810,945,30)),0,0,38⟩
/-- Rotation entry 2566 in the panel certificates modulo 83. -/
def e83_2566 : Entry := ⟨((-810,30,-945),(-705,810,630),(630,945,-510)),0,0,40⟩
/-- Rotation entry 2567 in the panel certificates modulo 83. -/
def e83_2567 : Entry := ⟨((-510,-630,945),(945,-810,-30),(-630,-705,-810)),0,0,41⟩
/-- Rotation entry 2568 in the panel certificates modulo 83. -/
def e83_2568 : Entry := ⟨((-945,510,630),(-30,945,-810),(-810,-630,-705)),0,0,43⟩
/-- Rotation entry 2569 in the panel certificates modulo 83. -/
def e83_2569 : Entry := ⟨((-945,30,-810),(510,-945,-630),(630,810,-705)),0,0,44⟩
/-- Rotation entry 2570 in the panel certificates modulo 83. -/
def e83_2570 : Entry := ⟨((-945,-30,810),(510,945,630),(-630,810,-705)),0,0,45⟩
/-- Rotation entry 2571 in the panel certificates modulo 83. -/
def e83_2571 : Entry := ⟨((-810,705,-630),(945,630,-510),(30,-810,-945)),0,0,47⟩
/-- Rotation entry 2572 in the panel certificates modulo 83. -/
def e83_2572 : Entry := ⟨((-945,-810,-30),(630,-705,-810),(510,-630,945)),0,0,48⟩
/-- Rotation entry 2573 in the panel certificates modulo 83. -/
def e83_2573 : Entry := ⟨((-945,-630,-510),(810,-705,-630),(-30,810,-945)),0,0,49⟩
/-- Rotation entry 2574 in the panel certificates modulo 83. -/
def e83_2574 : Entry := ⟨((-510,630,945),(630,-705,810),(-945,-810,30)),0,0,50⟩
/-- Rotation entry 2575 in the panel certificates modulo 83. -/
def e83_2575 : Entry := ⟨((-945,-30,-810),(-630,810,705),(-510,-945,630)),0,0,51⟩
/-- Rotation entry 2576 in the panel certificates modulo 83. -/
def e83_2576 : Entry := ⟨((-30,-945,-810),(945,510,-630),(810,-630,705)),0,0,52⟩
/-- Rotation entry 2577 in the panel certificates modulo 83. -/
def e83_2577 : Entry := ⟨((-810,-630,705),(945,-510,630),(-30,945,810)),0,0,53⟩
/-- Rotation entry 2578 in the panel certificates modulo 83. -/
def e83_2578 : Entry := ⟨((-510,945,-630),(-945,30,810),(-630,-810,-705)),0,0,54⟩
/-- Rotation entry 2579 in the panel certificates modulo 83. -/
def e83_2579 : Entry := ⟨((-810,-705,-630),(30,810,-945),(945,-630,-510)),0,0,56⟩
/-- Rotation entry 2580 in the panel certificates modulo 83. -/
def e83_2580 : Entry := ⟨((-810,-945,30),(-705,630,810),(-630,510,-945)),0,0,57⟩
/-- Rotation entry 2581 in the panel certificates modulo 83. -/
def e83_2581 : Entry := ⟨((-705,-810,630),(810,30,945),(-630,945,510)),0,0,59⟩
/-- Rotation entry 2582 in the panel certificates modulo 83. -/
def e83_2582 : Entry := ⟨((-990,270,705),(495,1110,270),(570,-495,990)),0,0,61⟩
/-- Rotation entry 2583 in the panel certificates modulo 83. -/
def e83_2583 : Entry := ⟨((-495,-570,990),(1110,-495,270),(-270,-990,-705)),0,0,62⟩
/-- Rotation entry 2584 in the panel certificates modulo 83. -/
def e83_2584 : Entry := ⟨((-1110,270,495),(495,990,570),(-270,705,-990)),0,0,63⟩
/-- Rotation entry 2585 in the panel certificates modulo 83. -/
def e83_2585 : Entry := ⟨((-990,705,-270),(495,270,-1110),(-570,-990,-495)),0,0,64⟩
/-- Rotation entry 2586 in the panel certificates modulo 83. -/
def e83_2586 : Entry := ⟨((-495,270,-1110),(990,705,-270),(570,-990,-495)),0,0,65⟩
/-- Rotation entry 2587 in the panel certificates modulo 83. -/
def e83_2587 : Entry := ⟨((495,-990,-570),(270,705,-990),(-1110,-270,-495)),0,0,66⟩
/-- Rotation entry 2588 in the panel certificates modulo 83. -/
def e83_2588 : Entry := ⟨((-495,570,-990),(-270,990,705),(-1110,-495,270)),0,0,67⟩
/-- Rotation entry 2589 in the panel certificates modulo 83. -/
def e83_2589 : Entry := ⟨((-990,-705,-270),(570,-990,495),(495,-270,-1110)),0,0,71⟩
/-- Rotation entry 2590 in the panel certificates modulo 83. -/
def e83_2590 : Entry := ⟨((-270,-495,-1110),(990,570,-495),(-705,990,-270)),0,0,73⟩
/-- Rotation entry 2591 in the panel certificates modulo 83. -/
def e83_2591 : Entry := ⟨((270,-1110,-495),(990,495,-570),(-705,270,-990)),0,0,74⟩
/-- Rotation entry 2592 in the panel certificates modulo 83. -/
def e83_2592 : Entry := ⟨((-990,-570,-495),(-270,-495,1110),(-705,990,270)),0,0,75⟩
/-- Rotation entry 2593 in the panel certificates modulo 83. -/
def e83_2593 : Entry := ⟨((-990,495,570),(705,270,990),(270,1110,-495)),0,0,76⟩
/-- Rotation entry 2594 in the panel certificates modulo 83. -/
def e83_2594 : Entry := ⟨((-990,-495,-570),(270,-1110,495),(705,-270,-990)),0,0,77⟩
/-- Rotation entry 2595 in the panel certificates modulo 83. -/
def e83_2595 : Entry := ⟨((-270,495,-1110),(-990,570,495),(-705,-990,-270)),0,0,78⟩
/-- Rotation entry 2596 in the panel certificates modulo 83. -/
def e83_2596 : Entry := ⟨((-705,-270,990),(-270,-1110,-495),(-990,495,-570)),0,0,79⟩
/-- Rotation entry 2597 in the panel certificates modulo 83. -/
def e83_2597 : Entry := ⟨((-705,-990,270),(990,-570,495),(270,-495,-1110)),0,0,80⟩
/-- Rotation entry 2598 in the panel certificates modulo 83. -/
def e83_2598 : Entry := ⟨((-1110,495,270),(270,990,-705),(-495,-570,-990)),0,0,81⟩
/-- Rotation entry 2599 in the panel certificates modulo 83. -/
def e83_2599 : Entry := ⟨((-495,990,-570),(270,705,990),(-1110,-270,495)),0,0,83⟩
/-- Rotation entry 2600 in the panel certificates modulo 83. -/
def e83_2600 : Entry := ⟨((-270,990,-705),(495,-570,-990),(-1110,-495,-270)),0,0,84⟩
/-- Rotation entry 2601 in the panel certificates modulo 83. -/
def e83_2601 : Entry := ⟨((-880,-605,-640),(35,880,-880),(-880,640,605)),3,0,2⟩
/-- Rotation entry 2602 in the panel certificates modulo 83. -/
def e83_2602 : Entry := ⟨((-1180,205,-340),(235,1220,-80),(320,-140,-1195)),3,0,16⟩
/-- Rotation entry 2603 in the panel certificates modulo 83. -/
def e83_2603 : Entry := ⟨((-1165,220,380),(380,1045,560),(-220,640,-1045)),3,0,19⟩
/-- Rotation entry 2604 in the panel certificates modulo 83. -/
def e83_2604 : Entry := ⟨((-880,-35,-880),(-640,880,605),(605,880,-640)),3,0,29⟩
/-- Rotation entry 2605 in the panel certificates modulo 83. -/
def e83_2605 : Entry := ⟨((-1075,-620,-100),(380,-800,875),(500,-725,-880)),3,0,55⟩
/-- Rotation entry 2606 in the panel certificates modulo 83. -/
def e83_2606 : Entry := ⟨((-1220,245,40),(220,1160,-395),(115,380,1180)),3,0,58⟩
/-- Rotation entry 2607 in the panel certificates modulo 83. -/
def e83_2607 : Entry := ⟨((-725,500,880),(620,1075,-100),(-800,380,-875)),3,0,60⟩
/-- Rotation entry 2608 in the panel certificates modulo 83. -/
def e83_2608 : Entry := ⟨((-975,450,630),(738,234,975),(234,1137,-450)),0,1,23⟩
/-- Rotation entry 2609 in the panel certificates modulo 83. -/
def e83_2609 : Entry := ⟨((-1215,30,-270),(-234,513,1110),(138,1134,-495)),0,1,32⟩
/-- Rotation entry 2610 in the panel certificates modulo 83. -/
def e83_2610 : Entry := ⟨((630,-510,-945),(-78,1071,-630),(-1071,-378,-510)),0,1,39⟩
/-- Rotation entry 2611 in the panel certificates modulo 83. -/
def e83_2611 : Entry := ⟨((-810,-705,630),(543,-1026,-450),(-774,18,-975)),0,1,42⟩
/-- Rotation entry 2612 in the panel certificates modulo 83. -/
def e83_2612 : Entry := ⟨((-945,-510,-630),(666,63,-1050),(-462,1134,-225)),0,1,46⟩
/-- Rotation entry 2613 in the panel certificates modulo 83. -/
def e83_2613 : Entry := ⟨((-159,-1062,630),(-738,591,810),(-990,-270,-705)),0,1,68⟩
/-- Rotation entry 2614 in the panel certificates modulo 83. -/
def e83_2614 : Entry := ⟨((-738,591,-810),(159,1062,630),(990,270,-705)),0,1,69⟩
/-- Rotation entry 2615 in the panel certificates modulo 83. -/
def e83_2615 : Entry := ⟨((-990,705,270),(753,954,270),(54,-378,1185)),0,1,70⟩
/-- Rotation entry 2616 in the panel certificates modulo 83. -/
def e83_2616 : Entry := ⟨((-495,-1110,270),(-138,-234,-1215),(-1134,513,30)),0,1,72⟩
/-- Rotation entry 2617 in the panel certificates modulo 83. -/
def e83_2617 : Entry := ⟨((-630,-1050,-225),(-510,63,1134),(-945,666,-462)),0,5,23⟩
/-- Rotation entry 2618 in the panel certificates modulo 83. -/
def e83_2618 : Entry := ⟨((-810,186,-927),(-30,1215,270),(-945,-198,786)),0,5,32⟩
/-- Rotation entry 2619 in the panel certificates modulo 83. -/
def e83_2619 : Entry := ⟨((-705,630,-810),(990,159,-738),(-270,-1062,-591)),0,5,39⟩
/-- Rotation entry 2620 in the panel certificates modulo 83. -/
def e83_2620 : Entry := ⟨((-510,-1071,-378),(-630,-78,1071),(945,-630,510)),0,5,42⟩
/-- Rotation entry 2621 in the panel certificates modulo 83. -/
def e83_2621 : Entry := ⟨((-945,-510,-630),(630,-1071,-78),(-510,-378,1071)),0,5,46⟩
/-- Rotation entry 2622 in the panel certificates modulo 83. -/
def e83_2622 : Entry := ⟨((-495,-882,-726),(570,495,-990),(990,-726,207)),0,5,68⟩
/-- Rotation entry 2623 in the panel certificates modulo 83. -/
def e83_2623 : Entry := ⟨((450,-81,-1158),(495,-1110,270),(-1050,-558,-369)),0,5,69⟩
/-- Rotation entry 2624 in the panel certificates modulo 83. -/
def e83_2624 : Entry := ⟨((-495,-270,-1110),(-450,1158,-81),(-1050,-369,558)),0,5,70⟩
/-- Rotation entry 2625 in the panel certificates modulo 83. -/
def e83_2625 : Entry := ⟨((-450,-81,-1158),(-1050,558,369),(-495,-1110,270)),0,5,72⟩
/-- Rotation entry 2626 in the panel certificates modulo 83. -/
def e83_2626 : Entry := ⟨((-747,0,996),(996,0,747),(0,1245,0)),0,3,0⟩
/-- Rotation entry 2627 in the panel certificates modulo 83. -/
def e83_2627 : Entry := ⟨((-415,-1162,-166),(830,-415,830),(830,-166,-913)),1,5,0⟩
/-- Rotation entry 2628 in the panel certificates modulo 83. -/
def e83_2628 : Entry := ⟨((-630,-975,-450),(1050,-450,-495),(225,-630,1050)),0,0,9⟩
/-- Rotation entry 2629 in the panel certificates modulo 83. -/
def e83_2629 : Entry := ⟨((-450,975,630),(-495,450,-1050),(-1050,-630,225)),0,0,16⟩
/-- Rotation entry 2630 in the panel certificates modulo 83. -/
def e83_2630 : Entry := ⟨((-450,-495,1050),(975,450,630),(-630,1050,225)),0,0,26⟩
/-- Rotation entry 2631 in the panel certificates modulo 83. -/
def e83_2631 : Entry := ⟨((-450,1050,-495),(-630,225,1050),(-975,-630,-450)),0,0,28⟩
/-- Rotation entry 2632 in the panel certificates modulo 83. -/
def e83_2632 : Entry := ⟨((-30,-945,-810),(-810,630,-705),(-945,-510,630)),0,0,52⟩
/-- Rotation entry 2633 in the panel certificates modulo 83. -/
def e83_2633 : Entry := ⟨((-630,-810,-705),(-510,945,-630),(945,-30,-810)),0,0,54⟩
/-- Rotation entry 2634 in the panel certificates modulo 83. -/
def e83_2634 : Entry := ⟨((-810,-945,30),(705,-630,-810),(-630,510,-945)),0,0,57⟩
/-- Rotation entry 2635 in the panel certificates modulo 83. -/
def e83_2635 : Entry := ⟨((-1060,620,-205),(520,565,-980),(-395,-920,-740)),1,0,2⟩
/-- Rotation entry 2636 in the panel certificates modulo 83. -/
def e83_2636 : Entry := ⟨((-220,380,-1165),(1045,-560,-380),(-640,-1045,-220)),1,0,7⟩
/-- Rotation entry 2637 in the panel certificates modulo 83. -/
def e83_2637 : Entry := ⟨((-380,-560,1045),(1165,-380,220),(-220,-1045,-640)),1,0,15⟩
/-- Rotation entry 2638 in the panel certificates modulo 83. -/
def e83_2638 : Entry := ⟨((-835,920,80),(880,760,445),(-280,-355,1160)),1,0,19⟩
/-- Rotation entry 2639 in the panel certificates modulo 83. -/
def e83_2639 : Entry := ⟨((-700,755,-700),(245,-700,-1000),(-1000,-700,245)),1,0,29⟩
/-- Rotation entry 2640 in the panel certificates modulo 83. -/
def e83_2640 : Entry := ⟨((-640,605,-880),(605,-640,-880),(-880,-880,35)),1,0,32⟩
/-- Rotation entry 2641 in the panel certificates modulo 83. -/
def e83_2641 : Entry := ⟨((-800,-380,-875),(-620,1075,100),(-725,-500,880)),1,0,39⟩
/-- Rotation entry 2642 in the panel certificates modulo 83. -/
def e83_2642 : Entry := ⟨((-1160,-80,445),(-355,920,-760),(-280,-835,-880)),1,0,40⟩
/-- Rotation entry 2643 in the panel certificates modulo 83. -/
def e83_2643 : Entry := ⟨((-1180,-235,320),(-205,1220,140),(-340,80,-1195)),1,0,46⟩
/-- Rotation entry 2644 in the panel certificates modulo 83. -/
def e83_2644 : Entry := ⟨((-1220,-140,205),(235,-320,1180),(-80,1195,340)),1,0,55⟩
/-- Rotation entry 2645 in the panel certificates modulo 83. -/
def e83_2645 : Entry := ⟨((-320,-605,-1040),(1085,320,-520),(520,-1040,445)),1,0,66⟩
/-- Rotation entry 2646 in the panel certificates modulo 83. -/
def e83_2646 : Entry := ⟨((-380,-1160,-245),(1180,-395,40),(115,220,-1220)),1,0,69⟩
/-- Rotation entry 2647 in the panel certificates modulo 83. -/
def e83_2647 : Entry := ⟨((-380,-500,1075),(800,725,620),(-875,880,100)),1,0,72⟩
/-- Rotation entry 2648 in the panel certificates modulo 83. -/
def e83_2648 : Entry := ⟨((-1075,500,380),(620,725,800),(-100,-880,875)),1,0,74⟩
/-- Rotation entry 2649 in the panel certificates modulo 83. -/
def e83_2649 : Entry := ⟨((-40,-1180,395),(1220,-115,-220),(-245,-380,-1160)),1,0,75⟩
/-- Rotation entry 2650 in the panel certificates modulo 83. -/
def e83_2650 : Entry := ⟨((-725,-620,-800),(880,100,-875),(-500,1075,-380)),1,0,82⟩
/-- Rotation entry 2651 in the panel certificates modulo 83. -/
def e83_2651 : Entry := ⟨((-520,-395,-1060),(980,-740,-205),(-565,-920,620)),3,0,15⟩
/-- Rotation entry 2652 in the panel certificates modulo 83. -/
def e83_2652 : Entry := ⟨((-880,100,875),(725,-620,800),(500,1075,380)),3,0,66⟩
/-- Rotation entry 2653 in the panel certificates modulo 83. -/
def e83_2653 : Entry := ⟨((-620,800,-725),(1075,380,-500),(-100,-875,-880)),3,0,75⟩
/-- Rotation entry 2654 in the panel certificates modulo 83. -/
def e83_2654 : Entry := ⟨((369,-1158,-270),(558,-81,1110),(-1050,-450,495)),0,1,7⟩
/-- Rotation entry 2655 in the panel certificates modulo 83. -/
def e83_2655 : Entry := ⟨((-705,810,630),(-18,-774,975),(-1026,-543,-450)),0,1,40⟩
/-- Rotation entry 2656 in the panel certificates modulo 83. -/
def e83_2656 : Entry := ⟨((-990,-270,705),(738,-591,810),(-159,-1062,-630)),0,1,69⟩
/-- Rotation entry 2657 in the panel certificates modulo 83. -/
def e83_2657 : Entry := ⟨((-558,-369,1050),(-81,-1158,-450),(-1110,270,-495)),0,1,82⟩
/-- Rotation entry 2658 in the panel certificates modulo 83. -/
def e83_2658 : Entry := ⟨((-630,975,-450),(-450,234,1137),(-975,-738,-234)),0,5,7⟩
/-- Rotation entry 2659 in the panel certificates modulo 83. -/
def e83_2659 : Entry := ⟨((-270,591,-1062),(705,-810,-630),(-990,-738,-159)),0,5,40⟩
/-- Rotation entry 2660 in the panel certificates modulo 83. -/
def e83_2660 : Entry := ⟨((-510,-1071,-378),(630,78,-1071),(945,-630,510)),0,5,42⟩
/-- Rotation entry 2661 in the panel certificates modulo 83. -/
def e83_2661 : Entry := ⟨((-630,-1062,159),(705,-270,990),(810,-591,-738)),0,5,74⟩
/-- Rotation entry 2662 in the panel certificates modulo 83. -/
def e83_2662 : Entry := ⟨((-270,954,-753),(270,-705,-990),(-1185,-378,-54)),0,5,82⟩
/-- Rotation entry 2663 in the panel certificates modulo 83. -/
def e83_2663 : Entry := ⟨((-140,205,-1220),(461,1148,140),(-1148,436,205)),1,1,58⟩
/-- Rotation entry 2664 in the panel certificates modulo 83. -/
def e83_2664 : Entry := ⟨((-1108,-269,500),(-115,1180,380),(-556,292,-1075)),3,1,39⟩
/-- Rotation entry 2665 in the panel certificates modulo 83. -/
def e83_2665 : Entry := ⟨((-830,-415,830),(-830,830,-415),(415,830,830)),4,0,0⟩
/-- Rotation entry 2666 in the panel certificates modulo 83. -/
def e83_2666 : Entry := ⟨((0,0,1245),(996,-747,0),(-747,-996,0)),0,1,0⟩
/-- Rotation entry 2667 in the panel certificates modulo 83. -/
def e83_2667 : Entry := ⟨((-1050,495,-450),(-225,-1050,-630),(-630,-450,975)),0,0,5⟩
/-- Rotation entry 2668 in the panel certificates modulo 83. -/
def e83_2668 : Entry := ⟨((-1050,-225,-630),(450,630,-975),(-495,1050,450)),0,0,13⟩
/-- Rotation entry 2669 in the panel certificates modulo 83. -/
def e83_2669 : Entry := ⟨((-450,975,630),(495,-450,1050),(-1050,-630,225)),0,0,16⟩
/-- Rotation entry 2670 in the panel certificates modulo 83. -/
def e83_2670 : Entry := ⟨((-705,810,630),(-810,30,-945),(-630,-945,510)),0,0,40⟩
/-- Rotation entry 2671 in the panel certificates modulo 83. -/
def e83_2671 : Entry := ⟨((-945,-630,510),(-810,705,-630),(-30,810,945)),0,0,47⟩
/-- Rotation entry 2672 in the panel certificates modulo 83. -/
def e83_2672 : Entry := ⟨((-945,30,810),(-510,945,-630),(630,810,705)),0,0,54⟩
/-- Rotation entry 2673 in the panel certificates modulo 83. -/
def e83_2673 : Entry := ⟨((205,-1180,340),(1220,235,80),(140,-320,-1195)),3,0,23⟩
/-- Rotation entry 2674 in the panel certificates modulo 83. -/
def e83_2674 : Entry := ⟨((-445,-1040,-520),(-520,-320,1085),(-1040,605,-320)),3,0,65⟩
/-- Rotation entry 2675 in the panel certificates modulo 83. -/
def e83_2675 : Entry := ⟨((140,-755,980),(280,980,715),(-1205,140,280)),3,0,72⟩
/-- Rotation entry 2676 in the panel certificates modulo 83. -/
def e83_2676 : Entry := ⟨((-1075,-380,500),(-620,800,-725),(100,875,880)),3,0,75⟩
/-- Rotation entry 2677 in the panel certificates modulo 83. -/
def e83_2677 : Entry := ⟨((-1220,-220,115),(40,395,1180),(-245,1160,-380)),3,0,79⟩
/-- Rotation entry 2678 in the panel certificates modulo 83. -/
def e83_2678 : Entry := ⟨((-755,140,-980),(980,280,-715),(140,-1205,-280)),3,0,84⟩
/-- Rotation entry 2679 in the panel certificates modulo 83. -/
def e83_2679 : Entry := ⟨((166,-1162,415),(830,415,830),(-913,166,830)),3,1,0⟩
/-- Rotation entry 2680 in the panel certificates modulo 83. -/
def e83_2680 : Entry := ⟨((-166,-913,830),(1162,166,415),(-415,830,830)),1,1,0⟩
/-- Rotation entry 2681 in the panel certificates modulo 83. -/
def e83_2681 : Entry := ⟨((450,-630,-975),(1050,-225,630),(-495,-1050,450)),0,0,19⟩
/-- Rotation entry 2682 in the panel certificates modulo 83. -/
def e83_2682 : Entry := ⟨((495,-1110,-270),(990,270,705),(-570,-495,990)),0,0,68⟩
/-- Rotation entry 2683 in the panel certificates modulo 83. -/
def e83_2683 : Entry := ⟨((-990,-570,-495),(-705,990,270),(-270,-495,1110)),0,0,75⟩
/-- Rotation entry 2684 in the panel certificates modulo 83. -/
def e83_2684 : Entry := ⟨((205,-1180,340),(1220,235,80),(-140,320,1195)),3,0,23⟩
/-- Rotation entry 2685 in the panel certificates modulo 83. -/
def e83_2685 : Entry := ⟨((340,-1195,-80),(1180,320,235),(-205,-140,1220)),3,0,42⟩
/-- Rotation entry 2686 in the panel certificates modulo 83. -/
def e83_2686 : Entry := ⟨((-445,-1040,-520),(-1040,605,-320),(-520,-320,1085)),3,0,65⟩
/-- Rotation entry 2687 in the panel certificates modulo 83. -/
def e83_2687 : Entry := ⟨((-220,-1220,-115),(395,40,-1180),(1160,-245,380)),3,0,83⟩
/-- Rotation entry 2688 in the panel certificates modulo 83. -/
def e83_2688 : Entry := ⟨((-810,-705,630),(-945,630,-510),(-30,-810,-945)),0,0,42⟩
/-- Rotation entry 2689 in the panel certificates modulo 83. -/
def e83_2689 : Entry := ⟨((-395,-220,-1160),(1180,-115,-380),(40,1220,-245)),3,0,50⟩
/-- Rotation entry 2690 in the panel certificates modulo 83. -/
def e83_2690 : Entry := ⟨((-620,725,-800),(100,-880,-875),(-1075,-500,380)),3,0,76⟩
/-- Rotation entry 2691 in the panel certificates modulo 83. -/
def e83_2691 : Entry := ⟨((-270,-30,-1215),(-270,1215,30),(1185,270,-270)),0,0,2⟩
/-- Rotation entry 2692 in the panel certificates modulo 83. -/
def e83_2692 : Entry := ⟨((-495,-1110,-270),(-990,270,705),(-570,495,-990)),0,0,61⟩
/-- Rotation entry 2693 in the panel certificates modulo 83. -/
def e83_2693 : Entry := ⟨((570,-495,-990),(495,1110,-270),(-990,270,-705)),0,0,72⟩
/-- Rotation entry 2694 in the panel certificates modulo 83. -/
def e83_2694 : Entry := ⟨((-980,-205,-740),(520,-1060,-395),(565,620,-920)),3,0,20⟩
/-- Rotation entry 2695 in the panel certificates modulo 83. -/
def e83_2695 : Entry := ⟨((-380,-1075,-500),(-875,-100,880),(800,-620,725)),3,0,70⟩
/-- Rotation entry 2696 in the panel certificates modulo 83. -/
def e83_2696 : Entry := ⟨((126,-657,-1050),(225,1050,-630),(1218,-126,225)),0,1,6⟩
/-- Rotation entry 2697 in the panel certificates modulo 83. -/
def e83_2697 : Entry := ⟨((-81,-1158,-450),(558,369,-1050),(1110,-270,495)),0,1,82⟩
/-- Rotation entry 2698 in the panel certificates modulo 83. -/
def e83_2698 : Entry := ⟨((-913,830,-166),(-166,-415,-1162),(-830,-830,415)),1,3,0⟩
/-- Rotation entry 2699 in the panel certificates modulo 83. -/
def e83_2699 : Entry := ⟨((166,-1162,415),(830,415,830),(913,-166,-830)),3,1,0⟩
/-- Rotation entry 2700 in the panel certificates modulo 83. -/
def e83_2700 : Entry := ⟨((-913,166,-830),(830,415,-830),(-166,1162,415)),4,1,0⟩
/-- Rotation entry 2701 in the panel certificates modulo 83. -/
def e83_2701 : Entry := ⟨((-166,-830,913),(415,830,830),(-1162,415,166)),4,3,0⟩
/-- Rotation entry 2702 in the panel certificates modulo 83. -/
def e83_2702 : Entry := ⟨((415,-166,1162),(-830,830,415),(-830,-913,166)),3,5,0⟩
/-- Rotation entry 2703 in the panel certificates modulo 83. -/
def e83_2703 : Entry := ⟨((-205,-740,980),(1060,395,520),(620,-920,-565)),3,0,7⟩
/-- Rotation entry 2704 in the panel certificates modulo 83. -/
def e83_2704 : Entry := ⟨((-880,445,-760),(835,80,-920),(-280,-1160,-355)),3,0,18⟩
/-- Rotation entry 2705 in the panel certificates modulo 83. -/
def e83_2705 : Entry := ⟨((-245,-1000,700),(1000,245,700),(700,-700,-755)),3,0,33⟩
/-- Rotation entry 2706 in the panel certificates modulo 83. -/
def e83_2706 : Entry := ⟨((-205,-140,1220),(1180,320,235),(340,-1195,-80)),3,0,42⟩
/-- Rotation entry 2707 in the panel certificates modulo 83. -/
def e83_2707 : Entry := ⟨((-715,280,980),(980,-140,755),(-280,-1205,140)),3,0,73⟩
/-- Rotation entry 2708 in the panel certificates modulo 83. -/
def e83_2708 : Entry := ⟨((-1040,-520,445),(320,-1085,-520),(605,-320,1040)),3,0,77⟩
/-- Rotation entry 2709 in the panel certificates modulo 83. -/
def e83_2709 : Entry := ⟨((-30,-270,1215),(810,-927,-186),(-945,-786,-198)),0,5,29⟩
/-- Rotation entry 2710 in the panel certificates modulo 83. -/
def e83_2710 : Entry := ⟨((-945,786,198),(30,-270,1215),(-810,-927,-186)),0,5,36⟩
/-- Rotation entry 2711 in the panel certificates modulo 83. -/
def e83_2711 : Entry := ⟨((-705,630,-810),(270,1062,591),(-990,-159,738)),0,5,39⟩
/-- Rotation entry 2712 in the panel certificates modulo 83. -/
def e83_2712 : Entry := ⟨((-945,30,-810),(30,-1242,-81),(-810,-81,942)),0,5,44⟩
/-- Rotation entry 2713 in the panel certificates modulo 83. -/
def e83_2713 : Entry := ⟨((-630,159,1062),(-810,738,-591),(-705,-990,-270)),0,5,78⟩
/-- Rotation entry 2714 in the panel certificates modulo 83. -/
def e83_2714 : Entry := ⟨((-395,-292,1144),(1060,-619,208),(520,1040,445)),3,5,82⟩
/-- Rotation entry 2715 in the panel certificates modulo 83. -/
def e83_2715 : Entry := ⟨((-415,830,830),(830,830,-415),(-830,415,-830)),1,0,0⟩
/-- Rotation entry 2716 in the panel certificates modulo 83. -/
def e83_2716 : Entry := ⟨((-830,-415,-830),(-415,-830,830),(-830,830,415)),3,0,0⟩
/-- Rotation entry 2717 in the panel certificates modulo 83. -/
def e83_2717 : Entry := ⟨((-830,-415,830),(-415,-830,-830),(830,-830,415)),4,0,0⟩
/-- Rotation entry 2718 in the panel certificates modulo 83. -/
def e83_2718 : Entry := ⟨((-830,830,415),(830,913,-166),(415,-166,1162)),3,5,0⟩
/-- Rotation entry 2719 in the panel certificates modulo 83. -/
def e83_2719 : Entry := ⟨((-830,-166,-913),(830,415,-830),(415,-1162,-166)),4,5,0⟩
/-- Rotation entry 2720 in the panel certificates modulo 83. -/
def e83_2720 : Entry := ⟨((-830,415,-830),(830,-166,-913),(-415,-1162,-166)),1,5,0⟩
/-- Rotation entry 2721 in the panel certificates modulo 83. -/
def e83_2721 : Entry := ⟨((-996,-747,0),(747,-996,0),(0,0,-1245)),0,4,0⟩
/-- Rotation entry 2722 in the panel certificates modulo 83. -/
def e83_2722 : Entry := ⟨((270,30,1215),(1185,270,-270),(270,-1215,-30)),0,0,2⟩
/-- Rotation entry 2723 in the panel certificates modulo 83. -/
def e83_2723 : Entry := ⟨((630,-450,975),(225,-1050,-630),(-1050,-495,450)),0,0,12⟩
/-- Rotation entry 2724 in the panel certificates modulo 83. -/
def e83_2724 : Entry := ⟨((-450,-975,-630),(1050,-630,225),(-495,-450,1050)),0,0,17⟩
/-- Rotation entry 2725 in the panel certificates modulo 83. -/
def e83_2725 : Entry := ⟨((450,-495,1050),(975,-450,-630),(-630,-1050,-225)),0,0,23⟩
/-- Rotation entry 2726 in the panel certificates modulo 83. -/
def e83_2726 : Entry := ⟨((-630,225,1050),(-450,1050,-495),(975,630,450)),0,0,28⟩
/-- Rotation entry 2727 in the panel certificates modulo 83. -/
def e83_2727 : Entry := ⟨((-30,-270,1215),(1215,-270,-30),(270,1185,270)),0,0,29⟩
/-- Rotation entry 2728 in the panel certificates modulo 83. -/
def e83_2728 : Entry := ⟨((30,-1215,-270),(-1215,30,-270),(-270,-270,1185)),0,0,32⟩
/-- Rotation entry 2729 in the panel certificates modulo 83. -/
def e83_2729 : Entry := ⟨((-1215,-270,-30),(270,-1185,-270),(-30,270,-1215)),0,0,36⟩
/-- Rotation entry 2730 in the panel certificates modulo 83. -/
def e83_2730 : Entry := ⟨((-810,945,30),(-630,-510,-945),(-705,-630,810)),0,0,38⟩
/-- Rotation entry 2731 in the panel certificates modulo 83. -/
def e83_2731 : Entry := ⟨((-630,510,945),(810,945,30),(-705,630,-810)),0,0,39⟩
/-- Rotation entry 2732 in the panel certificates modulo 83. -/
def e83_2732 : Entry := ⟨((705,-810,630),(630,945,510),(-810,30,945)),0,0,58⟩
/-- Rotation entry 2733 in the panel certificates modulo 83. -/
def e83_2733 : Entry := ⟨((-705,-810,630),(810,30,945),(630,-945,-510)),0,0,59⟩
/-- Rotation entry 2734 in the panel certificates modulo 83. -/
def e83_2734 : Entry := ⟨((-990,-705,270),(-495,270,-1110),(-570,990,495)),0,0,65⟩
/-- Rotation entry 2735 in the panel certificates modulo 83. -/
def e83_2735 : Entry := ⟨((-570,-990,495),(-495,-270,-1110),(990,-705,-270)),0,0,70⟩
/-- Rotation entry 2736 in the panel certificates modulo 83. -/
def e83_2736 : Entry := ⟨((-270,-1110,495),(-705,-270,-990),(-990,495,570)),0,0,76⟩
/-- Rotation entry 2737 in the panel certificates modulo 83. -/
def e83_2737 : Entry := ⟨((-990,-495,-570),(270,-1110,495),(-705,270,990)),0,0,77⟩
/-- Rotation entry 2738 in the panel certificates modulo 83. -/
def e83_2738 : Entry := ⟨((270,-495,1110),(705,990,270),(-990,570,495)),0,0,78⟩
/-- Rotation entry 2739 in the panel certificates modulo 83. -/
def e83_2739 : Entry := ⟨((-270,705,990),(1110,-270,495),(-495,-990,570)),0,0,82⟩
/-- Rotation entry 2740 in the panel certificates modulo 83. -/
def e83_2740 : Entry := ⟨((-880,-640,605),(-35,880,880),(-880,605,-640)),1,0,4⟩
/-- Rotation entry 2741 in the panel certificates modulo 83. -/
def e83_2741 : Entry := ⟨((235,-1220,-80),(320,140,-1195),(-1180,-205,-340)),1,0,18⟩
/-- Rotation entry 2742 in the panel certificates modulo 83. -/
def e83_2742 : Entry := ⟨((-235,80,1220),(1180,340,205),(320,-1195,140)),1,0,20⟩
/-- Rotation entry 2743 in the panel certificates modulo 83. -/
def e83_2743 : Entry := ⟨((-380,220,1165),(1045,640,220),(-560,1045,-380)),1,0,21⟩
/-- Rotation entry 2744 in the panel certificates modulo 83. -/
def e83_2744 : Entry := ⟨((80,-835,920),(1160,-280,-355),(-445,-880,-760)),1,0,24⟩
/-- Rotation entry 2745 in the panel certificates modulo 83. -/
def e83_2745 : Entry := ⟨((-880,-835,-280),(445,-80,-1160),(-760,920,-355)),1,0,44⟩
/-- Rotation entry 2746 in the panel certificates modulo 83. -/
def e83_2746 : Entry := ⟨((-1160,220,-395),(245,1220,-40),(-380,115,1180)),1,0,56⟩
/-- Rotation entry 2747 in the panel certificates modulo 83. -/
def e83_2747 : Entry := ⟨((-220,395,1160),(115,1180,-380),(-1220,40,-245)),1,0,60⟩
/-- Rotation entry 2748 in the panel certificates modulo 83. -/
def e83_2748 : Entry := ⟨((-1180,-40,395),(-115,1220,-220),(380,245,1160)),1,0,64⟩
/-- Rotation entry 2749 in the panel certificates modulo 83. -/
def e83_2749 : Entry := ⟨((-1180,395,-40),(-380,-1160,-245),(-115,-220,1220)),1,0,69⟩
/-- Rotation entry 2750 in the panel certificates modulo 83. -/
def e83_2750 : Entry := ⟨((-280,-715,980),(1205,-280,140),(140,980,755)),1,0,71⟩
/-- Rotation entry 2751 in the panel certificates modulo 83. -/
def e83_2751 : Entry := ⟨((-1040,520,445),(-605,-320,-1040),(-320,-1085,520)),1,0,79⟩
/-- Rotation entry 2752 in the panel certificates modulo 83. -/
def e83_2752 : Entry := ⟨((-980,715,280),(755,980,140),(140,-280,1205)),1,0,83⟩
/-- Rotation entry 2753 in the panel certificates modulo 83. -/
def e83_2753 : Entry := ⟨((-520,-445,1040),(1085,-520,320),(320,1040,605)),1,0,84⟩
/-- Rotation entry 2754 in the panel certificates modulo 83. -/
def e83_2754 : Entry := ⟨((-975,-738,-234),(-630,975,-450),(450,-234,-1137)),0,5,7⟩
/-- Rotation entry 2755 in the panel certificates modulo 83. -/
def e83_2755 : Entry := ⟨((-990,-639,-402),(570,-198,-1089),(-495,1050,-450)),0,5,14⟩
/-- Rotation entry 2756 in the panel certificates modulo 83. -/
def e83_2756 : Entry := ⟨((-30,-1215,-270),(-945,198,-786),(-810,-186,927)),0,5,33⟩
/-- Rotation entry 2757 in the panel certificates modulo 83. -/
def e83_2757 : Entry := ⟨((-630,-705,810),(975,18,774),(450,-1026,-543)),0,5,55⟩
/-- Rotation entry 2758 in the panel certificates modulo 83. -/
def e83_2758 : Entry := ⟨((-495,990,570),(-450,402,-1089),(-1050,-639,198)),0,5,66⟩
/-- Rotation entry 2759 in the panel certificates modulo 83. -/
def e83_2759 : Entry := ⟨((-1205,-56,-308),(280,355,-1160),(-140,1192,331)),1,5,19⟩
/-- Rotation entry 2760 in the panel certificates modulo 83. -/
def e83_2760 : Entry := ⟨((415,830,-830),(830,-830,-415),(830,415,830)),3,0,0⟩
/-- Rotation entry 2761 in the panel certificates modulo 83. -/
def e83_2761 : Entry := ⟨((0,996,-747),(0,-747,-996),(-1245,0,0)),0,5,0⟩
/-- Rotation entry 2762 in the panel certificates modulo 83. -/
def e83_2762 : Entry := ⟨((-166,830,913),(415,-830,830),(1162,415,-166)),2,3,0⟩
/-- Rotation entry 2763 in the panel certificates modulo 83. -/
def e83_2763 : Entry := ⟨((166,1162,-415),(-913,-166,-830),(-830,415,830)),2,4,0⟩
/-- Rotation entry 2764 in the panel certificates modulo 83. -/
def e83_2764 : Entry := ⟨((-270,1215,-30),(-1185,-270,-270),(-270,-30,1215)),0,0,1⟩
/-- Rotation entry 2765 in the panel certificates modulo 83. -/
def e83_2765 : Entry := ⟨((270,-30,-1215),(-1185,270,-270),(270,1215,30)),0,0,3⟩
/-- Rotation entry 2766 in the panel certificates modulo 83. -/
def e83_2766 : Entry := ⟨((225,630,1050),(630,-975,450),(-1050,-450,495)),0,0,7⟩
/-- Rotation entry 2767 in the panel certificates modulo 83. -/
def e83_2767 : Entry := ⟨((-630,975,450),(-225,-630,1050),(1050,450,495)),0,0,8⟩
/-- Rotation entry 2768 in the panel certificates modulo 83. -/
def e83_2768 : Entry := ⟨((1050,-225,630),(450,-630,-975),(495,1050,-450)),0,0,19⟩
/-- Rotation entry 2769 in the panel certificates modulo 83. -/
def e83_2769 : Entry := ⟨((975,-450,-630),(450,-495,1050),(630,1050,225)),0,0,23⟩
/-- Rotation entry 2770 in the panel certificates modulo 83. -/
def e83_2770 : Entry := ⟨((-630,1050,-225),(-975,-450,630),(450,495,1050)),0,0,25⟩
/-- Rotation entry 2771 in the panel certificates modulo 83. -/
def e83_2771 : Entry := ⟨((-450,1050,495),(-975,-630,450),(630,-225,1050)),0,0,27⟩
/-- Rotation entry 2772 in the panel certificates modulo 83. -/
def e83_2772 : Entry := ⟨((30,270,-1215),(1215,-270,-30),(270,1185,270)),0,0,29⟩
/-- Rotation entry 2773 in the panel certificates modulo 83. -/
def e83_2773 : Entry := ⟨((-30,1215,-270),(-270,-270,-1185),(-1215,30,270)),0,0,31⟩
/-- Rotation entry 2774 in the panel certificates modulo 83. -/
def e83_2774 : Entry := ⟨((1215,270,-30),(30,-270,-1215),(270,-1185,270)),0,0,35⟩
/-- Rotation entry 2775 in the panel certificates modulo 83. -/
def e83_2775 : Entry := ⟨((510,945,630),(-945,-30,810),(630,-810,705)),0,0,45⟩
/-- Rotation entry 2776 in the panel certificates modulo 83. -/
def e83_2776 : Entry := ⟨((945,810,-30),(510,-630,-945),(-630,705,-810)),0,0,50⟩
/-- Rotation entry 2777 in the panel certificates modulo 83. -/
def e83_2777 : Entry := ⟨((-630,810,705),(-945,-30,-810),(510,945,-630)),0,0,51⟩
/-- Rotation entry 2778 in the panel certificates modulo 83. -/
def e83_2778 : Entry := ⟨((630,705,-810),(945,-810,30),(-510,-630,-945)),0,0,55⟩
/-- Rotation entry 2779 in the panel certificates modulo 83. -/
def e83_2779 : Entry := ⟨((30,810,-945),(-810,-705,-630),(-945,630,510)),0,0,56⟩
/-- Rotation entry 2780 in the panel certificates modulo 83. -/
def e83_2780 : Entry := ⟨((705,630,810),(-810,945,-30),(-630,-510,945)),0,0,60⟩
/-- Rotation entry 2781 in the panel certificates modulo 83. -/
def e83_2781 : Entry := ⟨((-270,990,705),(-495,570,-990),(1110,495,-270)),0,0,67⟩
/-- Rotation entry 2782 in the panel certificates modulo 83. -/
def e83_2782 : Entry := ⟨((990,270,705),(495,-1110,-270),(570,495,-990)),0,0,68⟩
/-- Rotation entry 2783 in the panel certificates modulo 83. -/
def e83_2783 : Entry := ⟨((570,990,-495),(990,-705,-270),(495,270,1110)),0,0,70⟩
/-- Rotation entry 2784 in the panel certificates modulo 83. -/
def e83_2784 : Entry := ⟨((-705,990,270),(-990,-570,-495),(270,495,-1110)),0,0,75⟩
/-- Rotation entry 2785 in the panel certificates modulo 83. -/
def e83_2785 : Entry := ⟨((990,-495,570),(705,270,-990),(270,1110,495)),0,0,79⟩
/-- Rotation entry 2786 in the panel certificates modulo 83. -/
def e83_2786 : Entry := ⟨((-270,495,1110),(990,-570,495),(705,990,-270)),0,0,80⟩
/-- Rotation entry 2787 in the panel certificates modulo 83. -/
def e83_2787 : Entry := ⟨((495,570,990),(-270,-990,705),(-1110,495,270)),0,0,81⟩
/-- Rotation entry 2788 in the panel certificates modulo 83. -/
def e83_2788 : Entry := ⟨((1110,495,270),(495,-570,-990),(270,-990,705)),0,0,84⟩
/-- Rotation entry 2789 in the panel certificates modulo 83. -/
def e83_2789 : Entry := ⟨((1045,560,380),(220,380,-1165),(640,-1045,-220)),4,0,10⟩
/-- Rotation entry 2790 in the panel certificates modulo 83. -/
def e83_2790 : Entry := ⟨((-220,1165,-380),(-640,220,1045),(-1045,-380,-560)),4,0,12⟩
/-- Rotation entry 2791 in the panel certificates modulo 83. -/
def e83_2791 : Entry := ⟨((565,920,620),(-520,-395,1060),(-980,740,-205)),4,0,16⟩
/-- Rotation entry 2792 in the panel certificates modulo 83. -/
def e83_2792 : Entry := ⟨((380,220,1165),(-560,-1045,380),(1045,-640,-220)),4,0,28⟩
/-- Rotation entry 2793 in the panel certificates modulo 83. -/
def e83_2793 : Entry := ⟨((-640,880,-605),(-880,-35,880),(605,880,640)),4,0,30⟩
/-- Rotation entry 2794 in the panel certificates modulo 83. -/
def e83_2794 : Entry := ⟨((355,920,-760),(-1160,80,-445),(280,-835,-880)),4,0,37⟩
/-- Rotation entry 2795 in the panel certificates modulo 83. -/
def e83_2795 : Entry := ⟨((1075,620,-100),(-500,725,-880),(380,-800,-875)),4,0,41⟩
/-- Rotation entry 2796 in the panel certificates modulo 83. -/
def e83_2796 : Entry := ⟨((1180,-115,380),(-395,-220,1160),(40,1220,245)),4,0,48⟩
/-- Rotation entry 2797 in the panel certificates modulo 83. -/
def e83_2797 : Entry := ⟨((-245,1220,-40),(-380,-115,-1180),(-1160,-220,395)),4,0,49⟩
/-- Rotation entry 2798 in the panel certificates modulo 83. -/
def e83_2798 : Entry := ⟨((-380,875,800),(-1075,100,-620),(500,880,-725)),4,0,54⟩
/-- Rotation entry 2799 in the panel certificates modulo 83. -/
def e83_2799 : Entry := ⟨((1220,40,-245),(-220,-395,-1160),(-115,1180,-380)),4,0,57⟩
/-- Rotation entry 2800 in the panel certificates modulo 83. -/
def e83_2800 : Entry := ⟨((875,880,100),(380,-500,1075),(800,-725,-620)),4,0,69⟩
/-- Rotation entry 2801 in the panel certificates modulo 83. -/
def e83_2801 : Entry := ⟨((445,1040,-520),(-520,-320,-1085),(-1040,605,320)),4,0,71⟩
/-- Rotation entry 2802 in the panel certificates modulo 83. -/
def e83_2802 : Entry := ⟨((-245,1160,380),(-40,-395,1180),(1220,220,115)),4,0,76⟩
/-- Rotation entry 2803 in the panel certificates modulo 83. -/
def e83_2803 : Entry := ⟨((558,81,1110),(-1050,450,495),(369,1158,-270)),0,4,9⟩
/-- Rotation entry 2804 in the panel certificates modulo 83. -/
def e83_2804 : Entry := ⟨((1050,225,-630),(126,-1218,-225),(-657,126,-1050)),0,4,14⟩
/-- Rotation entry 2805 in the panel certificates modulo 83. -/
def e83_2805 : Entry := ⟨((450,975,630),(543,-774,810),(-1026,18,705)),0,4,17⟩
/-- Rotation entry 2806 in the panel certificates modulo 83. -/
def e83_2806 : Entry := ⟨((450,1050,-495),(-1158,369,-270),(-81,558,1110)),0,4,21⟩
/-- Rotation entry 2807 in the panel certificates modulo 83. -/
def e83_2807 : Entry := ⟨((1215,30,270),(138,-1134,-495),(234,513,-1110)),0,4,34⟩
/-- Rotation entry 2808 in the panel certificates modulo 83. -/
def e83_2808 : Entry := ⟨((-270,1185,270),(-753,54,-990),(-954,-378,705)),0,4,36⟩
/-- Rotation entry 2809 in the panel certificates modulo 83. -/
def e83_2809 : Entry := ⟨((81,1242,-30),(-810,30,-945),(942,-81,-810)),0,4,40⟩
/-- Rotation entry 2810 in the panel certificates modulo 83. -/
def e83_2810 : Entry := ⟨((81,942,-810),(-30,-810,-945),(-1242,81,-30)),0,4,42⟩
/-- Rotation entry 2811 in the panel certificates modulo 83. -/
def e83_2811 : Entry := ⟨((369,558,1050),(-1158,-81,450),(270,-1110,495)),0,4,77⟩
/-- Rotation entry 2812 in the panel certificates modulo 83. -/
def e83_2812 : Entry := ⟨((523,836,-760),(760,-880,-445),(-836,-277,-880)),4,4,5⟩
/-- Rotation entry 2813 in the panel certificates modulo 83. -/
def e83_2813 : Entry := ⟨((565,980,-520),(56,-608,-1085),(1108,-469,320)),4,4,32⟩
/-- Rotation entry 2814 in the panel certificates modulo 83. -/
def e83_2814 : Entry := ⟨((830,830,415),(830,-415,-830),(-415,830,-830)),2,0,0⟩
/-- Rotation entry 2815 in the panel certificates modulo 83. -/
def e83_2815 : Entry := ⟨((0,0,1245),(996,-747,0),(747,996,0)),0,1,0⟩
/-- Rotation entry 2816 in the panel certificates modulo 83. -/
def e83_2816 : Entry := ⟨((630,225,1050),(975,-630,-450),(-450,-1050,495)),0,0,21⟩
/-- Rotation entry 2817 in the panel certificates modulo 83. -/
def e83_2817 : Entry := ⟨((-630,225,1050),(450,-1050,495),(975,630,450)),0,0,28⟩
/-- Rotation entry 2818 in the panel certificates modulo 83. -/
def e83_2818 : Entry := ⟨((30,810,945),(945,-630,510),(-810,-705,630)),0,0,42⟩
/-- Rotation entry 2819 in the panel certificates modulo 83. -/
def e83_2819 : Entry := ⟨((-945,630,510),(30,810,-945),(810,705,630)),0,0,56⟩
/-- Rotation entry 2820 in the panel certificates modulo 83. -/
def e83_2820 : Entry := ⟨((-705,630,810),(-810,-945,30),(630,-510,945)),0,0,57⟩
/-- Rotation entry 2821 in the panel certificates modulo 83. -/
def e83_2821 : Entry := ⟨((705,270,990),(-990,495,570),(-270,-1110,495)),0,0,76⟩
/-- Rotation entry 2822 in the panel certificates modulo 83. -/
def e83_2822 : Entry := ⟨((245,700,1000),(-1000,700,-245),(-700,-755,700)),4,0,36⟩
/-- Rotation entry 2823 in the panel certificates modulo 83. -/
def e83_2823 : Entry := ⟨((715,980,-280),(-980,755,140),(280,140,1205)),4,0,77⟩
/-- Rotation entry 2824 in the panel certificates modulo 83. -/
def e83_2824 : Entry := ⟨((927,-186,810),(-270,-1215,30),(-786,198,945)),0,4,4⟩
/-- Rotation entry 2825 in the panel certificates modulo 83. -/
def e83_2825 : Entry := ⟨((-225,1050,630),(-126,-657,1050),(-1218,-126,-225)),0,4,12⟩
/-- Rotation entry 2826 in the panel certificates modulo 83. -/
def e83_2826 : Entry := ⟨((-945,510,-630),(-666,63,1050),(462,1134,225)),0,4,53⟩
/-- Rotation entry 2827 in the panel certificates modulo 83. -/
def e83_2827 : Entry := ⟨((-270,-270,1185),(1215,-30,270),(-30,1215,270)),0,0,32⟩
/-- Rotation entry 2828 in the panel certificates modulo 83. -/
def e83_2828 : Entry := ⟨((-945,630,-510),(-810,-705,630),(30,810,945)),0,0,42⟩
/-- Rotation entry 2829 in the panel certificates modulo 83. -/
def e83_2829 : Entry := ⟨((-510,945,-630),(-630,-810,-705),(-945,30,810)),0,0,54⟩
/-- Rotation entry 2830 in the panel certificates modulo 83. -/
def e83_2830 : Entry := ⟨((1060,620,-205),(520,-565,980),(395,-920,-740)),4,0,3⟩
/-- Rotation entry 2831 in the panel certificates modulo 83. -/
def e83_2831 : Entry := ⟨((-100,1075,-620),(875,-380,-800),(-880,-500,-725)),4,0,53⟩
/-- Rotation entry 2832 in the panel certificates modulo 83. -/
def e83_2832 : Entry := ⟨((1071,-378,510),(630,510,-945),(78,1071,630)),0,4,60⟩
/-- Rotation entry 2833 in the panel certificates modulo 83. -/
def e83_2833 : Entry := ⟨((558,-369,1050),(1110,270,-495),(-81,1158,450)),0,4,83⟩
/-- Rotation entry 2834 in the panel certificates modulo 83. -/
def e83_2834 : Entry := ⟨((450,630,-975),(-1050,-225,-630),(495,-1050,-450)),0,0,13⟩
/-- Rotation entry 2835 in the panel certificates modulo 83. -/
def e83_2835 : Entry := ⟨((-30,270,1215),(270,-1185,270),(1215,270,-30)),0,0,35⟩
/-- Rotation entry 2836 in the panel certificates modulo 83. -/
def e83_2836 : Entry := ⟨((220,380,-1165),(-1045,-560,-380),(-640,1045,220)),4,0,10⟩
/-- Rotation entry 2837 in the panel certificates modulo 83. -/
def e83_2837 : Entry := ⟨((-740,980,-205),(-395,-520,-1060),(-920,-565,620)),4,0,23⟩
/-- Rotation entry 2838 in the panel certificates modulo 83. -/
def e83_2838 : Entry := ⟨((-880,880,-35),(640,605,-880),(605,640,880)),4,0,33⟩
/-- Rotation entry 2839 in the panel certificates modulo 83. -/
def e83_2839 : Entry := ⟨((220,1160,395),(1220,-245,40),(-115,-380,1180)),4,0,40⟩
/-- Rotation entry 2840 in the panel certificates modulo 83. -/
def e83_2840 : Entry := ⟨((-500,725,-880),(-380,800,875),(1075,620,-100)),4,0,41⟩
/-- Rotation entry 2841 in the panel certificates modulo 83. -/
def e83_2841 : Entry := ⟨((880,875,-100),(-500,380,-1075),(-725,800,620)),4,0,62⟩
/-- Rotation entry 2842 in the panel certificates modulo 83. -/
def e83_2842 : Entry := ⟨((1075,500,380),(620,-725,-800),(-100,880,-875)),4,0,79⟩
/-- Rotation entry 2843 in the panel certificates modulo 83. -/
def e83_2843 : Entry := ⟨((980,715,280),(755,-980,-140),(140,280,-1205)),4,0,82⟩
/-- Rotation entry 2844 in the panel certificates modulo 83. -/
def e83_2844 : Entry := ⟨((-126,1218,225),(657,-126,1050),(-1050,-225,630)),0,4,14⟩
/-- Rotation entry 2845 in the panel certificates modulo 83. -/
def e83_2845 : Entry := ⟨((1089,198,-570),(402,639,990),(-450,1050,-495)),0,4,28⟩
/-- Rotation entry 2846 in the panel certificates modulo 83. -/
def e83_2846 : Entry := ⟨((630,510,-945),(-78,-1071,-630),(1071,-378,510)),0,4,60⟩
/-- Rotation entry 2847 in the panel certificates modulo 83. -/
def e83_2847 : Entry := ⟨((630,450,975),(1050,-495,-450),(225,1050,-630)),0,0,6⟩
/-- Rotation entry 2848 in the panel certificates modulo 83. -/
def e83_2848 : Entry := ⟨((225,630,-1050),(1050,450,495),(-630,975,450)),0,0,8⟩
/-- Rotation entry 2849 in the panel certificates modulo 83. -/
def e83_2849 : Entry := ⟨((-495,450,1050),(1050,630,225),(-450,975,-630)),0,0,15⟩
/-- Rotation entry 2850 in the panel certificates modulo 83. -/
def e83_2850 : Entry := ⟨((-570,990,-495),(495,-270,-1110),(-990,-705,-270)),0,0,71⟩
/-- Rotation entry 2851 in the panel certificates modulo 83. -/
def e83_2851 : Entry := ⟨((-700,700,-755),(-245,-1000,-700),(1000,245,-700)),4,0,34⟩
/-- Rotation entry 2852 in the panel certificates modulo 83. -/
def e83_2852 : Entry := ⟨((-500,725,-880),(1075,620,-100),(-380,800,875)),4,0,41⟩
/-- Rotation entry 2853 in the panel certificates modulo 83. -/
def e83_2853 : Entry := ⟨((980,280,715),(140,-1205,280),(-755,140,980)),4,0,67⟩
/-- Rotation entry 2854 in the panel certificates modulo 83. -/
def e83_2854 : Entry := ⟨((715,980,-280),(280,140,1205),(-980,755,140)),4,0,77⟩
/-- Rotation entry 2855 in the panel certificates modulo 83. -/
def e83_2855 : Entry := ⟨((990,639,-402),(495,-1050,-450),(-570,198,-1089)),0,6,13⟩
/-- Rotation entry 2856 in the panel certificates modulo 83. -/
def e83_2856 : Entry := ⟨((-495,1050,-450),(-1110,-558,-81),(270,-369,-1158)),0,6,14⟩
/-- Rotation entry 2857 in the panel certificates modulo 83. -/
def e83_2857 : Entry := ⟨((495,450,-1050),(990,402,639),(-570,1089,198)),0,6,17⟩
/-- Rotation entry 2858 in the panel certificates modulo 83. -/
def e83_2858 : Entry := ⟨((270,369,1158),(-495,-1050,450),(-1110,558,81)),0,6,19⟩
/-- Rotation entry 2859 in the panel certificates modulo 83. -/
def e83_2859 : Entry := ⟨((270,270,-1185),(990,-753,54),(705,954,378)),0,6,32⟩
/-- Rotation entry 2860 in the panel certificates modulo 83. -/
def e83_2860 : Entry := ⟨((-270,1185,270),(-990,-54,-753),(705,378,-954)),0,6,36⟩
/-- Rotation entry 2861 in the panel certificates modulo 83. -/
def e83_2861 : Entry := ⟨((-975,774,18),(-630,-810,705),(-450,-543,-1026)),0,6,44⟩
/-- Rotation entry 2862 in the panel certificates modulo 83. -/
def e83_2862 : Entry := ⟨((705,630,810),(-990,159,738),(-270,1062,-591)),0,6,60⟩
/-- Rotation entry 2863 in the panel certificates modulo 83. -/
def e83_2863 : Entry := ⟨((1050,639,198),(450,-402,-1089),(495,-990,570)),0,6,83⟩
/-- Rotation entry 2864 in the panel certificates modulo 83. -/
def e83_2864 : Entry := ⟨((-80,1220,-235),(-445,-248,-1136),(-1160,11,452)),4,6,9⟩
/-- Rotation entry 2865 in the panel certificates modulo 83. -/
def e83_2865 : Entry := ⟨((640,704,803),(1045,-220,-640),(220,-1003,704)),4,6,26⟩
/-- Rotation entry 2866 in the panel certificates modulo 83. -/
def e83_2866 : Entry := ⟨((-830,830,-415),(-166,415,1162),(913,830,-166)),4,2,0⟩
/-- Rotation entry 2867 in the panel certificates modulo 83. -/
def e83_2867 : Entry := ⟨((-270,705,-990),(1110,-270,-495),(495,990,570)),0,0,63⟩
/-- Rotation entry 2868 in the panel certificates modulo 83. -/
def e83_2868 : Entry := ⟨((380,1075,-500),(-875,-100,-880),(-800,620,725)),4,0,64⟩
/-- Rotation entry 2869 in the panel certificates modulo 83. -/
def e83_2869 : Entry := ⟨((-605,320,1040),(-1040,-520,-445),(-320,1085,-520)),4,0,74⟩
/-- Rotation entry 2870 in the panel certificates modulo 83. -/
def e83_2870 : Entry := ⟨((495,-138,1134),(-1110,234,513),(270,1215,30)),0,6,3⟩
/-- Rotation entry 2871 in the panel certificates modulo 83. -/
def e83_2871 : Entry := ⟨((630,975,-450),(-705,-18,-1026),(810,-774,-543)),0,6,10⟩
/-- Rotation entry 2872 in the panel certificates modulo 83. -/
def e83_2872 : Entry := ⟨((450,1137,234),(975,-234,-738),(630,-450,975)),0,6,12⟩
/-- Rotation entry 2873 in the panel certificates modulo 83. -/
def e83_2873 : Entry := ⟨((-945,198,786),(810,186,927),(30,1215,-270)),0,6,34⟩
/-- Rotation entry 2874 in the panel certificates modulo 83. -/
def e83_2874 : Entry := ⟨((-630,945,-510),(-1050,-666,63),(-225,462,1134)),0,6,37⟩
/-- Rotation entry 2875 in the panel certificates modulo 83. -/
def e83_2875 : Entry := ⟨((945,510,-630),(630,-1071,78),(510,378,1071)),0,6,52⟩
/-- Rotation entry 2876 in the panel certificates modulo 83. -/
def e83_2876 : Entry := ⟨((-705,270,990),(-810,591,-738),(630,1062,159)),0,6,77⟩
/-- Rotation entry 2877 in the panel certificates modulo 83. -/
def e83_2877 : Entry := ⟨((280,1160,-355),(1205,-308,-56),(140,331,1192)),4,6,17⟩
/-- Rotation entry 2878 in the panel certificates modulo 83. -/
def e83_2878 : Entry := ⟨((450,-495,1050),(975,-450,-630),(630,1050,225)),0,0,23⟩
/-- Rotation entry 2879 in the panel certificates modulo 83. -/
def e83_2879 : Entry := ⟨((-640,220,1045),(-220,1165,-380),(1045,380,560)),4,0,12⟩
/-- Rotation entry 2880 in the panel certificates modulo 83. -/
def e83_2880 : Entry := ⟨((280,-355,1160),(-835,-920,-80),(-880,760,445)),4,0,14⟩
/-- Rotation entry 2881 in the panel certificates modulo 83. -/
def e83_2881 : Entry := ⟨((-380,800,875),(-500,725,-880),(-1075,-620,100)),4,0,41⟩
/-- Rotation entry 2882 in the panel certificates modulo 83. -/
def e83_2882 : Entry := ⟨((-495,1134,138),(-270,30,-1215),(1110,513,-234)),0,6,4⟩
/-- Rotation entry 2883 in the panel certificates modulo 83. -/
def e83_2883 : Entry := ⟨((1110,-81,558),(495,-450,-1050),(270,1158,-369)),0,6,15⟩
/-- Rotation entry 2884 in the panel certificates modulo 83. -/
def e83_2884 : Entry := ⟨((990,402,639),(495,450,-1050),(570,-1089,-198)),0,6,17⟩
/-- Rotation entry 2885 in the panel certificates modulo 83. -/
def e83_2885 : Entry := ⟨((-270,1062,-591),(-705,-630,-810),(-990,159,738)),0,6,60⟩
/-- Rotation entry 2886 in the panel certificates modulo 83. -/
def e83_2886 : Entry := ⟨((245,1000,700),(-380,-616,1013),(1160,-413,184)),4,6,34⟩
/-- Rotation entry 2887 in the panel certificates modulo 83. -/
def e83_2887 : Entry := ⟨((-880,280,835),(-100,1141,-488),(875,412,784)),4,6,55⟩
/-- Rotation entry 2888 in the panel certificates modulo 83. -/
def e83_2888 : Entry := ⟨((395,40,1180),(1060,536,-373),(-520,1123,136)),4,6,66⟩
/-- Rotation entry 2889 in the panel certificates modulo 83. -/
def e83_2889 : Entry := ⟨((0,1245,0),(747,0,996),(-996,0,747)),0,2,0⟩
/-- Rotation entry 2890 in the panel certificates modulo 83. -/
def e83_2890 : Entry := ⟨((0,747,996),(0,996,-747),(1245,0,0)),0,5,0⟩
/-- Rotation entry 2891 in the panel certificates modulo 83. -/
def e83_2891 : Entry := ⟨((-270,1215,30),(-270,-30,-1215),(-1185,-270,270)),0,0,2⟩
/-- Rotation entry 2892 in the panel certificates modulo 83. -/
def e83_2892 : Entry := ⟨((-225,1050,-630),(1050,495,450),(-630,450,975)),0,0,11⟩
/-- Rotation entry 2893 in the panel certificates modulo 83. -/
def e83_2893 : Entry := ⟨((630,1050,-225),(450,-495,-1050),(-975,450,-630)),0,0,24⟩
/-- Rotation entry 2894 in the panel certificates modulo 83. -/
def e83_2894 : Entry := ⟨((-810,-30,945),(630,-945,510),(-705,-810,-630)),0,0,37⟩
/-- Rotation entry 2895 in the panel certificates modulo 83. -/
def e83_2895 : Entry := ⟨((-510,-630,945),(945,-810,-30),(630,705,810)),0,0,41⟩
/-- Rotation entry 2896 in the panel certificates modulo 83. -/
def e83_2896 : Entry := ⟨((-630,810,-705),(945,30,-810),(510,945,630)),0,0,45⟩
/-- Rotation entry 2897 in the panel certificates modulo 83. -/
def e83_2897 : Entry := ⟨((-30,945,810),(810,630,-705),(945,-510,630)),0,0,53⟩
/-- Rotation entry 2898 in the panel certificates modulo 83. -/
def e83_2898 : Entry := ⟨((-630,-510,945),(-705,-630,-810),(-810,945,-30)),0,0,60⟩
/-- Rotation entry 2899 in the panel certificates modulo 83. -/
def e83_2899 : Entry := ⟨((-990,270,705),(-495,-1110,-270),(570,-495,990)),0,0,61⟩
/-- Rotation entry 2900 in the panel certificates modulo 83. -/
def e83_2900 : Entry := ⟨((-990,570,495),(-270,495,-1110),(705,990,270)),0,0,78⟩
/-- Rotation entry 2901 in the panel certificates modulo 83. -/
def e83_2901 : Entry := ⟨((-520,980,-565),(-395,-740,-920),(-1060,-205,620)),1,0,3⟩
/-- Rotation entry 2902 in the panel certificates modulo 83. -/
def e83_2902 : Entry := ⟨((-920,-80,835),(760,445,880),(-355,1160,-280)),1,0,10⟩
/-- Rotation entry 2903 in the panel certificates modulo 83. -/
def e83_2903 : Entry := ⟨((-920,835,-80),(355,280,-1160),(760,880,445)),1,0,12⟩
/-- Rotation entry 2904 in the panel certificates modulo 83. -/
def e83_2904 : Entry := ⟨((-565,920,620),(-520,395,-1060),(980,740,-205)),1,0,17⟩
/-- Rotation entry 2905 in the panel certificates modulo 83. -/
def e83_2905 : Entry := ⟨((-835,920,80),(-880,-760,-445),(-280,-355,1160)),1,0,19⟩
/-- Rotation entry 2906 in the panel certificates modulo 83. -/
def e83_2906 : Entry := ⟨((-620,1060,205),(565,520,-980),(-920,-395,-740)),1,0,30⟩
/-- Rotation entry 2907 in the panel certificates modulo 83. -/
def e83_2907 : Entry := ⟨((740,920,395),(980,-565,-520),(-205,620,-1060)),1,0,34⟩
/-- Rotation entry 2908 in the panel certificates modulo 83. -/
def e83_2908 : Entry := ⟨((-760,920,-355),(-880,-835,-280),(-445,80,1160)),1,0,44⟩
/-- Rotation entry 2909 in the panel certificates modulo 83. -/
def e83_2909 : Entry := ⟨((-1075,620,-100),(-380,-800,-875),(500,725,-880)),1,0,48⟩
/-- Rotation entry 2910 in the panel certificates modulo 83. -/
def e83_2910 : Entry := ⟨((875,380,800),(-100,-1075,620),(-880,500,725)),1,0,52⟩
/-- Rotation entry 2911 in the panel certificates modulo 83. -/
def e83_2911 : Entry := ⟨((755,140,980),(-140,-1205,280),(-980,280,715)),1,0,62⟩
/-- Rotation entry 2912 in the panel certificates modulo 83. -/
def e83_2912 : Entry := ⟨((-395,40,1180),(220,-1220,115),(-1160,-245,-380)),1,0,63⟩
/-- Rotation entry 2913 in the panel certificates modulo 83. -/
def e83_2913 : Entry := ⟨((-115,1220,-220),(-380,-245,-1160),(-1180,-40,395)),1,0,64⟩
/-- Rotation entry 2914 in the panel certificates modulo 83. -/
def e83_2914 : Entry := ⟨((-1075,500,380),(-100,-880,875),(620,725,800)),1,0,74⟩
/-- Rotation entry 2915 in the panel certificates modulo 83. -/
def e83_2915 : Entry := ⟨((245,1160,380),(-40,395,-1180),(1220,-220,-115)),1,0,77⟩
/-- Rotation entry 2916 in the panel certificates modulo 83. -/
def e83_2916 : Entry := ⟨((-700,1000,245),(-700,-245,-1000),(755,700,-700)),3,0,3⟩
/-- Rotation entry 2917 in the panel certificates modulo 83. -/
def e83_2917 : Entry := ⟨((340,-205,1180),(1195,140,-320),(-80,1220,235)),3,0,10⟩
/-- Rotation entry 2918 in the panel certificates modulo 83. -/
def e83_2918 : Entry := ⟨((-980,740,205),(-520,-395,-1060),(565,920,-620)),3,0,15⟩
/-- Rotation entry 2919 in the panel certificates modulo 83. -/
def e83_2919 : Entry := ⟨((395,1060,-520),(740,205,980),(-920,620,565)),3,0,22⟩
/-- Rotation entry 2920 in the panel certificates modulo 83. -/
def e83_2920 : Entry := ⟨((640,605,880),(880,-880,-35),(-605,-640,880)),3,0,34⟩
/-- Rotation entry 2921 in the panel certificates modulo 83. -/
def e83_2921 : Entry := ⟨((-565,520,980),(920,-395,740),(620,1060,-205)),3,0,36⟩
/-- Rotation entry 2922 in the panel certificates modulo 83. -/
def e83_2922 : Entry := ⟨((-100,1075,620),(-875,380,-800),(-880,-500,725)),3,0,43⟩
/-- Rotation entry 2923 in the panel certificates modulo 83. -/
def e83_2923 : Entry := ⟨((500,880,725),(380,-875,800),(-1075,100,620)),3,0,44⟩
/-- Rotation entry 2924 in the panel certificates modulo 83. -/
def e83_2924 : Entry := ⟨((-1220,140,205),(-235,-320,-1180),(80,1195,-340)),3,0,48⟩
/-- Rotation entry 2925 in the panel certificates modulo 83. -/
def e83_2925 : Entry := ⟨((115,1220,220),(-380,245,-1160),(1180,-40,-395)),3,0,71⟩
/-- Rotation entry 2926 in the panel certificates modulo 83. -/
def e83_2926 : Entry := ⟨((-980,-280,715),(-755,140,-980),(-140,1205,280)),3,0,84⟩
/-- Rotation entry 2927 in the panel certificates modulo 83. -/
def e83_2927 : Entry := ⟨((-1050,-495,450),(639,-990,402),(198,570,1089)),0,2,12⟩
/-- Rotation entry 2928 in the panel certificates modulo 83. -/
def e83_2928 : Entry := ⟨((-666,945,462),(-1050,-630,-225),(63,-510,1134)),0,2,15⟩
/-- Rotation entry 2929 in the panel certificates modulo 83. -/
def e83_2929 : Entry := ⟨((63,510,1134),(-666,-945,462),(1050,-630,225)),0,2,17⟩
/-- Rotation entry 2930 in the panel certificates modulo 83. -/
def e83_2930 : Entry := ⟨((1026,705,18),(-543,810,-774),(-450,630,975)),0,2,19⟩
/-- Rotation entry 2931 in the panel certificates modulo 83. -/
def e83_2931 : Entry := ⟨((-18,705,1026),(-774,-810,543),(-975,630,-450)),0,2,22⟩
/-- Rotation entry 2932 in the panel certificates modulo 83. -/
def e83_2932 : Entry := ⟨((-513,1110,-234),(-30,-270,-1215),(1134,495,-138)),0,2,30⟩
/-- Rotation entry 2933 in the panel certificates modulo 83. -/
def e83_2933 : Entry := ⟨((513,1110,234),(1134,-495,-138),(-30,270,-1215)),0,2,36⟩
/-- Rotation entry 2934 in the panel certificates modulo 83. -/
def e83_2934 : Entry := ⟨((945,630,510),(462,225,-1134),(-666,1050,-63)),0,2,49⟩
/-- Rotation entry 2935 in the panel certificates modulo 83. -/
def e83_2935 : Entry := ⟨((-543,450,1026),(-774,-975,18),(-810,630,-705)),0,2,52⟩
/-- Rotation entry 2936 in the panel certificates modulo 83. -/
def e83_2936 : Entry := ⟨((513,30,1134),(-234,-1215,138),(1110,-270,-495)),0,2,63⟩
/-- Rotation entry 2937 in the panel certificates modulo 83. -/
def e83_2937 : Entry := ⟨((-990,705,-270),(738,810,-591),(159,630,1062)),0,2,64⟩
/-- Rotation entry 2938 in the panel certificates modulo 83. -/
def e83_2938 : Entry := ⟨((-270,-705,990),(1062,-630,-159),(591,810,738)),0,2,66⟩
/-- Rotation entry 2939 in the panel certificates modulo 83. -/
def e83_2939 : Entry := ⟨((705,-270,990),(378,1185,54),(-954,270,753)),0,2,74⟩
/-- Rotation entry 2940 in the panel certificates modulo 83. -/
def e83_2940 : Entry := ⟨((-378,1185,-54),(954,270,-753),(-705,-270,-990)),0,2,76⟩
/-- Rotation entry 2941 in the panel certificates modulo 83. -/
def e83_2941 : Entry := ⟨((-639,1050,198),(-402,-450,1089),(-990,-495,-570)),0,2,77⟩
/-- Rotation entry 2942 in the panel certificates modulo 83. -/
def e83_2942 : Entry := ⟨((630,-450,975),(810,-543,-774),(705,1026,18)),0,5,12⟩
/-- Rotation entry 2943 in the panel certificates modulo 83. -/
def e83_2943 : Entry := ⟨((-495,-450,1050),(-1110,-81,-558),(-270,1158,369)),0,5,17⟩
/-- Rotation entry 2944 in the panel certificates modulo 83. -/
def e83_2944 : Entry := ⟨((495,1050,-450),(-570,-198,-1089),(-990,639,402)),0,5,19⟩
/-- Rotation entry 2945 in the panel certificates modulo 83. -/
def e83_2945 : Entry := ⟨((945,462,666),(630,225,-1050),(-510,1134,-63)),0,5,22⟩
/-- Rotation entry 2946 in the panel certificates modulo 83. -/
def e83_2946 : Entry := ⟨((30,-270,1215),(-945,786,198),(810,927,186)),0,5,36⟩
/-- Rotation entry 2947 in the panel certificates modulo 83. -/
def e83_2947 : Entry := ⟨((630,1071,78),(945,-510,-630),(510,-378,1071)),0,5,43⟩
/-- Rotation entry 2948 in the panel certificates modulo 83. -/
def e83_2948 : Entry := ⟨((30,-810,945),(-1215,186,198),(270,927,786)),0,5,49⟩
/-- Rotation entry 2949 in the panel certificates modulo 83. -/
def e83_2949 : Entry := ⟨((30,945,810),(270,786,-927),(-1215,198,-186)),0,5,52⟩
/-- Rotation entry 2950 in the panel certificates modulo 83. -/
def e83_2950 : Entry := ⟨((-450,1089,402),(-1050,-198,-639),(-495,-570,990)),0,5,62⟩
/-- Rotation entry 2951 in the panel certificates modulo 83. -/
def e83_2951 : Entry := ⟨((-1050,639,-198),(-495,-990,-570),(-450,-402,1089)),0,5,63⟩
/-- Rotation entry 2952 in the panel certificates modulo 83. -/
def e83_2952 : Entry := ⟨((1050,558,369),(495,-1110,270),(-450,81,1158)),0,5,69⟩
/-- Rotation entry 2953 in the panel certificates modulo 83. -/
def e83_2953 : Entry := ⟨((705,-270,990),(-630,-1062,159),(-810,591,738)),0,5,74⟩
/-- Rotation entry 2954 in the panel certificates modulo 83. -/
def e83_2954 : Entry := ⟨((270,1110,-495),(30,-513,-1134),(1215,-234,138)),0,5,76⟩
/-- Rotation entry 2955 in the panel certificates modulo 83. -/
def e83_2955 : Entry := ⟨((-270,1110,-495),(-1215,-234,138),(30,513,1134)),0,5,77⟩
/-- Rotation entry 2956 in the panel certificates modulo 83. -/
def e83_2956 : Entry := ⟨((-157,920,824),(424,-740,907),(1160,395,-220)),1,2,43⟩
/-- Rotation entry 2957 in the panel certificates modulo 83. -/
def e83_2957 : Entry := ⟨((-380,-560,1045),(800,-931,-208),(875,608,644)),1,5,15⟩
/-- Rotation entry 2958 in the panel certificates modulo 83. -/
def e83_2958 : Entry := ⟨((-208,1060,-619),(445,-520,-1040),(1144,395,292)),3,2,69⟩
/-- Rotation entry 2959 in the panel certificates modulo 83. -/
def e83_2959 : Entry := ⟨((1160,-245,380),(413,1000,-616),(-184,700,1013)),3,2,83⟩
/-- Rotation entry 2960 in the panel certificates modulo 83. -/
def e83_2960 : Entry := ⟨((280,611,1048),(-980,-520,565),(715,-952,364)),3,5,30⟩
/-- Rotation entry 2961 in the panel certificates modulo 83. -/
def e83_2961 : Entry := ⟨((-395,-40,1180),(520,-1123,136),(1060,536,373)),3,5,83⟩
/-- Rotation entry 2962 in the panel certificates modulo 83. -/
def e83_2962 : Entry := ⟨((913,830,-166),(-166,415,1162),(-830,830,-415)),4,2,0⟩
/-- Rotation entry 2963 in the panel certificates modulo 83. -/
def e83_2963 : Entry := ⟨((-415,-830,830),(-830,-415,-830),(830,-830,-415)),3,0,0⟩
/-- Rotation entry 2964 in the panel certificates modulo 83. -/
def e83_2964 : Entry := ⟨((-415,-830,-830),(-830,-415,830),(-830,830,-415)),4,0,0⟩
/-- Rotation entry 2965 in the panel certificates modulo 83. -/
def e83_2965 : Entry := ⟨((0,-996,-747),(1245,0,0),(0,-747,996)),0,6,0⟩
/-- Rotation entry 2966 in the panel certificates modulo 83. -/
def e83_2966 : Entry := ⟨((495,-1050,450),(-1050,-225,630),(-450,-630,-975)),0,0,14⟩
/-- Rotation entry 2967 in the panel certificates modulo 83. -/
def e83_2967 : Entry := ⟨((450,-630,975),(-1050,225,630),(-495,-1050,-450)),0,0,20⟩
/-- Rotation entry 2968 in the panel certificates modulo 83. -/
def e83_2968 : Entry := ⟨((-450,-1050,-495),(-975,630,-450),(-630,-225,1050)),0,0,22⟩
/-- Rotation entry 2969 in the panel certificates modulo 83. -/
def e83_2969 : Entry := ⟨((270,-1185,-270),(-30,270,-1215),(1215,270,30)),0,0,36⟩
/-- Rotation entry 2970 in the panel certificates modulo 83. -/
def e83_2970 : Entry := ⟨((510,-945,-630),(945,-30,810),(-630,-810,705)),0,0,44⟩
/-- Rotation entry 2971 in the panel certificates modulo 83. -/
def e83_2971 : Entry := ⟨((-945,-810,-30),(-510,630,-945),(-630,705,810)),0,0,48⟩
/-- Rotation entry 2972 in the panel certificates modulo 83. -/
def e83_2972 : Entry := ⟨((810,-705,-630),(30,-810,945),(-945,-630,-510)),0,0,49⟩
/-- Rotation entry 2973 in the panel certificates modulo 83. -/
def e83_2973 : Entry := ⟨((510,-630,-945),(945,810,-30),(630,-705,810)),0,0,50⟩
/-- Rotation entry 2974 in the panel certificates modulo 83. -/
def e83_2974 : Entry := ⟨((-705,-630,-810),(-630,-510,945),(810,-945,30)),0,0,60⟩
/-- Rotation entry 2975 in the panel certificates modulo 83. -/
def e83_2975 : Entry := ⟨((990,-705,270),(495,270,-1110),(-570,-990,-495)),0,0,64⟩
/-- Rotation entry 2976 in the panel certificates modulo 83. -/
def e83_2976 : Entry := ⟨((-570,-495,-990),(-990,-270,705),(-495,1110,-270)),0,0,69⟩
/-- Rotation entry 2977 in the panel certificates modulo 83. -/
def e83_2977 : Entry := ⟨((990,-705,-270),(570,990,-495),(-495,-270,-1110)),0,0,70⟩
/-- Rotation entry 2978 in the panel certificates modulo 83. -/
def e83_2978 : Entry := ⟨((270,-1110,-495),(990,495,-570),(705,-270,990)),0,0,74⟩
/-- Rotation entry 2979 in the panel certificates modulo 83. -/
def e83_2979 : Entry := ⟨((-270,-990,705),(495,570,990),(1110,-495,-270)),0,0,81⟩
/-- Rotation entry 2980 in the panel certificates modulo 83. -/
def e83_2980 : Entry := ⟨((-495,-990,570),(-1110,270,-495),(270,-705,-990)),0,0,82⟩
/-- Rotation entry 2981 in the panel certificates modulo 83. -/
def e83_2981 : Entry := ⟨((495,-570,-990),(1110,495,270),(-270,990,-705)),0,0,84⟩
/-- Rotation entry 2982 in the panel certificates modulo 83. -/
def e83_2982 : Entry := ⟨((-1060,205,-620),(520,980,-565),(395,-740,-920)),4,0,2⟩
/-- Rotation entry 2983 in the panel certificates modulo 83. -/
def e83_2983 : Entry := ⟨((700,-1000,245),(700,245,-1000),(755,700,700)),4,0,4⟩
/-- Rotation entry 2984 in the panel certificates modulo 83. -/
def e83_2984 : Entry := ⟨((80,-1220,235),(340,-205,-1180),(1195,140,320)),4,0,9⟩
/-- Rotation entry 2985 in the panel certificates modulo 83. -/
def e83_2985 : Entry := ⟨((-520,-395,1060),(565,920,620),(980,-740,205)),4,0,16⟩
/-- Rotation entry 2986 in the panel certificates modulo 83. -/
def e83_2986 : Entry := ⟨((-620,-205,-1060),(-920,740,395),(565,980,-520)),4,0,32⟩
/-- Rotation entry 2987 in the panel certificates modulo 83. -/
def e83_2987 : Entry := ⟨((-445,-1160,-80),(-760,355,-920),(-880,280,835)),4,0,55⟩
/-- Rotation entry 2988 in the panel certificates modulo 83. -/
def e83_2988 : Entry := ⟨((140,-1205,280),(980,280,715),(755,-140,-980)),4,0,67⟩
/-- Rotation entry 2989 in the panel certificates modulo 83. -/
def e83_2989 : Entry := ⟨((-520,-320,-1085),(445,1040,-520),(1040,-605,-320)),4,0,71⟩
/-- Rotation entry 2990 in the panel certificates modulo 83. -/
def e83_2990 : Entry := ⟨((-1050,-495,-450),(369,270,-1158),(558,-1110,-81)),0,2,11⟩
/-- Rotation entry 2991 in the panel certificates modulo 83. -/
def e83_2991 : Entry := ⟨((954,-705,-378),(270,-270,1185),(-753,-990,-54)),0,2,33⟩
/-- Rotation entry 2992 in the panel certificates modulo 83. -/
def e83_2992 : Entry := ⟨((-543,-450,1026),(774,-975,-18),(-810,-630,-705)),0,2,43⟩
/-- Rotation entry 2993 in the panel certificates modulo 83. -/
def e83_2993 : Entry := ⟨((639,-1050,-198),(990,495,570),(-402,-450,1089)),0,2,77⟩
/-- Rotation entry 2994 in the panel certificates modulo 83. -/
def e83_2994 : Entry := ⟨((-1110,-270,495),(-513,30,-1134),(234,-1215,-138)),0,2,83⟩
/-- Rotation entry 2995 in the panel certificates modulo 83. -/
def e83_2995 : Entry := ⟨((225,-1050,630),(1218,126,-225),(-126,-657,-1050)),0,4,11⟩
/-- Rotation entry 2996 in the panel certificates modulo 83. -/
def e83_2996 : Entry := ⟨((-1215,-30,270),(234,513,1110),(138,-1134,495)),0,4,33⟩
/-- Rotation entry 2997 in the panel certificates modulo 83. -/
def e83_2997 : Entry := ⟨((927,-786,-270),(-186,198,-1215),(-810,-945,-30)),0,4,39⟩
/-- Rotation entry 2998 in the panel certificates modulo 83. -/
def e83_2998 : Entry := ⟨((-666,63,-1050),(462,1134,-225),(-945,510,630)),0,4,43⟩
/-- Rotation entry 2999 in the panel certificates modulo 83. -/
def e83_2999 : Entry := ⟨((-726,-882,-495),(207,-726,990),(-990,495,570)),0,4,76⟩
/-- Rotation entry 3000 in the panel certificates modulo 83. -/
def e83_3000 : Entry := ⟨((-369,-558,-1050),(-270,1110,-495),(-1158,-81,450)),0,4,77⟩
/-- Rotation entry 3001 in the panel certificates modulo 83. -/
def e83_3001 : Entry := ⟨((1123,-520,-136),(40,395,-1180),(-536,-1060,-373)),4,2,76⟩
/-- Rotation entry 3002 in the panel certificates modulo 83. -/
def e83_3002 : Entry := ⟨((1215,-270,-30),(30,270,-1215),(-270,-1185,-270)),0,0,29⟩
/-- Rotation entry 3003 in the panel certificates modulo 83. -/
def e83_3003 : Entry := ⟨((705,-810,630),(810,-30,-945),(-630,-945,-510)),0,0,58⟩
/-- Rotation entry 3004 in the panel certificates modulo 83. -/
def e83_3004 : Entry := ⟨((980,-740,205),(-520,-395,1060),(-565,-920,-620)),4,0,16⟩
/-- Rotation entry 3005 in the panel certificates modulo 83. -/
def e83_3005 : Entry := ⟨((-1180,235,-320),(205,1220,140),(340,80,-1195)),4,0,43⟩
/-- Rotation entry 3006 in the panel certificates modulo 83. -/
def e83_3006 : Entry := ⟨((-880,-725,-500),(-875,800,380),(-100,-620,1075)),4,0,47⟩
/-- Rotation entry 3007 in the panel certificates modulo 83. -/
def e83_3007 : Entry := ⟨((280,-880,-835),(355,-760,920),(-1160,-445,80)),4,0,60⟩
/-- Rotation entry 3008 in the panel certificates modulo 83. -/
def e83_3008 : Entry := ⟨((-1185,270,270),(-54,-990,753),(-378,-705,-954)),0,2,4⟩
/-- Rotation entry 3009 in the panel certificates modulo 83. -/
def e83_3009 : Entry := ⟨((30,-945,-810),(81,810,-942),(-1242,30,-81)),0,2,53⟩
/-- Rotation entry 3010 in the panel certificates modulo 83. -/
def e83_3010 : Entry := ⟨((159,-990,-738),(1062,-270,591),(630,705,-810)),0,2,55⟩
/-- Rotation entry 3011 in the panel certificates modulo 83. -/
def e83_3011 : Entry := ⟨((-513,30,-1134),(1110,270,-495),(-234,1215,138)),0,2,83⟩
/-- Rotation entry 3012 in the panel certificates modulo 83. -/
def e83_3012 : Entry := ⟨((-270,-1215,30),(927,-186,810),(786,-198,-945)),0,4,4⟩
/-- Rotation entry 3013 in the panel certificates modulo 83. -/
def e83_3013 : Entry := ⟨((-945,510,-630),(-666,63,1050),(-462,-1134,-225)),0,4,53⟩
/-- Rotation entry 3014 in the panel certificates modulo 83. -/
def e83_3014 : Entry := ⟨((-1110,-270,495),(558,-369,1050),(81,-1158,-450)),0,4,83⟩
/-- Rotation entry 3015 in the panel certificates modulo 83. -/
def e83_3015 : Entry := ⟨((-172,-920,-821),(304,-835,872),(1195,80,-340)),4,2,39⟩
/-- Rotation entry 3016 in the panel certificates modulo 83. -/
def e83_3016 : Entry := ⟨((415,-830,830),(-166,830,913),(-1162,-415,166)),2,3,0⟩
/-- Rotation entry 3017 in the panel certificates modulo 83. -/
def e83_3017 : Entry := ⟨((-913,-166,-830),(166,1162,-415),(830,-415,-830)),2,4,0⟩
/-- Rotation entry 3018 in the panel certificates modulo 83. -/
def e83_3018 : Entry := ⟨((-630,-975,450),(-1050,450,-495),(-225,630,1050)),0,0,10⟩
/-- Rotation entry 3019 in the panel certificates modulo 83. -/
def e83_3019 : Entry := ⟨((810,-630,-705),(945,510,630),(-30,-945,810)),0,0,46⟩
/-- Rotation entry 3020 in the panel certificates modulo 83. -/
def e83_3020 : Entry := ⟨((-270,-1110,-495),(-705,-270,990),(990,-495,570)),0,0,79⟩
/-- Rotation entry 3021 in the panel certificates modulo 83. -/
def e83_3021 : Entry := ⟨((755,-700,700),(-700,245,1000),(-700,-1000,-245)),2,0,2⟩
/-- Rotation entry 3022 in the panel certificates modulo 83. -/
def e83_3022 : Entry := ⟨((-395,-740,920),(-520,980,565),(-1060,-205,-620)),2,0,4⟩
/-- Rotation entry 3023 in the panel certificates modulo 83. -/
def e83_3023 : Entry := ⟨((-760,-880,445),(920,-835,-80),(355,280,1160)),2,0,11⟩
/-- Rotation entry 3024 in the panel certificates modulo 83. -/
def e83_3024 : Entry := ⟨((-1165,380,220),(220,1045,-640),(-380,-560,-1045)),2,0,16⟩
/-- Rotation entry 3025 in the panel certificates modulo 83. -/
def e83_3025 : Entry := ⟨((245,-1000,700),(700,700,755),(-1000,245,700)),2,0,32⟩
/-- Rotation entry 3026 in the panel certificates modulo 83. -/
def e83_3026 : Entry := ⟨((-355,-760,-920),(1160,-445,-80),(-280,-880,835)),2,0,39⟩
/-- Rotation entry 3027 in the panel certificates modulo 83. -/
def e83_3027 : Entry := ⟨((-835,-880,280),(920,-760,355),(-80,445,1160)),2,0,43⟩
/-- Rotation entry 3028 in the panel certificates modulo 83. -/
def e83_3028 : Entry := ⟨((-1075,-100,-620),(500,-880,-725),(-380,-875,800)),2,0,45⟩
/-- Rotation entry 3029 in the panel certificates modulo 83. -/
def e83_3029 : Entry := ⟨((380,-1180,115),(-245,40,1220),(-1160,-395,-220)),2,0,53⟩
/-- Rotation entry 3030 in the panel certificates modulo 83. -/
def e83_3030 : Entry := ⟨((395,-220,-1160),(1180,115,380),(40,-1220,245)),2,0,55⟩
/-- Rotation entry 3031 in the panel certificates modulo 83. -/
def e83_3031 : Entry := ⟨((-140,-1220,-205),(-1195,80,340),(320,-235,1180)),2,0,60⟩
/-- Rotation entry 3032 in the panel certificates modulo 83. -/
def e83_3032 : Entry := ⟨((-875,100,-880),(800,620,-725),(380,-1075,-500)),2,0,71⟩
/-- Rotation entry 3033 in the panel certificates modulo 83. -/
def e83_3033 : Entry := ⟨((520,-1040,-445),(-320,-605,1040),(-1085,-320,-520)),2,0,83⟩
/-- Rotation entry 3034 in the panel certificates modulo 83. -/
def e83_3034 : Entry := ⟨((-445,-80,-1160),(760,920,-355),(-880,835,280)),4,0,45⟩
/-- Rotation entry 3035 in the panel certificates modulo 83. -/
def e83_3035 : Entry := ⟨((-81,-450,-1158),(1110,495,-270),(-558,1050,-369)),0,2,67⟩
/-- Rotation entry 3036 in the panel certificates modulo 83. -/
def e83_3036 : Entry := ⟨((270,-30,1215),(-1185,270,270),(-270,-1215,30)),0,0,4⟩
/-- Rotation entry 3037 in the panel certificates modulo 83. -/
def e83_3037 : Entry := ⟨((945,-810,30),(630,705,-810),(510,630,945)),0,0,55⟩
/-- Rotation entry 3038 in the panel certificates modulo 83. -/
def e83_3038 : Entry := ⟨((-990,-270,705),(-570,-495,-990),(495,-1110,270)),0,0,69⟩
/-- Rotation entry 3039 in the panel certificates modulo 83. -/
def e83_3039 : Entry := ⟨((990,-270,705),(-570,495,990),(-495,-1110,270)),0,0,72⟩
/-- Rotation entry 3040 in the panel certificates modulo 83. -/
def e83_3040 : Entry := ⟨((-270,-495,1110),(-990,-570,-495),(705,-990,-270)),0,0,75⟩
/-- Rotation entry 3041 in the panel certificates modulo 83. -/
def e83_3041 : Entry := ⟨((990,-570,495),(-270,495,1110),(-705,-990,270)),0,0,80⟩
/-- Rotation entry 3042 in the panel certificates modulo 83. -/
def e83_3042 : Entry := ⟨((605,-640,880),(-640,605,880),(-880,-880,-35)),2,0,31⟩
/-- Rotation entry 3043 in the panel certificates modulo 83. -/
def e83_3043 : Entry := ⟨((-1195,-340,-80),(-320,1180,-235),(140,-205,-1220)),2,0,40⟩
/-- Rotation entry 3044 in the panel certificates modulo 83. -/
def e83_3044 : Entry := ⟨((-725,-620,800),(-500,1075,380),(880,100,875)),2,0,63⟩
/-- Rotation entry 3045 in the panel certificates modulo 83. -/
def e83_3045 : Entry := ⟨((100,-875,-880),(1075,-380,500),(620,800,-725)),2,0,78⟩
/-- Rotation entry 3046 in the panel certificates modulo 83. -/
def e83_3046 : Entry := ⟨((715,-980,-280),(980,755,-140),(280,-140,1205)),2,0,79⟩
/-- Rotation entry 3047 in the panel certificates modulo 83. -/
def e83_3047 : Entry := ⟨((880,-875,-100),(725,800,-620),(-500,-380,-1075)),2,0,84⟩
/-- Rotation entry 3048 in the panel certificates modulo 83. -/
def e83_3048 : Entry := ⟨((-954,-270,753),(-378,1185,-54),(705,270,990)),0,2,76⟩
/-- Rotation entry 3049 in the panel certificates modulo 83. -/
def e83_3049 : Entry := ⟨((1220,-245,40),(-115,-380,1180),(-220,-1160,-395)),4,0,40⟩
/-- Rotation entry 3050 in the panel certificates modulo 83. -/
def e83_3050 : Entry := ⟨((-1075,-500,-380),(100,-880,875),(620,-725,-800)),4,0,79⟩
/-- Rotation entry 3051 in the panel certificates modulo 83. -/
def e83_3051 : Entry := ⟨((340,80,-1195),(-544,1117,-80),(-1067,-544,-340)),4,4,43⟩
/-- Rotation entry 3052 in the panel certificates modulo 83. -/
def e83_3052 : Entry := ⟨((320,-605,-1040),(1085,-320,520),(-520,-1040,445)),4,0,63⟩
/-- Rotation entry 3053 in the panel certificates modulo 83. -/
def e83_3053 : Entry := ⟨((-40,-395,1180),(-245,1160,380),(-1220,-220,-115)),4,0,76⟩
/-- Rotation entry 3054 in the panel certificates modulo 83. -/
def e83_3054 : Entry := ⟨((620,-725,-800),(1075,500,380),(100,-880,875)),4,0,79⟩
/-- Rotation entry 3055 in the panel certificates modulo 83. -/
def e83_3055 : Entry := ⟨((220,-115,1220),(-1160,380,245),(-395,-1180,-40)),4,0,84⟩
/-- Rotation entry 3056 in the panel certificates modulo 83. -/
def e83_3056 : Entry := ⟨((-810,30,-945),(81,1242,-30),(-942,81,810)),0,4,40⟩
/-- Rotation entry 3057 in the panel certificates modulo 83. -/
def e83_3057 : Entry := ⟨((-510,-945,-630),(-1134,462,225),(-63,-666,1050)),0,4,45⟩
/-- Rotation entry 3058 in the panel certificates modulo 83. -/
def e83_3058 : Entry := ⟨((-1195,-320,-140),(-340,1180,205),(80,235,-1220)),4,0,6⟩
/-- Rotation entry 3059 in the panel certificates modulo 83. -/
def e83_3059 : Entry := ⟨((205,-1060,620),(-740,395,920),(980,520,565)),4,0,29⟩
/-- Rotation entry 3060 in the panel certificates modulo 83. -/
def e83_3060 : Entry := ⟨((-880,280,835),(-760,355,-920),(-445,-1160,-80)),4,0,55⟩
/-- Rotation entry 3061 in the panel certificates modulo 83. -/
def e83_3061 : Entry := ⟨((-1205,-280,140),(-140,980,755),(280,-715,980)),4,0,70⟩
/-- Rotation entry 3062 in the panel certificates modulo 83. -/
def e83_3062 : Entry := ⟨((56,-608,-1085),(565,980,-520),(-1108,469,-320)),4,4,32⟩
/-- Rotation entry 3063 in the panel certificates modulo 83. -/
def e83_3063 : Entry := ⟨((-755,-700,-700),(700,-1000,245),(700,245,-1000)),4,0,4⟩
/-- Rotation entry 3064 in the panel certificates modulo 83. -/
def e83_3064 : Entry := ⟨((205,-1060,620),(980,520,565),(-740,395,920)),4,0,29⟩
/-- Rotation entry 3065 in the panel certificates modulo 83. -/
def e83_3065 : Entry := ⟨((-280,-980,715),(-1205,140,-280),(140,-755,-980)),4,0,61⟩
/-- Rotation entry 3066 in the panel certificates modulo 83. -/
def e83_3066 : Entry := ⟨((380,-1160,-245),(-115,220,-1220),(1180,395,-40)),4,0,72⟩
/-- Rotation entry 3067 in the panel certificates modulo 83. -/
def e83_3067 : Entry := ⟨((755,-980,-140),(980,715,280),(-140,-280,1205)),4,0,82⟩
/-- Rotation entry 3068 in the panel certificates modulo 83. -/
def e83_3068 : Entry := ⟨((-1160,380,245),(220,-115,1220),(-395,-1180,-40)),4,0,84⟩
/-- Rotation entry 3069 in the panel certificates modulo 83. -/
def e83_3069 : Entry := ⟨((800,-725,-620),(472,1004,-565),(-829,-128,-920)),4,4,69⟩
/-- Rotation entry 3070 in the panel certificates modulo 83. -/
def e83_3070 : Entry := ⟨((80,-920,835),(1160,355,280),(445,-760,-880)),4,0,22⟩
/-- Rotation entry 3071 in the panel certificates modulo 83. -/
def e83_3071 : Entry := ⟨((-140,320,-1195),(1220,235,-80),(205,-1180,-340)),4,0,24⟩
/-- Rotation entry 3072 in the panel certificates modulo 83. -/
def e83_3072 : Entry := ⟨((-945,810,-30),(198,186,-1215),(-786,-927,-270)),0,4,55⟩
/-- Rotation entry 3073 in the panel certificates modulo 83. -/
def e83_3073 : Entry := ⟨((-415,-830,-830),(166,-913,830),(1162,-166,-415)),4,4,0⟩
/-- Rotation entry 3074 in the panel certificates modulo 83. -/
def e83_3074 : Entry := ⟨((-1160,395,-220),(-245,-40,1220),(-380,-1180,-115)),4,0,46⟩
/-- Rotation entry 3075 in the panel certificates modulo 83. -/
def e83_3075 : Entry := ⟨((-1220,140,-205),(235,320,-1180),(80,1195,340)),4,0,50⟩
/-- Rotation entry 3076 in the panel certificates modulo 83. -/
def e83_3076 : Entry := ⟨((-280,-980,715),(140,-755,-980),(-1205,140,-280)),4,0,61⟩
/-- Rotation entry 3077 in the panel certificates modulo 83. -/
def e83_3077 : Entry := ⟨((-990,270,-705),(-159,1062,630),(-738,-591,810)),0,4,72⟩
/-- Rotation entry 3078 in the panel certificates modulo 83. -/
def e83_3078 : Entry := ⟨((-495,-990,570),(882,-726,-495),(-726,-207,-990)),0,4,82⟩
/-- Rotation entry 3079 in the panel certificates modulo 83. -/
def e83_3079 : Entry := ⟨((-980,205,740),(565,-620,920),(-520,-1060,-395)),2,0,13⟩
/-- Rotation entry 3080 in the panel certificates modulo 83. -/
def e83_3080 : Entry := ⟨((-835,-880,280),(80,-445,-1160),(-920,760,-355)),2,0,43⟩
/-- Rotation entry 3081 in the panel certificates modulo 83. -/
def e83_3081 : Entry := ⟨((-605,-320,1040),(320,1085,520),(-1040,520,-445)),2,0,76⟩
/-- Rotation entry 3082 in the panel certificates modulo 83. -/
def e83_3082 : Entry := ⟨((520,-1040,-445),(-1085,-320,-520),(-320,-605,1040)),2,0,83⟩
/-- Rotation entry 3083 in the panel certificates modulo 83. -/
def e83_3083 : Entry := ⟨((-81,-450,-1158),(1110,495,-270),(558,-1050,369)),0,2,67⟩
/-- Rotation entry 3084 in the panel certificates modulo 83. -/
def e83_3084 : Entry := ⟨((-1003,-220,-704),(704,-640,-803),(-220,-1045,640)),2,2,16⟩
/-- Rotation entry 3085 in the panel certificates modulo 83. -/
def e83_3085 : Entry := ⟨((225,-1050,-630),(-630,450,-975),(1050,495,-450)),0,0,12⟩
/-- Rotation entry 3086 in the panel certificates modulo 83. -/
def e83_3086 : Entry := ⟨((-920,-395,740),(-620,1060,-205),(565,520,980)),2,0,29⟩
/-- Rotation entry 3087 in the panel certificates modulo 83. -/
def e83_3087 : Entry := ⟨((-380,-800,875),(500,725,880),(1075,-620,-100)),2,0,50⟩
/-- Rotation entry 3088 in the panel certificates modulo 83. -/
def e83_3088 : Entry := ⟨((-140,-1220,-205),(-320,235,-1180),(1195,-80,-340)),2,0,60⟩
/-- Rotation entry 3089 in the panel certificates modulo 83. -/
def e83_3089 : Entry := ⟨((126,-1218,-225),(1050,225,-630),(657,-126,1050)),0,4,14⟩
/-- Rotation entry 3090 in the panel certificates modulo 83. -/
def e83_3090 : Entry := ⟨((450,-975,-630),(234,738,-975),(1137,234,450)),0,4,16⟩
/-- Rotation entry 3091 in the panel certificates modulo 83. -/
def e83_3091 : Entry := ⟨((975,-450,630),(774,543,-810),(-18,-1026,-705)),0,4,24⟩
/-- Rotation entry 3092 in the panel certificates modulo 83. -/
def e83_3092 : Entry := ⟨((-1110,-495,270),(234,138,1215),(513,-1134,30)),0,4,67⟩
/-- Rotation entry 3093 in the panel certificates modulo 83. -/
def e83_3093 : Entry := ⟨((198,-639,-1050),(-1089,402,-450),(-570,-990,495)),0,4,70⟩
/-- Rotation entry 3094 in the panel certificates modulo 83. -/
def e83_3094 : Entry := ⟨((-54,-378,1185),(-753,954,270),(990,705,270)),0,4,71⟩
/-- Rotation entry 3095 in the panel certificates modulo 83. -/
def e83_3095 : Entry := ⟨((-61,-952,-800),(-448,764,-875),(1160,245,-380)),2,4,82⟩
/-- Rotation entry 3096 in the panel certificates modulo 83. -/
def e83_3096 : Entry := ⟨((0,-1245,0),(-996,0,-747),(-747,0,996)),0,3,0⟩
/-- Rotation entry 3097 in the panel certificates modulo 83. -/
def e83_3097 : Entry := ⟨((830,-415,830),(-913,-166,830),(-166,-1162,-415)),1,4,0⟩
/-- Rotation entry 3098 in the panel certificates modulo 83. -/
def e83_3098 : Entry := ⟨((830,-913,166),(-415,-166,1162),(-830,-830,-415)),2,5,0⟩
/-- Rotation entry 3099 in the panel certificates modulo 83. -/
def e83_3099 : Entry := ⟨((-945,510,630),(810,630,705),(30,-945,810)),0,0,43⟩
/-- Rotation entry 3100 in the panel certificates modulo 83. -/
def e83_3100 : Entry := ⟨((30,-810,945),(810,-705,-630),(945,630,510)),0,0,49⟩
/-- Rotation entry 3101 in the panel certificates modulo 83. -/
def e83_3101 : Entry := ⟨((-1220,40,245),(220,-395,1160),(-115,-1180,-380)),2,0,38⟩
/-- Rotation entry 3102 in the panel certificates modulo 83. -/
def e83_3102 : Entry := ⟨((138,-1134,-495),(1215,30,270),(-234,-513,1110)),0,4,34⟩
/-- Rotation entry 3103 in the panel certificates modulo 83. -/
def e83_3103 : Entry := ⟨((-990,-705,-270),(753,-954,-270),(-54,-378,1185)),0,4,71⟩
/-- Rotation entry 3104 in the panel certificates modulo 83. -/
def e83_3104 : Entry := ⟨((-1110,-495,270),(270,-990,-705),(495,-570,990)),0,0,67⟩
/-- Rotation entry 3105 in the panel certificates modulo 83. -/
def e83_3105 : Entry := ⟨((-395,-520,1060),(-740,980,205),(-920,-565,-620)),3,0,24⟩
/-- Rotation entry 3106 in the panel certificates modulo 83. -/
def e83_3106 : Entry := ⟨((355,-760,-920),(-280,880,-835),(-1160,-445,-80)),3,0,38⟩
/-- Rotation entry 3107 in the panel certificates modulo 83. -/
def e83_3107 : Entry := ⟨((500,-725,-880),(1075,620,100),(380,-800,875)),3,0,55⟩
/-- Rotation entry 3108 in the panel certificates modulo 83. -/
def e83_3108 : Entry := ⟨((140,280,1205),(-755,980,-140),(-980,-715,280)),3,0,63⟩
/-- Rotation entry 3109 in the panel certificates modulo 83. -/
def e83_3109 : Entry := ⟨((380,-245,1160),(-1180,40,395),(-115,-1220,-220)),3,0,71⟩
/-- Rotation entry 3110 in the panel certificates modulo 83. -/
def e83_3110 : Entry := ⟨((1071,-78,630),(510,-630,-945),(-378,-1071,510)),0,4,50⟩
/-- Rotation entry 3111 in the panel certificates modulo 83. -/
def e83_3111 : Entry := ⟨((-78,-1071,-630),(630,510,-945),(-1071,378,-510)),0,4,60⟩
/-- Rotation entry 3112 in the panel certificates modulo 83. -/
def e83_3112 : Entry := ⟨((-207,726,990),(990,-495,570),(-726,-882,495)),0,4,79⟩
/-- Rotation entry 3113 in the panel certificates modulo 83. -/
def e83_3113 : Entry := ⟨((-913,-166,830),(830,-415,830),(166,1162,415)),1,4,0⟩
/-- Rotation entry 3114 in the panel certificates modulo 83. -/
def e83_3114 : Entry := ⟨((760,-880,445),(355,-280,-1160),(-920,-835,-80)),3,0,6⟩
/-- Rotation entry 3115 in the panel certificates modulo 83. -/
def e83_3115 : Entry := ⟨((835,-880,280),(920,760,-355),(-80,-445,-1160)),3,0,46⟩
/-- Rotation entry 3116 in the panel certificates modulo 83. -/
def e83_3116 : Entry := ⟨((-657,126,1050),(1050,225,630),(-126,1218,-225)),0,4,13⟩
/-- Rotation entry 3117 in the panel certificates modulo 83. -/
def e83_3117 : Entry := ⟨((-198,-186,1215),(-945,810,-30),(786,927,270)),0,4,55⟩
/-- Rotation entry 3118 in the panel certificates modulo 83. -/
def e83_3118 : Entry := ⟨((-1162,166,-415),(415,830,-830),(166,-913,-830)),3,4,0⟩
/-- Rotation entry 3119 in the panel certificates modulo 83. -/
def e83_3119 : Entry := ⟨((-830,-830,415),(-166,-415,-1162),(-913,830,-166)),1,3,0⟩
/-- Rotation entry 3120 in the panel certificates modulo 83. -/
def e83_3120 : Entry := ⟨((-835,80,920),(880,445,760),(280,-1160,355)),1,0,16⟩
/-- Rotation entry 3121 in the panel certificates modulo 83. -/
def e83_3121 : Entry := ⟨((-740,-920,-395),(-205,620,-1060),(-980,565,520)),1,0,34⟩
/-- Rotation entry 3122 in the panel certificates modulo 83. -/
def e83_3122 : Entry := ⟨((-760,-355,920),(-445,1160,80),(-880,-280,-835)),1,0,50⟩
/-- Rotation entry 3123 in the panel certificates modulo 83. -/
def e83_3123 : Entry := ⟨((235,-320,1180),(-1220,-140,205),(80,-1195,-340)),1,0,55⟩
/-- Rotation entry 3124 in the panel certificates modulo 83. -/
def e83_3124 : Entry := ⟨((-395,40,1180),(-220,1220,-115),(-1160,-245,-380)),1,0,63⟩
/-- Rotation entry 3125 in the panel certificates modulo 83. -/
def e83_3125 : Entry := ⟨((-725,-800,-620),(880,-875,100),(500,380,-1075)),1,0,67⟩
/-- Rotation entry 3126 in the panel certificates modulo 83. -/
def e83_3126 : Entry := ⟨((378,-954,705),(-54,-753,-990),(-1185,-270,270)),0,4,2⟩
/-- Rotation entry 3127 in the panel certificates modulo 83. -/
def e83_3127 : Entry := ⟨((-225,-1050,630),(-462,666,945),(-1134,-63,-510)),0,4,6⟩
/-- Rotation entry 3128 in the panel certificates modulo 83. -/
def e83_3128 : Entry := ⟨((-1213,-16,-280),(16,1237,-140),(-280,140,1205)),1,4,76⟩
/-- Rotation entry 3129 in the panel certificates modulo 83. -/
def e83_3129 : Entry := ⟨((1050,-630,225),(-450,-975,-630),(-495,-450,1050)),0,0,17⟩
/-- Rotation entry 3130 in the panel certificates modulo 83. -/
def e83_3130 : Entry := ⟨((630,-945,510),(-810,-30,945),(705,810,630)),0,0,37⟩
/-- Rotation entry 3131 in the panel certificates modulo 83. -/
def e83_3131 : Entry := ⟨((-495,-570,990),(-270,-990,-705),(1110,-495,270)),0,0,62⟩
/-- Rotation entry 3132 in the panel certificates modulo 83. -/
def e83_3132 : Entry := ⟨((570,-990,495),(-990,-705,-270),(-495,270,1110)),0,0,71⟩
/-- Rotation entry 3133 in the panel certificates modulo 83. -/
def e83_3133 : Entry := ⟨((-340,1180,-205),(-80,-235,-1220),(1195,320,-140)),3,0,5⟩
/-- Rotation entry 3134 in the panel certificates modulo 83. -/
def e83_3134 : Entry := ⟨((340,-205,1180),(1195,140,-320),(80,-1220,-235)),3,0,10⟩
/-- Rotation entry 3135 in the panel certificates modulo 83. -/
def e83_3135 : Entry := ⟨((740,205,980),(395,1060,-520),(920,-620,-565)),3,0,22⟩
/-- Rotation entry 3136 in the panel certificates modulo 83. -/
def e83_3136 : Entry := ⟨((740,-395,920),(205,-1060,-620),(980,520,-565)),3,0,30⟩
/-- Rotation entry 3137 in the panel certificates modulo 83. -/
def e83_3137 : Entry := ⟨((620,1060,-205),(920,-395,740),(-565,520,980)),3,0,36⟩
/-- Rotation entry 3138 in the panel certificates modulo 83. -/
def e83_3138 : Entry := ⟨((1180,320,235),(340,-1195,-80),(205,140,-1220)),3,0,42⟩
/-- Rotation entry 3139 in the panel certificates modulo 83. -/
def e83_3139 : Entry := ⟨((-395,1160,220),(-40,-245,1220),(1180,380,115)),3,0,45⟩
/-- Rotation entry 3140 in the panel certificates modulo 83. -/
def e83_3140 : Entry := ⟨((620,1075,-100),(-725,500,880),(800,-380,875)),3,0,60⟩
/-- Rotation entry 3141 in the panel certificates modulo 83. -/
def e83_3141 : Entry := ⟨((1205,280,140),(280,-715,-980),(140,-980,755)),3,0,64⟩
/-- Rotation entry 3142 in the panel certificates modulo 83. -/
def e83_3142 : Entry := ⟨((500,1075,380),(-880,100,875),(-725,620,-800)),3,0,66⟩
/-- Rotation entry 3143 in the panel certificates modulo 83. -/
def e83_3143 : Entry := ⟨((-1085,320,520),(-520,-1040,-445),(320,-605,1040)),3,0,82⟩
/-- Rotation entry 3144 in the panel certificates modulo 83. -/
def e83_3144 : Entry := ⟨((666,945,462),(63,510,-1134),(1050,-630,-225)),0,3,18⟩
/-- Rotation entry 3145 in the panel certificates modulo 83. -/
def e83_3145 : Entry := ⟨((198,945,786),(1215,-30,-270),(-186,810,-927)),0,3,31⟩
/-- Rotation entry 3146 in the panel certificates modulo 83. -/
def e83_3146 : Entry := ⟨((510,-630,945),(1134,225,-462),(63,1050,666)),0,3,48⟩
/-- Rotation entry 3147 in the panel certificates modulo 83. -/
def e83_3147 : Entry := ⟨((30,945,810),(-81,810,-942),(1242,30,-81)),0,3,52⟩
/-- Rotation entry 3148 in the panel certificates modulo 83. -/
def e83_3148 : Entry := ⟨((402,-450,1089),(990,-495,-570),(-639,-1050,-198)),0,3,76⟩
/-- Rotation entry 3149 in the panel certificates modulo 83. -/
def e83_3149 : Entry := ⟨((954,-270,753),(705,-270,-990),(-378,-1185,54)),0,3,77⟩
/-- Rotation entry 3150 in the panel certificates modulo 83. -/
def e83_3150 : Entry := ⟨((-1137,-234,450),(450,-975,630),(234,738,975)),0,4,15⟩
/-- Rotation entry 3151 in the panel certificates modulo 83. -/
def e83_3151 : Entry := ⟨((1026,-18,705),(543,-774,-810),(450,975,-630)),0,4,18⟩
/-- Rotation entry 3152 in the panel certificates modulo 83. -/
def e83_3152 : Entry := ⟨((-738,234,975),(-975,-450,-630),(234,-1137,450)),0,4,26⟩
/-- Rotation entry 3153 in the panel certificates modulo 83. -/
def e83_3153 : Entry := ⟨((-30,1215,-270),(513,-234,-1110),(1134,138,495)),0,4,31⟩
/-- Rotation entry 3154 in the panel certificates modulo 83. -/
def e83_3154 : Entry := ⟨((1071,-378,-510),(-78,-1071,630),(630,510,945)),0,4,38⟩
/-- Rotation entry 3155 in the panel certificates modulo 83. -/
def e83_3155 : Entry := ⟨((378,1071,510),(-1071,78,630),(-510,630,-945)),0,4,48⟩
/-- Rotation entry 3156 in the panel certificates modulo 83. -/
def e83_3156 : Entry := ⟨((810,-630,705),(-591,-1062,-270),(-738,159,990)),0,4,52⟩
/-- Rotation entry 3157 in the panel certificates modulo 83. -/
def e83_3157 : Entry := ⟨((207,-726,990),(-726,-882,-495),(990,-495,-570)),0,4,76⟩
/-- Rotation entry 3158 in the panel certificates modulo 83. -/
def e83_3158 : Entry := ⟨((495,450,1050),(-270,1158,-369),(-1110,-81,558)),0,6,18⟩
/-- Rotation entry 3159 in the panel certificates modulo 83. -/
def e83_3159 : Entry := ⟨((945,198,786),(810,-186,-927),(-30,1215,-270)),0,6,31⟩
/-- Rotation entry 3160 in the panel certificates modulo 83. -/
def e83_3160 : Entry := ⟨((-1050,63,666),(225,-1134,462),(630,510,945)),0,6,38⟩
/-- Rotation entry 3161 in the panel certificates modulo 83. -/
def e83_3161 : Entry := ⟨((-630,705,810),(-450,-1026,543),(975,-18,774)),0,6,48⟩
/-- Rotation entry 3162 in the panel certificates modulo 83. -/
def e83_3162 : Entry := ⟨((-630,1062,159),(-705,-270,-990),(-810,-591,738)),0,6,76⟩
/-- Rotation entry 3163 in the panel certificates modulo 83. -/
def e83_3163 : Entry := ⟨((565,920,-620),(-1096,355,-472),(-172,760,971)),3,3,15⟩
/-- Rotation entry 3164 in the panel certificates modulo 83. -/
def e83_3164 : Entry := ⟨((-308,1205,-56),(-1160,-280,355),(331,140,1192)),3,3,26⟩
/-- Rotation entry 3165 in the panel certificates modulo 83. -/
def e83_3165 : Entry := ⟨((-40,-245,1220),(395,-1160,-220),(-1180,-380,-115)),3,0,45⟩
/-- Rotation entry 3166 in the panel certificates modulo 83. -/
def e83_3166 : Entry := ⟨((591,1062,270),(810,-630,705),(738,-159,-990)),0,4,52⟩
/-- Rotation entry 3167 in the panel certificates modulo 83. -/
def e83_3167 : Entry := ⟨((1158,81,450),(-369,-558,1050),(-270,1110,495)),0,4,74⟩
/-- Rotation entry 3168 in the panel certificates modulo 83. -/
def e83_3168 : Entry := ⟨((-990,495,570),(-207,726,-990),(726,882,495)),0,4,76⟩
/-- Rotation entry 3169 in the panel certificates modulo 83. -/
def e83_3169 : Entry := ⟨((-270,1110,495),(1215,234,138),(-30,-513,1134)),0,6,74⟩
/-- Rotation entry 3170 in the panel certificates modulo 83. -/
def e83_3170 : Entry := ⟨((705,270,990),(-810,-591,738),(-630,1062,159)),0,6,76⟩
/-- Rotation entry 3171 in the panel certificates modulo 83. -/
def e83_3171 : Entry := ⟨((-172,-179,1220),(-1165,-380,-220),(404,-1172,-115)),3,4,17⟩
/-- Rotation entry 3172 in the panel certificates modulo 83. -/
def e83_3172 : Entry := ⟨((-740,980,205),(395,520,-1060),(920,565,620)),3,0,24⟩
/-- Rotation entry 3173 in the panel certificates modulo 83. -/
def e83_3173 : Entry := ⟨((657,1050,-126),(126,-225,-1218),(1050,-630,225)),0,3,17⟩
/-- Rotation entry 3174 in the panel certificates modulo 83. -/
def e83_3174 : Entry := ⟨((-1215,30,270),(-186,810,-927),(198,945,786)),0,3,31⟩
/-- Rotation entry 3175 in the panel certificates modulo 83. -/
def e83_3175 : Entry := ⟨((-990,-495,570),(639,-1050,198),(402,450,1089)),0,3,74⟩
/-- Rotation entry 3176 in the panel certificates modulo 83. -/
def e83_3176 : Entry := ⟨((810,-630,705),(591,1062,270),(-738,159,990)),0,4,52⟩
/-- Rotation entry 3177 in the panel certificates modulo 83. -/
def e83_3177 : Entry := ⟨((270,-1158,369),(-1110,-81,558),(495,450,1050)),0,6,18⟩
/-- Rotation entry 3178 in the panel certificates modulo 83. -/
def e83_3178 : Entry := ⟨((-415,1162,-166),(-830,-415,-830),(830,166,-913)),3,6,0⟩
/-- Rotation entry 3179 in the panel certificates modulo 83. -/
def e83_3179 : Entry := ⟨((140,205,1220),(-320,-1180,235),(-1195,340,80)),3,0,37⟩
/-- Rotation entry 3180 in the panel certificates modulo 83. -/
def e83_3180 : Entry := ⟨((-495,-450,1050),(990,402,639),(-570,1089,198)),0,6,17⟩
/-- Rotation entry 3181 in the panel certificates modulo 83. -/
def e83_3181 : Entry := ⟨((-657,1050,126),(126,225,-1218),(-1050,-630,-225)),0,3,15⟩
/-- Rotation entry 3182 in the panel certificates modulo 83. -/
def e83_3182 : Entry := ⟨((510,378,1071),(630,-1071,78),(945,510,-630)),0,6,52⟩
/-- Rotation entry 3183 in the panel certificates modulo 83. -/
def e83_3183 : Entry := ⟨((-1215,-30,270),(-30,-1215,-270),(270,-270,1185)),0,0,33⟩
/-- Rotation entry 3184 in the panel certificates modulo 83. -/
def e83_3184 : Entry := ⟨((140,-980,755),(1205,280,140),(-280,715,980)),3,0,64⟩
/-- Rotation entry 3185 in the panel certificates modulo 83. -/
def e83_3185 : Entry := ⟨((-500,380,1075),(725,-800,620),(-880,-875,-100)),3,0,81⟩
/-- Rotation entry 3186 in the panel certificates modulo 83. -/
def e83_3186 : Entry := ⟨((-1071,78,630),(-510,630,-945),(-378,-1071,-510)),0,4,48⟩
/-- Rotation entry 3187 in the panel certificates modulo 83. -/
def e83_3187 : Entry := ⟨((495,990,570),(882,-726,495),(-726,-207,990)),0,4,63⟩
/-- Rotation entry 3188 in the panel certificates modulo 83. -/
def e83_3188 : Entry := ⟨((1050,-495,450),(198,-570,-1089),(639,990,-402)),0,3,5⟩
/-- Rotation entry 3189 in the panel certificates modulo 83. -/
def e83_3189 : Entry := ⟨((80,235,1220),(-752,-964,235),(989,-752,80)),3,4,5⟩
/-- Rotation entry 3190 in the panel certificates modulo 83. -/
def e83_3190 : Entry := ⟨((270,-1110,495),(-990,-495,-570),(-705,270,990)),0,0,77⟩
/-- Rotation entry 3191 in the panel certificates modulo 83. -/
def e83_3191 : Entry := ⟨((-605,-640,880),(-640,-605,-880),(880,-880,-35)),3,0,34⟩
/-- Rotation entry 3192 in the panel certificates modulo 83. -/
def e83_3192 : Entry := ⟨((-1180,115,380),(-40,-1220,245),(395,220,1160)),3,0,50⟩
/-- Rotation entry 3193 in the panel certificates modulo 83. -/
def e83_3193 : Entry := ⟨((980,-755,140),(280,140,-1205),(715,980,280)),3,0,74⟩
/-- Rotation entry 3194 in the panel certificates modulo 83. -/
def e83_3194 : Entry := ⟨((225,630,1050),(462,945,-666),(-1134,510,-63)),0,3,7⟩
/-- Rotation entry 3195 in the panel certificates modulo 83. -/
def e83_3195 : Entry := ⟨((-270,-270,1185),(-753,990,54),(954,705,378)),0,3,32⟩
/-- Rotation entry 3196 in the panel certificates modulo 83. -/
def e83_3196 : Entry := ⟨((810,-945,-30),(-942,-810,81),(81,30,1242)),0,3,38⟩
/-- Rotation entry 3197 in the panel certificates modulo 83. -/
def e83_3197 : Entry := ⟨((-1134,-138,495),(30,-1215,-270),(513,-234,1110)),0,4,32⟩
/-- Rotation entry 3198 in the panel certificates modulo 83. -/
def e83_3198 : Entry := ⟨((975,234,738),(-450,1137,234),(630,450,-975)),0,6,5⟩
/-- Rotation entry 3199 in the panel certificates modulo 83. -/
def e83_3199 : Entry := ⟨((-705,18,1026),(-810,-774,-543),(-630,975,-450)),0,6,7⟩
/-- Rotation entry 3200 in the panel certificates modulo 83. -/
def e83_3200 : Entry := ⟨((208,-1144,445),(-1060,-395,-520),(-619,292,1040)),3,4,7⟩
/-- Rotation entry 3201 in the panel certificates modulo 83. -/
def e83_3201 : Entry := ⟨((56,-608,1085),(-565,-980,-520),(-1108,469,320)),3,4,31⟩
/-- Rotation entry 3202 in the panel certificates modulo 83. -/
def e83_3202 : Entry := ⟨((620,-725,800),(725,-404,-928),(800,928,221)),3,6,76⟩
/-- Rotation entry 3203 in the panel certificates modulo 83. -/
def e83_3203 : Entry := ⟨((-830,913,166),(-830,-830,415),(415,166,1162)),1,6,0⟩
/-- Rotation entry 3204 in the panel certificates modulo 83. -/
def e83_3204 : Entry := ⟨((630,-1050,225),(-450,-495,-1050),(-975,-450,630)),0,0,25⟩
/-- Rotation entry 3205 in the panel certificates modulo 83. -/
def e83_3205 : Entry := ⟨((810,30,945),(-705,-810,630),(630,-945,-510)),0,0,59⟩
/-- Rotation entry 3206 in the panel certificates modulo 83. -/
def e83_3206 : Entry := ⟨((-755,700,700),(-700,245,-1000),(-700,-1000,245)),1,0,1⟩
/-- Rotation entry 3207 in the panel certificates modulo 83. -/
def e83_3207 : Entry := ⟨((640,220,1045),(1045,-380,-560),(220,1165,-380)),1,0,5⟩
/-- Rotation entry 3208 in the panel certificates modulo 83. -/
def e83_3208 : Entry := ⟨((1165,-380,220),(-380,-560,1045),(220,1045,640)),1,0,15⟩
/-- Rotation entry 3209 in the panel certificates modulo 83. -/
def e83_3209 : Entry := ⟨((-320,-140,1195),(235,-1220,-80),(1180,205,340)),1,0,18⟩
/-- Rotation entry 3210 in the panel certificates modulo 83. -/
def e83_3210 : Entry := ⟨((-245,1000,700),(700,700,-755),(1000,-245,700)),1,0,31⟩
/-- Rotation entry 3211 in the panel certificates modulo 83. -/
def e83_3211 : Entry := ⟨((640,-605,880),(880,880,-35),(605,-640,-880)),1,0,32⟩
/-- Rotation entry 3212 in the panel certificates modulo 83. -/
def e83_3212 : Entry := ⟨((-205,-1060,620),(-740,-395,-920),(-980,520,565)),1,0,36⟩
/-- Rotation entry 3213 in the panel certificates modulo 83. -/
def e83_3213 : Entry := ⟨((-880,725,500),(-875,-800,-380),(100,-620,1075)),1,0,42⟩
/-- Rotation entry 3214 in the panel certificates modulo 83. -/
def e83_3214 : Entry := ⟨((380,800,875),(500,725,-880),(-1075,620,-100)),1,0,48⟩
/-- Rotation entry 3215 in the panel certificates modulo 83. -/
def e83_3215 : Entry := ⟨((-880,500,725),(-100,-1075,620),(875,380,800)),1,0,52⟩
/-- Rotation entry 3216 in the panel certificates modulo 83. -/
def e83_3216 : Entry := ⟨((800,620,725),(875,-100,-880),(380,-1075,500)),1,0,65⟩
/-- Rotation entry 3217 in the panel certificates modulo 83. -/
def e83_3217 : Entry := ⟨((1040,605,320),(-445,1040,-520),(-520,320,1085)),1,0,70⟩
/-- Rotation entry 3218 in the panel certificates modulo 83. -/
def e83_3218 : Entry := ⟨((-380,-500,1075),(-800,-725,-620),(-875,880,100)),1,0,72⟩
/-- Rotation entry 3219 in the panel certificates modulo 83. -/
def e83_3219 : Entry := ⟨((620,725,800),(-1075,500,380),(100,880,-875)),1,0,74⟩
/-- Rotation entry 3220 in the panel certificates modulo 83. -/
def e83_3220 : Entry := ⟨((715,-980,280),(280,-140,-1205),(980,755,140)),1,0,76⟩
/-- Rotation entry 3221 in the panel certificates modulo 83. -/
def e83_3221 : Entry := ⟨((-880,-100,875),(-725,-620,-800),(500,-1075,380)),1,0,82⟩
/-- Rotation entry 3222 in the panel certificates modulo 83. -/
def e83_3222 : Entry := ⟨((-450,-630,975),(-1137,450,-234),(234,975,738)),0,3,13⟩
/-- Rotation entry 3223 in the panel certificates modulo 83. -/
def e83_3223 : Entry := ⟨((975,-630,450),(-738,-975,234),(-234,450,1137)),0,3,22⟩
/-- Rotation entry 3224 in the panel certificates modulo 83. -/
def e83_3224 : Entry := ⟨((-270,270,1185),(-954,705,-378),(753,990,-54)),0,3,34⟩
/-- Rotation entry 3225 in the panel certificates modulo 83. -/
def e83_3225 : Entry := ⟨((1110,270,495),(-234,1215,-138),(-513,30,1134)),0,3,66⟩
/-- Rotation entry 3226 in the panel certificates modulo 83. -/
def e83_3226 : Entry := ⟨((-207,990,726),(-726,495,-882),(990,570,-495)),0,3,73⟩
/-- Rotation entry 3227 in the panel certificates modulo 83. -/
def e83_3227 : Entry := ⟨((-207,-990,726),(-726,-495,-882),(-990,570,495)),0,3,78⟩
/-- Rotation entry 3228 in the panel certificates modulo 83. -/
def e83_3228 : Entry := ⟨((404,980,653),(947,140,-796),(-700,755,-700)),1,3,29⟩
/-- Rotation entry 3229 in the panel certificates modulo 83. -/
def e83_3229 : Entry := ⟨((-341,-980,688),(-880,-280,-835),(-812,715,616)),1,3,50⟩
/-- Rotation entry 3230 in the panel certificates modulo 83. -/
def e83_3230 : Entry := ⟨((-738,990,159),(810,705,-630),(591,270,1062)),0,3,42⟩
/-- Rotation entry 3231 in the panel certificates modulo 83. -/
def e83_3231 : Entry := ⟨((-1134,-63,510),(462,-666,945),(225,1050,630)),0,4,5⟩
/-- Rotation entry 3232 in the panel certificates modulo 83. -/
def e83_3232 : Entry := ⟨((-1071,78,630),(378,1071,510),(510,-630,945)),0,4,48⟩
/-- Rotation entry 3233 in the panel certificates modulo 83. -/
def e83_3233 : Entry := ⟨((-450,1137,234),(630,450,-975),(-975,-234,-738)),0,6,5⟩
/-- Rotation entry 3234 in the panel certificates modulo 83. -/
def e83_3234 : Entry := ⟨((-172,760,971),(-565,-920,620),(-1096,355,-472)),3,3,15⟩
/-- Rotation entry 3235 in the panel certificates modulo 83. -/
def e83_3235 : Entry := ⟨((-452,1136,235),(-1160,-445,-80),(-11,248,-1220)),3,4,38⟩
/-- Rotation entry 3236 in the panel certificates modulo 83. -/
def e83_3236 : Entry := ⟨((-320,1085,520),(-469,-608,980),(1108,56,565)),3,4,77⟩
/-- Rotation entry 3237 in the panel certificates modulo 83. -/
def e83_3237 : Entry := ⟨((1060,395,520),(-205,-740,980),(-620,920,565)),3,0,7⟩
/-- Rotation entry 3238 in the panel certificates modulo 83. -/
def e83_3238 : Entry := ⟨((-1162,-166,415),(-415,830,-830),(166,913,830)),2,1,0⟩
/-- Rotation entry 3239 in the panel certificates modulo 83. -/
def e83_3239 : Entry := ⟨((830,-166,913),(830,-415,-830),(-415,-1162,166)),2,6,0⟩
/-- Rotation entry 3240 in the panel certificates modulo 83. -/
def e83_3240 : Entry := ⟨((-205,740,980),(620,920,-565),(-1060,395,-520)),1,0,9⟩
/-- Rotation entry 3241 in the panel certificates modulo 83. -/
def e83_3241 : Entry := ⟨((280,-1160,355),(835,-80,-920),(880,445,760)),1,0,16⟩
/-- Rotation entry 3242 in the panel certificates modulo 83. -/
def e83_3242 : Entry := ⟨((-1075,-100,620),(-500,880,-725),(380,875,800)),1,0,51⟩
/-- Rotation entry 3243 in the panel certificates modulo 83. -/
def e83_3243 : Entry := ⟨((-100,-880,875),(-1075,500,380),(-620,-725,-800)),1,0,74⟩
/-- Rotation entry 3244 in the panel certificates modulo 83. -/
def e83_3244 : Entry := ⟨((395,-1180,-40),(1160,380,245),(-220,-115,1220)),1,0,81⟩
/-- Rotation entry 3245 in the panel certificates modulo 83. -/
def e83_3245 : Entry := ⟨((-369,1158,270),(1050,450,-495),(558,-81,1110)),0,1,7⟩
/-- Rotation entry 3246 in the panel certificates modulo 83. -/
def e83_3246 : Entry := ⟨((-63,-1134,510),(666,-462,-945),(-1050,-225,-630)),0,1,13⟩
/-- Rotation entry 3247 in the panel certificates modulo 83. -/
def e83_3247 : Entry := ⟨((-186,927,810),(-198,786,-945),(1215,270,-30)),0,1,35⟩
/-- Rotation entry 3248 in the panel certificates modulo 83. -/
def e83_3248 : Entry := ⟨((810,705,630),(-543,1026,-450),(-774,18,975)),0,1,56⟩
/-- Rotation entry 3249 in the panel certificates modulo 83. -/
def e83_3249 : Entry := ⟨((-942,-81,810),(-810,-30,-945),(81,-1242,-30)),0,1,59⟩
/-- Rotation entry 3250 in the panel certificates modulo 83. -/
def e83_3250 : Entry := ⟨((-495,990,570),(882,726,-495),(726,-207,990)),0,1,66⟩
/-- Rotation entry 3251 in the panel certificates modulo 83. -/
def e83_3251 : Entry := ⟨((-402,1089,450),(-990,-570,495),(639,-198,1050)),0,1,73⟩
/-- Rotation entry 3252 in the panel certificates modulo 83. -/
def e83_3252 : Entry := ⟨((-378,-54,1185),(-705,-990,-270),(954,-753,270)),0,1,78⟩
/-- Rotation entry 3253 in the panel certificates modulo 83. -/
def e83_3253 : Entry := ⟨((705,-378,954),(270,1185,270),(990,-54,-753)),0,6,29⟩
/-- Rotation entry 3254 in the panel certificates modulo 83. -/
def e83_3254 : Entry := ⟨((-30,-1215,270),(-945,198,786),(810,186,927)),0,6,34⟩
/-- Rotation entry 3255 in the panel certificates modulo 83. -/
def e83_3255 : Entry := ⟨((-945,630,510),(-510,-1071,378),(630,78,1071)),0,6,56⟩
/-- Rotation entry 3256 in the panel certificates modulo 83. -/
def e83_3256 : Entry := ⟨((270,591,1062),(705,810,-630),(990,-738,159)),0,6,59⟩
/-- Rotation entry 3257 in the panel certificates modulo 83. -/
def e83_3257 : Entry := ⟨((1185,-378,54),(270,954,753),(-270,-705,990)),0,6,66⟩
/-- Rotation entry 3258 in the panel certificates modulo 83. -/
def e83_3258 : Entry := ⟨((810,738,591),(-705,990,-270),(630,159,-1062)),0,6,73⟩
/-- Rotation entry 3259 in the panel certificates modulo 83. -/
def e83_3259 : Entry := ⟨((-30,1134,513),(1215,138,-234),(270,-495,1110)),0,6,78⟩
/-- Rotation entry 3260 in the panel certificates modulo 83. -/
def e83_3260 : Entry := ⟨((-1000,-700,245),(707,-1024,-40),(224,107,1220)),1,1,29⟩
/-- Rotation entry 3261 in the panel certificates modulo 83. -/
def e83_3261 : Entry := ⟨((740,920,395),(424,157,-1160),(907,-824,220)),1,1,34⟩
/-- Rotation entry 3262 in the panel certificates modulo 83. -/
def e83_3262 : Entry := ⟨((-30,-1215,270),(-1215,-30,-270),(270,-270,-1185)),0,0,34⟩
/-- Rotation entry 3263 in the panel certificates modulo 83. -/
def e83_3263 : Entry := ⟨((945,510,630),(810,-630,-705),(-30,-945,810)),0,0,46⟩
/-- Rotation entry 3264 in the panel certificates modulo 83. -/
def e83_3264 : Entry := ⟨((380,-1045,560),(-1165,-220,380),(-220,-640,-1045)),1,0,13⟩
/-- Rotation entry 3265 in the panel certificates modulo 83. -/
def e83_3265 : Entry := ⟨((-100,-1075,620),(-880,500,725),(-875,-380,-800)),1,0,52⟩
/-- Rotation entry 3266 in the panel certificates modulo 83. -/
def e83_3266 : Entry := ⟨((558,-81,1110),(369,-1158,-270),(1050,450,-495)),0,1,7⟩
/-- Rotation entry 3267 in the panel certificates modulo 83. -/
def e83_3267 : Entry := ⟨((-320,235,1180),(1195,-80,340),(-140,-1220,205)),1,0,38⟩
/-- Rotation entry 3268 in the panel certificates modulo 83. -/
def e83_3268 : Entry := ⟨((395,-220,1160),(40,-1220,-245),(1180,115,-380)),1,0,41⟩
/-- Rotation entry 3269 in the panel certificates modulo 83. -/
def e83_3269 : Entry := ⟨((520,565,980),(395,920,-740),(1060,-620,-205)),2,0,1⟩
/-- Rotation entry 3270 in the panel certificates modulo 83. -/
def e83_3270 : Entry := ⟨((1060,520,395),(-620,565,920),(205,-980,740)),2,0,5⟩
/-- Rotation entry 3271 in the panel certificates modulo 83. -/
def e83_3271 : Entry := ⟨((-340,-205,1180),(80,1220,235),(-1195,140,-320)),2,0,7⟩
/-- Rotation entry 3272 in the panel certificates modulo 83. -/
def e83_3272 : Entry := ⟨((-1045,-220,640),(380,-1165,220),(560,380,1045)),2,0,24⟩
/-- Rotation entry 3273 in the panel certificates modulo 83. -/
def e83_3273 : Entry := ⟨((-740,-395,920),(-980,520,-565),(205,1060,620)),2,0,35⟩
/-- Rotation entry 3274 in the panel certificates modulo 83. -/
def e83_3274 : Entry := ⟨((220,-395,1160),(-1220,40,245),(115,1180,380)),2,0,38⟩
/-- Rotation entry 3275 in the panel certificates modulo 83. -/
def e83_3275 : Entry := ⟨((1075,-620,-100),(380,800,-875),(500,725,880)),2,0,50⟩
/-- Rotation entry 3276 in the panel certificates modulo 83. -/
def e83_3276 : Entry := ⟨((-235,-1180,-320),(1220,-205,-140),(80,-340,1195)),2,0,51⟩
/-- Rotation entry 3277 in the panel certificates modulo 83. -/
def e83_3277 : Entry := ⟨((-340,80,1195),(-205,1220,-140),(-1180,-235,-320)),2,0,52⟩
/-- Rotation entry 3278 in the panel certificates modulo 83. -/
def e83_3278 : Entry := ⟨((880,-725,500),(100,-620,-1075),(-875,-800,380)),2,0,56⟩
/-- Rotation entry 3279 in the panel certificates modulo 83. -/
def e83_3279 : Entry := ⟨((-140,280,1205),(-755,-980,140),(-980,715,-280)),2,0,66⟩
/-- Rotation entry 3280 in the panel certificates modulo 83. -/
def e83_3280 : Entry := ⟨((-1040,-320,605),(445,520,1040),(520,-1085,320)),2,0,72⟩
/-- Rotation entry 3281 in the panel certificates modulo 83. -/
def e83_3281 : Entry := ⟨((-245,-380,1160),(-1220,115,-220),(40,1180,395)),2,0,73⟩
/-- Rotation entry 3282 in the panel certificates modulo 83. -/
def e83_3282 : Entry := ⟨((270,-1215,30),(-786,-198,-945),(927,186,-810)),0,1,1⟩
/-- Rotation entry 3283 in the panel certificates modulo 83. -/
def e83_3283 : Entry := ⟨((81,-1242,-30),(942,81,-810),(-810,-30,-945)),0,1,59⟩
/-- Rotation entry 3284 in the panel certificates modulo 83. -/
def e83_3284 : Entry := ⟨((-198,-639,1050),(570,-990,-495),(-1089,-402,-450)),0,1,65⟩
/-- Rotation entry 3285 in the panel certificates modulo 83. -/
def e83_3285 : Entry := ⟨((-990,-570,495),(-639,198,-1050),(-402,1089,450)),0,1,73⟩
/-- Rotation entry 3286 in the panel certificates modulo 83. -/
def e83_3286 : Entry := ⟨((1110,-495,-270),(513,1134,30),(234,-138,1215)),0,1,81⟩
/-- Rotation entry 3287 in the panel certificates modulo 83. -/
def e83_3287 : Entry := ⟨((-270,-30,1215),(-495,-1134,-138),(1110,-513,234)),0,6,1⟩
/-- Rotation entry 3288 in the panel certificates modulo 83. -/
def e83_3288 : Entry := ⟨((-510,-1071,378),(-630,-78,-1071),(-945,630,510)),0,6,56⟩
/-- Rotation entry 3289 in the panel certificates modulo 83. -/
def e83_3289 : Entry := ⟨((-830,-830,415),(-830,913,166),(-415,-166,-1162)),1,6,0⟩
/-- Rotation entry 3290 in the panel certificates modulo 83. -/
def e83_3290 : Entry := ⟨((-830,415,830),(415,1162,-166),(-830,166,-913)),2,6,0⟩
/-- Rotation entry 3291 in the panel certificates modulo 83. -/
def e83_3291 : Entry := ⟨((-166,-913,830),(1162,166,415),(415,-830,-830)),1,1,0⟩
/-- Rotation entry 3292 in the panel certificates modulo 83. -/
def e83_3292 : Entry := ⟨((-450,630,975),(495,1050,-450),(1050,-225,630)),0,0,19⟩
/-- Rotation entry 3293 in the panel certificates modulo 83. -/
def e83_3293 : Entry := ⟨((270,705,990),(-495,990,-570),(-1110,-270,495)),0,0,83⟩
/-- Rotation entry 3294 in the panel certificates modulo 83. -/
def e83_3294 : Entry := ⟨((620,-565,920),(1060,520,-395),(-205,980,740)),1,0,6⟩
/-- Rotation entry 3295 in the panel certificates modulo 83. -/
def e83_3295 : Entry := ⟨((-100,-1075,620),(875,380,800),(880,-500,-725)),1,0,52⟩
/-- Rotation entry 3296 in the panel certificates modulo 83. -/
def e83_3296 : Entry := ⟨((755,140,980),(140,1205,-280),(-980,280,715)),1,0,62⟩
/-- Rotation entry 3297 in the panel certificates modulo 83. -/
def e83_3297 : Entry := ⟨((1085,-520,320),(520,445,-1040),(-320,-1040,-605)),1,0,84⟩
/-- Rotation entry 3298 in the panel certificates modulo 83. -/
def e83_3298 : Entry := ⟨((1060,-620,-205),(520,565,980),(-395,-920,740)),2,0,1⟩
/-- Rotation entry 3299 in the panel certificates modulo 83. -/
def e83_3299 : Entry := ⟨((-340,-205,1180),(1195,-140,320),(-80,-1220,-235)),2,0,7⟩
/-- Rotation entry 3300 in the panel certificates modulo 83. -/
def e83_3300 : Entry := ⟨((-380,-875,800),(-500,880,725),(1075,100,620)),2,0,45⟩
/-- Rotation entry 3301 in the panel certificates modulo 83. -/
def e83_3301 : Entry := ⟨((-1160,-380,245),(395,-1180,40),(220,115,1220)),2,0,62⟩
/-- Rotation entry 3302 in the panel certificates modulo 83. -/
def e83_3302 : Entry := ⟨((-140,280,1205),(-980,715,-280),(-755,-980,140)),2,0,66⟩
/-- Rotation entry 3303 in the panel certificates modulo 83. -/
def e83_3303 : Entry := ⟨((-630,-450,975),(-705,1026,18),(810,543,774)),0,5,5⟩
/-- Rotation entry 3304 in the panel certificates modulo 83. -/
def e83_3304 : Entry := ⟨((630,450,975),(975,234,-738),(450,-1137,234)),0,5,6⟩
/-- Rotation entry 3305 in the panel certificates modulo 83. -/
def e83_3305 : Entry := ⟨((-450,234,1137),(-630,975,-450),(975,738,234)),0,5,7⟩
/-- Rotation entry 3306 in the panel certificates modulo 83. -/
def e83_3306 : Entry := ⟨((270,-369,1158),(1110,558,-81),(-495,1050,450)),0,5,13⟩
/-- Rotation entry 3307 in the panel certificates modulo 83. -/
def e83_3307 : Entry := ⟨((-570,198,1089),(-495,1050,-450),(-990,-639,-402)),0,5,14⟩
/-- Rotation entry 3308 in the panel certificates modulo 83. -/
def e83_3308 : Entry := ⟨((-630,-1050,225),(-1050,657,126),(225,126,1218)),0,5,24⟩
/-- Rotation entry 3309 in the panel certificates modulo 83. -/
def e83_3309 : Entry := ⟨((705,378,954),(-270,1185,-270),(-990,-54,753)),0,5,35⟩
/-- Rotation entry 3310 in the panel certificates modulo 83. -/
def e83_3310 : Entry := ⟨((-30,-81,1242),(-945,810,30),(-810,-942,-81)),0,5,41⟩
/-- Rotation entry 3311 in the panel certificates modulo 83. -/
def e83_3311 : Entry := ⟨((810,-81,942),(30,1242,81),(945,30,-810)),0,5,45⟩
/-- Rotation entry 3312 in the panel certificates modulo 83. -/
def e83_3312 : Entry := ⟨((270,-927,-786),(1215,186,198),(-30,-810,945)),0,5,56⟩
/-- Rotation entry 3313 in the panel certificates modulo 83. -/
def e83_3313 : Entry := ⟨((450,-402,1089),(1050,639,-198),(495,-990,-570)),0,5,66⟩
/-- Rotation entry 3314 in the panel certificates modulo 83. -/
def e83_3314 : Entry := ⟨((-270,-990,705),(-1185,54,-378),(270,-753,-954)),0,5,81⟩
/-- Rotation entry 3315 in the panel certificates modulo 83. -/
def e83_3315 : Entry := ⟨((565,172,1096),(620,971,-472),(-920,760,355)),1,5,53⟩
/-- Rotation entry 3316 in the panel certificates modulo 83. -/
def e83_3316 : Entry := ⟨((-700,-1024,-107),(-1000,707,-224),(245,-40,-1220)),2,5,53⟩
/-- Rotation entry 3317 in the panel certificates modulo 83. -/
def e83_3317 : Entry := ⟨((640,451,968),(-220,1160,-395),(-1045,32,676)),2,5,59⟩
/-- Rotation entry 3318 in the panel certificates modulo 83. -/
def e83_3318 : Entry := ⟨((-975,630,-450),(-450,-1050,-495),(630,225,-1050)),0,0,22⟩
/-- Rotation entry 3319 in the panel certificates modulo 83. -/
def e83_3319 : Entry := ⟨((270,705,-990),(495,-990,-570),(-1110,-270,-495)),0,0,66⟩
/-- Rotation entry 3320 in the panel certificates modulo 83. -/
def e83_3320 : Entry := ⟨((205,1180,-340),(-1220,235,80),(-140,-320,-1195)),2,0,26⟩
/-- Rotation entry 3321 in the panel certificates modulo 83. -/
def e83_3321 : Entry := ⟨((740,-205,-980),(920,620,565),(395,-1060,520)),2,0,27⟩
/-- Rotation entry 3322 in the panel certificates modulo 83. -/
def e83_3322 : Entry := ⟨((-80,1195,-340),(-1220,-140,-205),(235,-320,-1180)),2,0,41⟩
/-- Rotation entry 3323 in the panel certificates modulo 83. -/
def e83_3323 : Entry := ⟨((500,-880,-725),(-1075,-100,-620),(380,875,-800)),2,0,45⟩
/-- Rotation entry 3324 in the panel certificates modulo 83. -/
def e83_3324 : Entry := ⟨((1089,-450,-402),(-198,-1050,639),(-570,-495,-990)),0,3,69⟩
/-- Rotation entry 3325 in the panel certificates modulo 83. -/
def e83_3325 : Entry := ⟨((-716,115,-1012),(115,-1220,-220),(1012,220,-691)),2,3,70⟩
/-- Rotation entry 3326 in the panel certificates modulo 83. -/
def e83_3326 : Entry := ⟨((-913,166,-830),(-166,1162,415),(830,415,-830)),4,1,0⟩
/-- Rotation entry 3327 in the panel certificates modulo 83. -/
def e83_3327 : Entry := ⟨((-810,705,-630),(-945,-630,510),(30,-810,-945)),0,0,47⟩
/-- Rotation entry 3328 in the panel certificates modulo 83. -/
def e83_3328 : Entry := ⟨((495,270,-1110),(990,-705,270),(570,990,495)),0,0,64⟩
/-- Rotation entry 3329 in the panel certificates modulo 83. -/
def e83_3329 : Entry := ⟨((-495,-270,-1110),(-570,-990,495),(-990,705,270)),0,0,70⟩
/-- Rotation entry 3330 in the panel certificates modulo 83. -/
def e83_3330 : Entry := ⟨((-705,-270,-990),(-270,-1110,495),(990,-495,-570)),0,0,76⟩
/-- Rotation entry 3331 in the panel certificates modulo 83. -/
def e83_3331 : Entry := ⟨((205,740,-980),(620,-920,-565),(-1060,-395,-520)),3,0,7⟩
/-- Rotation entry 3332 in the panel certificates modulo 83. -/
def e83_3332 : Entry := ⟨((565,620,-920),(520,-1060,-395),(-980,-205,-740)),3,0,20⟩
/-- Rotation entry 3333 in the panel certificates modulo 83. -/
def e83_3333 : Entry := ⟨((560,1045,380),(-1045,640,-220),(380,220,-1165)),3,0,27⟩
/-- Rotation entry 3334 in the panel certificates modulo 83. -/
def e83_3334 : Entry := ⟨((-205,-620,-1060),(-980,-565,520),(740,-920,395)),3,0,32⟩
/-- Rotation entry 3335 in the panel certificates modulo 83. -/
def e83_3335 : Entry := ⟨((245,700,-1000),(-700,-755,-700),(-1000,700,245)),3,0,35⟩
/-- Rotation entry 3336 in the panel certificates modulo 83. -/
def e83_3336 : Entry := ⟨((320,1180,-235),(-1195,340,80),(140,205,1220)),3,0,37⟩
/-- Rotation entry 3337 in the panel certificates modulo 83. -/
def e83_3337 : Entry := ⟨((1180,320,235),(-205,-140,1220),(-340,1195,80)),3,0,42⟩
/-- Rotation entry 3338 in the panel certificates modulo 83. -/
def e83_3338 : Entry := ⟨((-280,835,-880),(-355,-920,-760),(1160,-80,-445)),3,0,59⟩
/-- Rotation entry 3339 in the panel certificates modulo 83. -/
def e83_3339 : Entry := ⟨((-320,1040,-605),(-1085,-520,-320),(520,-445,-1040)),3,0,62⟩
/-- Rotation entry 3340 in the panel certificates modulo 83. -/
def e83_3340 : Entry := ⟨((-755,980,-140),(140,280,1205),(980,715,-280)),3,0,63⟩
/-- Rotation entry 3341 in the panel certificates modulo 83. -/
def e83_3341 : Entry := ⟨((-980,140,-755),(280,1205,-140),(715,-280,-980)),3,0,73⟩
/-- Rotation entry 3342 in the panel certificates modulo 83. -/
def e83_3342 : Entry := ⟨((-245,380,-1160),(40,-1180,-395),(-1220,-115,220)),3,0,80⟩
/-- Rotation entry 3343 in the panel certificates modulo 83. -/
def e83_3343 : Entry := ⟨((1050,225,-630),(666,-462,945),(63,1134,510)),0,1,14⟩
/-- Rotation entry 3344 in the panel certificates modulo 83. -/
def e83_3344 : Entry := ⟨((975,450,630),(-774,543,810),(-18,1026,-705)),0,1,26⟩
/-- Rotation entry 3345 in the panel certificates modulo 83. -/
def e83_3345 : Entry := ⟨((1071,78,630),(-378,1071,510),(510,630,-945)),0,1,41⟩
/-- Rotation entry 3346 in the panel certificates modulo 83. -/
def e83_3346 : Entry := ⟨((159,-738,-990),(-1062,-591,270),(630,-810,705)),0,1,45⟩
/-- Rotation entry 3347 in the panel certificates modulo 83. -/
def e83_3347 : Entry := ⟨((-138,-234,-1215),(-495,-1110,270),(1134,-513,-30)),0,1,72⟩
/-- Rotation entry 3348 in the panel certificates modulo 83. -/
def e83_3348 : Entry := ⟨((913,-830,-166),(-830,-830,-415),(166,415,-1162)),2,2,0⟩
/-- Rotation entry 3349 in the panel certificates modulo 83. -/
def e83_3349 : Entry := ⟨((920,-80,-835),(-355,-1160,-280),(-760,445,-880)),3,0,8⟩
/-- Rotation entry 3350 in the panel certificates modulo 83. -/
def e83_3350 : Entry := ⟨((1075,-100,-620),(380,-875,800),(-500,-880,-725)),3,0,44⟩
/-- Rotation entry 3351 in the panel certificates modulo 83. -/
def e83_3351 : Entry := ⟨((80,340,-1195),(-1220,-205,-140),(-235,1180,320)),3,0,54⟩
/-- Rotation entry 3352 in the panel certificates modulo 83. -/
def e83_3352 : Entry := ⟨((520,1085,-320),(-445,520,1040),(-1040,320,-605)),3,0,69⟩
/-- Rotation entry 3353 in the panel certificates modulo 83. -/
def e83_3353 : Entry := ⟨((-620,800,-725),(-1075,-380,500),(-100,-875,-880)),3,0,75⟩
/-- Rotation entry 3354 in the panel certificates modulo 83. -/
def e83_3354 : Entry := ⟨((320,-1085,-520),(-1040,-520,445),(-605,320,-1040)),3,0,77⟩
/-- Rotation entry 3355 in the panel certificates modulo 83. -/
def e83_3355 : Entry := ⟨((126,1050,-657),(-1218,225,126),(225,630,1050)),0,2,7⟩
/-- Rotation entry 3356 in the panel certificates modulo 83. -/
def e83_3356 : Entry := ⟨((1137,-450,-234),(450,630,975),(-234,-975,738)),0,2,14⟩
/-- Rotation entry 3357 in the panel certificates modulo 83. -/
def e83_3357 : Entry := ⟨((1137,450,-234),(-234,975,738),(450,-630,975)),0,2,20⟩
/-- Rotation entry 3358 in the panel certificates modulo 83. -/
def e83_3358 : Entry := ⟨((1158,-270,369),(81,1110,558),(450,495,-1050)),0,2,26⟩
/-- Rotation entry 3359 in the panel certificates modulo 83. -/
def e83_3359 : Entry := ⟨((753,990,54),(270,-270,1185),(-954,705,378)),0,2,33⟩
/-- Rotation entry 3360 in the panel certificates modulo 83. -/
def e83_3360 : Entry := ⟨((63,-1050,-666),(-1134,225,-462),(510,630,-945)),0,2,41⟩
/-- Rotation entry 3361 in the panel certificates modulo 83. -/
def e83_3361 : Entry := ⟨((1071,-630,78),(510,945,630),(378,510,-1071)),0,2,45⟩
/-- Rotation entry 3362 in the panel certificates modulo 83. -/
def e83_3362 : Entry := ⟨((63,1050,-666),(-1134,-225,-462),(-510,630,945)),0,2,50⟩
/-- Rotation entry 3363 in the panel certificates modulo 83. -/
def e83_3363 : Entry := ⟨((1062,-630,-159),(-270,-705,990),(-591,-810,-738)),0,2,66⟩
/-- Rotation entry 3364 in the panel certificates modulo 83. -/
def e83_3364 : Entry := ⟨((1089,450,402),(198,-1050,639),(-570,495,990)),0,2,72⟩
/-- Rotation entry 3365 in the panel certificates modulo 83. -/
def e83_3365 : Entry := ⟨((1158,-450,-81),(-369,-1050,558),(270,495,1110)),0,2,73⟩
/-- Rotation entry 3366 in the panel certificates modulo 83. -/
def e83_3366 : Entry := ⟨((-990,570,-495),(207,990,726),(726,495,-882)),0,2,80⟩
/-- Rotation entry 3367 in the panel certificates modulo 83. -/
def e83_3367 : Entry := ⟨((630,-1050,-225),(-450,-495,1050),(975,450,630)),0,0,26⟩
/-- Rotation entry 3368 in the panel certificates modulo 83. -/
def e83_3368 : Entry := ⟨((520,-565,-980),(-395,920,-740),(1060,620,205)),3,0,4⟩
/-- Rotation entry 3369 in the panel certificates modulo 83. -/
def e83_3369 : Entry := ⟨((395,-1160,-220),(-40,-245,1220),(1180,380,115)),3,0,45⟩
/-- Rotation entry 3370 in the panel certificates modulo 83. -/
def e83_3370 : Entry := ⟨((-755,140,-980),(-980,-280,715),(140,-1205,-280)),3,0,84⟩
/-- Rotation entry 3371 in the panel certificates modulo 83. -/
def e83_3371 : Entry := ⟨((234,1215,-138),(513,30,1134),(-1110,270,495)),0,2,63⟩
/-- Rotation entry 3372 in the panel certificates modulo 83. -/
def e83_3372 : Entry := ⟨((-166,-830,-913),(-1162,415,-166),(-415,-830,830)),3,2,0⟩
/-- Rotation entry 3373 in the panel certificates modulo 83. -/
def e83_3373 : Entry := ⟨((1060,620,205),(-520,565,980),(-395,920,-740)),3,0,4⟩
/-- Rotation entry 3374 in the panel certificates modulo 83. -/
def e83_3374 : Entry := ⟨((-450,-630,-975),(1137,-450,-234),(234,975,-738)),0,2,14⟩
/-- Rotation entry 3375 in the panel certificates modulo 83. -/
def e83_3375 : Entry := ⟨((-1012,220,-691),(-115,-1220,-220),(716,115,-1012)),3,2,71⟩
/-- Rotation entry 3376 in the panel certificates modulo 83. -/
def e83_3376 : Entry := ⟨((1160,280,-355),(-445,880,-760),(-80,-835,-920)),3,0,26⟩
/-- Rotation entry 3377 in the panel certificates modulo 83. -/
def e83_3377 : Entry := ⟨((115,-1180,-380),(-1220,-40,-245),(220,395,-1160)),3,0,39⟩
/-- Rotation entry 3378 in the panel certificates modulo 83. -/
def e83_3378 : Entry := ⟨((875,880,-100),(-380,500,1075),(-800,725,-620)),3,0,68⟩
/-- Rotation entry 3379 in the panel certificates modulo 83. -/
def e83_3379 : Entry := ⟨((-380,245,-1160),(115,1220,220),(-1180,40,395)),3,0,71⟩
/-- Rotation entry 3380 in the panel certificates modulo 83. -/
def e83_3380 : Entry := ⟨((40,-1180,-395),(245,-380,1160),(1220,115,-220)),3,0,80⟩
/-- Rotation entry 3381 in the panel certificates modulo 83. -/
def e83_3381 : Entry := ⟨((810,30,-945),(927,-270,786),(186,1215,198)),0,2,37⟩
/-- Rotation entry 3382 in the panel certificates modulo 83. -/
def e83_3382 : Entry := ⟨((81,30,-1242),(-810,945,-30),(-942,-810,-81)),0,2,60⟩
/-- Rotation entry 3383 in the panel certificates modulo 83. -/
def e83_3383 : Entry := ⟨((-753,-270,-954),(54,1185,-378),(990,-270,-705)),0,2,61⟩
/-- Rotation entry 3384 in the panel certificates modulo 83. -/
def e83_3384 : Entry := ⟨((378,1185,54),(705,-270,990),(954,-270,-753)),0,2,74⟩
/-- Rotation entry 3385 in the panel certificates modulo 83. -/
def e83_3385 : Entry := ⟨((1062,630,-159),(-591,810,-738),(270,-705,-990)),0,2,82⟩
/-- Rotation entry 3386 in the panel certificates modulo 83. -/
def e83_3386 : Entry := ⟨((-395,-220,-1160),(-676,1045,32),(968,640,-451)),3,2,50⟩
/-- Rotation entry 3387 in the panel certificates modulo 83. -/
def e83_3387 : Entry := ⟨((-868,-740,-499),(755,-980,140),(476,205,-1132)),3,2,63⟩
/-- Rotation entry 3388 in the panel certificates modulo 83. -/
def e83_3388 : Entry := ⟨((-415,830,-830),(-1162,-166,415),(-166,-913,-830)),2,1,0⟩
/-- Rotation entry 3389 in the panel certificates modulo 83. -/
def e83_3389 : Entry := ⟨((-270,-270,-1185),(30,-1215,270),(1215,-30,-270)),0,0,31⟩
/-- Rotation entry 3390 in the panel certificates modulo 83. -/
def e83_3390 : Entry := ⟨((1050,450,-495),(-369,1158,270),(-558,81,-1110)),0,1,7⟩
/-- Rotation entry 3391 in the panel certificates modulo 83. -/
def e83_3391 : Entry := ⟨((-18,1026,-705),(-774,543,810),(975,450,630)),0,1,26⟩
/-- Rotation entry 3392 in the panel certificates modulo 83. -/
def e83_3392 : Entry := ⟨((786,-927,-270),(-945,-810,30),(-198,186,-1215)),0,1,50⟩
/-- Rotation entry 3393 in the panel certificates modulo 83. -/
def e83_3393 : Entry := ⟨((81,1158,-450),(-1110,270,495),(-558,-369,-1050)),0,1,63⟩
/-- Rotation entry 3394 in the panel certificates modulo 83. -/
def e83_3394 : Entry := ⟨((-726,207,-990),(-882,-726,495),(-495,990,570)),0,1,66⟩
/-- Rotation entry 3395 in the panel certificates modulo 83. -/
def e83_3395 : Entry := ⟨((558,369,-1050),(-81,-1158,-450),(-1110,270,-495)),0,1,82⟩
/-- Rotation entry 3396 in the panel certificates modulo 83. -/
def e83_3396 : Entry := ⟨((450,495,-1050),(1158,-270,369),(-81,-1110,-558)),0,2,26⟩
/-- Rotation entry 3397 in the panel certificates modulo 83. -/
def e83_3397 : Entry := ⟨((63,1050,-666),(1134,225,462),(-510,630,945)),0,2,50⟩
/-- Rotation entry 3398 in the panel certificates modulo 83. -/
def e83_3398 : Entry := ⟨((445,1160,-80),(248,-11,1220),(-1136,452,235)),3,1,41⟩
/-- Rotation entry 3399 in the panel certificates modulo 83. -/
def e83_3399 : Entry := ⟨((-725,620,-800),(-404,725,928),(928,800,-221)),3,2,66⟩
/-- Rotation entry 3400 in the panel certificates modulo 83. -/
def e83_3400 : Entry := ⟨((-1215,30,-270),(30,-1215,-270),(270,270,-1185)),0,0,32⟩
/-- Rotation entry 3401 in the panel certificates modulo 83. -/
def e83_3401 : Entry := ⟨((-30,-1215,-270),(-1215,-30,270),(-270,270,-1185)),0,0,33⟩
/-- Rotation entry 3402 in the panel certificates modulo 83. -/
def e83_3402 : Entry := ⟨((1218,-225,-126),(126,1050,-657),(-225,-630,-1050)),0,2,7⟩
/-- Rotation entry 3403 in the panel certificates modulo 83. -/
def e83_3403 : Entry := ⟨((-270,-990,-705),(-495,-570,990),(-1110,495,-270)),0,0,62⟩
/-- Rotation entry 3404 in the panel certificates modulo 83. -/
def e83_3404 : Entry := ⟨((-520,-1040,-445),(-1085,320,520),(-320,605,-1040)),3,0,82⟩
/-- Rotation entry 3405 in the panel certificates modulo 83. -/
def e83_3405 : Entry := ⟨((-63,-1134,-510),(-666,462,-945),(1050,225,-630)),0,1,14⟩
/-- Rotation entry 3406 in the panel certificates modulo 83. -/
def e83_3406 : Entry := ⟨((166,1162,-415),(913,166,830),(-830,415,830)),2,4,0⟩
/-- Rotation entry 3407 in the panel certificates modulo 83. -/
def e83_3407 : Entry := ⟨((-830,-166,-913),(415,-1162,-166),(830,415,-830)),4,5,0⟩
/-- Rotation entry 3408 in the panel certificates modulo 83. -/
def e83_3408 : Entry := ⟨((-630,810,705),(510,945,-630),(-945,-30,-810)),0,0,51⟩
/-- Rotation entry 3409 in the panel certificates modulo 83. -/
def e83_3409 : Entry := ⟨((-1060,205,620),(-395,740,-920),(-520,-980,-565)),3,0,1⟩
/-- Rotation entry 3410 in the panel certificates modulo 83. -/
def e83_3410 : Entry := ⟨((-755,-700,700),(700,245,1000),(-700,1000,245)),3,0,3⟩
/-- Rotation entry 3411 in the panel certificates modulo 83. -/
def e83_3411 : Entry := ⟨((-380,-1165,220),(560,-380,-1045),(-1045,220,-640)),3,0,25⟩
/-- Rotation entry 3412 in the panel certificates modulo 83. -/
def e83_3412 : Entry := ⟨((-920,740,-395),(620,205,-1060),(-565,-980,-520)),3,0,31⟩
/-- Rotation entry 3413 in the panel certificates modulo 83. -/
def e83_3413 : Entry := ⟨((-700,-755,-700),(245,700,-1000),(1000,-700,-245)),3,0,35⟩
/-- Rotation entry 3414 in the panel certificates modulo 83. -/
def e83_3414 : Entry := ⟨((-245,-40,-1220),(1160,-395,-220),(-380,-1180,115)),3,0,52⟩
/-- Rotation entry 3415 in the panel certificates modulo 83. -/
def e83_3415 : Entry := ⟨((-1220,-205,-140),(-235,1180,320),(-80,-340,1195)),3,0,54⟩
/-- Rotation entry 3416 in the panel certificates modulo 83. -/
def e83_3416 : Entry := ⟨((-1134,138,495),(30,1215,-270),(-513,-234,-1110)),0,1,34⟩
/-- Rotation entry 3417 in the panel certificates modulo 83. -/
def e83_3417 : Entry := ⟨((-705,-990,-270),(-378,-54,1185),(-954,753,-270)),0,1,78⟩
/-- Rotation entry 3418 in the panel certificates modulo 83. -/
def e83_3418 : Entry := ⟨((-1110,513,234),(495,1134,-138),(270,30,1215)),0,5,2⟩
/-- Rotation entry 3419 in the panel certificates modulo 83. -/
def e83_3419 : Entry := ⟨((-450,-234,-1137),(975,-738,-234),(630,975,-450)),0,5,10⟩
/-- Rotation entry 3420 in the panel certificates modulo 83. -/
def e83_3420 : Entry := ⟨((30,270,-1215),(810,-927,-186),(-945,-786,-198)),0,5,29⟩
/-- Rotation entry 3421 in the panel certificates modulo 83. -/
def e83_3421 : Entry := ⟨((-990,54,-753),(705,-378,-954),(-270,-1185,270)),0,5,30⟩
/-- Rotation entry 3422 in the panel certificates modulo 83. -/
def e83_3422 : Entry := ⟨((-920,-835,-80),(395,-536,1052),(-740,752,661)),3,5,6⟩
/-- Rotation entry 3423 in the panel certificates modulo 83. -/
def e83_3423 : Entry := ⟨((-355,-1160,-280),(280,203,-1196),(-1160,404,-203)),3,5,8⟩
/-- Rotation entry 3424 in the panel certificates modulo 83. -/
def e83_3424 : Entry := ⟨((-1050,-225,630),(495,-1050,450),(-450,-630,-975)),0,0,14⟩
/-- Rotation entry 3425 in the panel certificates modulo 83. -/
def e83_3425 : Entry := ⟨((-80,-235,-1220),(-340,1180,-205),(-1195,-320,140)),3,0,5⟩
/-- Rotation entry 3426 in the panel certificates modulo 83. -/
def e83_3426 : Entry := ⟨((-1195,-80,-340),(-320,-235,1180),(-140,1220,205)),3,0,57⟩
/-- Rotation entry 3427 in the panel certificates modulo 83. -/
def e83_3427 : Entry := ⟨((-220,-1220,-115),(1160,-245,380),(395,40,-1180)),3,0,83⟩
/-- Rotation entry 3428 in the panel certificates modulo 83. -/
def e83_3428 : Entry := ⟨((-1242,-81,30),(-30,810,945),(-81,942,-810)),0,1,47⟩
/-- Rotation entry 3429 in the panel certificates modulo 83. -/
def e83_3429 : Entry := ⟨((-1089,-402,-450),(-570,990,495),(198,639,-1050)),0,1,65⟩
/-- Rotation entry 3430 in the panel certificates modulo 83. -/
def e83_3430 : Entry := ⟨((-705,-990,-270),(-378,-54,1185),(954,-753,270)),0,1,78⟩
/-- Rotation entry 3431 in the panel certificates modulo 83. -/
def e83_3431 : Entry := ⟨((705,-810,-630),(-270,591,-1062),(-990,-738,-159)),0,5,40⟩
/-- Rotation entry 3432 in the panel certificates modulo 83. -/
def e83_3432 : Entry := ⟨((30,-1242,-81),(945,-30,810),(810,81,-942)),0,5,44⟩
/-- Rotation entry 3433 in the panel certificates modulo 83. -/
def e83_3433 : Entry := ⟨((495,-882,-726),(570,-495,990),(-990,-726,207)),0,5,61⟩
/-- Rotation entry 3434 in the panel certificates modulo 83. -/
def e83_3434 : Entry := ⟨((-810,-738,591),(630,159,1062),(705,-990,-270)),0,5,75⟩
/-- Rotation entry 3435 in the panel certificates modulo 83. -/
def e83_3435 : Entry := ⟨((-1215,-234,138),(-270,1110,-495),(-30,-513,-1134)),0,5,77⟩
/-- Rotation entry 3436 in the panel certificates modulo 83. -/
def e83_3436 : Entry := ⟨((980,520,565),(205,-1060,620),(740,-395,-920)),4,0,29⟩
/-- Rotation entry 3437 in the panel certificates modulo 83. -/
def e83_3437 : Entry := ⟨((-320,1085,-520),(-605,320,1040),(1040,520,445)),4,0,74⟩
/-- Rotation entry 3438 in the panel certificates modulo 83. -/
def e83_3438 : Entry := ⟨((402,639,990),(1089,198,-570),(-450,1050,-495)),0,4,28⟩
/-- Rotation entry 3439 in the panel certificates modulo 83. -/
def e83_3439 : Entry := ⟨((159,738,990),(-630,-810,705),(1062,-591,270)),0,4,44⟩
/-- Rotation entry 3440 in the panel certificates modulo 83. -/
def e83_3440 : Entry := ⟨((-159,1062,-630),(-738,-591,-810),(990,-270,-705)),0,4,61⟩
/-- Rotation entry 3441 in the panel certificates modulo 83. -/
def e83_3441 : Entry := ⟨((-270,1110,-495),(-369,-558,-1050),(1158,81,-450)),0,4,77⟩
/-- Rotation entry 3442 in the panel certificates modulo 83. -/
def e83_3442 : Entry := ⟨((630,705,810),(975,18,-774),(-450,1026,-543)),0,6,41⟩
/-- Rotation entry 3443 in the panel certificates modulo 83. -/
def e83_3443 : Entry := ⟨((270,1062,-591),(-990,-159,-738),(-705,630,810)),0,6,57⟩
/-- Rotation entry 3444 in the panel certificates modulo 83. -/
def e83_3444 : Entry := ⟨((-140,1220,-205),(-764,77,980),(-973,-236,-740)),4,4,39⟩
/-- Rotation entry 3445 in the panel certificates modulo 83. -/
def e83_3445 : Entry := ⟨((-172,1096,565),(-971,-472,620),(-760,355,-920)),4,4,55⟩
/-- Rotation entry 3446 in the panel certificates modulo 83. -/
def e83_3446 : Entry := ⟨((205,980,740),(-1060,520,-395),(-620,-565,920)),4,0,11⟩
/-- Rotation entry 3447 in the panel certificates modulo 83. -/
def e83_3447 : Entry := ⟨((1160,355,280),(80,-920,835),(-445,760,880)),4,0,22⟩
/-- Rotation entry 3448 in the panel certificates modulo 83. -/
def e83_3448 : Entry := ⟨((205,1220,140),(-1180,235,-320),(-340,-80,1195)),4,0,43⟩
/-- Rotation entry 3449 in the panel certificates modulo 83. -/
def e83_3449 : Entry := ⟨((520,1040,-445),(320,-605,-1040),(1085,-320,520)),4,0,63⟩
/-- Rotation entry 3450 in the panel certificates modulo 83. -/
def e83_3450 : Entry := ⟨((-270,30,1215),(-1110,-513,-234),(-495,1134,-138)),0,5,3⟩
/-- Rotation entry 3451 in the panel certificates modulo 83. -/
def e83_3451 : Entry := ⟨((-630,1050,225),(-945,-666,462),(-510,-63,-1134)),0,5,26⟩
/-- Rotation entry 3452 in the panel certificates modulo 83. -/
def e83_3452 : Entry := ⟨((705,810,630),(990,-738,-159),(270,591,-1062)),0,5,37⟩
/-- Rotation entry 3453 in the panel certificates modulo 83. -/
def e83_3453 : Entry := ⟨((270,786,-927),(1215,-198,186),(30,945,810)),0,5,52⟩
/-- Rotation entry 3454 in the panel certificates modulo 83. -/
def e83_3454 : Entry := ⟨((975,18,774),(-630,-705,810),(-450,1026,543)),0,5,55⟩
/-- Rotation entry 3455 in the panel certificates modulo 83. -/
def e83_3455 : Entry := ⟨((-560,323,1064),(-380,1064,-523),(1045,560,380)),4,5,10⟩
/-- Rotation entry 3456 in the panel certificates modulo 83. -/
def e83_3456 : Entry := ⟨((725,976,268),(500,-632,949),(880,-445,-760)),4,5,17⟩
/-- Rotation entry 3457 in the panel certificates modulo 83. -/
def e83_3457 : Entry := ⟨((-40,-707,1024),(1220,-224,-107),(245,1000,700)),4,5,34⟩
/-- Rotation entry 3458 in the panel certificates modulo 83. -/
def e83_3458 : Entry := ⟨((-605,1088,-16),(-880,-500,-725),(640,341,-1012)),4,5,53⟩
/-- Rotation entry 3459 in the panel certificates modulo 83. -/
def e83_3459 : Entry := ⟨((280,980,-715),(835,-688,-616),(880,341,812)),4,6,61⟩
/-- Rotation entry 3460 in the panel certificates modulo 83. -/
def e83_3460 : Entry := ⟨((830,415,-830),(-913,166,-830),(166,-1162,-415)),4,1,0⟩
/-- Rotation entry 3461 in the panel certificates modulo 83. -/
def e83_3461 : Entry := ⟨((80,1220,-235),(1195,-140,-320),(340,205,1180)),1,0,8⟩
/-- Rotation entry 3462 in the panel certificates modulo 83. -/
def e83_3462 : Entry := ⟨((1045,640,220),(560,-1045,380),(-380,220,1165)),1,0,21⟩
/-- Rotation entry 3463 in the panel certificates modulo 83. -/
def e83_3463 : Entry := ⟨((-395,520,1060),(920,-565,620),(740,980,-205)),1,0,26⟩
/-- Rotation entry 3464 in the panel certificates modulo 83. -/
def e83_3464 : Entry := ⟨((-220,1160,395),(1220,245,-40),(-115,380,-1180)),1,0,37⟩
/-- Rotation entry 3465 in the panel certificates modulo 83. -/
def e83_3465 : Entry := ⟨((-920,355,760),(-835,-280,-880),(80,1160,-445)),1,0,47⟩
/-- Rotation entry 3466 in the panel certificates modulo 83. -/
def e83_3466 : Entry := ⟨((-80,1195,340),(1220,140,-205),(235,-320,1180)),1,0,55⟩
/-- Rotation entry 3467 in the panel certificates modulo 83. -/
def e83_3467 : Entry := ⟨((320,1085,-520),(1040,-520,-445),(605,320,1040)),1,0,79⟩
/-- Rotation entry 3468 in the panel certificates modulo 83. -/
def e83_3468 : Entry := ⟨((355,1160,280),(920,-80,-835),(760,-445,880)),3,0,8⟩
/-- Rotation entry 3469 in the panel certificates modulo 83. -/
def e83_3469 : Entry := ⟨((-640,1045,-220),(1045,560,-380),(220,380,1165)),3,0,9⟩
/-- Rotation entry 3470 in the panel certificates modulo 83. -/
def e83_3470 : Entry := ⟨((-445,880,-760),(1160,280,-355),(80,835,920)),3,0,26⟩
/-- Rotation entry 3471 in the panel certificates modulo 83. -/
def e83_3471 : Entry := ⟨((-1045,640,-220),(-380,-220,1165),(560,1045,380)),3,0,27⟩
/-- Rotation entry 3472 in the panel certificates modulo 83. -/
def e83_3472 : Entry := ⟨((-245,1220,40),(380,115,-1180),(-1160,-220,-395)),3,0,47⟩
/-- Rotation entry 3473 in the panel certificates modulo 83. -/
def e83_3473 : Entry := ⟨((620,1075,-100),(725,-500,-880),(800,-380,875)),3,0,60⟩
/-- Rotation entry 3474 in the panel certificates modulo 83. -/
def e83_3474 : Entry := ⟨((-800,725,-620),(-875,-880,100),(-380,500,1075)),3,0,68⟩
/-- Rotation entry 3475 in the panel certificates modulo 83. -/
def e83_3475 : Entry := ⟨((198,570,1089),(1050,495,-450),(639,-990,402)),0,2,12⟩
/-- Rotation entry 3476 in the panel certificates modulo 83. -/
def e83_3476 : Entry := ⟨((774,810,-543),(-975,630,-450),(-18,705,1026)),0,2,22⟩
/-- Rotation entry 3477 in the panel certificates modulo 83. -/
def e83_3477 : Entry := ⟨((234,450,1137),(738,-975,234),(975,630,-450)),0,2,27⟩
/-- Rotation entry 3478 in the panel certificates modulo 83. -/
def e83_3478 : Entry := ⟨((-630,-705,810),(1062,-270,591),(-159,990,738)),0,2,55⟩
/-- Rotation entry 3479 in the panel certificates modulo 83. -/
def e83_3479 : Entry := ⟨((-810,945,-30),(81,30,-1242),(942,810,81)),0,2,60⟩
/-- Rotation entry 3480 in the panel certificates modulo 83. -/
def e83_3480 : Entry := ⟨((-1062,630,159),(-591,-810,-738),(270,705,-990)),0,2,66⟩
/-- Rotation entry 3481 in the panel certificates modulo 83. -/
def e83_3481 : Entry := ⟨((-1089,450,-402),(570,495,-990),(198,1050,639)),0,2,68⟩
/-- Rotation entry 3482 in the panel certificates modulo 83. -/
def e83_3482 : Entry := ⟨((378,1185,54),(-705,270,-990),(954,-270,-753)),0,2,74⟩
/-- Rotation entry 3483 in the panel certificates modulo 83. -/
def e83_3483 : Entry := ⟨((630,975,450),(705,18,-1026),(-810,774,-543)),0,5,9⟩
/-- Rotation entry 3484 in the panel certificates modulo 83. -/
def e83_3484 : Entry := ⟨((630,225,1050),(1050,126,-657),(-225,1218,-126)),0,5,21⟩
/-- Rotation entry 3485 in the panel certificates modulo 83. -/
def e83_3485 : Entry := ⟨((-510,63,1134),(-630,-1050,-225),(945,-666,462)),0,5,23⟩
/-- Rotation entry 3486 in the panel certificates modulo 83. -/
def e83_3486 : Entry := ⟨((810,591,738),(630,-1062,159),(-705,-270,990)),0,5,79⟩
/-- Rotation entry 3487 in the panel certificates modulo 83. -/
def e83_3487 : Entry := ⟨((676,1045,-32),(968,-640,-451),(395,-220,1160)),1,2,41⟩
/-- Rotation entry 3488 in the panel certificates modulo 83. -/
def e83_3488 : Entry := ⟨((884,760,437),(760,-355,-920),(437,-920,716)),3,2,41⟩
/-- Rotation entry 3489 in the panel certificates modulo 83. -/
def e83_3489 : Entry := ⟨((-520,-980,565),(-1060,205,-620),(-395,740,920)),4,0,2⟩
/-- Rotation entry 3490 in the panel certificates modulo 83. -/
def e83_3490 : Entry := ⟨((740,-920,-395),(-205,-620,1060),(-980,-565,-520)),4,0,31⟩
/-- Rotation entry 3491 in the panel certificates modulo 83. -/
def e83_3491 : Entry := ⟨((-1218,-225,126),(-225,630,-1050),(126,-1050,-657)),0,2,9⟩
/-- Rotation entry 3492 in the panel certificates modulo 83. -/
def e83_3492 : Entry := ⟨((-450,-630,975),(-1026,705,-18),(-543,-810,-774)),0,2,13⟩
/-- Rotation entry 3493 in the panel certificates modulo 83. -/
def e83_3493 : Entry := ⟨((-63,-510,-1134),(-1050,630,-225),(-666,-945,462)),0,2,17⟩
/-- Rotation entry 3494 in the panel certificates modulo 83. -/
def e83_3494 : Entry := ⟨((-198,-945,786),(-186,810,927),(1215,-30,270)),0,2,32⟩
/-- Rotation entry 3495 in the panel certificates modulo 83. -/
def e83_3495 : Entry := ⟨((-927,270,-786),(810,30,-945),(-186,-1215,-198)),0,2,37⟩
/-- Rotation entry 3496 in the panel certificates modulo 83. -/
def e83_3496 : Entry := ⟨((-1134,30,513),(495,-270,1110),(-138,-1215,-234)),0,2,65⟩
/-- Rotation entry 3497 in the panel certificates modulo 83. -/
def e83_3497 : Entry := ⟨((-1185,-270,-270),(-378,954,705),(-54,-753,990)),0,4,1⟩
/-- Rotation entry 3498 in the panel certificates modulo 83. -/
def e83_3498 : Entry := ⟨((738,-234,-975),(-975,-450,-630),(234,-1137,450)),0,4,26⟩
/-- Rotation entry 3499 in the panel certificates modulo 83. -/
def e83_3499 : Entry := ⟨((990,-570,-495),(-639,-198,-1050),(-402,-1089,450)),0,4,78⟩
/-- Rotation entry 3500 in the panel certificates modulo 83. -/
def e83_3500 : Entry := ⟨((-205,-1220,-140),(436,-205,1148),(1148,-140,-461)),4,2,43⟩
/-- Rotation entry 3501 in the panel certificates modulo 83. -/
def e83_3501 : Entry := ⟨((-380,-1165,-220),(560,-380,1045),(1045,-220,-640)),4,0,26⟩
/-- Rotation entry 3502 in the panel certificates modulo 83. -/
def e83_3502 : Entry := ⟨((-630,-945,510),(1071,-510,378),(78,-630,-1071)),0,2,40⟩
/-- Rotation entry 3503 in the panel certificates modulo 83. -/
def e83_3503 : Entry := ⟨((-1220,-115,-220),(-40,1180,-395),(-245,380,1160)),4,0,78⟩
/-- Rotation entry 3504 in the panel certificates modulo 83. -/
def e83_3504 : Entry := ⟨((-166,-913,-830),(-415,830,-830),(1162,166,-415)),2,1,0⟩
/-- Rotation entry 3505 in the panel certificates modulo 83. -/
def e83_3505 : Entry := ⟨((-1045,380,-560),(220,1165,380),(-640,-220,1045)),2,0,6⟩
/-- Rotation entry 3506 in the panel certificates modulo 83. -/
def e83_3506 : Entry := ⟨((220,-380,-1165),(640,1045,-220),(1045,-560,380)),2,0,8⟩
/-- Rotation entry 3507 in the panel certificates modulo 83. -/
def e83_3507 : Entry := ⟨((-620,-920,-565),(-1060,395,520),(205,-740,980)),2,0,10⟩
/-- Rotation entry 3508 in the panel certificates modulo 83. -/
def e83_3508 : Entry := ⟨((-760,-880,445),(920,-835,-80),(-355,-280,-1160)),2,0,11⟩
/-- Rotation entry 3509 in the panel certificates modulo 83. -/
def e83_3509 : Entry := ⟨((-280,-355,-1160),(-835,920,-80),(-880,-760,445)),2,0,20⟩
/-- Rotation entry 3510 in the panel certificates modulo 83. -/
def e83_3510 : Entry := ⟨((-1045,-220,640),(380,-1165,220),(-560,-380,-1045)),2,0,24⟩
/-- Rotation entry 3511 in the panel certificates modulo 83. -/
def e83_3511 : Entry := ⟨((-640,-880,-605),(880,-35,-880),(605,-880,640)),2,0,36⟩
/-- Rotation entry 3512 in the panel certificates modulo 83. -/
def e83_3512 : Entry := ⟨((100,-620,-1075),(880,-725,500),(875,800,-380)),2,0,56⟩
/-- Rotation entry 3513 in the panel certificates modulo 83. -/
def e83_3513 : Entry := ⟨((700,245,-1000),(700,-1000,245),(-755,-700,-700)),4,0,4⟩
/-- Rotation entry 3514 in the panel certificates modulo 83. -/
def e83_3514 : Entry := ⟨((-1060,-395,520),(620,-920,565),(-205,-740,-980)),4,0,8⟩
/-- Rotation entry 3515 in the panel certificates modulo 83. -/
def e83_3515 : Entry := ⟨((-380,-1045,560),(-220,640,1045),(-1165,220,-380)),4,0,20⟩
/-- Rotation entry 3516 in the panel certificates modulo 83. -/
def e83_3516 : Entry := ⟨((-140,320,-1195),(-205,1180,340),(-1220,-235,80)),4,0,24⟩
/-- Rotation entry 3517 in the panel certificates modulo 83. -/
def e83_3517 : Entry := ⟨((340,-1195,80),(205,140,1220),(-1180,-320,235)),4,0,56⟩
/-- Rotation entry 3518 in the panel certificates modulo 83. -/
def e83_3518 : Entry := ⟨((-1050,-495,-450),(-558,1110,81),(-369,-270,1158)),0,2,11⟩
/-- Rotation entry 3519 in the panel certificates modulo 83. -/
def e83_3519 : Entry := ⟨((-975,630,-450),(774,810,-543),(18,-705,-1026)),0,2,22⟩
/-- Rotation entry 3520 in the panel certificates modulo 83. -/
def e83_3520 : Entry := ⟨((198,-945,-786),(1215,30,270),(186,810,-927)),0,2,34⟩
/-- Rotation entry 3521 in the panel certificates modulo 83. -/
def e83_3521 : Entry := ⟨((-810,-945,-30),(942,-810,81),(81,-30,-1242)),0,2,39⟩
/-- Rotation entry 3522 in the panel certificates modulo 83. -/
def e83_3522 : Entry := ⟨((-1071,630,-78),(378,510,-1071),(-510,-945,-630)),0,2,45⟩
/-- Rotation entry 3523 in the panel certificates modulo 83. -/
def e83_3523 : Entry := ⟨((-234,-1215,138),(513,30,1134),(-1110,270,495)),0,2,63⟩
/-- Rotation entry 3524 in the panel certificates modulo 83. -/
def e83_3524 : Entry := ⟨((-753,270,-954),(990,270,-705),(54,-1185,-378)),0,2,69⟩
/-- Rotation entry 3525 in the panel certificates modulo 83. -/
def e83_3525 : Entry := ⟨((138,-1215,234),(495,270,1110),(1134,30,-513)),0,2,70⟩
/-- Rotation entry 3526 in the panel certificates modulo 83. -/
def e83_3526 : Entry := ⟨((198,-570,-1089),(1050,-495,450),(-639,-990,402)),0,3,5⟩
/-- Rotation entry 3527 in the panel certificates modulo 83. -/
def e83_3527 : Entry := ⟨((-1218,-225,-126),(-225,630,1050),(-126,1050,-657)),0,3,10⟩
/-- Rotation entry 3528 in the panel certificates modulo 83. -/
def e83_3528 : Entry := ⟨((-402,-990,-639),(1089,-570,198),(-450,-495,1050)),0,3,26⟩
/-- Rotation entry 3529 in the panel certificates modulo 83. -/
def e83_3529 : Entry := ⟨((234,-1110,513),(1215,270,30),(138,-495,-1134)),0,3,36⟩
/-- Rotation entry 3530 in the panel certificates modulo 83. -/
def e83_3530 : Entry := ⟨((30,-945,810),(-1242,30,81),(-81,-810,-942)),0,3,43⟩
/-- Rotation entry 3531 in the panel certificates modulo 83. -/
def e83_3531 : Entry := ⟨((-774,-975,-18),(543,-450,1026),(810,-630,-705)),0,3,46⟩
/-- Rotation entry 3532 in the panel certificates modulo 83. -/
def e83_3532 : Entry := ⟨((-920,-395,740),(-157,1160,424),(-824,220,-907)),2,2,29⟩
/-- Rotation entry 3533 in the panel certificates modulo 83. -/
def e83_3533 : Entry := ⟨((-80,-1160,-445),(920,-355,760),(-835,-280,880)),2,0,49⟩
/-- Rotation entry 3534 in the panel certificates modulo 83. -/
def e83_3534 : Entry := ⟨((159,-630,1062),(990,705,270),(738,-810,-591)),0,2,71⟩
/-- Rotation entry 3535 in the panel certificates modulo 83. -/
def e83_3535 : Entry := ⟨((591,-810,738),(-270,705,990),(-1062,-630,159)),0,2,82⟩
/-- Rotation entry 3536 in the panel certificates modulo 83. -/
def e83_3536 : Entry := ⟨((35,-880,-880),(-880,605,-640),(-880,-640,605)),1,0,4⟩
/-- Rotation entry 3537 in the panel certificates modulo 83. -/
def e83_3537 : Entry := ⟨((-760,-880,-445),(355,280,-1160),(920,-835,80)),1,0,12⟩
/-- Rotation entry 3538 in the panel certificates modulo 83. -/
def e83_3538 : Entry := ⟨((-220,-640,-1045),(-380,1045,-560),(-1165,-220,380)),1,0,13⟩
/-- Rotation entry 3539 in the panel certificates modulo 83. -/
def e83_3539 : Entry := ⟨((-875,-800,-380),(-880,725,500),(-100,620,-1075)),1,0,42⟩
/-- Rotation entry 3540 in the panel certificates modulo 83. -/
def e83_3540 : Entry := ⟨((380,-1180,-115),(1160,395,-220),(245,-40,1220)),1,0,43⟩
/-- Rotation entry 3541 in the panel certificates modulo 83. -/
def e83_3541 : Entry := ⟨((-340,-1195,80),(205,-140,-1220),(-1180,320,-235)),1,0,49⟩
/-- Rotation entry 3542 in the panel certificates modulo 83. -/
def e83_3542 : Entry := ⟨((520,-1085,-320),(445,520,-1040),(-1040,-320,-605)),1,0,61⟩
/-- Rotation entry 3543 in the panel certificates modulo 83. -/
def e83_3543 : Entry := ⟨((-980,-140,-755),(715,280,-980),(280,-1205,-140)),1,0,78⟩
/-- Rotation entry 3544 in the panel certificates modulo 83. -/
def e83_3544 : Entry := ⟨((-1195,-320,140),(-80,-235,-1220),(340,-1180,205)),3,0,5⟩
/-- Rotation entry 3545 in the panel certificates modulo 83. -/
def e83_3545 : Entry := ⟨((220,-1165,-380),(1045,380,-560),(640,-220,1045)),3,0,11⟩
/-- Rotation entry 3546 in the panel certificates modulo 83. -/
def e83_3546 : Entry := ⟨((-205,-980,740),(1060,-520,-395),(-620,-565,-920)),3,0,12⟩
/-- Rotation entry 3547 in the panel certificates modulo 83. -/
def e83_3547 : Entry := ⟨((-280,-1160,-355),(835,80,-920),(-880,445,-760)),3,0,18⟩
/-- Rotation entry 3548 in the panel certificates modulo 83. -/
def e83_3548 : Entry := ⟨((740,-920,395),(205,620,1060),(-980,-565,520)),3,0,32⟩
/-- Rotation entry 3549 in the panel certificates modulo 83. -/
def e83_3549 : Entry := ⟨((-725,-880,-500),(-800,875,-380),(-620,-100,1075)),3,0,40⟩
/-- Rotation entry 3550 in the panel certificates modulo 83. -/
def e83_3550 : Entry := ⟨((100,-1075,-620),(880,500,-725),(-875,380,-800)),3,0,43⟩
/-- Rotation entry 3551 in the panel certificates modulo 83. -/
def e83_3551 : Entry := ⟨((270,30,1215),(-927,810,186),(-786,-945,198)),0,3,2⟩
/-- Rotation entry 3552 in the panel certificates modulo 83. -/
def e83_3552 : Entry := ⟨((-927,-810,186),(-786,945,198),(270,-30,1215)),0,3,4⟩
/-- Rotation entry 3553 in the panel certificates modulo 83. -/
def e83_3553 : Entry := ⟨((-558,-1110,-81),(-369,270,-1158),(-1050,495,450)),0,3,6⟩
/-- Rotation entry 3554 in the panel certificates modulo 83. -/
def e83_3554 : Entry := ⟨((-198,-570,1089),(1050,495,450),(-639,990,402)),0,3,11⟩
/-- Rotation entry 3555 in the panel certificates modulo 83. -/
def e83_3555 : Entry := ⟨((-186,-810,-927),(1215,30,-270),(198,-945,786)),0,3,33⟩
/-- Rotation entry 3556 in the panel certificates modulo 83. -/
def e83_3556 : Entry := ⟨((954,-705,378),(-270,270,1185),(-753,-990,54)),0,3,34⟩
/-- Rotation entry 3557 in the panel certificates modulo 83. -/
def e83_3557 : Entry := ⟨((-1026,-450,543),(-18,975,774),(705,-630,810)),0,3,39⟩
/-- Rotation entry 3558 in the panel certificates modulo 83. -/
def e83_3558 : Entry := ⟨((591,-270,1062),(-810,705,630),(-738,-990,159)),0,3,49⟩
/-- Rotation entry 3559 in the panel certificates modulo 83. -/
def e83_3559 : Entry := ⟨((630,-705,810),(159,990,738),(-1062,-270,591)),0,3,50⟩
/-- Rotation entry 3560 in the panel certificates modulo 83. -/
def e83_3560 : Entry := ⟨((-510,-630,-945),(-63,1050,-666),(-1134,225,462)),0,3,55⟩
/-- Rotation entry 3561 in the panel certificates modulo 83. -/
def e83_3561 : Entry := ⟨((270,-705,990),(591,-810,-738),(-1062,-630,-159)),0,3,63⟩
/-- Rotation entry 3562 in the panel certificates modulo 83. -/
def e83_3562 : Entry := ⟨((-882,495,726),(-495,570,-990),(-726,-990,-207)),0,3,67⟩
/-- Rotation entry 3563 in the panel certificates modulo 83. -/
def e83_3563 : Entry := ⟨((-198,-1050,639),(1089,-450,-402),(570,495,990)),0,3,69⟩
/-- Rotation entry 3564 in the panel certificates modulo 83. -/
def e83_3564 : Entry := ⟨((-159,-630,1062),(738,810,591),(990,-705,-270)),0,3,70⟩
/-- Rotation entry 3565 in the panel certificates modulo 83. -/
def e83_3565 : Entry := ⟨((-705,-270,990),(954,270,753),(-378,1185,54)),0,3,79⟩
/-- Rotation entry 3566 in the panel certificates modulo 83. -/
def e83_3566 : Entry := ⟨((-234,-1215,-138),(1110,-270,495),(-513,-30,1134)),0,3,82⟩
/-- Rotation entry 3567 in the panel certificates modulo 83. -/
def e83_3567 : Entry := ⟨((-270,-705,-990),(-1062,630,-159),(-591,-810,738)),0,3,83⟩
/-- Rotation entry 3568 in the panel certificates modulo 83. -/
def e83_3568 : Entry := ⟨((-810,630,705),(738,-159,990),(-591,-1062,270)),0,4,46⟩
/-- Rotation entry 3569 in the panel certificates modulo 83. -/
def e83_3569 : Entry := ⟨((-738,-591,-810),(-159,1062,-630),(-990,270,705)),0,4,61⟩
/-- Rotation entry 3570 in the panel certificates modulo 83. -/
def e83_3570 : Entry := ⟨((-402,-1089,450),(990,-570,-495),(639,198,1050)),0,4,78⟩
/-- Rotation entry 3571 in the panel certificates modulo 83. -/
def e83_3571 : Entry := ⟨((-1110,-495,-270),(234,138,-1215),(-513,1134,30)),0,4,84⟩
/-- Rotation entry 3572 in the panel certificates modulo 83. -/
def e83_3572 : Entry := ⟨((-1067,-320,556),(44,1040,683),(640,-605,880)),1,3,32⟩
/-- Rotation entry 3573 in the panel certificates modulo 83. -/
def e83_3573 : Entry := ⟨((-835,-920,80),(-536,395,-1052),(752,-740,-661)),3,3,13⟩
/-- Rotation entry 3574 in the panel certificates modulo 83. -/
def e83_3574 : Entry := ⟨((-235,-1220,80),(-752,80,-989),(964,-235,-752)),3,3,16⟩
/-- Rotation entry 3575 in the panel certificates modulo 83. -/
def e83_3575 : Entry := ⟨((-880,-35,-880),(-149,1232,100),(-868,-176,875)),3,4,29⟩
/-- Rotation entry 3576 in the panel certificates modulo 83. -/
def e83_3576 : Entry := ⟨((835,920,-80),(-880,760,-445),(-280,355,1160)),3,0,13⟩
/-- Rotation entry 3577 in the panel certificates modulo 83. -/
def e83_3577 : Entry := ⟨((280,1205,-140),(-980,140,-755),(-715,280,980)),3,0,73⟩
/-- Rotation entry 3578 in the panel certificates modulo 83. -/
def e83_3578 : Entry := ⟨((-543,810,774),(-1026,-705,18),(-450,630,-975)),0,3,20⟩
/-- Rotation entry 3579 in the panel certificates modulo 83. -/
def e83_3579 : Entry := ⟨((1215,270,30),(234,-1110,513),(-138,495,1134)),0,3,36⟩
/-- Rotation entry 3580 in the panel certificates modulo 83. -/
def e83_3580 : Entry := ⟨((810,705,-630),(-738,990,159),(591,270,1062)),0,3,42⟩
/-- Rotation entry 3581 in the panel certificates modulo 83. -/
def e83_3581 : Entry := ⟨((78,-630,1071),(-630,-945,-510),(1071,-510,-378)),0,3,58⟩
/-- Rotation entry 3582 in the panel certificates modulo 83. -/
def e83_3582 : Entry := ⟨((450,-975,630),(-1137,-234,450),(234,738,975)),0,4,15⟩
/-- Rotation entry 3583 in the panel certificates modulo 83. -/
def e83_3583 : Entry := ⟨((63,-1134,510),(1050,-225,-630),(666,462,945)),0,4,20⟩
/-- Rotation entry 3584 in the panel certificates modulo 83. -/
def e83_3584 : Entry := ⟨((1242,-81,30),(-30,-810,-945),(-81,-942,810)),0,4,42⟩
/-- Rotation entry 3585 in the panel certificates modulo 83. -/
def e83_3585 : Entry := ⟨((-591,738,810),(-1062,-159,-630),(270,990,-705)),0,4,81⟩
/-- Rotation entry 3586 in the panel certificates modulo 83. -/
def e83_3586 : Entry := ⟨((990,738,-159),(-705,810,-630),(-270,591,1062)),0,6,58⟩
/-- Rotation entry 3587 in the panel certificates modulo 83. -/
def e83_3587 : Entry := ⟨((115,380,1180),(1220,-245,-40),(220,1160,-395)),3,0,58⟩
/-- Rotation entry 3588 in the panel certificates modulo 83. -/
def e83_3588 : Entry := ⟨((-520,-320,1085),(-445,-1040,-520),(1040,-605,320)),3,0,65⟩
/-- Rotation entry 3589 in the panel certificates modulo 83. -/
def e83_3589 : Entry := ⟨((-875,-100,880),(-380,-1075,-500),(-800,620,-725)),3,0,70⟩
/-- Rotation entry 3590 in the panel certificates modulo 83. -/
def e83_3590 : Entry := ⟨((54,1185,378),(753,270,-954),(-990,270,-705)),0,3,72⟩
/-- Rotation entry 3591 in the panel certificates modulo 83. -/
def e83_3591 : Entry := ⟨((-159,1062,630),(-990,270,-705),(-738,-591,810)),0,4,72⟩
/-- Rotation entry 3592 in the panel certificates modulo 83. -/
def e83_3592 : Entry := ⟨((-1003,220,704),(-704,-640,-803),(220,-1045,640)),3,3,17⟩
/-- Rotation entry 3593 in the panel certificates modulo 83. -/
def e83_3593 : Entry := ⟨((1108,-115,556),(500,-380,-1075),(-269,-1180,292)),3,3,81⟩
/-- Rotation entry 3594 in the panel certificates modulo 83. -/
def e83_3594 : Entry := ⟨((280,-980,715),(1205,140,-280),(140,755,980)),1,0,68⟩
/-- Rotation entry 3595 in the panel certificates modulo 83. -/
def e83_3595 : Entry := ⟨((-1026,-18,705),(543,774,810),(450,-975,630)),0,1,15⟩
/-- Rotation entry 3596 in the panel certificates modulo 83. -/
def e83_3596 : Entry := ⟨((-450,-975,630),(-1137,234,-450),(-234,738,975)),0,1,18⟩
/-- Rotation entry 3597 in the panel certificates modulo 83. -/
def e83_3597 : Entry := ⟨((-126,-1218,225),(-1050,225,630),(657,126,1050)),0,1,20⟩
/-- Rotation entry 3598 in the panel certificates modulo 83. -/
def e83_3598 : Entry := ⟨((-1089,198,570),(-450,-1050,-495),(402,-639,990)),0,1,22⟩
/-- Rotation entry 3599 in the panel certificates modulo 83. -/
def e83_3599 : Entry := ⟨((-543,810,774),(-450,630,-975),(-1026,-705,18)),0,3,20⟩
/-- Rotation entry 3600 in the panel certificates modulo 83. -/
def e83_3600 : Entry := ⟨((513,-1110,-234),(-1134,-495,-138),(-30,-270,1215)),0,3,29⟩
/-- Rotation entry 3601 in the panel certificates modulo 83. -/
def e83_3601 : Entry := ⟨((-186,-1215,198),(-810,-30,-945),(-927,270,786)),0,3,59⟩
/-- Rotation entry 3602 in the panel certificates modulo 83. -/
def e83_3602 : Entry := ⟨((-80,-920,835),(-445,-760,-880),(-1160,355,280)),1,0,27⟩
/-- Rotation entry 3603 in the panel certificates modulo 83. -/
def e83_3603 : Entry := ⟨((-945,-510,630),(-462,1134,225),(666,63,1050)),0,1,52⟩
/-- Rotation entry 3604 in the panel certificates modulo 83. -/
def e83_3604 : Entry := ⟨((-340,-1180,-205),(-1195,320,140),(80,-235,1220)),1,0,11⟩
/-- Rotation entry 3605 in the panel certificates modulo 83. -/
def e83_3605 : Entry := ⟨((565,-980,520),(-920,-740,-395),(-620,205,1060)),1,0,33⟩
/-- Rotation entry 3606 in the panel certificates modulo 83. -/
def e83_3606 : Entry := ⟨((245,-40,1220),(-380,1180,115),(1160,395,-220)),1,0,43⟩
/-- Rotation entry 3607 in the panel certificates modulo 83. -/
def e83_3607 : Entry := ⟨((80,-445,1160),(-835,-880,-280),(-920,760,355)),1,0,53⟩
/-- Rotation entry 3608 in the panel certificates modulo 83. -/
def e83_3608 : Entry := ⟨((1180,-380,115),(40,-245,-1220),(-395,-1160,220)),1,0,54⟩
/-- Rotation entry 3609 in the panel certificates modulo 83. -/
def e83_3609 : Entry := ⟨((-40,-1180,395),(-1220,115,220),(-245,-380,-1160)),1,0,75⟩
/-- Rotation entry 3610 in the panel certificates modulo 83. -/
def e83_3610 : Entry := ⟨((920,-835,-80),(-760,-880,445),(355,280,1160)),2,0,11⟩
/-- Rotation entry 3611 in the panel certificates modulo 83. -/
def e83_3611 : Entry := ⟨((835,-80,920),(880,445,-760),(280,-1160,-355)),2,0,15⟩
/-- Rotation entry 3612 in the panel certificates modulo 83. -/
def e83_3612 : Entry := ⟨((380,-220,1165),(-560,1045,380),(-1045,-640,220)),2,0,22⟩
/-- Rotation entry 3613 in the panel certificates modulo 83. -/
def e83_3613 : Entry := ⟨((395,-1060,520),(-920,-620,-565),(-740,205,980)),2,0,27⟩
/-- Rotation entry 3614 in the panel certificates modulo 83. -/
def e83_3614 : Entry := ⟨((1040,-445,520),(605,1040,-320),(320,-520,-1085)),2,0,75⟩
/-- Rotation entry 3615 in the panel certificates modulo 83. -/
def e83_3615 : Entry := ⟨((225,1050,630),(-1218,126,225),(126,-657,1050)),0,1,5⟩
/-- Rotation entry 3616 in the panel certificates modulo 83. -/
def e83_3616 : Entry := ⟨((-126,657,1050),(1218,-126,225),(-225,-1050,630)),0,1,6⟩
/-- Rotation entry 3617 in the panel certificates modulo 83. -/
def e83_3617 : Entry := ⟨((-462,-666,945),(-1134,63,-510),(-225,1050,630)),0,1,12⟩
/-- Rotation entry 3618 in the panel certificates modulo 83. -/
def e83_3618 : Entry := ⟨((666,-462,945),(1050,225,-630),(-63,-1134,-510)),0,1,14⟩
/-- Rotation entry 3619 in the panel certificates modulo 83. -/
def e83_3619 : Entry := ⟨((-774,543,810),(975,450,630),(18,-1026,705)),0,1,26⟩
/-- Rotation entry 3620 in the panel certificates modulo 83. -/
def e83_3620 : Entry := ⟨((-270,-1185,-270),(-954,378,-705),(-753,-54,990)),0,1,29⟩
/-- Rotation entry 3621 in the panel certificates modulo 83. -/
def e83_3621 : Entry := ⟨((-513,-234,1110),(-1134,138,-495),(30,1215,270)),0,1,33⟩
/-- Rotation entry 3622 in the panel certificates modulo 83. -/
def e83_3622 : Entry := ⟨((1134,462,225),(-510,945,630),(63,-666,1050)),0,1,44⟩
/-- Rotation entry 3623 in the panel certificates modulo 83. -/
def e83_3623 : Entry := ⟨((630,-810,-705),(-1062,-591,-270),(159,-738,990)),0,1,51⟩
/-- Rotation entry 3624 in the panel certificates modulo 83. -/
def e83_3624 : Entry := ⟨((738,159,990),(591,-1062,-270),(-810,-630,705)),0,1,53⟩
/-- Rotation entry 3625 in the panel certificates modulo 83. -/
def e83_3625 : Entry := ⟨((-63,666,1050),(1134,462,-225),(510,-945,630)),0,1,54⟩
/-- Rotation entry 3626 in the panel certificates modulo 83. -/
def e83_3626 : Entry := ⟨((810,705,630),(774,-18,-975),(543,-1026,450)),0,1,56⟩
/-- Rotation entry 3627 in the panel certificates modulo 83. -/
def e83_3627 : Entry := ⟨((-882,-726,495),(-726,207,-990),(495,-990,-570)),0,1,66⟩
/-- Rotation entry 3628 in the panel certificates modulo 83. -/
def e83_3628 : Entry := ⟨((378,54,1185),(-954,753,270),(705,990,-270)),0,1,80⟩
/-- Rotation entry 3629 in the panel certificates modulo 83. -/
def e83_3629 : Entry := ⟨((-495,450,1050),(570,1089,-198),(990,-402,639)),0,5,15⟩
/-- Rotation entry 3630 in the panel certificates modulo 83. -/
def e83_3630 : Entry := ⟨((510,-1134,63),(630,225,-1050),(-945,-462,-666)),0,5,22⟩
/-- Rotation entry 3631 in the panel certificates modulo 83. -/
def e83_3631 : Entry := ⟨((-945,-666,462),(-630,1050,225),(510,63,1134)),0,5,26⟩
/-- Rotation entry 3632 in the panel certificates modulo 83. -/
def e83_3632 : Entry := ⟨((705,378,954),(-270,1185,-270),(990,54,-753)),0,5,35⟩
/-- Rotation entry 3633 in the panel certificates modulo 83. -/
def e83_3633 : Entry := ⟨((510,-378,1071),(630,1071,78),(-945,510,630)),0,5,43⟩
/-- Rotation entry 3634 in the panel certificates modulo 83. -/
def e83_3634 : Entry := ⟨((30,-1242,-81),(-945,30,-810),(810,81,-942)),0,5,44⟩
/-- Rotation entry 3635 in the panel certificates modulo 83. -/
def e83_3635 : Entry := ⟨((270,495,1110),(1215,-138,-234),(-30,-1134,513)),0,5,73⟩
/-- Rotation entry 3636 in the panel certificates modulo 83. -/
def e83_3636 : Entry := ⟨((30,-1134,513),(-1215,-138,-234),(270,-495,-1110)),0,5,80⟩
/-- Rotation entry 3637 in the panel certificates modulo 83. -/
def e83_3637 : Entry := ⟨((630,-975,450),(810,774,543),(-705,18,1026)),0,6,7⟩
/-- Rotation entry 3638 in the panel certificates modulo 83. -/
def e83_3638 : Entry := ⟨((510,-63,1134),(-945,666,462),(630,1050,-225)),0,6,24⟩
/-- Rotation entry 3639 in the panel certificates modulo 83. -/
def e83_3639 : Entry := ⟨((630,-810,705),(450,-543,-1026),(-975,-774,-18)),0,6,45⟩
/-- Rotation entry 3640 in the panel certificates modulo 83. -/
def e83_3640 : Entry := ⟨((-368,-149,1180),(-1024,668,-235),(-605,-1040,-320)),1,1,73⟩
/-- Rotation entry 3641 in the panel certificates modulo 83. -/
def e83_3641 : Entry := ⟨((1045,-644,208),(560,608,-931),(380,875,800)),1,5,51⟩
/-- Rotation entry 3642 in the panel certificates modulo 83. -/
def e83_3642 : Entry := ⟨((975,-630,-450),(630,225,1050),(450,1050,-495)),0,0,21⟩
/-- Rotation entry 3643 in the panel certificates modulo 83. -/
def e83_3643 : Entry := ⟨((810,-30,-945),(705,-810,630),(630,945,510)),0,0,58⟩
/-- Rotation entry 3644 in the panel certificates modulo 83. -/
def e83_3644 : Entry := ⟨((990,495,-570),(270,-1110,-495),(-705,270,-990)),0,0,74⟩
/-- Rotation entry 3645 in the panel certificates modulo 83. -/
def e83_3645 : Entry := ⟨((1185,-270,-270),(54,-753,990),(-378,-954,-705)),0,1,4⟩
/-- Rotation entry 3646 in the panel certificates modulo 83. -/
def e83_3646 : Entry := ⟨((1215,270,-30),(186,-927,-810),(-198,786,-945)),0,1,35⟩
/-- Rotation entry 3647 in the panel certificates modulo 83. -/
def e83_3647 : Entry := ⟨((1245,0,0),(0,-1245,0),(0,0,-1245)),0,0,0⟩
/-- Rotation entry 3648 in the panel certificates modulo 83. -/
def e83_3648 : Entry := ⟨((830,-415,830),(415,-830,-830),(830,830,-415)),1,0,0⟩
/-- Rotation entry 3649 in the panel certificates modulo 83. -/
def e83_3649 : Entry := ⟨((415,830,-830),(-830,830,415),(830,415,830)),3,0,0⟩
/-- Rotation entry 3650 in the panel certificates modulo 83. -/
def e83_3650 : Entry := ⟨((747,996,0),(0,0,1245),(996,-747,0)),0,1,0⟩
/-- Rotation entry 3651 in the panel certificates modulo 83. -/
def e83_3651 : Entry := ⟨((747,0,-996),(-996,0,-747),(0,1245,0)),0,3,0⟩
/-- Rotation entry 3652 in the panel certificates modulo 83. -/
def e83_3652 : Entry := ⟨((415,-1162,-166),(-830,-166,-913),(-830,-415,830)),4,5,0⟩
/-- Rotation entry 3653 in the panel certificates modulo 83. -/
def e83_3653 : Entry := ⟨((415,-166,-1162),(-830,-913,-166),(-830,830,-415)),4,6,0⟩
/-- Rotation entry 3654 in the panel certificates modulo 83. -/
def e83_3654 : Entry := ⟨((-415,-166,-1162),(830,830,-415),(830,-913,-166)),1,6,0⟩
/-- Rotation entry 3655 in the panel certificates modulo 83. -/
def e83_3655 : Entry := ⟨((830,-415,-830),(415,-830,830),(-830,-830,-415)),2,0,0⟩
/-- Rotation entry 3656 in the panel certificates modulo 83. -/
def e83_3656 : Entry := ⟨((830,415,-830),(-415,1162,166),(830,166,913)),4,5,0⟩
/-- Rotation entry 3657 in the panel certificates modulo 83. -/
def e83_3657 : Entry := ⟨((1185,-270,270),(270,1215,30),(-270,30,1215)),0,0,3⟩
/-- Rotation entry 3658 in the panel certificates modulo 83. -/
def e83_3658 : Entry := ⟨((630,450,-975),(225,1050,630),(1050,-495,450)),0,0,5⟩
/-- Rotation entry 3659 in the panel certificates modulo 83. -/
def e83_3659 : Entry := ⟨((630,450,975),(-225,-1050,630),(1050,-495,-450)),0,0,6⟩
/-- Rotation entry 3660 in the panel certificates modulo 83. -/
def e83_3660 : Entry := ⟨((1050,450,495),(-225,-630,1050),(630,-975,-450)),0,0,8⟩
/-- Rotation entry 3661 in the panel certificates modulo 83. -/
def e83_3661 : Entry := ⟨((225,-630,-1050),(630,975,-450),(1050,-450,495)),0,0,10⟩
/-- Rotation entry 3662 in the panel certificates modulo 83. -/
def e83_3662 : Entry := ⟨((450,-975,630),(-1050,-630,-225),(495,-450,-1050)),0,0,15⟩
/-- Rotation entry 3663 in the panel certificates modulo 83. -/
def e83_3663 : Entry := ⟨((495,450,-1050),(-1050,630,-225),(450,975,630)),0,0,17⟩
/-- Rotation entry 3664 in the panel certificates modulo 83. -/
def e83_3664 : Entry := ⟨((450,975,-630),(495,450,1050),(1050,-630,-225)),0,0,18⟩
/-- Rotation entry 3665 in the panel certificates modulo 83. -/
def e83_3665 : Entry := ⟨((-450,-1050,-495),(630,225,-1050),(975,-630,450)),0,0,22⟩
/-- Rotation entry 3666 in the panel certificates modulo 83. -/
def e83_3666 : Entry := ⟨((450,-495,-1050),(-975,450,-630),(630,1050,-225)),0,0,24⟩
/-- Rotation entry 3667 in the panel certificates modulo 83. -/
def e83_3667 : Entry := ⟨((630,-225,1050),(-975,-630,450),(450,-1050,-495)),0,0,27⟩
/-- Rotation entry 3668 in the panel certificates modulo 83. -/
def e83_3668 : Entry := ⟨((630,-225,-1050),(-450,1050,-495),(975,630,450)),0,0,28⟩
/-- Rotation entry 3669 in the panel certificates modulo 83. -/
def e83_3669 : Entry := ⟨((-270,-1185,-270),(30,270,-1215),(1215,-270,-30)),0,0,29⟩
/-- Rotation entry 3670 in the panel certificates modulo 83. -/
def e83_3670 : Entry := ⟨((270,-270,-1185),(-1215,-30,-270),(30,1215,-270)),0,0,34⟩
/-- Rotation entry 3671 in the panel certificates modulo 83. -/
def e83_3671 : Entry := ⟨((30,-270,-1215),(-1215,-270,30),(-270,1185,-270)),0,0,35⟩
/-- Rotation entry 3672 in the panel certificates modulo 83. -/
def e83_3672 : Entry := ⟨((-705,-810,-630),(-630,945,-510),(810,30,-945)),0,0,37⟩
/-- Rotation entry 3673 in the panel certificates modulo 83. -/
def e83_3673 : Entry := ⟨((705,-810,-630),(-810,30,-945),(630,945,-510)),0,0,40⟩
/-- Rotation entry 3674 in the panel certificates modulo 83. -/
def e83_3674 : Entry := ⟨((510,-945,-630),(-945,30,-810),(-630,-810,705)),0,0,44⟩
/-- Rotation entry 3675 in the panel certificates modulo 83. -/
def e83_3675 : Entry := ⟨((810,-705,630),(-30,810,945),(-945,-630,510)),0,0,47⟩
/-- Rotation entry 3676 in the panel certificates modulo 83. -/
def e83_3676 : Entry := ⟨((810,-705,-630),(945,630,510),(30,-810,945)),0,0,49⟩
/-- Rotation entry 3677 in the panel certificates modulo 83. -/
def e83_3677 : Entry := ⟨((945,510,-630),(30,945,810),(810,-630,705)),0,0,52⟩
/-- Rotation entry 3678 in the panel certificates modulo 83. -/
def e83_3678 : Entry := ⟨((945,-30,-810),(-510,945,-630),(630,810,705)),0,0,54⟩
/-- Rotation entry 3679 in the panel certificates modulo 83. -/
def e83_3679 : Entry := ⟨((945,-810,30),(-630,-705,810),(-510,-630,-945)),0,0,55⟩
/-- Rotation entry 3680 in the panel certificates modulo 83. -/
def e83_3680 : Entry := ⟨((705,-810,630),(-630,-945,-510),(810,-30,-945)),0,0,58⟩
/-- Rotation entry 3681 in the panel certificates modulo 83. -/
def e83_3681 : Entry := ⟨((705,810,-630),(810,30,945),(630,-945,-510)),0,0,59⟩
/-- Rotation entry 3682 in the panel certificates modulo 83. -/
def e83_3682 : Entry := ⟨((1110,495,-270),(-270,990,705),(495,-570,990)),0,0,67⟩
/-- Rotation entry 3683 in the panel certificates modulo 83. -/
def e83_3683 : Entry := ⟨((990,705,270),(-495,270,1110),(570,-990,495)),0,0,71⟩
/-- Rotation entry 3684 in the panel certificates modulo 83. -/
def e83_3684 : Entry := ⟨((-495,-1110,270),(-990,270,-705),(570,-495,-990)),0,0,72⟩
/-- Rotation entry 3685 in the panel certificates modulo 83. -/
def e83_3685 : Entry := ⟨((-270,-495,-1110),(-705,990,-270),(990,570,-495)),0,0,73⟩
/-- Rotation entry 3686 in the panel certificates modulo 83. -/
def e83_3686 : Entry := ⟨((990,495,-570),(-705,270,-990),(-270,1110,495)),0,0,74⟩
/-- Rotation entry 3687 in the panel certificates modulo 83. -/
def e83_3687 : Entry := ⟨((-705,-990,-270),(-270,495,-1110),(990,-570,-495)),0,0,78⟩
/-- Rotation entry 3688 in the panel certificates modulo 83. -/
def e83_3688 : Entry := ⟨((990,-495,570),(-270,-1110,-495),(705,270,-990)),0,0,79⟩
/-- Rotation entry 3689 in the panel certificates modulo 83. -/
def e83_3689 : Entry := ⟨((1110,-495,-270),(-270,-990,705),(-495,-570,-990)),0,0,81⟩
/-- Rotation entry 3690 in the panel certificates modulo 83. -/
def e83_3690 : Entry := ⟨((1110,270,-495),(-495,990,-570),(270,705,990)),0,0,83⟩
/-- Rotation entry 3691 in the panel certificates modulo 83. -/
def e83_3691 : Entry := ⟨((-380,-560,-1045),(220,1045,-640),(1165,-380,-220)),2,0,16⟩
/-- Rotation entry 3692 in the panel certificates modulo 83. -/
def e83_3692 : Entry := ⟨((320,-1195,-140),(-1180,-340,205),(-235,80,-1220)),2,0,19⟩
/-- Rotation entry 3693 in the panel certificates modulo 83. -/
def e83_3693 : Entry := ⟨((-245,700,-1000),(1000,700,245),(700,-755,-700)),2,0,30⟩
/-- Rotation entry 3694 in the panel certificates modulo 83. -/
def e83_3694 : Entry := ⟨((205,-620,-1060),(-740,-920,395),(-980,565,-520)),2,0,33⟩
/-- Rotation entry 3695 in the panel certificates modulo 83. -/
def e83_3695 : Entry := ⟨((80,-445,-1160),(-835,-880,280),(920,-760,355)),2,0,43⟩
/-- Rotation entry 3696 in the panel certificates modulo 83. -/
def e83_3696 : Entry := ⟨((880,280,-835),(760,355,920),(-445,1160,-80)),2,0,48⟩
/-- Rotation entry 3697 in the panel certificates modulo 83. -/
def e83_3697 : Entry := ⟨((-235,-1180,-320),(-1220,205,140),(-80,340,-1195)),2,0,51⟩
/-- Rotation entry 3698 in the panel certificates modulo 83. -/
def e83_3698 : Entry := ⟨((-380,-500,-1075),(-875,880,-100),(800,725,-620)),2,0,61⟩
/-- Rotation entry 3699 in the panel certificates modulo 83. -/
def e83_3699 : Entry := ⟨((280,-980,-715),(-1205,-140,-280),(-140,-755,980)),2,0,69⟩
/-- Rotation entry 3700 in the panel certificates modulo 83. -/
def e83_3700 : Entry := ⟨((1180,40,395),(380,245,-1160),(115,-1220,-220)),2,0,70⟩
/-- Rotation entry 3701 in the panel certificates modulo 83. -/
def e83_3701 : Entry := ⟨((-100,-880,-875),(-620,-725,800),(1075,-500,380)),2,0,77⟩
/-- Rotation entry 3702 in the panel certificates modulo 83. -/
def e83_3702 : Entry := ⟨((1060,620,205),(-520,565,980),(395,-920,740)),3,0,4⟩
/-- Rotation entry 3703 in the panel certificates modulo 83. -/
def e83_3703 : Entry := ⟨((320,-140,-1195),(-1180,205,-340),(-235,-1220,80)),3,0,16⟩
/-- Rotation entry 3704 in the panel certificates modulo 83. -/
def e83_3704 : Entry := ⟨((205,-1060,-620),(-740,395,-920),(-980,-520,565)),3,0,30⟩
/-- Rotation entry 3705 in the panel certificates modulo 83. -/
def e83_3705 : Entry := ⟨((-235,-320,-1180),(-1220,140,205),(-80,-1195,340)),3,0,48⟩
/-- Rotation entry 3706 in the panel certificates modulo 83. -/
def e83_3706 : Entry := ⟨((880,-835,280),(760,920,355),(-445,-80,1160)),3,0,51⟩
/-- Rotation entry 3707 in the panel certificates modulo 83. -/
def e83_3707 : Entry := ⟨((80,-1160,-445),(-835,280,-880),(920,355,-760)),3,0,56⟩
/-- Rotation entry 3708 in the panel certificates modulo 83. -/
def e83_3708 : Entry := ⟨((1180,395,40),(380,-1160,245),(115,-220,-1220)),3,0,61⟩
/-- Rotation entry 3709 in the panel certificates modulo 83. -/
def e83_3709 : Entry := ⟨((280,-715,-980),(-1205,-280,-140),(-140,980,-755)),3,0,64⟩
/-- Rotation entry 3710 in the panel certificates modulo 83. -/
def e83_3710 : Entry := ⟨((-100,-875,-880),(-620,800,-725),(1075,380,-500)),3,0,75⟩
/-- Rotation entry 3711 in the panel certificates modulo 83. -/
def e83_3711 : Entry := ⟨((320,-1085,-520),(-1040,-520,445),(605,-320,1040)),3,0,77⟩
/-- Rotation entry 3712 in the panel certificates modulo 83. -/
def e83_3712 : Entry := ⟨((945,-510,-630),(630,1071,78),(-510,378,-1071)),0,5,43⟩
/-- Rotation entry 3713 in the panel certificates modulo 83. -/
def e83_3713 : Entry := ⟨((1050,639,-198),(-495,990,570),(450,-402,1089)),0,5,66⟩
/-- Rotation entry 3714 in the panel certificates modulo 83. -/
def e83_3714 : Entry := ⟨((495,-1110,270),(1050,558,369),(450,-81,-1158)),0,5,69⟩
/-- Rotation entry 3715 in the panel certificates modulo 83. -/
def e83_3715 : Entry := ⟨((-270,-753,-954),(-270,990,-705),(1185,54,-378)),0,5,84⟩
/-- Rotation entry 3716 in the panel certificates modulo 83. -/
def e83_3716 : Entry := ⟨((945,-630,-510),(630,78,1071),(-510,-1071,378)),0,6,56⟩
/-- Rotation entry 3717 in the panel certificates modulo 83. -/
def e83_3717 : Entry := ⟨((495,270,-1110),(1050,369,558),(450,-1158,-81)),0,6,64⟩
/-- Rotation entry 3718 in the panel certificates modulo 83. -/
def e83_3718 : Entry := ⟨((-270,-954,-753),(-270,-705,990),(1185,-378,54)),0,6,66⟩
/-- Rotation entry 3719 in the panel certificates modulo 83. -/
def e83_3719 : Entry := ⟨((1050,-198,639),(-495,570,990),(450,1089,-402)),0,6,84⟩
/-- Rotation entry 3720 in the panel certificates modulo 83. -/
def e83_3720 : Entry := ⟨((605,-16,-1088),(-880,725,-500),(-640,-1012,-341)),2,5,56⟩
/-- Rotation entry 3721 in the panel certificates modulo 83. -/
def e83_3721 : Entry := ⟨((605,-1088,-16),(-880,-500,725),(-640,-341,-1012)),3,6,43⟩
/-- Rotation entry 3722 in the panel certificates modulo 83. -/
def e83_3722 : Entry := ⟨((-830,830,415),(415,830,-830),(-830,-415,-830)),3,0,0⟩
/-- Rotation entry 3723 in the panel certificates modulo 83. -/
def e83_3723 : Entry := ⟨((0,0,1245),(747,996,0),(-996,747,0)),0,1,0⟩
/-- Rotation entry 3724 in the panel certificates modulo 83. -/
def e83_3724 : Entry := ⟨((-1245,0,0),(0,-996,747),(0,747,996)),0,5,0⟩
/-- Rotation entry 3725 in the panel certificates modulo 83. -/
def e83_3725 : Entry := ⟨((-830,-830,415),(166,415,1162),(-913,830,-166)),1,3,0⟩
/-- Rotation entry 3726 in the panel certificates modulo 83. -/
def e83_3726 : Entry := ⟨((-830,415,-830),(166,1162,415),(-913,-166,830)),1,4,0⟩
/-- Rotation entry 3727 in the panel certificates modulo 83. -/
def e83_3727 : Entry := ⟨((-270,1215,-30),(1185,270,270),(-270,-30,1215)),0,0,1⟩
/-- Rotation entry 3728 in the panel certificates modulo 83. -/
def e83_3728 : Entry := ⟨((270,1215,30),(1185,-270,270),(270,-30,-1215)),0,0,3⟩
/-- Rotation entry 3729 in the panel certificates modulo 83. -/
def e83_3729 : Entry := ⟨((225,1050,630),(630,450,-975),(-1050,495,-450)),0,0,5⟩
/-- Rotation entry 3730 in the panel certificates modulo 83. -/
def e83_3730 : Entry := ⟨((-225,-1050,630),(630,450,975),(-1050,495,450)),0,0,6⟩
/-- Rotation entry 3731 in the panel certificates modulo 83. -/
def e83_3731 : Entry := ⟨((-225,-630,1050),(1050,450,495),(-630,975,450)),0,0,8⟩
/-- Rotation entry 3732 in the panel certificates modulo 83. -/
def e83_3732 : Entry := ⟨((-1050,-225,-630),(-450,-630,975),(-495,1050,450)),0,0,13⟩
/-- Rotation entry 3733 in the panel certificates modulo 83. -/
def e83_3733 : Entry := ⟨((-450,975,630),(495,-450,1050),(1050,630,-225)),0,0,16⟩
/-- Rotation entry 3734 in the panel certificates modulo 83. -/
def e83_3734 : Entry := ⟨((-1050,630,-225),(495,450,-1050),(-450,-975,-630)),0,0,17⟩
/-- Rotation entry 3735 in the panel certificates modulo 83. -/
def e83_3735 : Entry := ⟨((495,450,1050),(450,975,-630),(-1050,630,225)),0,0,18⟩
/-- Rotation entry 3736 in the panel certificates modulo 83. -/
def e83_3736 : Entry := ⟨((-975,450,-630),(450,-495,-1050),(-630,-1050,225)),0,0,24⟩
/-- Rotation entry 3737 in the panel certificates modulo 83. -/
def e83_3737 : Entry := ⟨((-975,-450,630),(-450,-495,-1050),(630,-1050,225)),0,0,25⟩
/-- Rotation entry 3738 in the panel certificates modulo 83. -/
def e83_3738 : Entry := ⟨((-975,-630,450),(630,-225,1050),(-450,1050,495)),0,0,27⟩
/-- Rotation entry 3739 in the panel certificates modulo 83. -/
def e83_3739 : Entry := ⟨((-450,1050,-495),(630,-225,-1050),(-975,-630,-450)),0,0,28⟩
/-- Rotation entry 3740 in the panel certificates modulo 83. -/
def e83_3740 : Entry := ⟨((270,1185,-270),(30,270,1215),(-1215,270,-30)),0,0,30⟩
/-- Rotation entry 3741 in the panel certificates modulo 83. -/
def e83_3741 : Entry := ⟨((-1215,-270,30),(30,-270,-1215),(270,-1185,270)),0,0,35⟩
/-- Rotation entry 3742 in the panel certificates modulo 83. -/
def e83_3742 : Entry := ⟨((-1215,-270,-30),(270,-1185,-270),(30,-270,1215)),0,0,36⟩
/-- Rotation entry 3743 in the panel certificates modulo 83. -/
def e83_3743 : Entry := ⟨((-630,945,-510),(-705,-810,-630),(-810,-30,945)),0,0,37⟩
/-- Rotation entry 3744 in the panel certificates modulo 83. -/
def e83_3744 : Entry := ⟨((810,945,30),(-705,630,-810),(-630,510,945)),0,0,39⟩
/-- Rotation entry 3745 in the panel certificates modulo 83. -/
def e83_3745 : Entry := ⟨((-945,510,630),(30,-945,810),(810,630,705)),0,0,43⟩
/-- Rotation entry 3746 in the panel certificates modulo 83. -/
def e83_3746 : Entry := ⟨((-510,945,630),(630,810,-705),(-945,30,-810)),0,0,44⟩
/-- Rotation entry 3747 in the panel certificates modulo 83. -/
def e83_3747 : Entry := ⟨((-945,-30,-810),(-510,-945,630),(-630,810,705)),0,0,51⟩
/-- Rotation entry 3748 in the panel certificates modulo 83. -/
def e83_3748 : Entry := ⟨((30,945,810),(945,510,-630),(-810,630,-705)),0,0,52⟩
/-- Rotation entry 3749 in the panel certificates modulo 83. -/
def e83_3749 : Entry := ⟨((-945,510,-630),(-810,-630,705),(-30,945,810)),0,0,53⟩
/-- Rotation entry 3750 in the panel certificates modulo 83. -/
def e83_3750 : Entry := ⟨((-630,-705,810),(945,-810,30),(510,630,945)),0,0,55⟩
/-- Rotation entry 3751 in the panel certificates modulo 83. -/
def e83_3751 : Entry := ⟨((-945,630,510),(810,705,630),(30,810,-945)),0,0,56⟩
/-- Rotation entry 3752 in the panel certificates modulo 83. -/
def e83_3752 : Entry := ⟨((630,-510,945),(810,945,-30),(-705,630,810)),0,0,57⟩
/-- Rotation entry 3753 in the panel certificates modulo 83. -/
def e83_3753 : Entry := ⟨((-810,945,-30),(630,510,-945),(-705,-630,-810)),0,0,60⟩
/-- Rotation entry 3754 in the panel certificates modulo 83. -/
def e83_3754 : Entry := ⟨((495,990,570),(-270,705,-990),(-1110,270,495)),0,0,63⟩
/-- Rotation entry 3755 in the panel certificates modulo 83. -/
def e83_3755 : Entry := ⟨((-495,-270,1110),(570,990,495),(-990,705,-270)),0,0,64⟩
/-- Rotation entry 3756 in the panel certificates modulo 83. -/
def e83_3756 : Entry := ⟨((-495,1110,270),(990,270,705),(-570,-495,990)),0,0,68⟩
/-- Rotation entry 3757 in the panel certificates modulo 83. -/
def e83_3757 : Entry := ⟨((-495,1110,-270),(570,495,990),(-990,-270,705)),0,0,69⟩
/-- Rotation entry 3758 in the panel certificates modulo 83. -/
def e83_3758 : Entry := ⟨((-495,270,1110),(990,705,270),(-570,990,-495)),0,0,71⟩
/-- Rotation entry 3759 in the panel certificates modulo 83. -/
def e83_3759 : Entry := ⟨((-990,270,-705),(-495,-1110,270),(-570,495,990)),0,0,72⟩
/-- Rotation entry 3760 in the panel certificates modulo 83. -/
def e83_3760 : Entry := ⟨((-705,990,-270),(-270,-495,-1110),(-990,-570,495)),0,0,73⟩
/-- Rotation entry 3761 in the panel certificates modulo 83. -/
def e83_3761 : Entry := ⟨((-990,495,570),(-270,-1110,495),(705,270,990)),0,0,76⟩
/-- Rotation entry 3762 in the panel certificates modulo 83. -/
def e83_3762 : Entry := ⟨((-705,270,990),(-990,-495,-570),(270,-1110,495)),0,0,77⟩
/-- Rotation entry 3763 in the panel certificates modulo 83. -/
def e83_3763 : Entry := ⟨((-270,705,990),(-495,-990,570),(1110,-270,495)),0,0,82⟩
/-- Rotation entry 3764 in the panel certificates modulo 83. -/
def e83_3764 : Entry := ⟨((-740,395,920),(205,-1060,620),(-980,-520,-565)),4,0,29⟩
/-- Rotation entry 3765 in the panel certificates modulo 83. -/
def e83_3765 : Entry := ⟨((-740,920,395),(205,620,-1060),(-980,-565,-520)),4,0,31⟩
/-- Rotation entry 3766 in the panel certificates modulo 83. -/
def e83_3766 : Entry := ⟨((-800,380,875),(-725,500,-880),(-620,-1075,-100)),4,0,38⟩
/-- Rotation entry 3767 in the panel certificates modulo 83. -/
def e83_3767 : Entry := ⟨((-500,-880,725),(1075,-100,620),(-380,875,800)),4,0,54⟩
/-- Rotation entry 3768 in the panel certificates modulo 83. -/
def e83_3768 : Entry := ⟨((-800,875,380),(-725,-880,500),(-620,-100,-1075)),4,0,58⟩
/-- Rotation entry 3769 in the panel certificates modulo 83. -/
def e83_3769 : Entry := ⟨((-605,1040,320),(-1040,-445,-520),(-320,-520,1085)),4,0,80⟩
/-- Rotation entry 3770 in the panel certificates modulo 83. -/
def e83_3770 : Entry := ⟨((-225,630,1050),(-126,1050,-657),(1218,225,126)),0,3,10⟩
/-- Rotation entry 3771 in the panel certificates modulo 83. -/
def e83_3771 : Entry := ⟨((-1050,-495,450),(-369,-270,-1158),(-558,1110,-81)),0,3,12⟩
/-- Rotation entry 3772 in the panel certificates modulo 83. -/
def e83_3772 : Entry := ⟨((-975,630,450),(-18,705,-1026),(-774,-810,-543)),0,3,21⟩
/-- Rotation entry 3773 in the panel certificates modulo 83. -/
def e83_3773 : Entry := ⟨((543,-450,1026),(-774,-975,-18),(-810,630,705)),0,3,46⟩
/-- Rotation entry 3774 in the panel certificates modulo 83. -/
def e83_3774 : Entry := ⟨((-591,270,-1062),(738,990,-159),(-810,705,630)),0,3,49⟩
/-- Rotation entry 3775 in the panel certificates modulo 83. -/
def e83_3775 : Entry := ⟨((-1089,-450,402),(198,-1050,-639),(570,-495,990)),0,3,61⟩
/-- Rotation entry 3776 in the panel certificates modulo 83. -/
def e83_3776 : Entry := ⟨((-1110,-270,-495),(234,-1215,138),(-513,30,1134)),0,3,66⟩
/-- Rotation entry 3777 in the panel certificates modulo 83. -/
def e83_3777 : Entry := ⟨((-558,1050,369),(81,450,-1158),(1110,495,270)),0,3,84⟩
/-- Rotation entry 3778 in the panel certificates modulo 83. -/
def e83_3778 : Entry := ⟨((-1050,450,-495),(-369,-1158,-270),(-558,-81,1110)),0,4,10⟩
/-- Rotation entry 3779 in the panel certificates modulo 83. -/
def e83_3779 : Entry := ⟨((-225,1050,630),(-126,-657,1050),(1218,126,225)),0,4,12⟩
/-- Rotation entry 3780 in the panel certificates modulo 83. -/
def e83_3780 : Entry := ⟨((-975,450,630),(-18,-1026,705),(-774,-543,-810)),0,4,23⟩
/-- Rotation entry 3781 in the panel certificates modulo 83. -/
def e83_3781 : Entry := ⟨((-591,-1062,270),(738,-159,990),(-810,630,705)),0,4,46⟩
/-- Rotation entry 3782 in the panel certificates modulo 83. -/
def e83_3782 : Entry := ⟨((543,1026,-450),(-774,-18,-975),(-810,705,630)),0,4,49⟩
/-- Rotation entry 3783 in the panel certificates modulo 83. -/
def e83_3783 : Entry := ⟨((738,591,810),(-159,1062,-630),(-990,270,705)),0,4,61⟩
/-- Rotation entry 3784 in the panel certificates modulo 83. -/
def e83_3784 : Entry := ⟨((-558,369,1050),(81,-1158,450),(1110,270,495)),0,4,66⟩
/-- Rotation entry 3785 in the panel certificates modulo 83. -/
def e83_3785 : Entry := ⟨((-1089,402,-450),(198,-639,-1050),(570,990,-495)),0,4,70⟩
/-- Rotation entry 3786 in the panel certificates modulo 83. -/
def e83_3786 : Entry := ⟨((-630,450,-975),(-1050,-495,450),(-225,1050,630)),0,0,12⟩
/-- Rotation entry 3787 in the panel certificates modulo 83. -/
def e83_3787 : Entry := ⟨((-810,-705,630),(-30,-810,-945),(945,-630,510)),0,0,42⟩
/-- Rotation entry 3788 in the panel certificates modulo 83. -/
def e83_3788 : Entry := ⟨((-510,945,-630),(945,-30,-810),(-630,-810,-705)),0,0,54⟩
/-- Rotation entry 3789 in the panel certificates modulo 83. -/
def e83_3789 : Entry := ⟨((-270,495,-1110),(-705,-990,-270),(-990,570,495)),0,0,78⟩
/-- Rotation entry 3790 in the panel certificates modulo 83. -/
def e83_3790 : Entry := ⟨((-520,565,-980),(-1060,-620,205),(-395,920,740)),4,0,3⟩
/-- Rotation entry 3791 in the panel certificates modulo 83. -/
def e83_3791 : Entry := ⟨((220,395,1160),(1220,40,-245),(-115,1180,-380)),4,0,57⟩
/-- Rotation entry 3792 in the panel certificates modulo 83. -/
def e83_3792 : Entry := ⟨((-738,-810,-591),(-159,-630,1062),(-990,705,270)),0,3,70⟩
/-- Rotation entry 3793 in the panel certificates modulo 83. -/
def e83_3793 : Entry := ⟨((-499,-140,1132),(740,-980,205),(-868,-755,-476)),4,3,23⟩
/-- Rotation entry 3794 in the panel certificates modulo 83. -/
def e83_3794 : Entry := ⟨((61,1160,-448),(952,245,764),(-800,380,875)),4,3,38⟩
/-- Rotation entry 3795 in the panel certificates modulo 83. -/
def e83_3795 : Entry := ⟨((-499,1132,-140),(740,205,-980),(-868,-476,-755)),4,4,21⟩
/-- Rotation entry 3796 in the panel certificates modulo 83. -/
def e83_3796 : Entry := ⟨((-976,-632,445),(268,-949,-760),(725,-500,880)),4,4,38⟩
/-- Rotation entry 3797 in the panel certificates modulo 83. -/
def e83_3797 : Entry := ⟨((166,-913,830),(415,830,830),(-1162,166,415)),4,4,0⟩
/-- Rotation entry 3798 in the panel certificates modulo 83. -/
def e83_3798 : Entry := ⟨((-996,0,-747),(747,0,-996),(0,-1245,0)),0,3,0⟩
/-- Rotation entry 3799 in the panel certificates modulo 83. -/
def e83_3799 : Entry := ⟨((-990,705,270),(495,270,1110),(570,990,-495)),0,0,70⟩
/-- Rotation entry 3800 in the panel certificates modulo 83. -/
def e83_3800 : Entry := ⟨((-725,500,-880),(800,-380,-875),(620,1075,100)),4,0,38⟩
/-- Rotation entry 3801 in the panel certificates modulo 83. -/
def e83_3801 : Entry := ⟨((-725,-880,500),(800,-875,-380),(620,100,1075)),4,0,58⟩
/-- Rotation entry 3802 in the panel certificates modulo 83. -/
def e83_3802 : Entry := ⟨((-1160,245,380),(220,1220,-115),(-395,-40,-1180)),4,0,66⟩
/-- Rotation entry 3803 in the panel certificates modulo 83. -/
def e83_3803 : Entry := ⟨((-450,-1050,495),(81,-558,-1110),(-1158,369,-270)),0,4,21⟩
/-- Rotation entry 3804 in the panel certificates modulo 83. -/
def e83_3804 : Entry := ⟨((-1050,-495,450),(-630,450,-975),(225,-1050,-630)),0,0,12⟩
/-- Rotation entry 3805 in the panel certificates modulo 83. -/
def e83_3805 : Entry := ⟨((-450,495,-1050),(81,-1110,-558),(-1158,-270,369)),0,3,23⟩
/-- Rotation entry 3806 in the panel certificates modulo 83. -/
def e83_3806 : Entry := ⟨((166,830,-913),(-415,-830,-830),(-1162,415,166)),4,3,0⟩
/-- Rotation entry 3807 in the panel certificates modulo 83. -/
def e83_3807 : Entry := ⟨((-1050,450,-495),(-630,-975,450),(225,-630,-1050)),0,0,10⟩
/-- Rotation entry 3808 in the panel certificates modulo 83. -/
def e83_3808 : Entry := ⟨((320,1180,235),(1195,-340,80),(140,205,-1220)),4,0,59⟩
/-- Rotation entry 3809 in the panel certificates modulo 83. -/
def e83_3809 : Entry := ⟨((-320,-520,1085),(605,-1040,-320),(-1040,-445,-520)),4,0,80⟩
/-- Rotation entry 3810 in the panel certificates modulo 83. -/
def e83_3810 : Entry := ⟨((-140,1220,-205),(973,236,740),(764,-77,-980)),4,4,39⟩
/-- Rotation entry 3811 in the panel certificates modulo 83. -/
def e83_3811 : Entry := ⟨((166,-913,830),(-415,-830,-830),(-1162,166,415)),4,4,0⟩
/-- Rotation entry 3812 in the panel certificates modulo 83. -/
def e83_3812 : Entry := ⟨((270,-270,1185),(30,1215,270),(-1215,-30,270)),0,0,33⟩
/-- Rotation entry 3813 in the panel certificates modulo 83. -/
def e83_3813 : Entry := ⟨((320,235,1180),(1195,80,-340),(140,-1220,205)),4,0,39⟩
/-- Rotation entry 3814 in the panel certificates modulo 83. -/
def e83_3814 : Entry := ⟨((-320,1085,-520),(605,-320,-1040),(-1040,-520,-445)),4,0,74⟩
/-- Rotation entry 3815 in the panel certificates modulo 83. -/
def e83_3815 : Entry := ⟨((-495,-570,990),(270,990,705),(-1110,495,-270)),0,0,62⟩
/-- Rotation entry 3816 in the panel certificates modulo 83. -/
def e83_3816 : Entry := ⟨((-80,-235,1220),(340,-1180,-205),(-1195,-320,-140)),4,0,6⟩
/-- Rotation entry 3817 in the panel certificates modulo 83. -/
def e83_3817 : Entry := ⟨((270,30,1215),(786,945,-198),(-927,810,186)),0,3,2⟩
/-- Rotation entry 3818 in the panel certificates modulo 83. -/
def e83_3818 : Entry := ⟨((-225,630,1050),(-126,1050,-657),(-1218,-225,-126)),0,3,10⟩
/-- Rotation entry 3819 in the panel certificates modulo 83. -/
def e83_3819 : Entry := ⟨((-810,630,705),(-774,-975,-18),(543,-450,1026)),0,3,46⟩
/-- Rotation entry 3820 in the panel certificates modulo 83. -/
def e83_3820 : Entry := ⟨((-1185,-270,270),(-54,-753,-990),(378,-954,705)),0,4,2⟩
/-- Rotation entry 3821 in the panel certificates modulo 83. -/
def e83_3821 : Entry := ⟨((369,1158,270),(-558,-81,1110),(-1050,450,-495)),0,4,10⟩
/-- Rotation entry 3822 in the panel certificates modulo 83. -/
def e83_3822 : Entry := ⟨((-639,-198,1050),(-402,-1089,-450),(990,-570,495)),0,4,80⟩
/-- Rotation entry 3823 in the panel certificates modulo 83. -/
def e83_3823 : Entry := ⟨((30,270,1215),(-270,-1185,270),(1215,-270,30)),0,0,30⟩
/-- Rotation entry 3824 in the panel certificates modulo 83. -/
def e83_3824 : Entry := ⟨((-80,1220,-235),(340,-205,-1180),(-1195,-140,-320)),4,0,9⟩
/-- Rotation entry 3825 in the panel certificates modulo 83. -/
def e83_3825 : Entry := ⟨((-1185,270,-270),(-54,-990,-753),(378,705,-954)),0,3,3⟩
/-- Rotation entry 3826 in the panel certificates modulo 83. -/
def e83_3826 : Entry := ⟨((369,270,1158),(-558,1110,-81),(-1050,-495,450)),0,3,12⟩
/-- Rotation entry 3827 in the panel certificates modulo 83. -/
def e83_3827 : Entry := ⟨((-639,1050,-198),(-402,-450,-1089),(990,495,-570)),0,3,74⟩
/-- Rotation entry 3828 in the panel certificates modulo 83. -/
def e83_3828 : Entry := ⟨((270,1215,30),(786,-198,945),(-927,186,810)),0,4,3⟩
/-- Rotation entry 3829 in the panel certificates modulo 83. -/
def e83_3829 : Entry := ⟨((-810,705,630),(-774,-18,-975),(543,1026,-450)),0,4,49⟩
/-- Rotation entry 3830 in the panel certificates modulo 83. -/
def e83_3830 : Entry := ⟨((-369,-558,1050),(1158,81,450),(270,-1110,-495)),0,4,74⟩
/-- Rotation entry 3831 in the panel certificates modulo 83. -/
def e83_3831 : Entry := ⟨((-830,166,913),(-415,-1162,-166),(830,-415,830)),1,5,0⟩
/-- Rotation entry 3832 in the panel certificates modulo 83. -/
def e83_3832 : Entry := ⟨((-830,913,166),(-415,-166,-1162),(830,830,-415)),1,6,0⟩
/-- Rotation entry 3833 in the panel certificates modulo 83. -/
def e83_3833 : Entry := ⟨((-415,1162,166),(830,415,-830),(-830,-166,-913)),4,5,0⟩
/-- Rotation entry 3834 in the panel certificates modulo 83. -/
def e83_3834 : Entry := ⟨((-415,166,1162),(830,-830,415),(-830,-913,-166)),4,6,0⟩
/-- Rotation entry 3835 in the panel certificates modulo 83. -/
def e83_3835 : Entry := ⟨((30,1215,270),(270,-270,1185),(1215,30,-270)),0,0,33⟩
/-- Rotation entry 3836 in the panel certificates modulo 83. -/
def e83_3836 : Entry := ⟨((-270,990,705),(1110,495,-270),(-495,570,-990)),0,0,67⟩
/-- Rotation entry 3837 in the panel certificates modulo 83. -/
def e83_3837 : Entry := ⟨((-445,880,760),(80,835,-920),(1160,280,355)),4,0,25⟩
/-- Rotation entry 3838 in the panel certificates modulo 83. -/
def e83_3838 : Entry := ⟨((-462,666,945),(-225,-1050,630),(-1134,-63,-510)),0,4,6⟩
/-- Rotation entry 3839 in the panel certificates modulo 83. -/
def e83_3839 : Entry := ⟨((-975,-450,-630),(738,-234,-975),(-234,1137,-450)),0,4,26⟩
/-- Rotation entry 3840 in the panel certificates modulo 83. -/
def e83_3840 : Entry := ⟨((-186,198,-1215),(-810,-945,-30),(-927,786,270)),0,4,39⟩
/-- Rotation entry 3841 in the panel certificates modulo 83. -/
def e83_3841 : Entry := ⟨((-1205,140,-280),(308,331,-1160),(56,1192,355)),4,4,61⟩
/-- Rotation entry 3842 in the panel certificates modulo 83. -/
def e83_3842 : Entry := ⟨((-630,1050,225),(-450,-495,1050),(975,450,630)),0,0,26⟩
/-- Rotation entry 3843 in the panel certificates modulo 83. -/
def e83_3843 : Entry := ⟨((30,270,-1215),(-270,-1185,-270),(-1215,270,30)),0,0,29⟩
/-- Rotation entry 3844 in the panel certificates modulo 83. -/
def e83_3844 : Entry := ⟨((-705,630,-810),(810,945,30),(630,-510,-945)),0,0,39⟩
/-- Rotation entry 3845 in the panel certificates modulo 83. -/
def e83_3845 : Entry := ⟨((-945,810,30),(-510,-630,945),(630,705,810)),0,0,41⟩
/-- Rotation entry 3846 in the panel certificates modulo 83. -/
def e83_3846 : Entry := ⟨((-30,810,945),(810,-705,630),(945,630,-510)),0,0,47⟩
/-- Rotation entry 3847 in the panel certificates modulo 83. -/
def e83_3847 : Entry := ⟨((-705,270,-990),(990,495,-570),(270,-1110,-495)),0,0,74⟩
/-- Rotation entry 3848 in the panel certificates modulo 83. -/
def e83_3848 : Entry := ⟨((-1060,205,-620),(-520,-980,565),(395,-740,-920)),4,0,2⟩
/-- Rotation entry 3849 in the panel certificates modulo 83. -/
def e83_3849 : Entry := ⟨((-1195,-320,-140),(80,235,-1220),(340,-1180,-205)),4,0,6⟩
/-- Rotation entry 3850 in the panel certificates modulo 83. -/
def e83_3850 : Entry := ⟨((-980,-565,-520),(740,-920,-395),(205,620,-1060)),4,0,31⟩
/-- Rotation entry 3851 in the panel certificates modulo 83. -/
def e83_3851 : Entry := ⟨((-760,355,-920),(-445,-1160,-80),(880,-280,-835)),4,0,55⟩
/-- Rotation entry 3852 in the panel certificates modulo 83. -/
def e83_3852 : Entry := ⟨((-942,81,-810),(-81,-1242,-30),(810,-30,-945)),0,4,58⟩
/-- Rotation entry 3853 in the panel certificates modulo 83. -/
def e83_3853 : Entry := ⟨((-954,-753,270),(705,-990,-270),(-378,54,-1185)),0,4,75⟩
/-- Rotation entry 3854 in the panel certificates modulo 83. -/
def e83_3854 : Entry := ⟨((-990,570,-495),(-402,-1089,-450),(639,198,-1050)),0,4,80⟩
/-- Rotation entry 3855 in the panel certificates modulo 83. -/
def e83_3855 : Entry := ⟨((-830,415,-830),(-166,-1162,-415),(-913,-166,830)),1,4,0⟩
/-- Rotation entry 3856 in the panel certificates modulo 83. -/
def e83_3856 : Entry := ⟨((-1162,166,-415),(166,-913,-830),(-415,-830,830)),3,4,0⟩
/-- Rotation entry 3857 in the panel certificates modulo 83. -/
def e83_3857 : Entry := ⟨((630,975,-450),(225,-630,-1050),(-1050,450,-495)),0,0,10⟩
/-- Rotation entry 3858 in the panel certificates modulo 83. -/
def e83_3858 : Entry := ⟨((-1050,-630,-225),(450,-975,630),(-495,450,1050)),0,0,15⟩
/-- Rotation entry 3859 in the panel certificates modulo 83. -/
def e83_3859 : Entry := ⟨((-450,630,975),(495,1050,-450),(-1050,225,-630)),0,0,19⟩
/-- Rotation entry 3860 in the panel certificates modulo 83. -/
def e83_3860 : Entry := ⟨((-630,705,810),(-945,-810,-30),(510,-630,945)),0,0,48⟩
/-- Rotation entry 3861 in the panel certificates modulo 83. -/
def e83_3861 : Entry := ⟨((270,495,-1110),(-990,-570,-495),(-705,990,270)),0,0,75⟩
/-- Rotation entry 3862 in the panel certificates modulo 83. -/
def e83_3862 : Entry := ⟨((-990,-495,-570),(-705,270,990),(-270,1110,-495)),0,0,77⟩
/-- Rotation entry 3863 in the panel certificates modulo 83. -/
def e83_3863 : Entry := ⟨((30,270,1215),(270,1185,-270),(1215,-270,30)),0,0,30⟩
/-- Rotation entry 3864 in the panel certificates modulo 83. -/
def e83_3864 : Entry := ⟨((-945,-810,30),(510,-630,-945),(630,-705,810)),0,0,50⟩
/-- Rotation entry 3865 in the panel certificates modulo 83. -/
def e83_3865 : Entry := ⟨((-445,760,880),(80,-920,835),(1160,355,280)),4,0,22⟩
/-- Rotation entry 3866 in the panel certificates modulo 83. -/
def e83_3866 : Entry := ⟨((-462,945,666),(-225,630,-1050),(-1134,-510,-63)),0,3,9⟩
/-- Rotation entry 3867 in the panel certificates modulo 83. -/
def e83_3867 : Entry := ⟨((-975,-630,-450),(738,-975,-234),(-234,-450,1137)),0,3,28⟩
/-- Rotation entry 3868 in the panel certificates modulo 83. -/
def e83_3868 : Entry := ⟨((-810,705,630),(738,990,-159),(-591,270,-1062)),0,3,49⟩
/-- Rotation entry 3869 in the panel certificates modulo 83. -/
def e83_3869 : Entry := ⟨((-1205,-280,140),(308,-1160,331),(56,355,1192)),4,3,70⟩
/-- Rotation entry 3870 in the panel certificates modulo 83. -/
def e83_3870 : Entry := ⟨((-270,-1185,270),(30,270,1215),(-1215,270,-30)),0,0,30⟩
/-- Rotation entry 3871 in the panel certificates modulo 83. -/
def e83_3871 : Entry := ⟨((-945,-510,-630),(810,-630,-705),(-30,-945,810)),0,0,46⟩
/-- Rotation entry 3872 in the panel certificates modulo 83. -/
def e83_3872 : Entry := ⟨((-630,-945,-510),(705,-810,630),(-810,30,945)),0,0,58⟩
/-- Rotation entry 3873 in the panel certificates modulo 83. -/
def e83_3873 : Entry := ⟨((-495,-990,570),(-270,705,990),(-1110,270,-495)),0,0,82⟩
/-- Rotation entry 3874 in the panel certificates modulo 83. -/
def e83_3874 : Entry := ⟨((-1060,-620,205),(-520,565,-980),(395,-920,-740)),4,0,3⟩
/-- Rotation entry 3875 in the panel certificates modulo 83. -/
def e83_3875 : Entry := ⟨((-1195,-140,-320),(80,-1220,235),(340,-205,-1180)),4,0,9⟩
/-- Rotation entry 3876 in the panel certificates modulo 83. -/
def e83_3876 : Entry := ⟨((-760,-920,355),(-445,-80,-1160),(880,-835,-280)),4,0,45⟩
/-- Rotation entry 3877 in the panel certificates modulo 83. -/
def e83_3877 : Entry := ⟨((-1160,-220,395),(-245,1220,-40),(-380,-115,-1180)),4,0,49⟩
/-- Rotation entry 3878 in the panel certificates modulo 83. -/
def e83_3878 : Entry := ⟨((-942,-810,81),(-81,-30,-1242),(810,-945,-30)),0,3,38⟩
/-- Rotation entry 3879 in the panel certificates modulo 83. -/
def e83_3879 : Entry := ⟨((-990,-495,570),(-402,-450,-1089),(639,-1050,198)),0,3,74⟩
/-- Rotation entry 3880 in the panel certificates modulo 83. -/
def e83_3880 : Entry := ⟨((-954,270,-753),(705,-270,-990),(-378,-1185,54)),0,3,77⟩
/-- Rotation entry 3881 in the panel certificates modulo 83. -/
def e83_3881 : Entry := ⟨((-880,-35,880),(640,-880,605),(605,880,640)),4,0,30⟩
/-- Rotation entry 3882 in the panel certificates modulo 83. -/
def e83_3882 : Entry := ⟨((-1050,450,495),(225,-630,1050),(630,975,450)),0,0,9⟩
/-- Rotation entry 3883 in the panel certificates modulo 83. -/
def e83_3883 : Entry := ⟨((-1162,-415,166),(166,-830,-913),(-415,830,-830)),2,3,0⟩
/-- Rotation entry 3884 in the panel certificates modulo 83. -/
def e83_3884 : Entry := ⟨((270,-30,1215),(270,1215,-30),(-1185,270,270)),0,0,4⟩
/-- Rotation entry 3885 in the panel certificates modulo 83. -/
def e83_3885 : Entry := ⟨((225,-1050,630),(1050,495,450),(-630,450,975)),0,0,11⟩
/-- Rotation entry 3886 in the panel certificates modulo 83. -/
def e83_3886 : Entry := ⟨((630,-810,705),(510,945,630),(-945,-30,810)),0,0,45⟩
/-- Rotation entry 3887 in the panel certificates modulo 83. -/
def e83_3887 : Entry := ⟨((520,-565,980),(395,-920,-740),(-1060,-620,205)),4,0,3⟩
/-- Rotation entry 3888 in the panel certificates modulo 83. -/
def e83_3888 : Entry := ⟨((-1134,-495,-138),(513,-1110,-234),(30,270,-1215)),0,3,29⟩
/-- Rotation entry 3889 in the panel certificates modulo 83. -/
def e83_3889 : Entry := ⟨((-913,-830,166),(830,-830,415),(-166,415,1162)),4,2,0⟩
/-- Rotation entry 3890 in the panel certificates modulo 83. -/
def e83_3890 : Entry := ⟨((-1050,-450,495),(630,-975,450),(225,630,1050)),0,0,7⟩
/-- Rotation entry 3891 in the panel certificates modulo 83. -/
def e83_3891 : Entry := ⟨((-495,-1050,-450),(1050,-225,-630),(450,-630,975)),0,0,20⟩
/-- Rotation entry 3892 in the panel certificates modulo 83. -/
def e83_3892 : Entry := ⟨((-810,30,-945),(705,-810,-630),(-630,-945,510)),0,0,40⟩
/-- Rotation entry 3893 in the panel certificates modulo 83. -/
def e83_3893 : Entry := ⟨((-990,-270,-705),(570,495,-990),(495,-1110,-270)),0,0,68⟩
/-- Rotation entry 3894 in the panel certificates modulo 83. -/
def e83_3894 : Entry := ⟨((-990,-570,-495),(270,495,-1110),(705,-990,-270)),0,0,75⟩
/-- Rotation entry 3895 in the panel certificates modulo 83. -/
def e83_3895 : Entry := ⟨((-700,245,-1000),(755,-700,-700),(-700,-1000,245)),1,0,1⟩
/-- Rotation entry 3896 in the panel certificates modulo 83. -/
def e83_3896 : Entry := ⟨((-520,-565,980),(395,920,740),(-1060,620,-205)),1,0,2⟩
/-- Rotation entry 3897 in the panel certificates modulo 83. -/
def e83_3897 : Entry := ⟨((-520,980,-565),(395,740,920),(-1060,-205,620)),1,0,3⟩
/-- Rotation entry 3898 in the panel certificates modulo 83. -/
def e83_3898 : Entry := ⟨((-920,-80,835),(355,-1160,280),(760,445,880)),1,0,10⟩
/-- Rotation entry 3899 in the panel certificates modulo 83. -/
def e83_3899 : Entry := ⟨((-835,-280,-880),(80,1160,-445),(920,-355,-760)),1,0,47⟩
/-- Rotation entry 3900 in the panel certificates modulo 83. -/
def e83_3900 : Entry := ⟨((-835,-880,-280),(80,-445,1160),(920,-760,-355)),1,0,53⟩
/-- Rotation entry 3901 in the panel certificates modulo 83. -/
def e83_3901 : Entry := ⟨((-320,-605,-1040),(1085,320,-520),(-520,1040,-445)),1,0,66⟩
/-- Rotation entry 3902 in the panel certificates modulo 83. -/
def e83_3902 : Entry := ⟨((-980,-755,-140),(-280,140,1205),(-715,980,-280)),1,0,76⟩
/-- Rotation entry 3903 in the panel certificates modulo 83. -/
def e83_3903 : Entry := ⟨((-980,-140,-755),(-280,1205,140),(-715,-280,980)),1,0,78⟩
/-- Rotation entry 3904 in the panel certificates modulo 83. -/
def e83_3904 : Entry := ⟨((-395,1180,40),(220,115,-1220),(-1160,-380,-245)),1,0,81⟩
/-- Rotation entry 3905 in the panel certificates modulo 83. -/
def e83_3905 : Entry := ⟨((-320,-1040,-605),(1085,-520,320),(-520,-445,1040)),1,0,84⟩
/-- Rotation entry 3906 in the panel certificates modulo 83. -/
def e83_3906 : Entry := ⟨((-1185,270,270),(-54,753,-990),(-378,-954,-705)),0,1,4⟩
/-- Rotation entry 3907 in the panel certificates modulo 83. -/
def e83_3907 : Entry := ⟨((-369,1158,-270),(-558,81,1110),(-1050,-450,-495)),0,1,8⟩
/-- Rotation entry 3908 in the panel certificates modulo 83. -/
def e83_3908 : Entry := ⟨((-462,-666,-945),(1134,-63,-510),(225,-1050,630)),0,1,11⟩
/-- Rotation entry 3909 in the panel certificates modulo 83. -/
def e83_3909 : Entry := ⟨((-975,450,630),(234,1137,-450),(-738,-234,-975)),0,1,23⟩
/-- Rotation entry 3910 in the panel certificates modulo 83. -/
def e83_3910 : Entry := ⟨((-186,927,810),(-198,786,-945),(-1215,-270,30)),0,1,35⟩
/-- Rotation entry 3911 in the panel certificates modulo 83. -/
def e83_3911 : Entry := ⟨((-159,738,-990),(630,-810,-705),(-1062,-591,-270)),0,1,51⟩
/-- Rotation entry 3912 in the panel certificates modulo 83. -/
def e83_3912 : Entry := ⟨((-945,-510,630),(-462,1134,225),(-666,-63,-1050)),0,1,52⟩
/-- Rotation entry 3913 in the panel certificates modulo 83. -/
def e83_3913 : Entry := ⟨((-462,-945,-666),(1134,-510,-63),(225,630,-1050)),0,2,8⟩
/-- Rotation entry 3914 in the panel certificates modulo 83. -/
def e83_3914 : Entry := ⟨((-369,-270,1158),(-558,1110,81),(-1050,-495,-450)),0,2,11⟩
/-- Rotation entry 3915 in the panel certificates modulo 83. -/
def e83_3915 : Entry := ⟨((-975,630,450),(234,-450,1137),(-738,-975,-234)),0,2,21⟩
/-- Rotation entry 3916 in the panel certificates modulo 83. -/
def e83_3916 : Entry := ⟨((-198,-945,786),(-186,810,927),(-1215,30,-270)),0,2,32⟩
/-- Rotation entry 3917 in the panel certificates modulo 83. -/
def e83_3917 : Entry := ⟨((-945,630,-510),(-462,225,1134),(-666,-1050,-63)),0,2,42⟩
/-- Rotation entry 3918 in the panel certificates modulo 83. -/
def e83_3918 : Entry := ⟨((-159,-990,738),(630,-705,-810),(-1062,-270,-591)),0,2,48⟩
/-- Rotation entry 3919 in the panel certificates modulo 83. -/
def e83_3919 : Entry := ⟨((-810,630,-705),(543,-450,-1026),(-774,-975,18)),0,2,52⟩
/-- Rotation entry 3920 in the panel certificates modulo 83. -/
def e83_3920 : Entry := ⟨((-495,270,-1110),(-138,-1215,-234),(-1134,30,513)),0,2,65⟩
/-- Rotation entry 3921 in the panel certificates modulo 83. -/
def e83_3921 : Entry := ⟨((-198,1050,-639),(570,-495,-990),(-1089,-450,-402)),0,2,72⟩
/-- Rotation entry 3922 in the panel certificates modulo 83. -/
def e83_3922 : Entry := ⟨((-560,1045,-380),(-608,-644,-875),(-931,-208,800)),1,1,21⟩
/-- Rotation entry 3923 in the panel certificates modulo 83. -/
def e83_3923 : Entry := ⟨((-640,605,-880),(341,1088,500),(-1012,-16,725)),1,1,32⟩
/-- Rotation entry 3924 in the panel certificates modulo 83. -/
def e83_3924 : Entry := ⟨((-560,-380,1045),(608,875,644),(-931,800,-208)),1,2,23⟩
/-- Rotation entry 3925 in the panel certificates modulo 83. -/
def e83_3925 : Entry := ⟨((-640,-880,605),(341,500,1088),(-1012,725,-16)),1,2,35⟩
/-- Rotation entry 3926 in the panel certificates modulo 83. -/
def e83_3926 : Entry := ⟨((415,-830,-830),(830,-415,830),(-830,-830,415)),1,0,0⟩
/-- Rotation entry 3927 in the panel certificates modulo 83. -/
def e83_3927 : Entry := ⟨((-830,-415,830),(-830,830,-415),(-415,-830,-830)),4,0,0⟩
/-- Rotation entry 3928 in the panel certificates modulo 83. -/
def e83_3928 : Entry := ⟨((-270,-30,-1215),(1185,270,-270),(270,-1215,-30)),0,0,2⟩
/-- Rotation entry 3929 in the panel certificates modulo 83. -/
def e83_3929 : Entry := ⟨((30,-270,-1215),(1215,270,-30),(-270,1185,-270)),0,0,35⟩
/-- Rotation entry 3930 in the panel certificates modulo 83. -/
def e83_3930 : Entry := ⟨((-30,-810,-945),(-810,-705,630),(-945,630,-510)),0,0,42⟩
/-- Rotation entry 3931 in the panel certificates modulo 83. -/
def e83_3931 : Entry := ⟨((-945,-810,-30),(-630,705,810),(-510,630,-945)),0,0,48⟩
/-- Rotation entry 3932 in the panel certificates modulo 83. -/
def e83_3932 : Entry := ⟨((-270,705,-990),(495,990,570),(1110,-270,-495)),0,0,63⟩
/-- Rotation entry 3933 in the panel certificates modulo 83. -/
def e83_3933 : Entry := ⟨((35,-880,-880),(-880,-640,605),(-880,605,-640)),1,0,4⟩
/-- Rotation entry 3934 in the panel certificates modulo 83. -/
def e83_3934 : Entry := ⟨((80,-1195,-340),(235,-320,1180),(-1220,-140,205)),1,0,55⟩
/-- Rotation entry 3935 in the panel certificates modulo 83. -/
def e83_3935 : Entry := ⟨((-800,-725,-620),(-380,-500,1075),(875,-880,-100)),1,0,72⟩
/-- Rotation entry 3936 in the panel certificates modulo 83. -/
def e83_3936 : Entry := ⟨((-270,-270,-1185),(-954,-705,378),(-753,990,-54)),0,2,31⟩
/-- Rotation entry 3937 in the panel certificates modulo 83. -/
def e83_3937 : Entry := ⟨((-560,1045,-380),(608,644,875),(-931,-208,800)),1,1,21⟩
/-- Rotation entry 3938 in the panel certificates modulo 83. -/
def e83_3938 : Entry := ⟨((-270,-1215,-30),(1185,-270,270),(270,-30,-1215)),0,0,3⟩
/-- Rotation entry 3939 in the panel certificates modulo 83. -/
def e83_3939 : Entry := ⟨((495,-570,-990),(270,-990,705),(-1110,-495,-270)),0,0,84⟩
/-- Rotation entry 3940 in the panel certificates modulo 83. -/
def e83_3940 : Entry := ⟨((-500,880,-725),(-1075,-100,620),(-380,-875,-800)),1,0,51⟩
/-- Rotation entry 3941 in the panel certificates modulo 83. -/
def e83_3941 : Entry := ⟨((-800,-620,-725),(-380,1075,-500),(875,-100,-880)),1,0,65⟩
/-- Rotation entry 3942 in the panel certificates modulo 83. -/
def e83_3942 : Entry := ⟨((-639,-402,990),(1050,-450,495),(-198,-1089,-570)),0,1,10⟩
/-- Rotation entry 3943 in the panel certificates modulo 83. -/
def e83_3943 : Entry := ⟨((-1215,30,-270),(-138,-1134,495),(-234,513,1110)),0,1,32⟩
/-- Rotation entry 3944 in the panel certificates modulo 83. -/
def e83_3944 : Entry := ⟨((-639,990,-402),(1050,495,-450),(-198,-570,-1089)),0,2,12⟩
/-- Rotation entry 3945 in the panel certificates modulo 83. -/
def e83_3945 : Entry := ⟨((-608,-875,-644),(-560,-380,1045),(931,-800,208)),1,2,23⟩
/-- Rotation entry 3946 in the panel certificates modulo 83. -/
def e83_3946 : Entry := ⟨((30,-1215,-270),(1215,-30,270),(-270,-270,1185)),0,0,32⟩
/-- Rotation entry 3947 in the panel certificates modulo 83. -/
def e83_3947 : Entry := ⟨((80,-340,-1195),(235,1180,-320),(-1220,205,-140)),1,0,45⟩
/-- Rotation entry 3948 in the panel certificates modulo 83. -/
def e83_3948 : Entry := ⟨((0,-1245,0),(1245,0,0),(0,0,1245)),0,0,0⟩
/-- Rotation entry 3949 in the panel certificates modulo 83. -/
def e83_3949 : Entry := ⟨((-270,-1110,495),(-990,495,570),(-705,-270,-990)),0,0,76⟩
/-- Rotation entry 3950 in the panel certificates modulo 83. -/
def e83_3950 : Entry := ⟨((-500,-725,880),(-1075,620,-100),(-380,-800,-875)),1,0,48⟩
/-- Rotation entry 3951 in the panel certificates modulo 83. -/
def e83_3951 : Entry := ⟨((-198,786,-945),(-186,927,810),(-1215,-270,30)),0,1,35⟩
/-- Rotation entry 3952 in the panel certificates modulo 83. -/
def e83_3952 : Entry := ⟨((-1215,-270,30),(-138,495,-1134),(-234,1110,513)),0,2,35⟩
/-- Rotation entry 3953 in the panel certificates modulo 83. -/
def e83_3953 : Entry := ⟨((0,0,-1245),(-996,-747,0),(-747,996,0)),0,4,0⟩
/-- Rotation entry 3954 in the panel certificates modulo 83. -/
def e83_3954 : Entry := ⟨((0,996,747),(0,-747,996),(1245,0,0)),0,6,0⟩
/-- Rotation entry 3955 in the panel certificates modulo 83. -/
def e83_3955 : Entry := ⟨((-415,830,830),(1162,166,415),(166,913,-830)),1,1,0⟩
/-- Rotation entry 3956 in the panel certificates modulo 83. -/
def e83_3956 : Entry := ⟨((-450,-495,-1050),(-975,-450,630),(-630,1050,-225)),0,0,25⟩
/-- Rotation entry 3957 in the panel certificates modulo 83. -/
def e83_3957 : Entry := ⟨((-620,565,-920),(1060,520,-395),(205,-980,-740)),1,0,6⟩
/-- Rotation entry 3958 in the panel certificates modulo 83. -/
def e83_3958 : Entry := ⟨((-235,1220,80),(1180,205,340),(320,140,-1195)),1,0,18⟩
/-- Rotation entry 3959 in the panel certificates modulo 83. -/
def e83_3959 : Entry := ⟨((80,1160,-445),(-835,-280,-880),(-920,355,760)),1,0,47⟩
/-- Rotation entry 3960 in the panel certificates modulo 83. -/
def e83_3960 : Entry := ⟨((-920,760,355),(-835,-880,-280),(80,-445,1160)),1,0,53⟩
/-- Rotation entry 3961 in the panel certificates modulo 83. -/
def e83_3961 : Entry := ⟨((-320,1180,235),(1195,340,-80),(-140,205,-1220)),1,0,58⟩
/-- Rotation entry 3962 in the panel certificates modulo 83. -/
def e83_3962 : Entry := ⟨((-800,-875,-380),(-620,100,1075),(-725,880,-500)),1,0,59⟩
/-- Rotation entry 3963 in the panel certificates modulo 83. -/
def e83_3963 : Entry := ⟨((-1075,380,500),(620,800,725),(-100,875,-880)),1,0,80⟩
/-- Rotation entry 3964 in the panel certificates modulo 83. -/
def e83_3964 : Entry := ⟨((-395,1180,40),(220,115,-1220),(1160,380,245)),1,0,81⟩
/-- Rotation entry 3965 in the panel certificates modulo 83. -/
def e83_3965 : Entry := ⟨((-220,1045,640),(1165,380,-220),(-380,560,-1045)),4,0,18⟩
/-- Rotation entry 3966 in the panel certificates modulo 83. -/
def e83_3966 : Entry := ⟨((-220,640,1045),(380,1045,-560),(-1165,220,-380)),4,0,20⟩
/-- Rotation entry 3967 in the panel certificates modulo 83. -/
def e83_3967 : Entry := ⟨((-920,-355,-760),(835,-280,-880),(-80,1160,-445)),4,0,42⟩
/-- Rotation entry 3968 in the panel certificates modulo 83. -/
def e83_3968 : Entry := ⟨((-100,1075,-620),(880,500,725),(-875,380,800)),4,0,53⟩
/-- Rotation entry 3969 in the panel certificates modulo 83. -/
def e83_3969 : Entry := ⟨((140,205,-1220),(320,1180,235),(-1195,340,-80)),4,0,59⟩
/-- Rotation entry 3970 in the panel certificates modulo 83. -/
def e83_3970 : Entry := ⟨((-395,-40,-1180),(1160,-245,-380),(220,1220,-115)),4,0,66⟩
/-- Rotation entry 3971 in the panel certificates modulo 83. -/
def e83_3971 : Entry := ⟨((-520,445,-1040),(320,-1040,-605),(1085,520,-320)),4,0,81⟩
/-- Rotation entry 3972 in the panel certificates modulo 83. -/
def e83_3972 : Entry := ⟨((-810,-543,774),(-630,-450,-975),(-705,1026,-18)),0,6,6⟩
/-- Rotation entry 3973 in the panel certificates modulo 83. -/
def e83_3973 : Entry := ⟨((495,1050,450),(570,198,-1089),(-990,639,-402)),0,6,20⟩
/-- Rotation entry 3974 in the panel certificates modulo 83. -/
def e83_3974 : Entry := ⟨((-510,1134,63),(945,462,-666),(630,225,1050)),0,6,21⟩
/-- Rotation entry 3975 in the panel certificates modulo 83. -/
def e83_3975 : Entry := ⟨((-630,-1050,-225),(225,126,-1218),(-1050,657,-126)),0,6,23⟩
/-- Rotation entry 3976 in the panel certificates modulo 83. -/
def e83_3976 : Entry := ⟨((-30,1215,-270),(810,-186,-927),(-945,-198,-786)),0,6,31⟩
/-- Rotation entry 3977 in the panel certificates modulo 83. -/
def e83_3977 : Entry := ⟨((-270,927,-786),(1215,186,-198),(30,810,945)),0,6,42⟩
/-- Rotation entry 3978 in the panel certificates modulo 83. -/
def e83_3978 : Entry := ⟨((-1215,186,-198),(-270,-927,786),(-30,810,945)),0,6,47⟩
/-- Rotation entry 3979 in the panel certificates modulo 83. -/
def e83_3979 : Entry := ⟨((-1050,639,198),(495,990,-570),(450,402,1089)),0,6,82⟩
/-- Rotation entry 3980 in the panel certificates modulo 83. -/
def e83_3980 : Entry := ⟨((-495,570,990),(1050,-198,639),(-450,-1089,402)),0,6,84⟩
/-- Rotation entry 3981 in the panel certificates modulo 83. -/
def e83_3981 : Entry := ⟨((-630,-1071,78),(945,-510,630),(-510,378,1071)),0,6,53⟩
/-- Rotation entry 3982 in the panel certificates modulo 83. -/
def e83_3982 : Entry := ⟨((-115,908,-844),(1180,340,205),(380,-781,-892)),1,6,20⟩
/-- Rotation entry 3983 in the panel certificates modulo 83. -/
def e83_3983 : Entry := ⟨((0,-747,996),(0,996,747),(-1245,0,0)),0,6,0⟩
/-- Rotation entry 3984 in the panel certificates modulo 83. -/
def e83_3984 : Entry := ⟨((-880,605,-640),(35,-880,-880),(880,640,-605)),1,0,4⟩
/-- Rotation entry 3985 in the panel certificates modulo 83. -/
def e83_3985 : Entry := ⟨((-380,1075,-500),(-800,-620,-725),(-875,100,880)),1,0,65⟩
/-- Rotation entry 3986 in the panel certificates modulo 83. -/
def e83_3986 : Entry := ⟨((-402,639,-990),(450,1050,495),(-1089,198,570)),0,1,22⟩
/-- Rotation entry 3987 in the panel certificates modulo 83. -/
def e83_3987 : Entry := ⟨((-198,1215,186),(945,30,810),(-786,-270,927)),0,2,51⟩
/-- Rotation entry 3988 in the panel certificates modulo 83. -/
def e83_3988 : Entry := ⟨((-1050,225,630),(-126,-1218,225),(657,126,1050)),0,1,20⟩
/-- Rotation entry 3989 in the panel certificates modulo 83. -/
def e83_3989 : Entry := ⟨((-543,1026,450),(-774,18,-975),(-810,-705,630)),0,1,42⟩
/-- Rotation entry 3990 in the panel certificates modulo 83. -/
def e83_3990 : Entry := ⟨((-198,186,1215),(945,810,30),(-786,927,-270)),0,1,48⟩
/-- Rotation entry 3991 in the panel certificates modulo 83. -/
def e83_3991 : Entry := ⟨((-415,830,830),(1162,415,166),(166,-830,913)),1,2,0⟩
/-- Rotation entry 3992 in the panel certificates modulo 83. -/
def e83_3992 : Entry := ⟨((-270,-30,1215),(1185,270,270),(-270,1215,-30)),0,0,1⟩
/-- Rotation entry 3993 in the panel certificates modulo 83. -/
def e83_3993 : Entry := ⟨((495,-450,1050),(-450,975,630),(-1050,-630,225)),0,0,16⟩
/-- Rotation entry 3994 in the panel certificates modulo 83. -/
def e83_3994 : Entry := ⟨((-270,-1110,-495),(990,-495,570),(-705,-270,990)),0,0,79⟩
/-- Rotation entry 3995 in the panel certificates modulo 83. -/
def e83_3995 : Entry := ⟨((-270,-990,705),(1110,-495,-270),(495,570,990)),0,0,81⟩
/-- Rotation entry 3996 in the panel certificates modulo 83. -/
def e83_3996 : Entry := ⟨((-620,-920,565),(1060,-395,520),(205,-740,-980)),1,0,9⟩
/-- Rotation entry 3997 in the panel certificates modulo 83. -/
def e83_3997 : Entry := ⟨((-620,1075,100),(725,500,-880),(-800,-380,-875)),1,0,39⟩
/-- Rotation entry 3998 in the panel certificates modulo 83. -/
def e83_3998 : Entry := ⟨((-395,40,1180),(220,-1220,115),(1160,245,380)),1,0,63⟩
/-- Rotation entry 3999 in the panel certificates modulo 83. -/
def e83_3999 : Entry := ⟨((-725,-800,-620),(880,-875,100),(-500,-380,1075)),1,0,67⟩
/-- Rotation entry 4000 in the panel certificates modulo 83. -/
def e83_4000 : Entry := ⟨((-220,-380,1165),(-640,1045,220),(-1045,-560,-380)),4,0,10⟩
/-- Rotation entry 4001 in the panel certificates modulo 83. -/
def e83_4001 : Entry := ⟨((-220,1045,640),(380,-560,1045),(-1165,-380,220)),4,0,18⟩
/-- Rotation entry 4002 in the panel certificates modulo 83. -/
def e83_4002 : Entry := ⟨((-220,640,1045),(1165,-220,380),(-380,-1045,560)),4,0,20⟩
/-- Rotation entry 4003 in the panel certificates modulo 83. -/
def e83_4003 : Entry := ⟨((140,-1220,205),(320,235,1180),(-1195,-80,340)),4,0,39⟩
/-- Rotation entry 4004 in the panel certificates modulo 83. -/
def e83_4004 : Entry := ⟨((-100,-620,1075),(880,725,500),(-875,800,380)),4,0,47⟩
/-- Rotation entry 4005 in the panel certificates modulo 83. -/
def e83_4005 : Entry := ⟨((-920,-760,-355),(835,-880,-280),(-80,-445,1160)),4,0,52⟩
/-- Rotation entry 4006 in the panel certificates modulo 83. -/
def e83_4006 : Entry := ⟨((-520,-1040,445),(320,-605,-1040),(1085,-320,520)),4,0,63⟩
/-- Rotation entry 4007 in the panel certificates modulo 83. -/
def e83_4007 : Entry := ⟨((-395,-1180,-40),(1160,-380,-245),(220,-115,1220)),4,0,84⟩
/-- Rotation entry 4008 in the panel certificates modulo 83. -/
def e83_4008 : Entry := ⟨((-630,-975,-450),(-810,774,-543),(-705,-18,1026)),0,5,9⟩
/-- Rotation entry 4009 in the panel certificates modulo 83. -/
def e83_4009 : Entry := ⟨((495,450,1050),(570,-1089,198),(-990,-402,639)),0,5,18⟩
/-- Rotation entry 4010 in the panel certificates modulo 83. -/
def e83_4010 : Entry := ⟨((-630,-225,-1050),(225,-1218,126),(-1050,-126,657)),0,5,21⟩
/-- Rotation entry 4011 in the panel certificates modulo 83. -/
def e83_4011 : Entry := ⟨((-510,63,1134),(945,-666,462),(630,1050,225)),0,5,23⟩
/-- Rotation entry 4012 in the panel certificates modulo 83. -/
def e83_4012 : Entry := ⟨((-270,-786,927),(1215,-198,186),(30,945,810)),0,5,52⟩
/-- Rotation entry 4013 in the panel certificates modulo 83. -/
def e83_4013 : Entry := ⟨((-1215,-198,186),(-270,786,-927),(-30,945,810)),0,5,53⟩
/-- Rotation entry 4014 in the panel certificates modulo 83. -/
def e83_4014 : Entry := ⟨((-495,990,570),(1050,639,-198),(-450,402,-1089)),0,5,66⟩
/-- Rotation entry 4015 in the panel certificates modulo 83. -/
def e83_4015 : Entry := ⟨((-1050,198,639),(495,-570,990),(450,1089,402)),0,5,67⟩
/-- Rotation entry 4016 in the panel certificates modulo 83. -/
def e83_4016 : Entry := ⟨((-630,78,-1071),(945,630,-510),(-510,1071,378)),0,5,47⟩
/-- Rotation entry 4017 in the panel certificates modulo 83. -/
def e83_4017 : Entry := ⟨((-115,-844,908),(1180,205,340),(380,-892,-781)),1,5,18⟩
/-- Rotation entry 4018 in the panel certificates modulo 83. -/
def e83_4018 : Entry := ⟨((-80,340,1195),(1220,-205,140),(235,1180,-320)),1,0,45⟩
/-- Rotation entry 4019 in the panel certificates modulo 83. -/
def e83_4019 : Entry := ⟨((-880,-640,605),(35,-880,-880),(880,-605,640)),1,0,4⟩
/-- Rotation entry 4020 in the panel certificates modulo 83. -/
def e83_4020 : Entry := ⟨((-402,-990,639),(450,495,1050),(-1089,570,198)),0,2,25⟩
/-- Rotation entry 4021 in the panel certificates modulo 83. -/
def e83_4021 : Entry := ⟨((-1050,630,225),(-126,225,-1218),(657,1050,126)),0,2,18⟩
/-- Rotation entry 4022 in the panel certificates modulo 83. -/
def e83_4022 : Entry := ⟨((-830,830,-415),(-830,-415,830),(415,830,830)),4,0,0⟩
/-- Rotation entry 4023 in the panel certificates modulo 83. -/
def e83_4023 : Entry := ⟨((0,1245,0),(996,0,-747),(-747,0,-996)),0,2,0⟩
/-- Rotation entry 4024 in the panel certificates modulo 83. -/
def e83_4024 : Entry := ⟨((1050,495,450),(225,-1050,630),(630,-450,-975)),0,0,11⟩
/-- Rotation entry 4025 in the panel certificates modulo 83. -/
def e83_4025 : Entry := ⟨((1050,225,-630),(-450,-630,-975),(-495,1050,-450)),0,0,14⟩
/-- Rotation entry 4026 in the panel certificates modulo 83. -/
def e83_4026 : Entry := ⟨((630,1050,225),(975,-450,-630),(-450,495,-1050)),0,0,23⟩
/-- Rotation entry 4027 in the panel certificates modulo 83. -/
def e83_4027 : Entry := ⟨((1215,-30,270),(30,-1215,-270),(270,270,-1185)),0,0,32⟩
/-- Rotation entry 4028 in the panel certificates modulo 83. -/
def e83_4028 : Entry := ⟨((705,630,-810),(810,-945,-30),(-630,-510,-945)),0,0,38⟩
/-- Rotation entry 4029 in the panel certificates modulo 83. -/
def e83_4029 : Entry := ⟨((510,945,630),(630,-810,705),(945,30,-810)),0,0,45⟩
/-- Rotation entry 4030 in the panel certificates modulo 83. -/
def e83_4030 : Entry := ⟨((945,630,510),(810,-705,-630),(-30,810,-945)),0,0,49⟩
/-- Rotation entry 4031 in the panel certificates modulo 83. -/
def e83_4031 : Entry := ⟨((810,945,-30),(630,-510,945),(705,-630,-810)),0,0,57⟩
/-- Rotation entry 4032 in the panel certificates modulo 83. -/
def e83_4032 : Entry := ⟨((630,510,-945),(-810,945,-30),(705,630,810)),0,0,60⟩
/-- Rotation entry 4033 in the panel certificates modulo 83. -/
def e83_4033 : Entry := ⟨((495,-270,1110),(570,-990,-495),(990,705,-270)),0,0,65⟩
/-- Rotation entry 4034 in the panel certificates modulo 83. -/
def e83_4034 : Entry := ⟨((570,495,-990),(-990,-270,-705),(-495,1110,270)),0,0,68⟩
/-- Rotation entry 4035 in the panel certificates modulo 83. -/
def e83_4035 : Entry := ⟨((340,1180,-205),(1195,-320,140),(80,-235,-1220)),2,0,12⟩
/-- Rotation entry 4036 in the panel certificates modulo 83. -/
def e83_4036 : Entry := ⟨((565,-620,920),(-980,205,740),(520,1060,395)),2,0,13⟩
/-- Rotation entry 4037 in the panel certificates modulo 83. -/
def e83_4037 : Entry := ⟨((-520,395,1060),(-565,920,-620),(980,740,205)),2,0,18⟩
/-- Rotation entry 4038 in the panel certificates modulo 83. -/
def e83_4038 : Entry := ⟨((740,980,205),(395,-520,1060),(920,-565,-620)),2,0,25⟩
/-- Rotation entry 4039 in the panel certificates modulo 83. -/
def e83_4039 : Entry := ⟨((-740,205,980),(395,-1060,520),(920,620,565)),2,0,27⟩
/-- Rotation entry 4040 in the panel certificates modulo 83. -/
def e83_4040 : Entry := ⟨((-565,980,520),(620,-205,1060),(-920,-740,395)),2,0,34⟩
/-- Rotation entry 4041 in the panel certificates modulo 83. -/
def e83_4041 : Entry := ⟨((640,880,605),(880,-35,-880),(-605,880,-640)),2,0,36⟩
/-- Rotation entry 4042 in the panel certificates modulo 83. -/
def e83_4042 : Entry := ⟨((-40,1220,-245),(395,-220,-1160),(-1180,-115,-380)),2,0,55⟩
/-- Rotation entry 4043 in the panel certificates modulo 83. -/
def e83_4043 : Entry := ⟨((1205,140,280),(280,-980,-715),(140,755,-980)),2,0,69⟩
/-- Rotation entry 4044 in the panel certificates modulo 83. -/
def e83_4044 : Entry := ⟨((-1075,500,-380),(-620,-725,800),(100,880,875)),2,0,77⟩
/-- Rotation entry 4045 in the panel certificates modulo 83. -/
def e83_4045 : Entry := ⟨((927,810,-186),(-270,30,-1215),(-786,945,198)),0,3,4⟩
/-- Rotation entry 4046 in the panel certificates modulo 83. -/
def e83_4046 : Entry := ⟨((1137,450,234),(234,-975,738),(450,-630,-975)),0,3,19⟩
/-- Rotation entry 4047 in the panel certificates modulo 83. -/
def e83_4047 : Entry := ⟨((738,975,-234),(975,-630,450),(234,-450,-1137)),0,3,22⟩
/-- Rotation entry 4048 in the panel certificates modulo 83. -/
def e83_4048 : Entry := ⟨((1071,630,-78),(510,-945,-630),(-378,510,-1071)),0,3,44⟩
/-- Rotation entry 4049 in the panel certificates modulo 83. -/
def e83_4049 : Entry := ⟨((1242,30,-81),(-30,-945,-810),(-81,810,-942)),0,3,52⟩
/-- Rotation entry 4050 in the panel certificates modulo 83. -/
def e83_4050 : Entry := ⟨((705,270,-990),(-954,-270,-753),(-378,1185,54)),0,3,79⟩
/-- Rotation entry 4051 in the panel certificates modulo 83. -/
def e83_4051 : Entry := ⟨((-81,558,-1110),(1158,-369,-270),(450,1050,495)),0,4,22⟩
/-- Rotation entry 4052 in the panel certificates modulo 83. -/
def e83_4052 : Entry := ⟨((630,810,-705),(1062,-591,270),(159,738,990)),0,4,44⟩
/-- Rotation entry 4053 in the panel certificates modulo 83. -/
def e83_4053 : Entry := ⟨((-738,159,990),(810,-630,705),(591,1062,270)),0,4,52⟩
/-- Rotation entry 4054 in the panel certificates modulo 83. -/
def e83_4054 : Entry := ⟨((-990,639,402),(-495,-1050,450),(570,198,1089)),0,5,19⟩
/-- Rotation entry 4055 in the panel certificates modulo 83. -/
def e83_4055 : Entry := ⟨((945,462,666),(510,-1134,63),(630,225,-1050)),0,5,22⟩
/-- Rotation entry 4056 in the panel certificates modulo 83. -/
def e83_4056 : Entry := ⟨((270,270,1185),(-705,-954,378),(-990,753,54)),0,5,31⟩
/-- Rotation entry 4057 in the panel certificates modulo 83. -/
def e83_4057 : Entry := ⟨((945,-30,810),(30,-1242,-81),(-810,-81,942)),0,5,44⟩
/-- Rotation entry 4058 in the panel certificates modulo 83. -/
def e83_4058 : Entry := ⟨((810,591,738),(-705,-270,990),(630,-1062,159)),0,5,79⟩
/-- Rotation entry 4059 in the panel certificates modulo 83. -/
def e83_4059 : Entry := ⟨((-964,752,235),(-752,-989,80),(-235,80,-1220)),2,4,19⟩
/-- Rotation entry 4060 in the panel certificates modulo 83. -/
def e83_4060 : Entry := ⟨((1160,80,445),(355,-920,-760),(-280,-835,880)),2,0,58⟩
/-- Rotation entry 4061 in the panel certificates modulo 83. -/
def e83_4061 : Entry := ⟨((-54,753,-990),(-1185,270,270),(378,954,705)),0,1,4⟩
/-- Rotation entry 4062 in the panel certificates modulo 83. -/
def e83_4062 : Entry := ⟨((657,126,-1050),(1050,-225,630),(126,1218,225)),0,1,19⟩
/-- Rotation entry 4063 in the panel certificates modulo 83. -/
def e83_4063 : Entry := ⟨((-402,639,-990),(-1089,198,570),(450,1050,495)),0,1,22⟩
/-- Rotation entry 4064 in the panel certificates modulo 83. -/
def e83_4064 : Entry := ⟨((1215,-30,-270),(234,-513,1110),(138,1134,495)),0,1,31⟩
/-- Rotation entry 4065 in the panel certificates modulo 83. -/
def e83_4065 : Entry := ⟨((1134,462,225),(63,-666,1050),(510,-945,-630)),0,1,44⟩
/-- Rotation entry 4066 in the panel certificates modulo 83. -/
def e83_4066 : Entry := ⟨((-462,1134,225),(-945,-510,630),(666,63,1050)),0,1,52⟩
/-- Rotation entry 4067 in the panel certificates modulo 83. -/
def e83_4067 : Entry := ⟨((1158,-81,-450),(-369,558,-1050),(270,1110,495)),0,1,79⟩
/-- Rotation entry 4068 in the panel certificates modulo 83. -/
def e83_4068 : Entry := ⟨((1134,-30,513),(495,-270,-1110),(138,1215,-234)),0,3,71⟩
/-- Rotation entry 4069 in the panel certificates modulo 83. -/
def e83_4069 : Entry := ⟨((-753,954,270),(54,378,-1185),(-990,-705,-270)),0,4,71⟩
/-- Rotation entry 4070 in the panel certificates modulo 83. -/
def e83_4070 : Entry := ⟨((-495,138,1134),(-270,-1215,30),(1110,-234,513)),0,5,4⟩
/-- Rotation entry 4071 in the panel certificates modulo 83. -/
def e83_4071 : Entry := ⟨((-495,270,1110),(-1050,369,-558),(450,1158,-81)),0,5,71⟩
/-- Rotation entry 4072 in the panel certificates modulo 83. -/
def e83_4072 : Entry := ⟨((450,1050,-495),(975,-630,-450),(-630,-225,-1050)),0,0,21⟩
/-- Rotation entry 4073 in the panel certificates modulo 83. -/
def e83_4073 : Entry := ⟨((270,990,705),(-495,-570,990),(1110,-495,270)),0,0,62⟩
/-- Rotation entry 4074 in the panel certificates modulo 83. -/
def e83_4074 : Entry := ⟨((-520,980,565),(1060,205,620),(395,740,-920)),2,0,4⟩
/-- Rotation entry 4075 in the panel certificates modulo 83. -/
def e83_4075 : Entry := ⟨((500,725,880),(-380,-800,875),(-1075,620,100)),2,0,50⟩
/-- Rotation entry 4076 in the panel certificates modulo 83. -/
def e83_4076 : Entry := ⟨((990,705,-270),(-54,-378,-1185),(753,-954,270)),0,4,65⟩
/-- Rotation entry 4077 in the panel certificates modulo 83. -/
def e83_4077 : Entry := ⟨((-570,990,495),(990,207,726),(495,726,-882)),0,5,65⟩
/-- Rotation entry 4078 in the panel certificates modulo 83. -/
def e83_4078 : Entry := ⟨((570,-495,990),(990,-270,-705),(495,1110,270)),0,0,61⟩
/-- Rotation entry 4079 in the panel certificates modulo 83. -/
def e83_4079 : Entry := ⟨((880,835,-280),(-445,80,-1160),(-760,920,355)),2,0,54⟩
/-- Rotation entry 4080 in the panel certificates modulo 83. -/
def e83_4080 : Entry := ⟨((-513,234,-1110),(1134,138,-495),(-30,1215,270)),0,4,32⟩
/-- Rotation entry 4081 in the panel certificates modulo 83. -/
def e83_4081 : Entry := ⟨((945,198,-786),(-810,186,-927),(-30,1215,270)),0,5,32⟩
/-- Rotation entry 4082 in the panel certificates modulo 83. -/
def e83_4082 : Entry := ⟨((-810,-81,942),(945,-30,810),(-30,1242,81)),0,5,44⟩
/-- Rotation entry 4083 in the panel certificates modulo 83. -/
def e83_4083 : Entry := ⟨((220,640,-1045),(1165,220,380),(-380,1045,560)),2,0,14⟩
/-- Rotation entry 4084 in the panel certificates modulo 83. -/
def e83_4084 : Entry := ⟨((-620,1060,-205),(-920,-395,740),(-565,-520,-980)),2,0,29⟩
/-- Rotation entry 4085 in the panel certificates modulo 83. -/
def e83_4085 : Entry := ⟨((-1215,30,270),(186,-810,927),(198,945,786)),0,3,31⟩
/-- Rotation entry 4086 in the panel certificates modulo 83. -/
def e83_4086 : Entry := ⟨((-666,-462,945),(1050,-225,630),(-63,1134,510)),0,4,19⟩
/-- Rotation entry 4087 in the panel certificates modulo 83. -/
def e83_4087 : Entry := ⟨((-30,1215,270),(1134,138,-495),(-513,234,-1110)),0,4,32⟩
/-- Rotation entry 4088 in the panel certificates modulo 83. -/
def e83_4088 : Entry := ⟨((-753,954,270),(-54,-378,1185),(-990,-705,-270)),0,4,71⟩
/-- Rotation entry 4089 in the panel certificates modulo 83. -/
def e83_4089 : Entry := ⟨((821,920,172),(-872,835,-304),(340,-80,-1195)),2,3,52⟩
/-- Rotation entry 4090 in the panel certificates modulo 83. -/
def e83_4090 : Entry := ⟨((-753,990,54),(-270,-270,1185),(-954,-705,-378)),0,3,32⟩
/-- Rotation entry 4091 in the panel certificates modulo 83. -/
def e83_4091 : Entry := ⟨((-927,186,-810),(-786,198,945),(270,1215,-30)),0,4,4⟩
/-- Rotation entry 4092 in the panel certificates modulo 83. -/
def e83_4092 : Entry := ⟨((415,-830,830),(830,-415,-830),(830,830,415)),2,0,0⟩
/-- Rotation entry 4093 in the panel certificates modulo 83. -/
def e83_4093 : Entry := ⟨((630,810,-705),(-510,945,630),(945,-30,810)),0,0,44⟩
/-- Rotation entry 4094 in the panel certificates modulo 83. -/
def e83_4094 : Entry := ⟨((495,270,1110),(-990,705,270),(-570,-990,495)),0,0,70⟩
/-- Rotation entry 4095 in the panel certificates modulo 83. -/
def e83_4095 : Entry := ⟨((1195,-320,140),(-340,-1180,205),(-80,235,1220)),2,0,12⟩
/-- Rotation entry 4096 in the panel certificates modulo 83. -/
def e83_4096 : Entry := ⟨((880,445,-760),(835,-80,920),(-280,1160,355)),2,0,15⟩
/-- Rotation entry 4097 in the panel certificates modulo 83. -/
def e83_4097 : Entry := ⟨((605,-640,880),(640,-605,-880),(880,880,35)),2,0,31⟩
/-- Rotation entry 4098 in the panel certificates modulo 83. -/
def e83_4098 : Entry := ⟨((640,880,605),(-605,880,-640),(880,-35,-880)),2,0,36⟩
/-- Rotation entry 4099 in the panel certificates modulo 83. -/
def e83_4099 : Entry := ⟨((1160,395,220),(380,-1180,115),(245,-40,-1220)),2,0,53⟩
/-- Rotation entry 4100 in the panel certificates modulo 83. -/
def e83_4100 : Entry := ⟨((1089,402,-450),(-198,-639,-1050),(570,-990,495)),0,1,71⟩
/-- Rotation entry 4101 in the panel certificates modulo 83. -/
def e83_4101 : Entry := ⟨((1134,-30,513),(495,-270,-1110),(-138,-1215,234)),0,3,71⟩
/-- Rotation entry 4102 in the panel certificates modulo 83. -/
def e83_4102 : Entry := ⟨((-30,-270,1215),(513,-1110,-234),(1134,495,138)),0,3,29⟩
/-- Rotation entry 4103 in the panel certificates modulo 83. -/
def e83_4103 : Entry := ⟨((-1215,270,30),(186,927,-810),(198,786,945)),0,4,29⟩
/-- Rotation entry 4104 in the panel certificates modulo 83. -/
def e83_4104 : Entry := ⟨((945,786,198),(810,-927,-186),(30,270,-1215)),0,5,29⟩
/-- Rotation entry 4105 in the panel certificates modulo 83. -/
def e83_4105 : Entry := ⟨((990,-570,495),(270,-495,-1110),(705,990,-270)),0,0,80⟩
/-- Rotation entry 4106 in the panel certificates modulo 83. -/
def e83_4106 : Entry := ⟨((1134,462,225),(-63,666,-1050),(510,-945,-630)),0,1,44⟩
/-- Rotation entry 4107 in the panel certificates modulo 83. -/
def e83_4107 : Entry := ⟨((570,990,495),(-495,-270,1110),(990,-705,270)),0,0,64⟩
/-- Rotation entry 4108 in the panel certificates modulo 83. -/
def e83_4108 : Entry := ⟨((1110,270,495),(495,-990,-570),(270,705,-990)),0,0,66⟩
/-- Rotation entry 4109 in the panel certificates modulo 83. -/
def e83_4109 : Entry := ⟨((-835,920,-80),(-280,-355,-1160),(880,760,-445)),2,0,20⟩
/-- Rotation entry 4110 in the panel certificates modulo 83. -/
def e83_4110 : Entry := ⟨((700,700,755),(-245,1000,-700),(1000,-245,-700)),2,0,32⟩
/-- Rotation entry 4111 in the panel certificates modulo 83. -/
def e83_4111 : Entry := ⟨((620,-205,1060),(920,740,-395),(-565,980,520)),2,0,34⟩
/-- Rotation entry 4112 in the panel certificates modulo 83. -/
def e83_4112 : Entry := ⟨((115,220,1220),(-380,-1160,245),(1180,-395,-40)),2,0,68⟩
/-- Rotation entry 4113 in the panel certificates modulo 83. -/
def e83_4113 : Entry := ⟨((657,-126,1050),(126,-1218,-225),(1050,225,-630)),0,4,14⟩
/-- Rotation entry 4114 in the panel certificates modulo 83. -/
def e83_4114 : Entry := ⟨((990,639,402),(495,-1050,450),(570,-198,-1089)),0,5,14⟩
/-- Rotation entry 4115 in the panel certificates modulo 83. -/
def e83_4115 : Entry := ⟨((-404,115,1172),(-172,1220,-179),(1165,220,380)),2,3,14⟩
/-- Rotation entry 4116 in the panel certificates modulo 83. -/
def e83_4116 : Entry := ⟨((913,166,830),(166,1162,-415),(-830,415,830)),2,4,0⟩
/-- Rotation entry 4117 in the panel certificates modulo 83. -/
def e83_4117 : Entry := ⟨((140,1220,205),(-320,235,-1180),(-1195,80,340)),2,0,60⟩
/-- Rotation entry 4118 in the panel certificates modulo 83. -/
def e83_4118 : Entry := ⟨((1165,220,380),(-172,1220,-179),(-404,115,1172)),2,3,14⟩
/-- Rotation entry 4119 in the panel certificates modulo 83. -/
def e83_4119 : Entry := ⟨((-415,-166,1162),(-830,-830,-415),(830,-913,166)),2,5,0⟩
/-- Rotation entry 4120 in the panel certificates modulo 83. -/
def e83_4120 : Entry := ⟨((1185,270,-270),(-270,-30,-1215),(-270,1215,30)),0,0,2⟩
/-- Rotation entry 4121 in the panel certificates modulo 83. -/
def e83_4121 : Entry := ⟨((1040,605,-320),(445,-1040,-520),(520,-320,1085)),2,0,64⟩
/-- Rotation entry 4122 in the panel certificates modulo 83. -/
def e83_4122 : Entry := ⟨((-715,980,280),(980,755,-140),(280,-140,1205)),2,0,79⟩
/-- Rotation entry 4123 in the panel certificates modulo 83. -/
def e83_4123 : Entry := ⟨((1050,630,225),(657,-1050,-126),(126,225,-1218)),0,3,15⟩
/-- Rotation entry 4124 in the panel certificates modulo 83. -/
def e83_4124 : Entry := ⟨((166,415,1162),(-830,-830,415),(913,-830,166)),1,3,0⟩
/-- Rotation entry 4125 in the panel certificates modulo 83. -/
def e83_4125 : Entry := ⟨((166,1162,415),(-830,415,-830),(913,166,-830)),1,4,0⟩
/-- Rotation entry 4126 in the panel certificates modulo 83. -/
def e83_4126 : Entry := ⟨((-495,990,-570),(1110,270,-495),(-270,-705,-990)),0,0,83⟩
/-- Rotation entry 4127 in the panel certificates modulo 83. -/
def e83_4127 : Entry := ⟨((1060,520,-395),(-620,565,-920),(-205,980,740)),1,0,6⟩
/-- Rotation entry 4128 in the panel certificates modulo 83. -/
def e83_4128 : Entry := ⟨((-565,620,920),(-520,-1060,395),(980,-205,740)),1,0,14⟩
/-- Rotation entry 4129 in the panel certificates modulo 83. -/
def e83_4129 : Entry := ⟨((205,1180,340),(-140,-320,1195),(-1220,235,-80)),1,0,25⟩
/-- Rotation entry 4130 in the panel certificates modulo 83. -/
def e83_4130 : Entry := ⟨((640,880,-605),(605,-880,-640),(880,-35,880)),1,0,35⟩
/-- Rotation entry 4131 in the panel certificates modulo 83. -/
def e83_4131 : Entry := ⟨((-1180,-235,320),(-340,80,-1195),(-205,1220,140)),1,0,46⟩
/-- Rotation entry 4132 in the panel certificates modulo 83. -/
def e83_4132 : Entry := ⟨((-1180,395,-40),(-115,-220,1220),(380,1160,245)),1,0,69⟩
/-- Rotation entry 4133 in the panel certificates modulo 83. -/
def e83_4133 : Entry := ⟨((-234,975,-738),(450,-630,-975),(1137,450,234)),0,3,19⟩
/-- Rotation entry 4134 in the panel certificates modulo 83. -/
def e83_4134 : Entry := ⟨((-234,1110,-513),(138,-495,-1134),(-1215,-270,-30)),0,3,36⟩
/-- Rotation entry 4135 in the panel certificates modulo 83. -/
def e83_4135 : Entry := ⟨((1089,450,-402),(570,-495,990),(-198,1050,639)),0,3,61⟩
/-- Rotation entry 4136 in the panel certificates modulo 83. -/
def e83_4136 : Entry := ⟨((-234,1215,-138),(-1110,-270,-495),(513,-30,-1134)),0,3,66⟩
/-- Rotation entry 4137 in the panel certificates modulo 83. -/
def e83_4137 : Entry := ⟨((1110,495,270),(81,450,-1158),(-558,1050,369)),0,3,84⟩
/-- Rotation entry 4138 in the panel certificates modulo 83. -/
def e83_4138 : Entry := ⟨((520,445,-1040),(1085,-520,320),(320,1040,605)),1,0,84⟩
/-- Rotation entry 4139 in the panel certificates modulo 83. -/
def e83_4139 : Entry := ⟨((810,30,945),(705,810,-630),(-630,945,510)),0,0,59⟩
/-- Rotation entry 4140 in the panel certificates modulo 83. -/
def e83_4140 : Entry := ⟨((395,920,740),(-520,-565,980),(1060,-620,205)),1,0,2⟩
/-- Rotation entry 4141 in the panel certificates modulo 83. -/
def e83_4141 : Entry := ⟨((-1132,140,-499),(205,-980,-740),(476,755,-868)),1,3,6⟩
/-- Rotation entry 4142 in the panel certificates modulo 83. -/
def e83_4142 : Entry := ⟨((-760,920,-355),(880,835,280),(445,-80,-1160)),1,0,44⟩
/-- Rotation entry 4143 in the panel certificates modulo 83. -/
def e83_4143 : Entry := ⟨((-245,700,1000),(700,-755,700),(1000,700,-245)),1,0,29⟩
/-- Rotation entry 4144 in the panel certificates modulo 83. -/
def e83_4144 : Entry := ⟨((880,880,-35),(640,-605,880),(-605,640,880)),1,0,32⟩
/-- Rotation entry 4145 in the panel certificates modulo 83. -/
def e83_4145 : Entry := ⟨((880,-35,880),(640,880,-605),(-605,880,640)),1,0,35⟩
/-- Rotation entry 4146 in the panel certificates modulo 83. -/
def e83_4146 : Entry := ⟨((280,880,835),(1160,-445,80),(355,760,-920)),1,0,57⟩
/-- Rotation entry 4147 in the panel certificates modulo 83. -/
def e83_4147 : Entry := ⟨((-100,875,-880),(620,800,725),(-1075,380,500)),1,0,80⟩
/-- Rotation entry 4148 in the panel certificates modulo 83. -/
def e83_4148 : Entry := ⟨((451,640,-968),(-1160,220,-395),(-32,1045,676)),1,3,56⟩
/-- Rotation entry 4149 in the panel certificates modulo 83. -/
def e83_4149 : Entry := ⟨((-149,1180,-368),(-1040,-320,-605),(668,-235,-1024)),1,3,61⟩
/-- Rotation entry 4150 in the panel certificates modulo 83. -/
def e83_4150 : Entry := ⟨((395,920,740),(1060,-620,205),(-520,-565,980)),1,0,2⟩
/-- Rotation entry 4151 in the panel certificates modulo 83. -/
def e83_4151 : Entry := ⟨((1045,640,220),(380,-220,-1165),(-560,1045,-380)),1,0,21⟩
/-- Rotation entry 4152 in the panel certificates modulo 83. -/
def e83_4152 : Entry := ⟨((740,980,-205),(395,-520,-1060),(-920,565,-620)),1,0,26⟩
/-- Rotation entry 4153 in the panel certificates modulo 83. -/
def e83_4153 : Entry := ⟨((-1180,320,-235),(-340,-1195,80),(-205,140,1220)),1,0,49⟩
/-- Rotation entry 4154 in the panel certificates modulo 83. -/
def e83_4154 : Entry := ⟨((-30,270,1215),(1134,-495,138),(-513,-1110,234)),0,3,35⟩
/-- Rotation entry 4155 in the panel certificates modulo 83. -/
def e83_4155 : Entry := ⟨((-620,100,1075),(725,-880,500),(-800,-875,-380)),1,0,59⟩
/-- Rotation entry 4156 in the panel certificates modulo 83. -/
def e83_4156 : Entry := ⟨((1088,500,341),(16,-725,1012),(-605,880,640)),1,3,35⟩
/-- Rotation entry 4157 in the panel certificates modulo 83. -/
def e83_4157 : Entry := ⟨((-1012,-640,341),(16,-605,-1088),(-725,880,-500)),1,3,59⟩
/-- Rotation entry 4158 in the panel certificates modulo 83. -/
def e83_4158 : Entry := ⟨((415,830,830),(166,-913,830),(1162,-166,-415)),4,4,0⟩
/-- Rotation entry 4159 in the panel certificates modulo 83. -/
def e83_4159 : Entry := ⟨((-205,980,740),(-620,565,-920),(1060,520,-395)),1,0,6⟩
/-- Rotation entry 4160 in the panel certificates modulo 83. -/
def e83_4160 : Entry := ⟨((-1205,-140,280),(-140,-755,-980),(-280,980,-715)),1,0,68⟩
/-- Rotation entry 4161 in the panel certificates modulo 83. -/
def e83_4161 : Entry := ⟨((830,415,830),(-830,-166,913),(415,-1162,166)),3,6,0⟩
/-- Rotation entry 4162 in the panel certificates modulo 83. -/
def e83_4162 : Entry := ⟨((810,-945,-30),(705,630,-810),(630,510,945)),0,0,38⟩
/-- Rotation entry 4163 in the panel certificates modulo 83. -/
def e83_4163 : Entry := ⟨((495,-1110,270),(990,270,-705),(570,495,990)),0,0,69⟩
/-- Rotation entry 4164 in the panel certificates modulo 83. -/
def e83_4164 : Entry := ⟨((1195,140,-320),(-340,205,-1180),(-80,1220,235)),3,0,10⟩
/-- Rotation entry 4165 in the panel certificates modulo 83. -/
def e83_4165 : Entry := ⟨((880,-760,445),(835,920,-80),(-280,355,1160)),3,0,13⟩
/-- Rotation entry 4166 in the panel certificates modulo 83. -/
def e83_4166 : Entry := ⟨((565,920,-620),(-980,740,205),(520,395,1060)),3,0,15⟩
/-- Rotation entry 4167 in the panel certificates modulo 83. -/
def e83_4167 : Entry := ⟨((-520,1060,395),(-565,-620,920),(980,205,740)),3,0,20⟩
/-- Rotation entry 4168 in the panel certificates modulo 83. -/
def e83_4168 : Entry := ⟨((605,880,-640),(640,-880,-605),(880,35,880)),3,0,29⟩
/-- Rotation entry 4169 in the panel certificates modulo 83. -/
def e83_4169 : Entry := ⟨((640,605,880),(-605,-640,880),(880,-880,-35)),3,0,34⟩
/-- Rotation entry 4170 in the panel certificates modulo 83. -/
def e83_4170 : Entry := ⟨((-565,520,980),(620,1060,-205),(-920,395,-740)),3,0,36⟩
/-- Rotation entry 4171 in the panel certificates modulo 83. -/
def e83_4171 : Entry := ⟨((1160,220,395),(380,115,-1180),(245,-1220,-40)),3,0,47⟩
/-- Rotation entry 4172 in the panel certificates modulo 83. -/
def e83_4172 : Entry := ⟨((-666,945,-462),(1050,630,-225),(-63,510,1134)),0,3,16⟩
/-- Rotation entry 4173 in the panel certificates modulo 83. -/
def e83_4173 : Entry := ⟨((-81,-1110,558),(1158,-270,-369),(450,495,1050)),0,3,25⟩
/-- Rotation entry 4174 in the panel certificates modulo 83. -/
def e83_4174 : Entry := ⟨((-753,270,954),(54,-1185,378),(-990,-270,-705)),0,3,68⟩
/-- Rotation entry 4175 in the panel certificates modulo 83. -/
def e83_4175 : Entry := ⟨((1137,234,450),(234,738,-975),(450,-975,-630)),0,4,16⟩
/-- Rotation entry 4176 in the panel certificates modulo 83. -/
def e83_4176 : Entry := ⟨((738,-234,975),(975,450,-630),(234,-1137,-450)),0,4,25⟩
/-- Rotation entry 4177 in the panel certificates modulo 83. -/
def e83_4177 : Entry := ⟨((1134,513,-30),(495,-1110,-270),(-138,234,-1215)),0,4,68⟩
/-- Rotation entry 4178 in the panel certificates modulo 83. -/
def e83_4178 : Entry := ⟨((-620,-205,1060),(-920,740,-395),(-565,-980,-520)),3,0,31⟩
/-- Rotation entry 4179 in the panel certificates modulo 83. -/
def e83_4179 : Entry := ⟨((220,1160,-395),(-1220,245,40),(115,380,1180)),3,0,58⟩
/-- Rotation entry 4180 in the panel certificates modulo 83. -/
def e83_4180 : Entry := ⟨((-54,-990,753),(1185,-270,-270),(378,705,954)),0,2,4⟩
/-- Rotation entry 4181 in the panel certificates modulo 83. -/
def e83_4181 : Entry := ⟨((657,-1050,126),(1050,630,-225),(126,225,1218)),0,2,16⟩
/-- Rotation entry 4182 in the panel certificates modulo 83. -/
def e83_4182 : Entry := ⟨((450,495,1050),(-402,-990,639),(1089,-570,-198)),0,2,25⟩
/-- Rotation entry 4183 in the panel certificates modulo 83. -/
def e83_4183 : Entry := ⟨((-462,225,1134),(-945,630,-510),(666,1050,63)),0,2,42⟩
/-- Rotation entry 4184 in the panel certificates modulo 83. -/
def e83_4184 : Entry := ⟨((1089,-450,402),(-198,-1050,-639),(570,495,-990)),0,2,68⟩
/-- Rotation entry 4185 in the panel certificates modulo 83. -/
def e83_4185 : Entry := ⟨((570,1089,198),(990,-402,-639),(-495,450,-1050)),0,6,16⟩
/-- Rotation entry 4186 in the panel certificates modulo 83. -/
def e83_4186 : Entry := ⟨((945,666,462),(510,63,-1134),(630,-1050,225)),0,6,25⟩
/-- Rotation entry 4187 in the panel certificates modulo 83. -/
def e83_4187 : Entry := ⟨((270,-927,786),(1215,186,-198),(30,810,945)),0,6,42⟩
/-- Rotation entry 4188 in the panel certificates modulo 83. -/
def e83_4188 : Entry := ⟨((-495,1110,270),(-1050,-558,369),(450,-81,1158)),0,6,68⟩
/-- Rotation entry 4189 in the panel certificates modulo 83. -/
def e83_4189 : Entry := ⟨((-835,-80,920),(-280,-1160,-355),(880,-445,760)),3,0,18⟩
/-- Rotation entry 4190 in the panel certificates modulo 83. -/
def e83_4190 : Entry := ⟨((700,755,700),(-245,-700,1000),(1000,-700,-245)),3,0,35⟩
/-- Rotation entry 4191 in the panel certificates modulo 83. -/
def e83_4191 : Entry := ⟨((1160,445,80),(355,-760,-920),(-280,880,-835)),3,0,38⟩
/-- Rotation entry 4192 in the panel certificates modulo 83. -/
def e83_4192 : Entry := ⟨((945,198,786),(810,-186,-927),(30,-1215,270)),0,6,31⟩
/-- Rotation entry 4193 in the panel certificates modulo 83. -/
def e83_4193 : Entry := ⟨((-404,1172,115),(-172,-179,1220),(1165,380,220)),3,4,17⟩
/-- Rotation entry 4194 in the panel certificates modulo 83. -/
def e83_4194 : Entry := ⟨((821,172,920),(-872,-304,835),(340,-1195,-80)),3,4,42⟩
/-- Rotation entry 4195 in the panel certificates modulo 83. -/
def e83_4195 : Entry := ⟨((220,-1045,640),(1165,380,220),(-380,560,1045)),3,0,17⟩
/-- Rotation entry 4196 in the panel certificates modulo 83. -/
def e83_4196 : Entry := ⟨((1134,225,462),(-63,-1050,666),(510,-630,-945)),0,2,50⟩
/-- Rotation entry 4197 in the panel certificates modulo 83. -/
def e83_4197 : Entry := ⟨((630,-705,810),(1062,270,-591),(159,990,738)),0,3,50⟩
/-- Rotation entry 4198 in the panel certificates modulo 83. -/
def e83_4198 : Entry := ⟨((945,810,-30),(30,-81,-1242),(-810,942,-81)),0,6,50⟩
/-- Rotation entry 4199 in the panel certificates modulo 83. -/
def e83_4199 : Entry := ⟨((-280,-140,1205),(-715,-980,-280),(980,-755,140)),3,0,74⟩
/-- Rotation entry 4200 in the panel certificates modulo 83. -/
def e83_4200 : Entry := ⟨((-270,1185,-270),(-753,54,990),(954,378,705)),0,4,35⟩
/-- Rotation entry 4201 in the panel certificates modulo 83. -/
def e83_4201 : Entry := ⟨((-920,740,-395),(-620,-205,1060),(565,980,520)),3,0,31⟩
/-- Rotation entry 4202 in the panel certificates modulo 83. -/
def e83_4202 : Entry := ⟨((-740,920,-395),(-980,-565,520),(205,620,1060)),3,0,32⟩
/-- Rotation entry 4203 in the panel certificates modulo 83. -/
def e83_4203 : Entry := ⟨((1040,-320,605),(445,-520,-1040),(520,1085,-320)),3,0,69⟩
/-- Rotation entry 4204 in the panel certificates modulo 83. -/
def e83_4204 : Entry := ⟨((-715,280,980),(980,-140,755),(280,1205,-140)),3,0,73⟩
/-- Rotation entry 4205 in the panel certificates modulo 83. -/
def e83_4205 : Entry := ⟨((1050,225,630),(657,-126,-1050),(126,-1218,225)),0,4,13⟩
/-- Rotation entry 4206 in the panel certificates modulo 83. -/
def e83_4206 : Entry := ⟨((1134,513,-30),(495,-1110,-270),(138,-234,1215)),0,4,68⟩
/-- Rotation entry 4207 in the panel certificates modulo 83. -/
def e83_4207 : Entry := ⟨((1165,380,220),(-172,-179,1220),(-404,1172,115)),3,4,17⟩
/-- Rotation entry 4208 in the panel certificates modulo 83. -/
def e83_4208 : Entry := ⟨((270,1185,270),(-705,378,-954),(-990,54,753)),0,6,29⟩
/-- Rotation entry 4209 in the panel certificates modulo 83. -/
def e83_4209 : Entry := ⟨((-450,-630,975),(-1050,-225,-630),(495,-1050,-450)),0,0,13⟩
/-- Rotation entry 4210 in the panel certificates modulo 83. -/
def e83_4210 : Entry := ⟨((30,-1215,270),(1215,-30,-270),(270,270,1185)),0,0,31⟩
/-- Rotation entry 4211 in the panel certificates modulo 83. -/
def e83_4211 : Entry := ⟨((1215,-270,-30),(234,1110,-513),(138,495,1134)),0,2,29⟩
/-- Rotation entry 4212 in the panel certificates modulo 83. -/
def e83_4212 : Entry := ⟨((1134,225,462),(63,1050,-666),(510,-630,-945)),0,2,50⟩
/-- Rotation entry 4213 in the panel certificates modulo 83. -/
def e83_4213 : Entry := ⟨((270,495,1110),(-1158,450,81),(-369,-1050,558)),0,2,73⟩
/-- Rotation entry 4214 in the panel certificates modulo 83. -/
def e83_4214 : Entry := ⟨((705,-990,270),(-954,-753,-270),(-378,54,1185)),0,4,73⟩
/-- Rotation entry 4215 in the panel certificates modulo 83. -/
def e83_4215 : Entry := ⟨((-964,235,752),(-752,80,-989),(-235,-1220,80)),3,3,16⟩
/-- Rotation entry 4216 in the panel certificates modulo 83. -/
def e83_4216 : Entry := ⟨((225,-630,1050),(-1050,450,495),(-630,-975,-450)),0,0,9⟩
/-- Rotation entry 4217 in the panel certificates modulo 83. -/
def e83_4217 : Entry := ⟨((-520,565,980),(1060,620,205),(395,-920,740)),3,0,4⟩
/-- Rotation entry 4218 in the panel certificates modulo 83. -/
def e83_4218 : Entry := ⟨((500,880,725),(-380,875,-800),(-1075,100,620)),3,0,44⟩
/-- Rotation entry 4219 in the panel certificates modulo 83. -/
def e83_4219 : Entry := ⟨((990,-270,705),(-54,-1185,-378),(753,270,-954)),0,3,72⟩
/-- Rotation entry 4220 in the panel certificates modulo 83. -/
def e83_4220 : Entry := ⟨((-990,402,639),(-495,450,-1050),(570,1089,198)),0,6,16⟩
/-- Rotation entry 4221 in the panel certificates modulo 83. -/
def e83_4221 : Entry := ⟨((-570,495,990),(990,726,207),(495,-882,726)),0,6,72⟩
/-- Rotation entry 4222 in the panel certificates modulo 83. -/
def e83_4222 : Entry := ⟨((-753,270,954),(-54,1185,-378),(-990,-270,-705)),0,3,68⟩
/-- Rotation entry 4223 in the panel certificates modulo 83. -/
def e83_4223 : Entry := ⟨((-513,-1110,234),(1134,-495,138),(-30,270,1215)),0,3,35⟩
/-- Rotation entry 4224 in the panel certificates modulo 83. -/
def e83_4224 : Entry := ⟨((-753,54,990),(-270,1185,-270),(-954,-378,-705)),0,4,35⟩
/-- Rotation entry 4225 in the panel certificates modulo 83. -/
def e83_4225 : Entry := ⟨((880,-280,835),(-445,-1160,80),(-760,355,920)),3,0,41⟩
/-- Rotation entry 4226 in the panel certificates modulo 83. -/
def e83_4226 : Entry := ⟨((-810,942,-81),(945,810,-30),(-30,81,1242)),0,6,50⟩
/-- Rotation entry 4227 in the panel certificates modulo 83. -/
def e83_4227 : Entry := ⟨((395,740,920),(1060,205,-620),(-520,980,-565)),1,0,3⟩
/-- Rotation entry 4228 in the panel certificates modulo 83. -/
def e83_4228 : Entry := ⟨((1060,-395,520),(-620,-920,565),(-205,740,980)),1,0,9⟩
/-- Rotation entry 4229 in the panel certificates modulo 83. -/
def e83_4229 : Entry := ⟨((205,340,1180),(-140,1195,-320),(-1220,-80,235)),1,0,22⟩
/-- Rotation entry 4230 in the panel certificates modulo 83. -/
def e83_4230 : Entry := ⟨((280,835,880),(1160,80,-445),(355,-920,760)),1,0,40⟩
/-- Rotation entry 4231 in the panel certificates modulo 83. -/
def e83_4231 : Entry := ⟨((-100,-880,875),(620,725,800),(-1075,500,380)),1,0,74⟩
/-- Rotation entry 4232 in the panel certificates modulo 83. -/
def e83_4232 : Entry := ⟨((-234,-738,975),(450,-975,-630),(1137,234,450)),0,4,16⟩
/-- Rotation entry 4233 in the panel certificates modulo 83. -/
def e83_4233 : Entry := ⟨((-234,-513,1110),(138,-1134,-495),(-1215,-30,-270)),0,4,34⟩
/-- Rotation entry 4234 in the panel certificates modulo 83. -/
def e83_4234 : Entry := ⟨((-234,-138,1215),(-1110,-495,-270),(513,-1134,-30)),0,4,84⟩
/-- Rotation entry 4235 in the panel certificates modulo 83. -/
def e83_4235 : Entry := ⟨((451,-968,640),(-1160,-395,220),(-32,676,1045)),1,4,43⟩
/-- Rotation entry 4236 in the panel certificates modulo 83. -/
def e83_4236 : Entry := ⟨((-149,-368,1180),(-1040,-605,-320),(668,-1024,-235)),1,4,70⟩
/-- Rotation entry 4237 in the panel certificates modulo 83. -/
def e83_4237 : Entry := ⟨((-510,-945,630),(-945,-30,-810),(630,-810,-705)),0,0,51⟩
/-- Rotation entry 4238 in the panel certificates modulo 83. -/
def e83_4238 : Entry := ⟨((640,-605,880),(605,-640,-880),(880,880,-35)),1,0,32⟩
/-- Rotation entry 4239 in the panel certificates modulo 83. -/
def e83_4239 : Entry := ⟨((1089,-402,450),(570,990,-495),(-198,639,1050)),0,4,70⟩
/-- Rotation entry 4240 in the panel certificates modulo 83. -/
def e83_4240 : Entry := ⟨((270,-990,705),(495,-570,-990),(1110,495,270)),0,0,84⟩
/-- Rotation entry 4241 in the panel certificates modulo 83. -/
def e83_4241 : Entry := ⟨((520,-1040,445),(1085,320,-520),(320,605,1040)),1,0,66⟩
/-- Rotation entry 4242 in the panel certificates modulo 83. -/
def e83_4242 : Entry := ⟨((245,380,1160),(-40,-1180,395),(1220,-115,-220)),1,0,75⟩
/-- Rotation entry 4243 in the panel certificates modulo 83. -/
def e83_4243 : Entry := ⟨((-760,-355,920),(880,280,835),(445,-1160,-80)),1,0,50⟩
/-- Rotation entry 4244 in the panel certificates modulo 83. -/
def e83_4244 : Entry := ⟨((-1132,-499,140),(205,-740,-980),(476,-868,755)),1,4,9⟩
/-- Rotation entry 4245 in the panel certificates modulo 83. -/
def e83_4245 : Entry := ⟨((-205,740,980),(-620,-920,565),(1060,-395,520)),1,0,9⟩
/-- Rotation entry 4246 in the panel certificates modulo 83. -/
def e83_4246 : Entry := ⟨((740,-205,980),(395,-1060,-520),(-920,-620,565)),1,0,28⟩
/-- Rotation entry 4247 in the panel certificates modulo 83. -/
def e83_4247 : Entry := ⟨((-1160,-395,220),(245,-40,1220),(-380,1180,115)),1,0,43⟩
/-- Rotation entry 4248 in the panel certificates modulo 83. -/
def e83_4248 : Entry := ⟨((-1205,280,-140),(-140,-980,-755),(-280,-715,980)),1,0,71⟩
/-- Rotation entry 4249 in the panel certificates modulo 83. -/
def e83_4249 : Entry := ⟨((1045,220,640),(380,-1165,-220),(-560,-380,1045)),1,0,23⟩
/-- Rotation entry 4250 in the panel certificates modulo 83. -/
def e83_4250 : Entry := ⟨((1088,341,500),(16,1012,-725),(-605,640,880)),1,4,32⟩
/-- Rotation entry 4251 in the panel certificates modulo 83. -/
def e83_4251 : Entry := ⟨((-1215,-30,-270),(270,-270,-1185),(-30,-1215,270)),0,0,34⟩
/-- Rotation entry 4252 in the panel certificates modulo 83. -/
def e83_4252 : Entry := ⟨((1110,270,495),(81,-1158,450),(-558,369,1050)),0,4,66⟩
/-- Rotation entry 4253 in the panel certificates modulo 83. -/
def e83_4253 : Entry := ⟨((-1012,341,-640),(16,-1088,-605),(-725,-500,880)),1,4,39⟩
/-- Rotation entry 4254 in the panel certificates modulo 83. -/
def e83_4254 : Entry := ⟨((-996,-747,0),(0,0,-1245),(747,-996,0)),0,4,0⟩
/-- Rotation entry 4255 in the panel certificates modulo 83. -/
def e83_4255 : Entry := ⟨((415,830,830),(166,830,-913),(1162,-415,-166)),4,3,0⟩
/-- Rotation entry 4256 in the panel certificates modulo 83. -/
def e83_4256 : Entry := ⟨((495,1050,-450),(-450,630,975),(1050,-225,630)),0,0,19⟩
/-- Rotation entry 4257 in the panel certificates modulo 83. -/
def e83_4257 : Entry := ⟨((1050,-225,-630),(-495,-1050,-450),(-450,630,-975)),0,0,20⟩
/-- Rotation entry 4258 in the panel certificates modulo 83. -/
def e83_4258 : Entry := ⟨((810,-630,-705),(-945,-510,-630),(30,945,-810)),0,0,46⟩
/-- Rotation entry 4259 in the panel certificates modulo 83. -/
def e83_4259 : Entry := ⟨((570,-990,-495),(495,-270,1110),(-990,-705,270)),0,0,65⟩
/-- Rotation entry 4260 in the panel certificates modulo 83. -/
def e83_4260 : Entry := ⟨((560,-1045,380),(1045,640,220),(380,-220,-1165)),1,0,21⟩
/-- Rotation entry 4261 in the panel certificates modulo 83. -/
def e83_4261 : Entry := ⟨((560,380,-1045),(1045,220,640),(380,-1165,-220)),1,0,23⟩
/-- Rotation entry 4262 in the panel certificates modulo 83. -/
def e83_4262 : Entry := ⟨((920,395,740),(-620,1060,205),(565,520,-980)),1,0,30⟩
/-- Rotation entry 4263 in the panel certificates modulo 83. -/
def e83_4263 : Entry := ⟨((920,740,395),(-620,205,1060),(565,-980,520)),1,0,33⟩
/-- Rotation entry 4264 in the panel certificates modulo 83. -/
def e83_4264 : Entry := ⟨((640,880,-605),(880,-35,880),(605,-880,-640)),1,0,35⟩
/-- Rotation entry 4265 in the panel certificates modulo 83. -/
def e83_4265 : Entry := ⟨((1180,40,-395),(-380,-245,-1160),(-115,1220,-220)),1,0,64⟩
/-- Rotation entry 4266 in the panel certificates modulo 83. -/
def e83_4266 : Entry := ⟨((1180,-395,40),(-380,-1160,-245),(-115,-220,1220)),1,0,69⟩
/-- Rotation entry 4267 in the panel certificates modulo 83. -/
def e83_4267 : Entry := ⟨((980,755,140),(-280,140,1205),(-715,980,-280)),1,0,76⟩
/-- Rotation entry 4268 in the panel certificates modulo 83. -/
def e83_4268 : Entry := ⟨((980,140,755),(-280,1205,140),(-715,-280,980)),1,0,78⟩
/-- Rotation entry 4269 in the panel certificates modulo 83. -/
def e83_4269 : Entry := ⟨((225,-126,-1218),(-630,1050,-225),(-1050,-657,-126)),0,5,25⟩
/-- Rotation entry 4270 in the panel certificates modulo 83. -/
def e83_4270 : Entry := ⟨((945,810,30),(-30,81,-1242),(810,-942,-81)),0,5,48⟩
/-- Rotation entry 4271 in the panel certificates modulo 83. -/
def e83_4271 : Entry := ⟨((495,-882,-726),(-570,495,-990),(990,726,-207)),0,5,61⟩
/-- Rotation entry 4272 in the panel certificates modulo 83. -/
def e83_4272 : Entry := ⟨((270,-1110,495),(-30,-513,-1134),(1215,234,-138)),0,5,77⟩
/-- Rotation entry 4273 in the panel certificates modulo 83. -/
def e83_4273 : Entry := ⟨((945,30,810),(-30,-1242,81),(810,-81,-942)),0,6,51⟩
/-- Rotation entry 4274 in the panel certificates modulo 83. -/
def e83_4274 : Entry := ⟨((495,-726,-882),(-570,-990,495),(990,-207,726)),0,6,70⟩
/-- Rotation entry 4275 in the panel certificates modulo 83. -/
def e83_4275 : Entry := ⟨((996,0,-747),(0,1245,0),(747,0,996)),0,2,0⟩
/-- Rotation entry 4276 in the panel certificates modulo 83. -/
def e83_4276 : Entry := ⟨((510,-630,-945),(-945,-810,30),(-630,705,-810)),0,0,50⟩
/-- Rotation entry 4277 in the panel certificates modulo 83. -/
def e83_4277 : Entry := ⟨((1045,-380,560),(-640,-220,1045),(-220,-1165,-380)),2,0,6⟩
/-- Rotation entry 4278 in the panel certificates modulo 83. -/
def e83_4278 : Entry := ⟨((760,445,-880),(-355,1160,280),(-920,-80,-835)),2,0,9⟩
/-- Rotation entry 4279 in the panel certificates modulo 83. -/
def e83_4279 : Entry := ⟨((1165,220,380),(220,640,-1045),(380,-1045,-560)),2,0,14⟩
/-- Rotation entry 4280 in the panel certificates modulo 83. -/
def e83_4280 : Entry := ⟨((-320,-140,-1195),(-235,1220,-80),(1180,205,-340)),2,0,17⟩
/-- Rotation entry 4281 in the panel certificates modulo 83. -/
def e83_4281 : Entry := ⟨((-340,-1195,-80),(-205,140,-1220),(1180,-320,-235)),2,0,47⟩
/-- Rotation entry 4282 in the panel certificates modulo 83. -/
def e83_4282 : Entry := ⟨((880,280,-835),(760,355,920),(445,-1160,80)),2,0,48⟩
/-- Rotation entry 4283 in the panel certificates modulo 83. -/
def e83_4283 : Entry := ⟨((1160,395,220),(-380,1180,-115),(245,-40,-1220)),2,0,53⟩
/-- Rotation entry 4284 in the panel certificates modulo 83. -/
def e83_4284 : Entry := ⟨((725,620,-800),(-500,1075,380),(880,100,875)),2,0,63⟩
/-- Rotation entry 4285 in the panel certificates modulo 83. -/
def e83_4285 : Entry := ⟨((380,-1075,-500),(-800,-620,725),(875,-100,880)),2,0,71⟩
/-- Rotation entry 4286 in the panel certificates modulo 83. -/
def e83_4286 : Entry := ⟨((40,-395,-1180),(245,1160,-380),(1220,-220,115)),2,0,74⟩
/-- Rotation entry 4287 in the panel certificates modulo 83. -/
def e83_4287 : Entry := ⟨((980,-280,715),(-140,-1205,-280),(755,140,-980)),2,0,81⟩
/-- Rotation entry 4288 in the panel certificates modulo 83. -/
def e83_4288 : Entry := ⟨((760,-880,445),(-355,280,1160),(-920,-835,-80)),3,0,6⟩
/-- Rotation entry 4289 in the panel certificates modulo 83. -/
def e83_4289 : Entry := ⟨((1045,560,-380),(-640,1045,-220),(-220,-380,-1165)),3,0,9⟩
/-- Rotation entry 4290 in the panel certificates modulo 83. -/
def e83_4290 : Entry := ⟨((-320,-1195,-140),(-235,-80,1220),(1180,-340,205)),3,0,14⟩
/-- Rotation entry 4291 in the panel certificates modulo 83. -/
def e83_4291 : Entry := ⟨((1165,380,220),(220,-1045,640),(380,-560,-1045)),3,0,17⟩
/-- Rotation entry 4292 in the panel certificates modulo 83. -/
def e83_4292 : Entry := ⟨((-380,-1165,220),(-1045,220,-640),(560,-380,-1045)),3,0,25⟩
/-- Rotation entry 4293 in the panel certificates modulo 83. -/
def e83_4293 : Entry := ⟨((1160,220,395),(-380,-115,1180),(245,-1220,-40)),3,0,47⟩
/-- Rotation entry 4294 in the panel certificates modulo 83. -/
def e83_4294 : Entry := ⟨((880,-835,280),(760,920,355),(445,80,-1160)),3,0,51⟩
/-- Rotation entry 4295 in the panel certificates modulo 83. -/
def e83_4295 : Entry := ⟨((1180,-235,-320),(205,1220,-140),(340,80,1195)),3,0,53⟩
/-- Rotation entry 4296 in the panel certificates modulo 83. -/
def e83_4296 : Entry := ⟨((980,715,-280),(-140,-280,-1205),(755,-980,140)),3,0,63⟩
/-- Rotation entry 4297 in the panel certificates modulo 83. -/
def e83_4297 : Entry := ⟨((380,-500,-1075),(-800,725,-620),(875,880,-100)),3,0,68⟩
/-- Rotation entry 4298 in the panel certificates modulo 83. -/
def e83_4298 : Entry := ⟨((725,-800,620),(-500,380,1075),(880,875,100)),3,0,81⟩
/-- Rotation entry 4299 in the panel certificates modulo 83. -/
def e83_4299 : Entry := ⟨((990,-726,207),(-570,-495,990),(495,882,726)),0,5,68⟩
/-- Rotation entry 4300 in the panel certificates modulo 83. -/
def e83_4300 : Entry := ⟨((1050,-369,558),(-450,-1158,81),(495,-270,-1110)),0,5,71⟩
/-- Rotation entry 4301 in the panel certificates modulo 83. -/
def e83_4301 : Entry := ⟨((1215,138,234),(-270,495,1110),(30,-1134,513)),0,5,80⟩
/-- Rotation entry 4302 in the panel certificates modulo 83. -/
def e83_4302 : Entry := ⟨((-653,-404,-980),(700,700,-755),(796,-947,-140)),1,1,31⟩
/-- Rotation entry 4303 in the panel certificates modulo 83. -/
def e83_4303 : Entry := ⟨((-620,565,-920),(-205,980,740),(-1060,-520,395)),1,0,6⟩
/-- Rotation entry 4304 in the panel certificates modulo 83. -/
def e83_4304 : Entry := ⟨((-835,80,920),(880,445,760),(-280,1160,-355)),1,0,16⟩
/-- Rotation entry 4305 in the panel certificates modulo 83. -/
def e83_4305 : Entry := ⟨((-835,920,80),(880,760,445),(280,355,-1160)),1,0,19⟩
/-- Rotation entry 4306 in the panel certificates modulo 83. -/
def e83_4306 : Entry := ⟨((-380,-245,-1160),(1180,40,-395),(115,-1220,220)),1,0,64⟩
/-- Rotation entry 4307 in the panel certificates modulo 83. -/
def e83_4307 : Entry := ⟨((-1089,198,570),(-402,639,-990),(-450,-1050,-495)),0,1,22⟩
/-- Rotation entry 4308 in the panel certificates modulo 83. -/
def e83_4308 : Entry := ⟨((-752,835,-536),(740,920,395),(661,-80,-1052)),1,2,34⟩
/-- Rotation entry 4309 in the panel certificates modulo 83. -/
def e83_4309 : Entry := ⟨((-620,-920,565),(-205,740,980),(-1060,395,-520)),1,0,9⟩
/-- Rotation entry 4310 in the panel certificates modulo 83. -/
def e83_4310 : Entry := ⟨((-1089,570,198),(-402,-990,639),(-450,-495,-1050)),0,2,25⟩
/-- Rotation entry 4311 in the panel certificates modulo 83. -/
def e83_4311 : Entry := ⟨((-752,-536,835),(740,395,920),(661,-1052,-80)),1,1,36⟩
/-- Rotation entry 4312 in the panel certificates modulo 83. -/
def e83_4312 : Entry := ⟨((-653,-980,-404),(700,-755,700),(796,-140,-947)),1,2,29⟩
/-- Rotation entry 4313 in the panel certificates modulo 83. -/
def e83_4313 : Entry := ⟨((-830,-166,913),(830,415,830),(-415,1162,-166)),3,6,0⟩
/-- Rotation entry 4314 in the panel certificates modulo 83. -/
def e83_4314 : Entry := ⟨((-591,1062,270),(738,159,990),(810,630,-705)),0,1,53⟩
/-- Rotation entry 4315 in the panel certificates modulo 83. -/
def e83_4315 : Entry := ⟨((-450,630,-975),(-234,975,738),(-1137,-450,234)),0,2,20⟩
/-- Rotation entry 4316 in the panel certificates modulo 83. -/
def e83_4316 : Entry := ⟨((-1062,-270,-591),(630,-705,-810),(-159,-990,738)),0,2,48⟩
/-- Rotation entry 4317 in the panel certificates modulo 83. -/
def e83_4317 : Entry := ⟨((81,810,-942),(30,-945,-810),(-1242,30,-81)),0,2,53⟩
/-- Rotation entry 4318 in the panel certificates modulo 83. -/
def e83_4318 : Entry := ⟨((-1062,270,-591),(159,-990,-738),(-630,-705,810)),0,2,55⟩
/-- Rotation entry 4319 in the panel certificates modulo 83. -/
def e83_4319 : Entry := ⟨((-726,-990,207),(882,-495,726),(495,-570,-990)),0,2,84⟩
/-- Rotation entry 4320 in the panel certificates modulo 83. -/
def e83_4320 : Entry := ⟨((-975,-738,234),(630,-975,-450),(450,-234,1137)),0,6,8⟩
/-- Rotation entry 4321 in the panel certificates modulo 83. -/
def e83_4321 : Entry := ⟨((-225,1218,126),(-630,-225,1050),(-1050,-126,-657)),0,6,22⟩
/-- Rotation entry 4322 in the panel certificates modulo 83. -/
def e83_4322 : Entry := ⟨((-975,18,-774),(450,1026,-543),(630,-705,-810)),0,6,48⟩
/-- Rotation entry 4323 in the panel certificates modulo 83. -/
def e83_4323 : Entry := ⟨((-830,913,-166),(830,830,415),(-415,-166,1162)),2,5,0⟩
/-- Rotation entry 4324 in the panel certificates modulo 83. -/
def e83_4324 : Entry := ⟨((-450,-975,630),(-234,738,975),(-1137,234,-450)),0,1,18⟩
/-- Rotation entry 4325 in the panel certificates modulo 83. -/
def e83_4325 : Entry := ⟨((-1062,-591,270),(159,-738,-990),(-630,810,-705)),0,1,45⟩
/-- Rotation entry 4326 in the panel certificates modulo 83. -/
def e83_4326 : Entry := ⟨((81,-942,810),(30,-810,-945),(-1242,-81,30)),0,1,47⟩
/-- Rotation entry 4327 in the panel certificates modulo 83. -/
def e83_4327 : Entry := ⟨((-1062,-591,-270),(630,-810,-705),(-159,738,-990)),0,1,51⟩
/-- Rotation entry 4328 in the panel certificates modulo 83. -/
def e83_4328 : Entry := ⟨((-726,207,-990),(882,726,-495),(495,-990,-570)),0,1,66⟩
/-- Rotation entry 4329 in the panel certificates modulo 83. -/
def e83_4329 : Entry := ⟨((-591,270,1062),(738,990,159),(810,-705,630)),0,2,47⟩
/-- Rotation entry 4330 in the panel certificates modulo 83. -/
def e83_4330 : Entry := ⟨((-975,234,-738),(630,-450,-975),(450,1137,-234)),0,5,11⟩
/-- Rotation entry 4331 in the panel certificates modulo 83. -/
def e83_4331 : Entry := ⟨((-225,126,1218),(-630,1050,-225),(-1050,-657,-126)),0,5,25⟩
/-- Rotation entry 4332 in the panel certificates modulo 83. -/
def e83_4332 : Entry := ⟨((-975,-774,18),(450,-543,1026),(630,-810,-705)),0,5,51⟩
/-- Rotation entry 4333 in the panel certificates modulo 83. -/
def e83_4333 : Entry := ⟨((-1000,-700,245),(-224,-107,-1220),(-707,1024,40)),1,1,29⟩
/-- Rotation entry 4334 in the panel certificates modulo 83. -/
def e83_4334 : Entry := ⟨((-270,1215,-30),(927,186,-810),(-786,-198,-945)),0,1,1⟩
/-- Rotation entry 4335 in the panel certificates modulo 83. -/
def e83_4335 : Entry := ⟨((30,1215,-270),(1134,-138,-495),(513,234,1110)),0,1,34⟩
/-- Rotation entry 4336 in the panel certificates modulo 83. -/
def e83_4336 : Entry := ⟨((1215,270,30),(198,-786,-945),(-186,927,-810)),0,1,36⟩
/-- Rotation entry 4337 in the panel certificates modulo 83. -/
def e83_4337 : Entry := ⟨((990,495,570),(-207,-726,990),(-726,882,495)),0,1,77⟩
/-- Rotation entry 4338 in the panel certificates modulo 83. -/
def e83_4338 : Entry := ⟨((-378,705,954),(-1185,-270,-270),(54,-990,753)),0,3,1⟩
/-- Rotation entry 4339 in the panel certificates modulo 83. -/
def e83_4339 : Entry := ⟨((-378,954,705),(-1185,-270,-270),(54,753,-990)),0,4,1⟩
/-- Rotation entry 4340 in the panel certificates modulo 83. -/
def e83_4340 : Entry := ⟨((1215,30,270),(234,513,-1110),(-138,1134,495)),0,4,34⟩
/-- Rotation entry 4341 in the panel certificates modulo 83. -/
def e83_4341 : Entry := ⟨((-270,1185,270),(-954,-378,705),(753,-54,990)),0,4,36⟩
/-- Rotation entry 4342 in the panel certificates modulo 83. -/
def e83_4342 : Entry := ⟨((80,920,835),(-1160,355,-280),(445,760,-880)),2,0,28⟩
/-- Rotation entry 4343 in the panel certificates modulo 83. -/
def e83_4343 : Entry := ⟨((740,920,-395),(-980,565,-520),(205,-620,-1060)),2,0,33⟩
/-- Rotation entry 4344 in the panel certificates modulo 83. -/
def e83_4344 : Entry := ⟨((920,740,-395),(620,-205,1060),(565,-980,-520)),2,0,34⟩
/-- Rotation entry 4345 in the panel certificates modulo 83. -/
def e83_4345 : Entry := ⟨((760,355,920),(880,280,-835),(-445,1160,-80)),2,0,48⟩
/-- Rotation entry 4346 in the panel certificates modulo 83. -/
def e83_4346 : Entry := ⟨((402,639,-990),(-1089,-198,-570),(450,-1050,-495)),0,4,27⟩
/-- Rotation entry 4347 in the panel certificates modulo 83. -/
def e83_4347 : Entry := ⟨((-207,726,-990),(-726,-882,-495),(-990,495,570)),0,4,76⟩
/-- Rotation entry 4348 in the panel certificates modulo 83. -/
def e83_4348 : Entry := ⟨((-207,726,990),(-726,-882,495),(990,-495,570)),0,4,79⟩
/-- Rotation entry 4349 in the panel certificates modulo 83. -/
def e83_4349 : Entry := ⟨((-705,1026,18),(-810,-543,-774),(-630,-450,975)),0,5,5⟩
/-- Rotation entry 4350 in the panel certificates modulo 83. -/
def e83_4350 : Entry := ⟨((990,-54,753),(705,-378,-954),(270,1185,-270)),0,5,30⟩
/-- Rotation entry 4351 in the panel certificates modulo 83. -/
def e83_4351 : Entry := ⟨((-35,880,-880),(-1232,-149,-100),(-176,868,875)),2,4,3⟩
/-- Rotation entry 4352 in the panel certificates modulo 83. -/
def e83_4352 : Entry := ⟨((1000,700,245),(-245,700,-1000),(-700,755,700)),2,0,30⟩
/-- Rotation entry 4353 in the panel certificates modulo 83. -/
def e83_4353 : Entry := ⟨((-875,880,-100),(-380,-500,-1075),(-800,-725,620)),2,0,61⟩
/-- Rotation entry 4354 in the panel certificates modulo 83. -/
def e83_4354 : Entry := ⟨((-380,1075,500),(875,-100,880),(800,620,-725)),2,0,71⟩
/-- Rotation entry 4355 in the panel certificates modulo 83. -/
def e83_4355 : Entry := ⟨((810,-30,-945),(-942,81,-810),(81,1242,30)),0,4,58⟩
/-- Rotation entry 4356 in the panel certificates modulo 83. -/
def e83_4356 : Entry := ⟨((-513,1134,-30),(-1110,-495,270),(234,138,1215)),0,4,67⟩
/-- Rotation entry 4357 in the panel certificates modulo 83. -/
def e83_4357 : Entry := ⟨((-558,369,-1050),(-1110,-270,495),(-81,1158,450)),0,4,83⟩
/-- Rotation entry 4358 in the panel certificates modulo 83. -/
def e83_4358 : Entry := ⟨((-395,1060,-520),(-292,-619,-1040),(1144,208,-445)),2,4,27⟩
/-- Rotation entry 4359 in the panel certificates modulo 83. -/
def e83_4359 : Entry := ⟨((-220,380,1165),(1045,-560,380),(640,1045,-220)),2,0,8⟩
/-- Rotation entry 4360 in the panel certificates modulo 83. -/
def e83_4360 : Entry := ⟨((-1085,520,320),(320,1040,-605),(520,445,1040)),2,0,67⟩
/-- Rotation entry 4361 in the panel certificates modulo 83. -/
def e83_4361 : Entry := ⟨((-63,666,-1050),(1134,462,225),(-510,945,630)),0,1,44⟩
/-- Rotation entry 4362 in the panel certificates modulo 83. -/
def e83_4362 : Entry := ⟨((-705,810,-630),(1026,543,-450),(18,774,975)),0,1,58⟩
/-- Rotation entry 4363 in the panel certificates modulo 83. -/
def e83_4363 : Entry := ⟨((1089,402,450),(198,639,-1050),(-570,990,495)),0,1,65⟩
/-- Rotation entry 4364 in the panel certificates modulo 83. -/
def e83_4364 : Entry := ⟨((882,726,495),(495,-990,570),(-726,207,990)),0,1,83⟩
/-- Rotation entry 4365 in the panel certificates modulo 83. -/
def e83_4365 : Entry := ⟨((450,630,-975),(-1137,450,-234),(234,975,738)),0,3,13⟩
/-- Rotation entry 4366 in the panel certificates modulo 83. -/
def e83_4366 : Entry := ⟨((-159,630,1062),(-990,-705,270),(738,-810,591)),0,3,65⟩
/-- Rotation entry 4367 in the panel certificates modulo 83. -/
def e83_4367 : Entry := ⟨((-1062,630,-159),(-270,-705,-990),(591,810,-738)),0,3,83⟩
/-- Rotation entry 4368 in the panel certificates modulo 83. -/
def e83_4368 : Entry := ⟨((558,-369,1050),(-1110,-270,495),(-81,1158,450)),0,4,83⟩
/-- Rotation entry 4369 in the panel certificates modulo 83. -/
def e83_4369 : Entry := ⟨((630,945,510),(-225,-462,1134),(-1050,666,63)),0,5,58⟩
/-- Rotation entry 4370 in the panel certificates modulo 83. -/
def e83_4370 : Entry := ⟨((-136,-373,1180),(1123,-536,-40),(520,1060,395)),2,1,13⟩
/-- Rotation entry 4371 in the panel certificates modulo 83. -/
def e83_4371 : Entry := ⟨((-796,947,-140),(-700,-700,-755),(653,404,-980)),2,1,32⟩
/-- Rotation entry 4372 in the panel certificates modulo 83. -/
def e83_4372 : Entry := ⟨((-397,1004,-620),(4,-653,-1060),(-1180,-340,205)),2,1,19⟩
/-- Rotation entry 4373 in the panel certificates modulo 83. -/
def e83_4373 : Entry := ⟨((-666,-462,945),(-1050,225,-630),(-63,1134,510)),0,4,19⟩
/-- Rotation entry 4374 in the panel certificates modulo 83. -/
def e83_4374 : Entry := ⟨((1215,-30,270),(-138,-1134,495),(-234,513,1110)),0,1,32⟩
/-- Rotation entry 4375 in the panel certificates modulo 83. -/
def e83_4375 : Entry := ⟨((-1215,270,30),(-186,-927,810),(198,786,945)),0,4,29⟩
/-- Rotation entry 4376 in the panel certificates modulo 83. -/
def e83_4376 : Entry := ⟨((-235,1220,-80),(-320,-140,-1195),(-1180,-205,340)),2,0,17⟩
/-- Rotation entry 4377 in the panel certificates modulo 83. -/
def e83_4377 : Entry := ⟨((81,-30,1242),(-810,-945,30),(942,-810,-81)),0,3,57⟩
/-- Rotation entry 4378 in the panel certificates modulo 83. -/
def e83_4378 : Entry := ⟨((450,1050,495),(-81,558,-1110),(-1158,369,270)),0,4,22⟩
/-- Rotation entry 4379 in the panel certificates modulo 83. -/
def e83_4379 : Entry := ⟨((-927,786,-270),(-186,198,1215),(810,945,-30)),0,4,57⟩
/-- Rotation entry 4380 in the panel certificates modulo 83. -/
def e83_4380 : Entry := ⟨((1134,513,30),(138,-234,-1215),(495,-1110,270)),0,4,69⟩
/-- Rotation entry 4381 in the panel certificates modulo 83. -/
def e83_4381 : Entry := ⟨((630,945,510),(1050,-666,-63),(225,462,-1134)),0,5,58⟩
/-- Rotation entry 4382 in the panel certificates modulo 83. -/
def e83_4382 : Entry := ⟨((-495,1110,-270),(450,-81,-1158),(-1050,-558,-369)),0,5,69⟩
/-- Rotation entry 4383 in the panel certificates modulo 83. -/
def e83_4383 : Entry := ⟨((726,990,207),(882,-495,-726),(495,-570,990)),0,3,67⟩
/-- Rotation entry 4384 in the panel certificates modulo 83. -/
def e83_4384 : Entry := ⟨((-1062,591,-270),(-159,-738,-990),(-630,-810,705)),0,4,44⟩
/-- Rotation entry 4385 in the panel certificates modulo 83. -/
def e83_4385 : Entry := ⟨((81,942,810),(1242,-81,-30),(-30,-810,945)),0,4,56⟩
/-- Rotation entry 4386 in the panel certificates modulo 83. -/
def e83_4386 : Entry := ⟨((570,990,495),(198,-639,1050),(-1089,402,450)),0,4,64⟩
/-- Rotation entry 4387 in the panel certificates modulo 83. -/
def e83_4387 : Entry := ⟨((-380,1045,-560),(-220,-640,-1045),(1165,220,-380)),1,0,13⟩
/-- Rotation entry 4388 in the panel certificates modulo 83. -/
def e83_4388 : Entry := ⟨((-1220,235,-80),(-205,-1180,-340),(-140,-320,1195)),1,0,25⟩
/-- Rotation entry 4389 in the panel certificates modulo 83. -/
def e83_4389 : Entry := ⟨((395,1160,-220),(40,-245,-1220),(-1180,380,-115)),1,0,54⟩
/-- Rotation entry 4390 in the panel certificates modulo 83. -/
def e83_4390 : Entry := ⟨((-280,1205,140),(980,140,755),(715,280,-980)),1,0,78⟩
/-- Rotation entry 4391 in the panel certificates modulo 83. -/
def e83_4391 : Entry := ⟨((755,980,140),(-140,280,-1205),(-980,715,280)),1,0,83⟩
/-- Rotation entry 4392 in the panel certificates modulo 83. -/
def e83_4392 : Entry := ⟨((402,990,639),(1089,-570,198),(450,495,-1050)),0,3,26⟩
/-- Rotation entry 4393 in the panel certificates modulo 83. -/
def e83_4393 : Entry := ⟨((-159,990,-738),(-630,-705,-810),(-1062,270,591)),0,3,41⟩
/-- Rotation entry 4394 in the panel certificates modulo 83. -/
def e83_4394 : Entry := ⟨((-450,975,-630),(-1137,-234,450),(234,738,975)),0,4,15⟩
/-- Rotation entry 4395 in the panel certificates modulo 83. -/
def e83_4395 : Entry := ⟨((-666,945,-462),(-1050,-630,225),(-63,510,1134)),0,3,16⟩
/-- Rotation entry 4396 in the panel certificates modulo 83. -/
def e83_4396 : Entry := ⟨((-397,-620,1004),(4,-1060,-653),(-1180,205,-340)),3,2,16⟩
/-- Rotation entry 4397 in the panel certificates modulo 83. -/
def e83_4397 : Entry := ⟨((1215,270,-30),(-138,495,-1134),(-234,1110,513)),0,2,35⟩
/-- Rotation entry 4398 in the panel certificates modulo 83. -/
def e83_4398 : Entry := ⟨((-220,1165,380),(1045,380,-560),(640,-220,1045)),3,0,11⟩
/-- Rotation entry 4399 in the panel certificates modulo 83. -/
def e83_4399 : Entry := ⟨((-235,-80,1220),(-320,-1195,-140),(-1180,340,-205)),3,0,14⟩
/-- Rotation entry 4400 in the panel certificates modulo 83. -/
def e83_4400 : Entry := ⟨((450,495,1050),(-81,-1110,558),(-1158,270,369)),0,3,25⟩
/-- Rotation entry 4401 in the panel certificates modulo 83. -/
def e83_4401 : Entry := ⟨((-927,-270,786),(-186,1215,198),(810,-30,945)),0,3,40⟩
/-- Rotation entry 4402 in the panel certificates modulo 83. -/
def e83_4402 : Entry := ⟨((1134,30,513),(138,-1215,-234),(495,270,-1110)),0,3,64⟩
/-- Rotation entry 4403 in the panel certificates modulo 83. -/
def e83_4403 : Entry := ⟨((630,510,945),(1050,-63,-666),(225,-1134,462)),0,6,38⟩
/-- Rotation entry 4404 in the panel certificates modulo 83. -/
def e83_4404 : Entry := ⟨((-495,-270,1110),(450,-1158,-81),(-1050,-369,-558)),0,6,64⟩
/-- Rotation entry 4405 in the panel certificates modulo 83. -/
def e83_4405 : Entry := ⟨((-270,-30,1215),(927,-810,186),(-786,-945,-198)),0,2,1⟩
/-- Rotation entry 4406 in the panel certificates modulo 83. -/
def e83_4406 : Entry := ⟨((1215,30,270),(198,-945,-786),(-186,-810,927)),0,2,34⟩
/-- Rotation entry 4407 in the panel certificates modulo 83. -/
def e83_4407 : Entry := ⟨((30,-270,1215),(1134,-495,-138),(513,1110,234)),0,2,36⟩
/-- Rotation entry 4408 in the panel certificates modulo 83. -/
def e83_4408 : Entry := ⟨((990,570,495),(-207,990,-726),(-726,495,882)),0,2,75⟩
/-- Rotation entry 4409 in the panel certificates modulo 83. -/
def e83_4409 : Entry := ⟨((-270,-495,1110),(-369,-1050,-558),(1158,-450,81)),0,3,75⟩
/-- Rotation entry 4410 in the panel certificates modulo 83. -/
def e83_4410 : Entry := ⟨((80,835,920),(-1160,-280,355),(445,-880,760)),3,0,26⟩
/-- Rotation entry 4411 in the panel certificates modulo 83. -/
def e83_4411 : Entry := ⟨((740,-395,920),(-980,-520,565),(205,-1060,-620)),3,0,30⟩
/-- Rotation entry 4412 in the panel certificates modulo 83. -/
def e83_4412 : Entry := ⟨((920,-395,740),(620,1060,-205),(565,-520,-980)),3,0,36⟩
/-- Rotation entry 4413 in the panel certificates modulo 83. -/
def e83_4413 : Entry := ⟨((402,-990,639),(-1089,-570,-198),(450,-495,-1050)),0,3,24⟩
/-- Rotation entry 4414 in the panel certificates modulo 83. -/
def e83_4414 : Entry := ⟨((-705,18,1026),(-630,975,-450),(-810,-774,-543)),0,6,7⟩
/-- Rotation entry 4415 in the panel certificates modulo 83. -/
def e83_4415 : Entry := ⟨((990,753,-54),(705,-954,-378),(270,-270,1185)),0,6,33⟩
/-- Rotation entry 4416 in the panel certificates modulo 83. -/
def e83_4416 : Entry := ⟨((-35,-880,880),(-1232,-100,-149),(-176,875,868)),3,3,2⟩
/-- Rotation entry 4417 in the panel certificates modulo 83. -/
def e83_4417 : Entry := ⟨((-1085,320,520),(320,-605,1040),(520,1040,445)),3,0,82⟩
/-- Rotation entry 4418 in the panel certificates modulo 83. -/
def e83_4418 : Entry := ⟨((-705,-630,810),(1026,-450,543),(18,975,774)),0,2,38⟩
/-- Rotation entry 4419 in the panel certificates modulo 83. -/
def e83_4419 : Entry := ⟨((-63,-1050,666),(1134,225,462),(-510,630,945)),0,2,50⟩
/-- Rotation entry 4420 in the panel certificates modulo 83. -/
def e83_4420 : Entry := ⟨((882,495,726),(495,570,-990),(-726,990,207)),0,2,62⟩
/-- Rotation entry 4421 in the panel certificates modulo 83. -/
def e83_4421 : Entry := ⟨((558,1050,-369),(-1110,495,-270),(-81,450,1158)),0,3,62⟩
/-- Rotation entry 4422 in the panel certificates modulo 83. -/
def e83_4422 : Entry := ⟨((-1062,-159,630),(-270,-990,-705),(591,-738,810)),0,4,62⟩
/-- Rotation entry 4423 in the panel certificates modulo 83. -/
def e83_4423 : Entry := ⟨((-159,1062,630),(-990,270,-705),(738,591,-810)),0,4,72⟩
/-- Rotation entry 4424 in the panel certificates modulo 83. -/
def e83_4424 : Entry := ⟨((630,510,945),(-225,1134,-462),(-1050,63,666)),0,6,38⟩
/-- Rotation entry 4425 in the panel certificates modulo 83. -/
def e83_4425 : Entry := ⟨((-136,1180,-373),(1123,-40,-536),(520,395,1060)),3,2,15⟩
/-- Rotation entry 4426 in the panel certificates modulo 83. -/
def e83_4426 : Entry := ⟨((-796,-140,947),(-700,-755,-700),(653,-980,404)),3,2,35⟩
/-- Rotation entry 4427 in the panel certificates modulo 83. -/
def e83_4427 : Entry := ⟨((1000,245,700),(-245,-1000,700),(-700,700,755)),3,0,33⟩
/-- Rotation entry 4428 in the panel certificates modulo 83. -/
def e83_4428 : Entry := ⟨((-380,500,1075),(875,880,-100),(800,-725,620)),3,0,68⟩
/-- Rotation entry 4429 in the panel certificates modulo 83. -/
def e83_4429 : Entry := ⟨((-558,-1050,369),(-1110,495,-270),(-81,450,1158)),0,3,62⟩
/-- Rotation entry 4430 in the panel certificates modulo 83. -/
def e83_4430 : Entry := ⟨((-513,-30,1134),(-1110,270,-495),(234,1215,138)),0,3,82⟩
/-- Rotation entry 4431 in the panel certificates modulo 83. -/
def e83_4431 : Entry := ⟨((-395,-520,1060),(-292,-1040,-619),(1144,-445,208)),3,3,24⟩
/-- Rotation entry 4432 in the panel certificates modulo 83. -/
def e83_4432 : Entry := ⟨((-753,-990,54),(954,-705,378),(-270,270,1185)),0,3,34⟩
/-- Rotation entry 4433 in the panel certificates modulo 83. -/
def e83_4433 : Entry := ⟨((81,810,942),(1242,-30,-81),(-30,945,-810)),0,3,43⟩
/-- Rotation entry 4434 in the panel certificates modulo 83. -/
def e83_4434 : Entry := ⟨((570,495,990),(198,1050,-639),(-1089,450,402)),0,3,69⟩
/-- Rotation entry 4435 in the panel certificates modulo 83. -/
def e83_4435 : Entry := ⟨((-159,-630,1062),(-738,-810,-591),(990,-705,-270)),0,3,70⟩
/-- Rotation entry 4436 in the panel certificates modulo 83. -/
def e83_4436 : Entry := ⟨((234,1215,138),(-1110,270,-495),(-513,-30,1134)),0,3,82⟩
/-- Rotation entry 4437 in the panel certificates modulo 83. -/
def e83_4437 : Entry := ⟨((-380,-560,1045),(-220,-1045,-640),(1165,-380,220)),1,0,15⟩
/-- Rotation entry 4438 in the panel certificates modulo 83. -/
def e83_4438 : Entry := ⟨((-1220,-80,235),(-205,-340,-1180),(-140,1195,-320)),1,0,22⟩
/-- Rotation entry 4439 in the panel certificates modulo 83. -/
def e83_4439 : Entry := ⟨((395,-220,1160),(40,-1220,-245),(-1180,-115,380)),1,0,41⟩
/-- Rotation entry 4440 in the panel certificates modulo 83. -/
def e83_4440 : Entry := ⟨((-280,140,1205),(-980,-755,-140),(715,-980,280)),1,0,76⟩
/-- Rotation entry 4441 in the panel certificates modulo 83. -/
def e83_4441 : Entry := ⟨((-945,30,810),(-786,270,-927),(-198,-1215,-186)),0,3,54⟩
/-- Rotation entry 4442 in the panel certificates modulo 83. -/
def e83_4442 : Entry := ⟨((402,639,990),(1089,198,-570),(450,-1050,495)),0,4,28⟩
/-- Rotation entry 4443 in the panel certificates modulo 83. -/
def e83_4443 : Entry := ⟨((1245,0,0),(0,0,1245),(0,1245,0)),0,0,0⟩
/-- Rotation entry 4444 in the panel certificates modulo 83. -/
def e83_4444 : Entry := ⟨((747,996,0),(-996,747,0),(0,0,-1245)),0,1,0⟩
/-- Rotation entry 4445 in the panel certificates modulo 83. -/
def e83_4445 : Entry := ⟨((0,-747,996),(-1245,0,0),(0,996,747)),0,6,0⟩
/-- Rotation entry 4446 in the panel certificates modulo 83. -/
def e83_4446 : Entry := ⟨((-166,415,1162),(-830,830,-415),(913,830,-166)),4,2,0⟩
/-- Rotation entry 4447 in the panel certificates modulo 83. -/
def e83_4447 : Entry := ⟨((1185,270,-270),(-270,1215,30),(-270,-30,-1215)),0,0,2⟩
/-- Rotation entry 4448 in the panel certificates modulo 83. -/
def e83_4448 : Entry := ⟨((1185,-270,270),(270,-30,-1215),(-270,-1215,-30)),0,0,3⟩
/-- Rotation entry 4449 in the panel certificates modulo 83. -/
def e83_4449 : Entry := ⟨((1185,-270,-270),(-270,-1215,30),(270,-30,1215)),0,0,4⟩
/-- Rotation entry 4450 in the panel certificates modulo 83. -/
def e83_4450 : Entry := ⟨((225,1050,630),(630,450,-975),(1050,-495,450)),0,0,5⟩
/-- Rotation entry 4451 in the panel certificates modulo 83. -/
def e83_4451 : Entry := ⟨((1050,-495,-450),(-225,-1050,630),(630,450,975)),0,0,6⟩
/-- Rotation entry 4452 in the panel certificates modulo 83. -/
def e83_4452 : Entry := ⟨((630,-975,-450),(-225,-630,1050),(1050,450,495)),0,0,8⟩
/-- Rotation entry 4453 in the panel certificates modulo 83. -/
def e83_4453 : Entry := ⟨((630,975,-450),(225,-630,-1050),(1050,-450,495)),0,0,10⟩
/-- Rotation entry 4454 in the panel certificates modulo 83. -/
def e83_4454 : Entry := ⟨((225,-1050,630),(-1050,-495,-450),(-630,450,975)),0,0,11⟩
/-- Rotation entry 4455 in the panel certificates modulo 83. -/
def e83_4455 : Entry := ⟨((630,-450,975),(-1050,-495,450),(-225,1050,630)),0,0,12⟩
/-- Rotation entry 4456 in the panel certificates modulo 83. -/
def e83_4456 : Entry := ⟨((495,-1050,450),(-450,-630,-975),(-1050,-225,630)),0,0,14⟩
/-- Rotation entry 4457 in the panel certificates modulo 83. -/
def e83_4457 : Entry := ⟨((1050,630,-225),(-450,975,630),(-495,450,-1050)),0,0,16⟩
/-- Rotation entry 4458 in the panel certificates modulo 83. -/
def e83_4458 : Entry := ⟨((450,-630,975),(-1050,225,630),(495,1050,450)),0,0,20⟩
/-- Rotation entry 4459 in the panel certificates modulo 83. -/
def e83_4459 : Entry := ⟨((450,1050,495),(-975,630,-450),(630,225,-1050)),0,0,22⟩
/-- Rotation entry 4460 in the panel certificates modulo 83. -/
def e83_4460 : Entry := ⟨((630,1050,225),(-450,495,-1050),(975,-450,-630)),0,0,23⟩
/-- Rotation entry 4461 in the panel certificates modulo 83. -/
def e83_4461 : Entry := ⟨((-450,495,1050),(630,1050,-225),(975,-450,630)),0,0,24⟩
/-- Rotation entry 4462 in the panel certificates modulo 83. -/
def e83_4462 : Entry := ⟨((630,-1050,225),(-975,-450,630),(450,495,1050)),0,0,25⟩
/-- Rotation entry 4463 in the panel certificates modulo 83. -/
def e83_4463 : Entry := ⟨((975,450,630),(450,495,-1050),(630,-1050,-225)),0,0,26⟩
/-- Rotation entry 4464 in the panel certificates modulo 83. -/
def e83_4464 : Entry := ⟨((975,630,450),(630,-225,-1050),(450,-1050,495)),0,0,28⟩
/-- Rotation entry 4465 in the panel certificates modulo 83. -/
def e83_4465 : Entry := ⟨((270,270,1185),(-1215,30,270),(-30,1215,-270)),0,0,31⟩
/-- Rotation entry 4466 in the panel certificates modulo 83. -/
def e83_4466 : Entry := ⟨((705,630,-810),(810,-945,-30),(630,510,945)),0,0,38⟩
/-- Rotation entry 4467 in the panel certificates modulo 83. -/
def e83_4467 : Entry := ⟨((705,-630,810),(-630,510,945),(810,945,30)),0,0,39⟩
/-- Rotation entry 4468 in the panel certificates modulo 83. -/
def e83_4468 : Entry := ⟨((-510,-630,945),(-945,810,30),(630,705,810)),0,0,41⟩
/-- Rotation entry 4469 in the panel certificates modulo 83. -/
def e83_4469 : Entry := ⟨((945,-30,810),(-630,-810,705),(-510,945,630)),0,0,44⟩
/-- Rotation entry 4470 in the panel certificates modulo 83. -/
def e83_4470 : Entry := ⟨((510,945,630),(-945,-30,810),(-630,810,-705)),0,0,45⟩
/-- Rotation entry 4471 in the panel certificates modulo 83. -/
def e83_4471 : Entry := ⟨((945,630,-510),(30,-810,-945),(810,-705,630)),0,0,47⟩
/-- Rotation entry 4472 in the panel certificates modulo 83. -/
def e83_4472 : Entry := ⟨((945,810,30),(-510,630,-945),(630,-705,-810)),0,0,48⟩
/-- Rotation entry 4473 in the panel certificates modulo 83. -/
def e83_4473 : Entry := ⟨((810,-630,705),(-30,-945,-810),(-945,-510,630)),0,0,52⟩
/-- Rotation entry 4474 in the panel certificates modulo 83. -/
def e83_4474 : Entry := ⟨((630,810,705),(-510,945,-630),(-945,30,810)),0,0,54⟩
/-- Rotation entry 4475 in the panel certificates modulo 83. -/
def e83_4475 : Entry := ⟨((810,705,630),(-945,630,510),(30,810,-945)),0,0,56⟩
/-- Rotation entry 4476 in the panel certificates modulo 83. -/
def e83_4476 : Entry := ⟨((705,630,810),(-810,945,-30),(630,510,-945)),0,0,60⟩
/-- Rotation entry 4477 in the panel certificates modulo 83. -/
def e83_4477 : Entry := ⟨((990,-270,-705),(-495,-1110,-270),(570,-495,990)),0,0,61⟩
/-- Rotation entry 4478 in the panel certificates modulo 83. -/
def e83_4478 : Entry := ⟨((-495,-270,1110),(-990,705,-270),(570,990,495)),0,0,64⟩
/-- Rotation entry 4479 in the panel certificates modulo 83. -/
def e83_4479 : Entry := ⟨((1110,495,-270),(-495,570,-990),(270,-990,-705)),0,0,67⟩
/-- Rotation entry 4480 in the panel certificates modulo 83. -/
def e83_4480 : Entry := ⟨((-705,270,990),(-270,1110,-495),(990,495,570)),0,0,77⟩
/-- Rotation entry 4481 in the panel certificates modulo 83. -/
def e83_4481 : Entry := ⟨((1045,-560,-380),(220,-380,1165),(640,1045,220)),1,0,7⟩
/-- Rotation entry 4482 in the panel certificates modulo 83. -/
def e83_4482 : Entry := ⟨((-320,-140,1195),(-1180,-205,-340),(-235,1220,80)),1,0,18⟩
/-- Rotation entry 4483 in the panel certificates modulo 83. -/
def e83_4483 : Entry := ⟨((1045,640,220),(-380,220,1165),(-560,1045,-380)),1,0,21⟩
/-- Rotation entry 4484 in the panel certificates modulo 83. -/
def e83_4484 : Entry := ⟨((-245,700,1000),(-700,755,-700),(1000,700,-245)),1,0,29⟩
/-- Rotation entry 4485 in the panel certificates modulo 83. -/
def e83_4485 : Entry := ⟨((-620,205,1060),(-565,980,-520),(920,740,395)),1,0,33⟩
/-- Rotation entry 4486 in the panel certificates modulo 83. -/
def e83_4486 : Entry := ⟨((-605,880,640),(640,880,-605),(880,-35,880)),1,0,35⟩
/-- Rotation entry 4487 in the panel certificates modulo 83. -/
def e83_4487 : Entry := ⟨((-205,-1060,620),(980,-520,-565),(740,395,920)),1,0,36⟩
/-- Rotation entry 4488 in the panel certificates modulo 83. -/
def e83_4488 : Entry := ⟨((1220,245,-40),(220,-1160,-395),(115,-380,1180)),1,0,37⟩
/-- Rotation entry 4489 in the panel certificates modulo 83. -/
def e83_4489 : Entry := ⟨((355,-920,760),(-1160,-80,445),(280,835,880)),1,0,40⟩
/-- Rotation entry 4490 in the panel certificates modulo 83. -/
def e83_4490 : Entry := ⟨((1160,-445,80),(-355,-760,920),(-280,-880,-835)),1,0,57⟩
/-- Rotation entry 4491 in the panel certificates modulo 83. -/
def e83_4491 : Entry := ⟨((725,-880,500),(-800,-875,-380),(620,-100,-1075)),1,0,59⟩
/-- Rotation entry 4492 in the panel certificates modulo 83. -/
def e83_4492 : Entry := ⟨((140,1205,-280),(980,-280,-715),(755,140,980)),1,0,62⟩
/-- Rotation entry 4493 in the panel certificates modulo 83. -/
def e83_4493 : Entry := ⟨((715,-980,280),(280,-140,-1205),(-980,-755,-140)),1,0,76⟩
/-- Rotation entry 4494 in the panel certificates modulo 83. -/
def e83_4494 : Entry := ⟨((-520,-445,1040),(320,1040,605),(1085,-520,320)),1,0,84⟩
/-- Rotation entry 4495 in the panel certificates modulo 83. -/
def e83_4495 : Entry := ⟨((1242,30,81),(30,945,-810),(81,-810,-942)),0,2,46⟩
/-- Rotation entry 4496 in the panel certificates modulo 83. -/
def e83_4496 : Entry := ⟨((945,30,810),(-786,-270,927),(-198,1215,186)),0,2,51⟩
/-- Rotation entry 4497 in the panel certificates modulo 83. -/
def e83_4497 : Entry := ⟨((996,747,0),(0,0,-1245),(747,-996,0)),0,4,0⟩
/-- Rotation entry 4498 in the panel certificates modulo 83. -/
def e83_4498 : Entry := ⟨((415,-830,-830),(166,-830,913),(1162,415,166)),1,2,0⟩
/-- Rotation entry 4499 in the panel certificates modulo 83. -/
def e83_4499 : Entry := ⟨((-830,-415,830),(166,-1162,-415),(913,-166,830)),4,1,0⟩
/-- Rotation entry 4500 in the panel certificates modulo 83. -/
def e83_4500 : Entry := ⟨((270,-1215,30),(270,30,-1215),(-1185,-270,-270)),0,0,1⟩
/-- Rotation entry 4501 in the panel certificates modulo 83. -/
def e83_4501 : Entry := ⟨((-450,-975,630),(-1050,630,225),(495,450,1050)),0,0,18⟩
/-- Rotation entry 4502 in the panel certificates modulo 83. -/
def e83_4502 : Entry := ⟨((30,-1215,-270),(-270,-270,1185),(1215,-30,270)),0,0,32⟩
/-- Rotation entry 4503 in the panel certificates modulo 83. -/
def e83_4503 : Entry := ⟨((-270,270,1185),(30,1215,-270),(1215,30,270)),0,0,34⟩
/-- Rotation entry 4504 in the panel certificates modulo 83. -/
def e83_4504 : Entry := ⟨((270,-1185,270),(30,-270,-1215),(-1215,-270,30)),0,0,35⟩
/-- Rotation entry 4505 in the panel certificates modulo 83. -/
def e83_4505 : Entry := ⟨((630,-945,510),(810,30,-945),(-705,-810,-630)),0,0,37⟩
/-- Rotation entry 4506 in the panel certificates modulo 83. -/
def e83_4506 : Entry := ⟨((810,-945,-30),(705,630,-810),(-630,-510,-945)),0,0,38⟩
/-- Rotation entry 4507 in the panel certificates modulo 83. -/
def e83_4507 : Entry := ⟨((810,-630,-705),(-945,-510,-630),(-30,-945,810)),0,0,46⟩
/-- Rotation entry 4508 in the panel certificates modulo 83. -/
def e83_4508 : Entry := ⟨((630,705,-810),(-510,-630,-945),(945,-810,30)),0,0,55⟩
/-- Rotation entry 4509 in the panel certificates modulo 83. -/
def e83_4509 : Entry := ⟨((810,30,945),(705,810,-630),(630,-945,-510)),0,0,59⟩
/-- Rotation entry 4510 in the panel certificates modulo 83. -/
def e83_4510 : Entry := ⟨((-270,-990,-705),(-495,-570,990),(1110,-495,270)),0,0,62⟩
/-- Rotation entry 4511 in the panel certificates modulo 83. -/
def e83_4511 : Entry := ⟨((270,-705,990),(495,990,570),(1110,-270,-495)),0,0,63⟩
/-- Rotation entry 4512 in the panel certificates modulo 83. -/
def e83_4512 : Entry := ⟨((495,-1110,-270),(-990,-270,-705),(-570,-495,990)),0,0,68⟩
/-- Rotation entry 4513 in the panel certificates modulo 83. -/
def e83_4513 : Entry := ⟨((990,-495,570),(270,1110,495),(705,270,-990)),0,0,79⟩
/-- Rotation entry 4514 in the panel certificates modulo 83. -/
def e83_4514 : Entry := ⟨((270,-705,-990),(-495,-990,570),(1110,-270,495)),0,0,82⟩
/-- Rotation entry 4515 in the panel certificates modulo 83. -/
def e83_4515 : Entry := ⟨((1110,270,-495),(-270,-705,-990),(495,-990,570)),0,0,83⟩
/-- Rotation entry 4516 in the panel certificates modulo 83. -/
def e83_4516 : Entry := ⟨((1220,80,-235),(140,-1195,320),(205,340,1180)),1,0,22⟩
/-- Rotation entry 4517 in the panel certificates modulo 83. -/
def e83_4517 : Entry := ⟨((355,-920,760),(280,835,880),(-1160,-80,445)),1,0,40⟩
/-- Rotation entry 4518 in the panel certificates modulo 83. -/
def e83_4518 : Entry := ⟨((880,-880,35),(640,605,-880),(-605,-640,-880)),4,0,33⟩
/-- Rotation entry 4519 in the panel certificates modulo 83. -/
def e83_4519 : Entry := ⟨((-115,-380,1180),(-220,-1160,-395),(1220,-245,40)),4,0,40⟩
/-- Rotation entry 4520 in the panel certificates modulo 83. -/
def e83_4520 : Entry := ⟨((445,80,1160),(-880,835,280),(760,920,-355)),4,0,45⟩
/-- Rotation entry 4521 in the panel certificates modulo 83. -/
def e83_4521 : Entry := ⟨((40,245,1220),(1180,380,-115),(395,-1160,220)),4,0,51⟩
/-- Rotation entry 4522 in the panel certificates modulo 83. -/
def e83_4522 : Entry := ⟨((725,880,-500),(-620,-100,-1075),(800,-875,-380)),4,0,58⟩
/-- Rotation entry 4523 in the panel certificates modulo 83. -/
def e83_4523 : Entry := ⟨((245,-1160,-380),(-40,-395,1180),(1220,220,115)),4,0,76⟩
/-- Rotation entry 4524 in the panel certificates modulo 83. -/
def e83_4524 : Entry := ⟨((220,-115,1220),(-395,-1180,-40),(-1160,380,245)),4,0,84⟩
/-- Rotation entry 4525 in the panel certificates modulo 83. -/
def e83_4525 : Entry := ⟨((270,1185,270),(-753,-54,990),(954,-378,705)),0,1,29⟩
/-- Rotation entry 4526 in the panel certificates modulo 83. -/
def e83_4526 : Entry := ⟨((513,234,-1110),(30,1215,270),(1134,-138,495)),0,1,33⟩
/-- Rotation entry 4527 in the panel certificates modulo 83. -/
def e83_4527 : Entry := ⟨((630,-810,705),(159,-738,-990),(1062,591,-270)),0,1,45⟩
/-- Rotation entry 4528 in the panel certificates modulo 83. -/
def e83_4528 : Entry := ⟨((1062,591,270),(-159,738,-990),(-630,810,705)),0,1,51⟩
/-- Rotation entry 4529 in the panel certificates modulo 83. -/
def e83_4529 : Entry := ⟨((810,-927,-186),(-945,-786,-198),(30,270,-1215)),0,5,29⟩
/-- Rotation entry 4530 in the panel certificates modulo 83. -/
def e83_4530 : Entry := ⟨((-30,-1215,-270),(-810,-186,927),(945,-198,786)),0,5,33⟩
/-- Rotation entry 4531 in the panel certificates modulo 83. -/
def e83_4531 : Entry := ⟨((810,927,186),(-30,270,-1215),(945,-786,-198)),0,5,36⟩
/-- Rotation entry 4532 in the panel certificates modulo 83. -/
def e83_4532 : Entry := ⟨((945,30,-810),(30,1242,81),(810,-81,942)),0,5,45⟩
/-- Rotation entry 4533 in the panel certificates modulo 83. -/
def e83_4533 : Entry := ⟨((450,-543,1026),(630,-810,-705),(-975,-774,18)),0,5,51⟩
/-- Rotation entry 4534 in the panel certificates modulo 83. -/
def e83_4534 : Entry := ⟨((225,1134,462),(1050,63,-666),(630,-510,945)),0,5,57⟩
/-- Rotation entry 4535 in the panel certificates modulo 83. -/
def e83_4535 : Entry := ⟨((395,-1052,-536),(740,661,-752),(920,-80,835)),4,5,7⟩
/-- Rotation entry 4536 in the panel certificates modulo 83. -/
def e83_4536 : Entry := ⟨((990,495,-570),(-207,-726,-990),(726,-882,495)),0,1,74⟩
/-- Rotation entry 4537 in the panel certificates modulo 83. -/
def e83_4537 : Entry := ⟨((1110,234,-513),(-270,1215,-30),(495,138,1134)),0,5,1⟩
/-- Rotation entry 4538 in the panel certificates modulo 83. -/
def e83_4538 : Entry := ⟨((975,738,234),(-450,234,1137),(-630,975,-450)),0,5,7⟩
/-- Rotation entry 4539 in the panel certificates modulo 83. -/
def e83_4539 : Entry := ⟨((980,-280,-715),(140,1205,-280),(-755,-140,-980)),1,0,62⟩
/-- Rotation entry 4540 in the panel certificates modulo 83. -/
def e83_4540 : Entry := ⟨((880,875,-100),(-725,800,620),(-500,380,-1075)),4,0,62⟩
/-- Rotation entry 4541 in the panel certificates modulo 83. -/
def e83_4541 : Entry := ⟨((-415,830,830),(166,913,-830),(1162,166,415)),1,1,0⟩
/-- Rotation entry 4542 in the panel certificates modulo 83. -/
def e83_4542 : Entry := ⟨((166,-1162,-415),(-830,-415,830),(913,-166,830)),4,1,0⟩
/-- Rotation entry 4543 in the panel certificates modulo 83. -/
def e83_4543 : Entry := ⟨((880,445,760),(-280,1160,-355),(835,-80,-920)),1,0,16⟩
/-- Rotation entry 4544 in the panel certificates modulo 83. -/
def e83_4544 : Entry := ⟨((1195,-80,340),(320,-235,-1180),(-140,-1220,205)),1,0,38⟩
/-- Rotation entry 4545 in the panel certificates modulo 83. -/
def e83_4545 : Entry := ⟨((1180,115,-380),(-395,220,-1160),(40,-1220,-245)),1,0,41⟩
/-- Rotation entry 4546 in the panel certificates modulo 83. -/
def e83_4546 : Entry := ⟨((235,-320,1180),(-1220,-140,205),(-80,1195,340)),1,0,55⟩
/-- Rotation entry 4547 in the panel certificates modulo 83. -/
def e83_4547 : Entry := ⟨((1165,380,-220),(220,-1045,-640),(-380,560,-1045)),4,0,18⟩
/-- Rotation entry 4548 in the panel certificates modulo 83. -/
def e83_4548 : Entry := ⟨((395,1060,520),(740,205,-980),(920,-620,565)),4,0,21⟩
/-- Rotation entry 4549 in the panel certificates modulo 83. -/
def e83_4549 : Entry := ⟨((920,-395,-740),(-620,-1060,-205),(565,-520,980)),4,0,35⟩
/-- Rotation entry 4550 in the panel certificates modulo 83. -/
def e83_4550 : Entry := ⟨((1160,-80,445),(280,-835,-880),(-355,-920,760)),4,0,37⟩
/-- Rotation entry 4551 in the panel certificates modulo 83. -/
def e83_4551 : Entry := ⟨((1195,-340,80),(320,1180,235),(140,205,-1220)),4,0,59⟩
/-- Rotation entry 4552 in the panel certificates modulo 83. -/
def e83_4552 : Entry := ⟨((1050,-630,225),(-666,-945,462),(63,510,1134)),0,2,17⟩
/-- Rotation entry 4553 in the panel certificates modulo 83. -/
def e83_4553 : Entry := ⟨((126,-225,1218),(657,1050,126),(1050,-630,-225)),0,2,18⟩
/-- Rotation entry 4554 in the panel certificates modulo 83. -/
def e83_4554 : Entry := ⟨((1215,-270,-30),(234,1110,-513),(-138,-495,-1134)),0,2,29⟩
/-- Rotation entry 4555 in the panel certificates modulo 83. -/
def e83_4555 : Entry := ⟨((954,-705,-378),(-270,270,-1185),(753,990,54)),0,2,33⟩
/-- Rotation entry 4556 in the panel certificates modulo 83. -/
def e83_4556 : Entry := ⟨((1215,270,-30),(-234,1110,513),(138,-495,1134)),0,2,35⟩
/-- Rotation entry 4557 in the panel certificates modulo 83. -/
def e83_4557 : Entry := ⟨((-495,-570,990),(726,-990,-207),(882,495,726)),0,2,62⟩
/-- Rotation entry 4558 in the panel certificates modulo 83. -/
def e83_4558 : Entry := ⟨((1110,-81,-558),(-495,450,-1050),(270,1158,369)),0,5,16⟩
/-- Rotation entry 4559 in the panel certificates modulo 83. -/
def e83_4559 : Entry := ⟨((570,-1089,198),(-495,-450,-1050),(-990,-402,639)),0,5,18⟩
/-- Rotation entry 4560 in the panel certificates modulo 83. -/
def e83_4560 : Entry := ⟨((990,-159,738),(270,-1062,-591),(705,630,-810)),0,5,38⟩
/-- Rotation entry 4561 in the panel certificates modulo 83. -/
def e83_4561 : Entry := ⟨((810,942,81),(-945,810,30),(-30,-81,1242)),0,5,41⟩
/-- Rotation entry 4562 in the panel certificates modulo 83. -/
def e83_4562 : Entry := ⟨((1232,35,176),(-149,880,868),(100,880,-875)),1,2,74⟩
/-- Rotation entry 4563 in the panel certificates modulo 83. -/
def e83_4563 : Entry := ⟨((605,-880,-640),(-320,556,-1067),(1040,683,44)),1,5,35⟩
/-- Rotation entry 4564 in the panel certificates modulo 83. -/
def e83_4564 : Entry := ⟨((880,875,-100),(-835,784,-488),(-280,412,1141)),4,5,62⟩
/-- Rotation entry 4565 in the panel certificates modulo 83. -/
def e83_4565 : Entry := ⟨((747,0,-996),(0,-1245,0),(996,0,747)),0,3,0⟩
/-- Rotation entry 4566 in the panel certificates modulo 83. -/
def e83_4566 : Entry := ⟨((630,945,-510),(-810,30,-945),(705,-810,-630)),0,0,40⟩
/-- Rotation entry 4567 in the panel certificates modulo 83. -/
def e83_4567 : Entry := ⟨((810,-30,-945),(-705,810,-630),(-630,-945,-510)),0,0,58⟩
/-- Rotation entry 4568 in the panel certificates modulo 83. -/
def e83_4568 : Entry := ⟨((495,-1110,270),(570,495,990),(990,270,-705)),0,0,69⟩
/-- Rotation entry 4569 in the panel certificates modulo 83. -/
def e83_4569 : Entry := ⟨((990,570,-495),(-705,990,-270),(-270,-495,-1110)),0,0,73⟩
/-- Rotation entry 4570 in the panel certificates modulo 83. -/
def e83_4570 : Entry := ⟨((980,-520,-565),(-205,-1060,620),(-740,-395,-920)),1,0,36⟩
/-- Rotation entry 4571 in the panel certificates modulo 83. -/
def e83_4571 : Entry := ⟨((80,-340,-1195),(-235,-1180,320),(1220,-205,140)),1,0,45⟩
/-- Rotation entry 4572 in the panel certificates modulo 83. -/
def e83_4572 : Entry := ⟨((1180,40,-395),(-380,-245,-1160),(115,-1220,220)),1,0,64⟩
/-- Rotation entry 4573 in the panel certificates modulo 83. -/
def e83_4573 : Entry := ⟨((-40,-1180,395),(-1220,115,220),(245,380,1160)),1,0,75⟩
/-- Rotation entry 4574 in the panel certificates modulo 83. -/
def e83_4574 : Entry := ⟨((980,205,-740),(-565,-620,-920),(-520,1060,-395)),4,0,19⟩
/-- Rotation entry 4575 in the panel certificates modulo 83. -/
def e83_4575 : Entry := ⟨((700,755,-700),(-1000,700,-245),(245,700,1000)),4,0,36⟩
/-- Rotation entry 4576 in the panel certificates modulo 83. -/
def e83_4576 : Entry := ⟨((1180,380,-115),(40,245,1220),(-395,1160,-220)),4,0,51⟩
/-- Rotation entry 4577 in the panel certificates modulo 83. -/
def e83_4577 : Entry := ⟨((875,100,880),(380,1075,-500),(-800,620,725)),4,0,64⟩
/-- Rotation entry 4578 in the panel certificates modulo 83. -/
def e83_4578 : Entry := ⟨((715,-280,980),(-280,-1205,-140),(980,-140,-755)),4,0,75⟩
/-- Rotation entry 4579 in the panel certificates modulo 83. -/
def e83_4579 : Entry := ⟨((1218,-225,-126),(-126,-1050,657),(-225,-630,-1050)),0,2,7⟩
/-- Rotation entry 4580 in the panel certificates modulo 83. -/
def e83_4580 : Entry := ⟨((81,-1110,558),(450,-495,-1050),(1158,270,369)),0,2,24⟩
/-- Rotation entry 4581 in the panel certificates modulo 83. -/
def e83_4581 : Entry := ⟨((63,-1050,-666),(510,630,-945),(1134,-225,462)),0,2,41⟩
/-- Rotation entry 4582 in the panel certificates modulo 83. -/
def e83_4582 : Entry := ⟨((705,-270,990),(378,1185,54),(954,-270,-753)),0,2,74⟩
/-- Rotation entry 4583 in the panel certificates modulo 83. -/
def e83_4583 : Entry := ⟨((225,126,1218),(-1050,657,126),(-630,-1050,225)),0,5,24⟩
/-- Rotation entry 4584 in the panel certificates modulo 83. -/
def e83_4584 : Entry := ⟨((990,54,-753),(-705,-378,-954),(-270,1185,-270)),0,5,35⟩
/-- Rotation entry 4585 in the panel certificates modulo 83. -/
def e83_4585 : Entry := ⟨((945,-810,-30),(-30,-81,1242),(810,942,81)),0,5,41⟩
/-- Rotation entry 4586 in the panel certificates modulo 83. -/
def e83_4586 : Entry := ⟨((630,-810,-705),(450,-543,1026),(975,774,-18)),0,5,51⟩
/-- Rotation entry 4587 in the panel certificates modulo 83. -/
def e83_4587 : Entry := ⟨((630,-510,945),(-1050,-63,666),(-225,-1134,-462)),0,5,57⟩
/-- Rotation entry 4588 in the panel certificates modulo 83. -/
def e83_4588 : Entry := ⟨((495,570,-990),(-450,1089,402),(1050,198,639)),0,5,62⟩
/-- Rotation entry 4589 in the panel certificates modulo 83. -/
def e83_4589 : Entry := ⟨((495,-270,1110),(990,705,-270),(570,-990,-495)),0,0,65⟩
/-- Rotation entry 4590 in the panel certificates modulo 83. -/
def e83_4590 : Entry := ⟨((1085,-520,320),(320,1040,605),(-520,-445,1040)),1,0,84⟩
/-- Rotation entry 4591 in the panel certificates modulo 83. -/
def e83_4591 : Entry := ⟨((927,186,-810),(-270,1215,-30),(-786,-198,-945)),0,1,1⟩
/-- Rotation entry 4592 in the panel certificates modulo 83. -/
def e83_4592 : Entry := ⟨((402,-639,990),(-1089,198,570),(450,1050,495)),0,1,22⟩
/-- Rotation entry 4593 in the panel certificates modulo 83. -/
def e83_4593 : Entry := ⟨((975,-630,450),(-774,-810,543),(18,-705,-1026)),0,2,22⟩
/-- Rotation entry 4594 in the panel certificates modulo 83. -/
def e83_4594 : Entry := ⟨((495,138,1134),(1110,234,-513),(270,-1215,30)),0,5,1⟩
/-- Rotation entry 4595 in the panel certificates modulo 83. -/
def e83_4595 : Entry := ⟨((630,225,-1050),(-945,-462,-666),(510,-1134,63)),0,5,22⟩
/-- Rotation entry 4596 in the panel certificates modulo 83. -/
def e83_4596 : Entry := ⟨((35,880,880),(176,-875,868),(1232,100,-149)),4,2,1⟩
/-- Rotation entry 4597 in the panel certificates modulo 83. -/
def e83_4597 : Entry := ⟨((-620,-920,565),(205,-740,-980),(1060,-395,520)),1,0,9⟩
/-- Rotation entry 4598 in the panel certificates modulo 83. -/
def e83_4598 : Entry := ⟨((630,-810,-705),(-450,543,-1026),(975,774,-18)),0,5,51⟩
/-- Rotation entry 4599 in the panel certificates modulo 83. -/
def e83_4599 : Entry := ⟨((404,-980,-653),(-700,-755,700),(947,-140,796)),4,2,36⟩
/-- Rotation entry 4600 in the panel certificates modulo 83. -/
def e83_4600 : Entry := ⟨((1137,-234,450),(-234,738,975),(-450,-975,630)),0,1,18⟩
/-- Rotation entry 4601 in the panel certificates modulo 83. -/
def e83_4601 : Entry := ⟨((630,225,-1050),(-510,1134,-63),(945,462,666)),0,5,22⟩
/-- Rotation entry 4602 in the panel certificates modulo 83. -/
def e83_4602 : Entry := ⟨((1185,54,-378),(-270,-753,-954),(-270,990,-705)),0,5,84⟩
/-- Rotation entry 4603 in the panel certificates modulo 83. -/
def e83_4603 : Entry := ⟨((445,760,880),(-80,-920,835),(1160,-355,-280)),1,0,27⟩
/-- Rotation entry 4604 in the panel certificates modulo 83. -/
def e83_4604 : Entry := ⟨((975,630,-450),(-738,975,-234),(-234,-450,-1137)),0,2,27⟩
/-- Rotation entry 4605 in the panel certificates modulo 83. -/
def e83_4605 : Entry := ⟨((630,-225,1050),(510,1134,-63),(-945,462,666)),0,5,27⟩
/-- Rotation entry 4606 in the panel certificates modulo 83. -/
def e83_4606 : Entry := ⟨((495,-1050,-450),(450,630,-975),(-1050,-225,-630)),0,0,13⟩
/-- Rotation entry 4607 in the panel certificates modulo 83. -/
def e83_4607 : Entry := ⟨((630,-705,810),(510,-630,-945),(-945,-810,30)),0,0,50⟩
/-- Rotation entry 4608 in the panel certificates modulo 83. -/
def e83_4608 : Entry := ⟨((1160,-445,80),(-280,-880,-835),(-355,-760,920)),1,0,57⟩
/-- Rotation entry 4609 in the panel certificates modulo 83. -/
def e83_4609 : Entry := ⟨((605,1040,320),(-320,520,-1085),(1040,-445,-520)),1,0,73⟩
/-- Rotation entry 4610 in the panel certificates modulo 83. -/
def e83_4610 : Entry := ⟨((-355,-1160,280),(-920,80,-835),(760,-445,-880)),4,0,7⟩
/-- Rotation entry 4611 in the panel certificates modulo 83. -/
def e83_4611 : Entry := ⟨((620,-800,-725),(-100,-875,880),(1075,380,500)),4,0,73⟩
/-- Rotation entry 4612 in the panel certificates modulo 83. -/
def e83_4612 : Entry := ⟨((-395,-1180,-40),(220,-115,1220),(1160,-380,-245)),4,0,84⟩
/-- Rotation entry 4613 in the panel certificates modulo 83. -/
def e83_4613 : Entry := ⟨((0,0,1245),(1245,0,0),(0,-1245,0)),0,0,0⟩
/-- Rotation entry 4614 in the panel certificates modulo 83. -/
def e83_4614 : Entry := ⟨((-830,415,-830),(-830,-830,415),(415,-830,-830)),1,0,0⟩
/-- Rotation entry 4615 in the panel certificates modulo 83. -/
def e83_4615 : Entry := ⟨((-830,-415,-830),(415,830,-830),(-830,830,415)),3,0,0⟩
/-- Rotation entry 4616 in the panel certificates modulo 83. -/
def e83_4616 : Entry := ⟨((0,0,-1245),(996,747,0),(-747,996,0)),0,4,0⟩
/-- Rotation entry 4617 in the panel certificates modulo 83. -/
def e83_4617 : Entry := ⟨((-1245,0,0),(0,-747,996),(0,-996,-747)),0,6,0⟩
/-- Rotation entry 4618 in the panel certificates modulo 83. -/
def e83_4618 : Entry := ⟨((-415,1162,166),(830,415,-830),(830,166,913)),4,5,0⟩
/-- Rotation entry 4619 in the panel certificates modulo 83. -/
def e83_4619 : Entry := ⟨((-913,-166,830),(830,-415,830),(-166,-1162,-415)),1,4,0⟩
/-- Rotation entry 4620 in the panel certificates modulo 83. -/
def e83_4620 : Entry := ⟨((415,1162,166),(-830,166,913),(-830,415,-830)),1,5,0⟩
/-- Rotation entry 4621 in the panel certificates modulo 83. -/
def e83_4621 : Entry := ⟨((-166,913,-830),(1162,-166,-415),(415,830,830)),4,4,0⟩
/-- Rotation entry 4622 in the panel certificates modulo 83. -/
def e83_4622 : Entry := ⟨((-996,747,0),(747,996,0),(0,0,1245)),0,1,0⟩
/-- Rotation entry 4623 in the panel certificates modulo 83. -/
def e83_4623 : Entry := ⟨((-996,0,747),(0,1245,0),(747,0,996)),0,2,0⟩
/-- Rotation entry 4624 in the panel certificates modulo 83. -/
def e83_4624 : Entry := ⟨((0,-996,747),(0,-747,-996),(-1245,0,0)),0,5,0⟩
/-- Rotation entry 4625 in the panel certificates modulo 83. -/
def e83_4625 : Entry := ⟨((-270,-1215,30),(1185,-270,-270),(-270,30,-1215)),0,0,4⟩
/-- Rotation entry 4626 in the panel certificates modulo 83. -/
def e83_4626 : Entry := ⟨((-225,-1050,630),(1050,-495,-450),(-630,-450,-975)),0,0,6⟩
/-- Rotation entry 4627 in the panel certificates modulo 83. -/
def e83_4627 : Entry := ⟨((-630,975,-450),(-1050,-450,495),(-225,-630,-1050)),0,0,7⟩
/-- Rotation entry 4628 in the panel certificates modulo 83. -/
def e83_4628 : Entry := ⟨((-225,-630,1050),(630,-975,-450),(-1050,-450,-495)),0,0,8⟩
/-- Rotation entry 4629 in the panel certificates modulo 83. -/
def e83_4629 : Entry := ⟨((225,-630,-1050),(630,975,-450),(-1050,450,-495)),0,0,10⟩
/-- Rotation entry 4630 in the panel certificates modulo 83. -/
def e83_4630 : Entry := ⟨((-1050,-495,450),(630,-450,975),(225,-1050,-630)),0,0,12⟩
/-- Rotation entry 4631 in the panel certificates modulo 83. -/
def e83_4631 : Entry := ⟨((-450,-975,-630),(495,450,-1050),(-1050,630,-225)),0,0,17⟩
/-- Rotation entry 4632 in the panel certificates modulo 83. -/
def e83_4632 : Entry := ⟨((-1050,225,630),(450,-630,975),(-495,-1050,-450)),0,0,20⟩
/-- Rotation entry 4633 in the panel certificates modulo 83. -/
def e83_4633 : Entry := ⟨((-450,495,-1050),(630,1050,225),(-975,450,630)),0,0,23⟩
/-- Rotation entry 4634 in the panel certificates modulo 83. -/
def e83_4634 : Entry := ⟨((-975,-630,450),(-450,1050,495),(630,-225,1050)),0,0,27⟩
/-- Rotation entry 4635 in the panel certificates modulo 83. -/
def e83_4635 : Entry := ⟨((-1215,270,30),(270,1185,270),(-30,-270,1215)),0,0,29⟩
/-- Rotation entry 4636 in the panel certificates modulo 83. -/
def e83_4636 : Entry := ⟨((-1215,30,270),(270,270,1185),(30,-1215,270)),0,0,31⟩
/-- Rotation entry 4637 in the panel certificates modulo 83. -/
def e83_4637 : Entry := ⟨((-1215,-30,270),(30,1215,270),(270,-270,1185)),0,0,33⟩
/-- Rotation entry 4638 in the panel certificates modulo 83. -/
def e83_4638 : Entry := ⟨((-630,510,945),(705,-630,810),(-810,-945,-30)),0,0,39⟩
/-- Rotation entry 4639 in the panel certificates modulo 83. -/
def e83_4639 : Entry := ⟨((-810,30,-945),(630,945,-510),(-705,810,630)),0,0,40⟩
/-- Rotation entry 4640 in the panel certificates modulo 83. -/
def e83_4640 : Entry := ⟨((-945,810,30),(-510,-630,945),(-630,-705,-810)),0,0,41⟩
/-- Rotation entry 4641 in the panel certificates modulo 83. -/
def e83_4641 : Entry := ⟨((-945,-30,810),(510,945,630),(630,-810,705)),0,0,45⟩
/-- Rotation entry 4642 in the panel certificates modulo 83. -/
def e83_4642 : Entry := ⟨((-945,-510,-630),(810,-630,-705),(30,945,-810)),0,0,46⟩
/-- Rotation entry 4643 in the panel certificates modulo 83. -/
def e83_4643 : Entry := ⟨((-510,630,-945),(945,810,30),(-630,705,810)),0,0,48⟩
/-- Rotation entry 4644 in the panel certificates modulo 83. -/
def e83_4644 : Entry := ⟨((-945,-630,-510),(30,-810,945),(810,-705,-630)),0,0,49⟩
/-- Rotation entry 4645 in the panel certificates modulo 83. -/
def e83_4645 : Entry := ⟨((-810,-630,705),(-30,945,810),(945,-510,630)),0,0,53⟩
/-- Rotation entry 4646 in the panel certificates modulo 83. -/
def e83_4646 : Entry := ⟨((-945,630,510),(810,705,630),(-30,-810,945)),0,0,56⟩
/-- Rotation entry 4647 in the panel certificates modulo 83. -/
def e83_4647 : Entry := ⟨((-630,510,-945),(-705,630,810),(-810,-945,30)),0,0,57⟩
/-- Rotation entry 4648 in the panel certificates modulo 83. -/
def e83_4648 : Entry := ⟨((-705,810,-630),(810,-30,-945),(630,945,510)),0,0,58⟩
/-- Rotation entry 4649 in the panel certificates modulo 83. -/
def e83_4649 : Entry := ⟨((-810,945,-30),(705,630,810),(-630,-510,945)),0,0,60⟩
/-- Rotation entry 4650 in the panel certificates modulo 83. -/
def e83_4650 : Entry := ⟨((-495,-1110,-270),(990,-270,-705),(-570,495,-990)),0,0,61⟩
/-- Rotation entry 4651 in the panel certificates modulo 83. -/
def e83_4651 : Entry := ⟨((-495,-570,990),(-270,-990,-705),(-1110,495,-270)),0,0,62⟩
/-- Rotation entry 4652 in the panel certificates modulo 83. -/
def e83_4652 : Entry := ⟨((-990,705,-270),(-495,-270,1110),(-570,-990,-495)),0,0,64⟩
/-- Rotation entry 4653 in the panel certificates modulo 83. -/
def e83_4653 : Entry := ⟨((-495,570,-990),(1110,495,-270),(-270,990,705)),0,0,67⟩
/-- Rotation entry 4654 in the panel certificates modulo 83. -/
def e83_4654 : Entry := ⟨((-990,-270,-705),(495,-1110,-270),(570,495,-990)),0,0,68⟩
/-- Rotation entry 4655 in the panel certificates modulo 83. -/
def e83_4655 : Entry := ⟨((-990,705,270),(570,990,-495),(495,270,1110)),0,0,70⟩
/-- Rotation entry 4656 in the panel certificates modulo 83. -/
def e83_4656 : Entry := ⟨((-495,-1110,270),(570,-495,-990),(-990,270,-705)),0,0,72⟩
/-- Rotation entry 4657 in the panel certificates modulo 83. -/
def e83_4657 : Entry := ⟨((-705,270,-990),(-270,1110,495),(-990,-495,570)),0,0,74⟩
/-- Rotation entry 4658 in the panel certificates modulo 83. -/
def e83_4658 : Entry := ⟨((-990,-570,-495),(-270,-495,1110),(705,-990,-270)),0,0,75⟩
/-- Rotation entry 4659 in the panel certificates modulo 83. -/
def e83_4659 : Entry := ⟨((-270,1110,-495),(-705,270,990),(-990,-495,-570)),0,0,77⟩
/-- Rotation entry 4660 in the panel certificates modulo 83. -/
def e83_4660 : Entry := ⟨((-495,-990,570),(270,-705,-990),(-1110,270,-495)),0,0,82⟩
/-- Rotation entry 4661 in the panel certificates modulo 83. -/
def e83_4661 : Entry := ⟨((-270,-705,-990),(1110,270,-495),(-495,990,-570)),0,0,83⟩
/-- Rotation entry 4662 in the panel certificates modulo 83. -/
def e83_4662 : Entry := ⟨((495,-570,-990),(-270,990,-705),(-1110,-495,-270)),0,0,84⟩
/-- Rotation entry 4663 in the panel certificates modulo 83. -/
def e83_4663 : Entry := ⟨((-395,-920,-740),(520,565,-980),(1060,-620,205)),1,0,2⟩
/-- Rotation entry 4664 in the panel certificates modulo 83. -/
def e83_4664 : Entry := ⟨((-395,-740,-920),(1060,205,-620),(520,-980,565)),1,0,3⟩
/-- Rotation entry 4665 in the panel certificates modulo 83. -/
def e83_4665 : Entry := ⟨((205,-740,-980),(-620,-920,565),(-1060,395,-520)),1,0,9⟩
/-- Rotation entry 4666 in the panel certificates modulo 83. -/
def e83_4666 : Entry := ⟨((-220,-1045,-640),(380,560,-1045),(-1165,380,-220)),1,0,15⟩
/-- Rotation entry 4667 in the panel certificates modulo 83. -/
def e83_4667 : Entry := ⟨((-445,-880,-760),(80,-835,920),(1160,-280,-355)),1,0,24⟩
/-- Rotation entry 4668 in the panel certificates modulo 83. -/
def e83_4668 : Entry := ⟨((-920,-395,-740),(565,520,-980),(-620,1060,205)),1,0,30⟩
/-- Rotation entry 4669 in the panel certificates modulo 83. -/
def e83_4669 : Entry := ⟨((-980,565,520),(740,920,395),(205,-620,1060)),1,0,34⟩
/-- Rotation entry 4670 in the panel certificates modulo 83. -/
def e83_4670 : Entry := ⟨((-740,-395,-920),(205,1060,-620),(-980,520,565)),1,0,36⟩
/-- Rotation entry 4671 in the panel certificates modulo 83. -/
def e83_4671 : Entry := ⟨((220,-1160,-395),(1220,245,-40),(-115,380,-1180)),1,0,37⟩
/-- Rotation entry 4672 in the panel certificates modulo 83. -/
def e83_4672 : Entry := ⟨((-875,-800,-380),(880,-725,-500),(100,-620,1075)),1,0,42⟩
/-- Rotation entry 4673 in the panel certificates modulo 83. -/
def e83_4673 : Entry := ⟨((40,-245,-1220),(-395,-1160,220),(-1180,380,-115)),1,0,54⟩
/-- Rotation entry 4674 in the panel certificates modulo 83. -/
def e83_4674 : Entry := ⟨((-800,-875,-380),(725,-880,500),(-620,100,1075)),1,0,59⟩
/-- Rotation entry 4675 in the panel certificates modulo 83. -/
def e83_4675 : Entry := ⟨((-875,100,880),(800,620,725),(-380,1075,-500)),1,0,65⟩
/-- Rotation entry 4676 in the panel certificates modulo 83. -/
def e83_4676 : Entry := ⟨((-320,-605,-1040),(520,-1040,445),(-1085,-320,520)),1,0,66⟩
/-- Rotation entry 4677 in the panel certificates modulo 83. -/
def e83_4677 : Entry := ⟨((115,220,-1220),(-380,-1160,-245),(-1180,395,-40)),1,0,69⟩
/-- Rotation entry 4678 in the panel certificates modulo 83. -/
def e83_4678 : Entry := ⟨((-1040,445,520),(-320,520,-1085),(-605,-1040,-320)),1,0,73⟩
/-- Rotation entry 4679 in the panel certificates modulo 83. -/
def e83_4679 : Entry := ⟨((-620,-800,-725),(1075,-380,-500),(100,-875,880)),1,0,80⟩
/-- Rotation entry 4680 in the panel certificates modulo 83. -/
def e83_4680 : Entry := ⟨((-1050,-630,225),(126,225,1218),(-657,1050,-126)),0,2,16⟩
/-- Rotation entry 4681 in the panel certificates modulo 83. -/
def e83_4681 : Entry := ⟨((-1110,270,495),(513,30,1134),(234,1215,-138)),0,2,63⟩
/-- Rotation entry 4682 in the panel certificates modulo 83. -/
def e83_4682 : Entry := ⟨((-270,30,1215),(270,1215,30),(-1185,270,-270)),0,0,3⟩
/-- Rotation entry 4683 in the panel certificates modulo 83. -/
def e83_4683 : Entry := ⟨((-1050,-495,-450),(225,-1050,630),(630,-450,-975)),0,0,11⟩
/-- Rotation entry 4684 in the panel certificates modulo 83. -/
def e83_4684 : Entry := ⟨((-630,-225,-1050),(-450,-1050,495),(975,-630,-450)),0,0,21⟩
/-- Rotation entry 4685 in the panel certificates modulo 83. -/
def e83_4685 : Entry := ⟨((30,1215,-270),(-270,270,1185),(-1215,-30,-270)),0,0,34⟩
/-- Rotation entry 4686 in the panel certificates modulo 83. -/
def e83_4686 : Entry := ⟨((30,-810,-945),(945,630,-510),(-810,705,-630)),0,0,47⟩
/-- Rotation entry 4687 in the panel certificates modulo 83. -/
def e83_4687 : Entry := ⟨((-705,990,-270),(990,570,-495),(270,495,1110)),0,0,73⟩
/-- Rotation entry 4688 in the panel certificates modulo 83. -/
def e83_4688 : Entry := ⟨((-220,-640,-1045),(1165,220,-380),(-380,1045,-560)),1,0,13⟩
/-- Rotation entry 4689 in the panel certificates modulo 83. -/
def e83_4689 : Entry := ⟨((-280,1160,-355),(880,445,760),(-835,80,920)),1,0,16⟩
/-- Rotation entry 4690 in the panel certificates modulo 83. -/
def e83_4690 : Entry := ⟨((-880,35,-880),(-605,880,640),(640,880,-605)),1,0,35⟩
/-- Rotation entry 4691 in the panel certificates modulo 83. -/
def e83_4691 : Entry := ⟨((-445,1160,80),(-760,-355,920),(-880,-280,-835)),1,0,50⟩
/-- Rotation entry 4692 in the panel certificates modulo 83. -/
def e83_4692 : Entry := ⟨((-1185,-270,270),(-54,990,753),(378,-705,954)),0,2,2⟩
/-- Rotation entry 4693 in the panel certificates modulo 83. -/
def e83_4693 : Entry := ⟨((-927,270,-786),(-186,-1215,-198),(810,30,-945)),0,2,37⟩
/-- Rotation entry 4694 in the panel certificates modulo 83. -/
def e83_4694 : Entry := ⟨((-990,738,159),(-270,-591,1062),(705,810,630)),0,5,37⟩
/-- Rotation entry 4695 in the panel certificates modulo 83. -/
def e83_4695 : Entry := ⟨((-270,-753,-954),(1185,54,-378),(270,-990,705)),0,5,84⟩
/-- Rotation entry 4696 in the panel certificates modulo 83. -/
def e83_4696 : Entry := ⟨((-803,640,-704),(-704,220,1003),(640,1045,220)),1,2,7⟩
/-- Rotation entry 4697 in the panel certificates modulo 83. -/
def e83_4697 : Entry := ⟨((-560,-323,-1064),(-380,-1064,523),(1045,-560,-380)),1,5,7⟩
/-- Rotation entry 4698 in the panel certificates modulo 83. -/
def e83_4698 : Entry := ⟨((-945,-30,-810),(-510,-945,630),(630,-810,-705)),0,0,51⟩
/-- Rotation entry 4699 in the panel certificates modulo 83. -/
def e83_4699 : Entry := ⟨((-1195,140,320),(80,1220,-235),(340,205,1180)),1,0,8⟩
/-- Rotation entry 4700 in the panel certificates modulo 83. -/
def e83_4700 : Entry := ⟨((-639,-990,-402),(-198,570,-1089),(-1050,495,450)),0,2,6⟩
/-- Rotation entry 4701 in the panel certificates modulo 83. -/
def e83_4701 : Entry := ⟨((-945,30,-810),(-198,-1215,186),(786,-270,-927)),0,2,44⟩
/-- Rotation entry 4702 in the panel certificates modulo 83. -/
def e83_4702 : Entry := ⟨((0,-747,-996),(0,-996,747),(1245,0,0)),0,5,0⟩
/-- Rotation entry 4703 in the panel certificates modulo 83. -/
def e83_4703 : Entry := ⟨((-1162,415,-166),(166,830,913),(-415,-830,830)),3,2,0⟩
/-- Rotation entry 4704 in the panel certificates modulo 83. -/
def e83_4704 : Entry := ⟨((-830,-913,166),(830,-830,-415),(-415,166,-1162)),3,5,0⟩
/-- Rotation entry 4705 in the panel certificates modulo 83. -/
def e83_4705 : Entry := ⟨((-1050,630,225),(-450,-975,630),(-495,-450,-1050)),0,0,18⟩
/-- Rotation entry 4706 in the panel certificates modulo 83. -/
def e83_4706 : Entry := ⟨((-975,-450,630),(630,-1050,225),(-450,-495,-1050)),0,0,25⟩
/-- Rotation entry 4707 in the panel certificates modulo 83. -/
def e83_4707 : Entry := ⟨((-520,-565,-980),(1060,-620,-205),(395,920,-740)),2,0,1⟩
/-- Rotation entry 4708 in the panel certificates modulo 83. -/
def e83_4708 : Entry := ⟨((-880,605,640),(35,-880,880),(-880,-640,-605)),2,0,3⟩
/-- Rotation entry 4709 in the panel certificates modulo 83. -/
def e83_4709 : Entry := ⟨((-220,-1165,-380),(1045,-380,560),(640,220,-1045)),2,0,6⟩
/-- Rotation entry 4710 in the panel certificates modulo 83. -/
def e83_4710 : Entry := ⟨((-640,-1045,220),(1045,-560,380),(220,-380,-1165)),2,0,8⟩
/-- Rotation entry 4711 in the panel certificates modulo 83. -/
def e83_4711 : Entry := ⟨((-380,1165,-220),(560,380,1045),(-1045,-220,640)),2,0,24⟩
/-- Rotation entry 4712 in the panel certificates modulo 83. -/
def e83_4712 : Entry := ⟨((-1160,355,-280),(80,920,835),(445,760,-880)),2,0,28⟩
/-- Rotation entry 4713 in the panel certificates modulo 83. -/
def e83_4713 : Entry := ⟨((-725,880,500),(-800,-875,380),(-620,100,-1075)),2,0,37⟩
/-- Rotation entry 4714 in the panel certificates modulo 83. -/
def e83_4714 : Entry := ⟨((-40,245,-1220),(395,1160,220),(-1180,380,115)),2,0,44⟩
/-- Rotation entry 4715 in the panel certificates modulo 83. -/
def e83_4715 : Entry := ⟨((500,-880,-725),(380,875,-800),(-1075,-100,-620)),2,0,45⟩
/-- Rotation entry 4716 in the panel certificates modulo 83. -/
def e83_4716 : Entry := ⟨((-1075,620,100),(500,725,880),(380,800,-875)),2,0,50⟩
/-- Rotation entry 4717 in the panel certificates modulo 83. -/
def e83_4717 : Entry := ⟨((-1220,-245,-40),(220,-1160,395),(115,-380,-1180)),2,0,59⟩
/-- Rotation entry 4718 in the panel certificates modulo 83. -/
def e83_4718 : Entry := ⟨((-1160,-380,245),(395,-1180,40),(-220,-115,-1220)),2,0,62⟩
/-- Rotation entry 4719 in the panel certificates modulo 83. -/
def e83_4719 : Entry := ⟨((-880,-100,-875),(500,-1075,-380),(725,620,-800)),2,0,63⟩
/-- Rotation entry 4720 in the panel certificates modulo 83. -/
def e83_4720 : Entry := ⟨((-715,-280,-980),(980,140,-755),(-280,1205,-140)),2,0,80⟩
/-- Rotation entry 4721 in the panel certificates modulo 83. -/
def e83_4721 : Entry := ⟨((-1134,495,138),(513,1110,234),(30,-270,1215)),0,2,36⟩
/-- Rotation entry 4722 in the panel certificates modulo 83. -/
def e83_4722 : Entry := ⟨((-942,810,-81),(810,945,30),(-81,30,1242)),0,2,39⟩
/-- Rotation entry 4723 in the panel certificates modulo 83. -/
def e83_4723 : Entry := ⟨((270,705,-990),(1062,-630,-159),(-591,-810,-738)),0,2,66⟩
/-- Rotation entry 4724 in the panel certificates modulo 83. -/
def e83_4724 : Entry := ⟨((270,-30,-1215),(1185,-270,270),(270,1215,30)),0,0,3⟩
/-- Rotation entry 4725 in the panel certificates modulo 83. -/
def e83_4725 : Entry := ⟨((-945,630,-510),(-810,-705,630),(-30,-810,-945)),0,0,42⟩
/-- Rotation entry 4726 in the panel certificates modulo 83. -/
def e83_4726 : Entry := ⟨((-700,-1000,-245),(-700,245,1000),(755,-700,700)),2,0,2⟩
/-- Rotation entry 4727 in the panel certificates modulo 83. -/
def e83_4727 : Entry := ⟨((380,245,-1160),(1180,40,395),(115,-1220,-220)),2,0,70⟩
/-- Rotation entry 4728 in the panel certificates modulo 83. -/
def e83_4728 : Entry := ⟨((450,-495,-1050),(81,-1110,558),(-1158,-270,-369)),0,2,24⟩
/-- Rotation entry 4729 in the panel certificates modulo 83. -/
def e83_4729 : Entry := ⟨((270,705,-990),(591,810,738),(-1062,630,159)),0,2,66⟩
/-- Rotation entry 4730 in the panel certificates modulo 83. -/
def e83_4730 : Entry := ⟨((-705,-990,-270),(-990,570,495),(270,-495,1110)),0,0,78⟩
/-- Rotation entry 4731 in the panel certificates modulo 83. -/
def e83_4731 : Entry := ⟨((-620,205,-1060),(565,-980,-520),(920,740,-395)),2,0,34⟩
/-- Rotation entry 4732 in the panel certificates modulo 83. -/
def e83_4732 : Entry := ⟨((245,380,-1160),(40,1180,395),(-1220,115,-220)),2,0,73⟩
/-- Rotation entry 4733 in the panel certificates modulo 83. -/
def e83_4733 : Entry := ⟨((-630,-810,-705),(-945,30,810),(510,-945,630)),0,0,54⟩
/-- Rotation entry 4734 in the panel certificates modulo 83. -/
def e83_4734 : Entry := ⟨((-800,-875,380),(-725,880,500),(620,-100,1075)),2,0,37⟩
/-- Rotation entry 4735 in the panel certificates modulo 83. -/
def e83_4735 : Entry := ⟨((-495,-270,-1110),(138,-1215,234),(-1134,-30,513)),0,2,70⟩
/-- Rotation entry 4736 in the panel certificates modulo 83. -/
def e83_4736 : Entry := ⟨((-975,630,-450),(450,1050,495),(-630,-225,1050)),0,0,22⟩
/-- Rotation entry 4737 in the panel certificates modulo 83. -/
def e83_4737 : Entry := ⟨((-380,-245,1160),(115,-1220,-220),(-1180,-40,-395)),2,0,70⟩
/-- Rotation entry 4738 in the panel certificates modulo 83. -/
def e83_4738 : Entry := ⟨((-11,-1160,452),(1220,80,235),(248,-445,-1136)),2,2,21⟩
/-- Rotation entry 4739 in the panel certificates modulo 83. -/
def e83_4739 : Entry := ⟨((-1050,-450,495),(-630,975,-450),(225,630,1050)),0,0,7⟩
/-- Rotation entry 4740 in the panel certificates modulo 83. -/
def e83_4740 : Entry := ⟨((225,-630,1050),(1050,-450,-495),(-630,-975,-450)),0,0,9⟩
/-- Rotation entry 4741 in the panel certificates modulo 83. -/
def e83_4741 : Entry := ⟨((-30,-945,-810),(810,-630,705),(945,510,-630)),0,0,52⟩
/-- Rotation entry 4742 in the panel certificates modulo 83. -/
def e83_4742 : Entry := ⟨((-270,-705,990),(1110,270,495),(495,-990,-570)),0,0,66⟩
/-- Rotation entry 4743 in the panel certificates modulo 83. -/
def e83_4743 : Entry := ⟨((-445,-880,760),(1160,-280,355),(80,-835,-920)),2,0,23⟩
/-- Rotation entry 4744 in the panel certificates modulo 83. -/
def e83_4744 : Entry := ⟨((-920,760,-355),(835,880,-280),(80,-445,-1160)),2,0,43⟩
/-- Rotation entry 4745 in the panel certificates modulo 83. -/
def e83_4745 : Entry := ⟨((-140,-1220,-205),(1195,-80,-340),(-320,235,-1180)),2,0,60⟩
/-- Rotation entry 4746 in the panel certificates modulo 83. -/
def e83_4746 : Entry := ⟨((-140,-755,980),(1205,140,280),(280,-980,-715)),2,0,69⟩
/-- Rotation entry 4747 in the panel certificates modulo 83. -/
def e83_4747 : Entry := ⟨((450,-975,-630),(543,774,-810),(-1026,-18,-705)),0,1,16⟩
/-- Rotation entry 4748 in the panel certificates modulo 83. -/
def e83_4748 : Entry := ⟨((-234,-1137,-450),(738,234,-975),(975,-450,630)),0,1,24⟩
/-- Rotation entry 4749 in the panel certificates modulo 83. -/
def e83_4749 : Entry := ⟨((-810,-705,630),(-543,1026,450),(-774,18,-975)),0,1,42⟩
/-- Rotation entry 4750 in the panel certificates modulo 83. -/
def e83_4750 : Entry := ⟨((-1137,-234,-450),(234,738,-975),(-450,975,630)),0,4,16⟩
/-- Rotation entry 4751 in the panel certificates modulo 83. -/
def e83_4751 : Entry := ⟨((-975,450,-630),(-774,-543,810),(-18,-1026,-705)),0,4,24⟩
/-- Rotation entry 4752 in the panel certificates modulo 83. -/
def e83_4752 : Entry := ⟨((-954,-378,705),(-270,1185,270),(753,-54,990)),0,4,36⟩
/-- Rotation entry 4753 in the panel certificates modulo 83. -/
def e83_4753 : Entry := ⟨((-1062,591,270),(630,810,705),(-159,-738,990)),0,4,54⟩
/-- Rotation entry 4754 in the panel certificates modulo 83. -/
def e83_4754 : Entry := ⟨((-942,81,-810),(81,1242,30),(810,-30,-945)),0,4,58⟩
/-- Rotation entry 4755 in the panel certificates modulo 83. -/
def e83_4755 : Entry := ⟨((-880,35,880),(-149,-1232,-100),(-868,176,-875)),2,1,36⟩
/-- Rotation entry 4756 in the panel certificates modulo 83. -/
def e83_4756 : Entry := ⟨((-880,-280,835),(760,355,920),(-445,1160,-80)),2,0,48⟩
/-- Rotation entry 4757 in the panel certificates modulo 83. -/
def e83_4757 : Entry := ⟨((-1075,500,-380),(100,880,875),(-620,-725,800)),2,0,77⟩
/-- Rotation entry 4758 in the panel certificates modulo 83. -/
def e83_4758 : Entry := ⟨((-755,-140,980),(140,1205,280),(-980,280,-715)),2,0,81⟩
/-- Rotation entry 4759 in the panel certificates modulo 83. -/
def e83_4759 : Entry := ⟨((234,-138,-1215),(-1110,495,-270),(-513,-1134,30)),0,1,62⟩
/-- Rotation entry 4760 in the panel certificates modulo 83. -/
def e83_4760 : Entry := ⟨((-159,-1062,630),(990,270,705),(-738,591,810)),0,1,68⟩
/-- Rotation entry 4761 in the panel certificates modulo 83. -/
def e83_4761 : Entry := ⟨((-753,-954,-270),(-54,378,-1185),(990,-705,-270)),0,1,70⟩
/-- Rotation entry 4762 in the panel certificates modulo 83. -/
def e83_4762 : Entry := ⟨((-810,-945,-30),(927,-786,-270),(-186,198,-1215)),0,4,39⟩
/-- Rotation entry 4763 in the panel certificates modulo 83. -/
def e83_4763 : Entry := ⟨((-630,-810,-705),(159,738,-990),(1062,-591,-270)),0,4,54⟩
/-- Rotation entry 4764 in the panel certificates modulo 83. -/
def e83_4764 : Entry := ⟨((-705,-810,630),(1026,-543,450),(18,-774,-975)),0,4,59⟩
/-- Rotation entry 4765 in the panel certificates modulo 83. -/
def e83_4765 : Entry := ⟨((-1062,-159,630),(270,990,705),(591,-738,810)),0,4,62⟩
/-- Rotation entry 4766 in the panel certificates modulo 83. -/
def e83_4766 : Entry := ⟨((-138,234,-1215),(495,-1110,-270),(-1134,-513,30)),0,4,68⟩
/-- Rotation entry 4767 in the panel certificates modulo 83. -/
def e83_4767 : Entry := ⟨((-908,781,-340),(-115,380,1180),(-844,-892,205)),2,1,59⟩
/-- Rotation entry 4768 in the panel certificates modulo 83. -/
def e83_4768 : Entry := ⟨((-700,245,1000),(700,1000,245),(-755,700,-700)),2,0,2⟩
/-- Rotation entry 4769 in the panel certificates modulo 83. -/
def e83_4769 : Entry := ⟨((-1085,520,320),(-320,-1040,605),(-520,-445,-1040)),2,0,67⟩
/-- Rotation entry 4770 in the panel certificates modulo 83. -/
def e83_4770 : Entry := ⟨((-415,830,-830),(166,913,830),(-1162,-166,415)),2,1,0⟩
/-- Rotation entry 4771 in the panel certificates modulo 83. -/
def e83_4771 : Entry := ⟨((-810,-705,630),(-945,630,-510),(30,810,945)),0,0,42⟩
/-- Rotation entry 4772 in the panel certificates modulo 83. -/
def e83_4772 : Entry := ⟨((-1220,-140,-205),(-235,320,1180),(80,-1195,340)),2,0,41⟩
/-- Rotation entry 4773 in the panel certificates modulo 83. -/
def e83_4773 : Entry := ⟨((-280,-835,880),(-355,920,760),(1160,80,445)),2,0,58⟩
/-- Rotation entry 4774 in the panel certificates modulo 83. -/
def e83_4774 : Entry := ⟨((500,-1075,-380),(-880,-100,-875),(-725,-620,800)),2,0,63⟩
/-- Rotation entry 4775 in the panel certificates modulo 83. -/
def e83_4775 : Entry := ⟨((-875,100,-880),(-380,1075,500),(-800,-620,725)),2,0,71⟩
/-- Rotation entry 4776 in the panel certificates modulo 83. -/
def e83_4776 : Entry := ⟨((270,-1215,-30),(786,198,-945),(-927,-186,-810)),0,1,2⟩
/-- Rotation entry 4777 in the panel certificates modulo 83. -/
def e83_4777 : Entry := ⟨((-810,-630,-705),(738,159,-990),(-591,1062,-270)),0,1,43⟩
/-- Rotation entry 4778 in the panel certificates modulo 83. -/
def e83_4778 : Entry := ⟨((-990,-570,495),(-402,1089,450),(639,-198,1050)),0,1,73⟩
/-- Rotation entry 4779 in the panel certificates modulo 83. -/
def e83_4779 : Entry := ⟨((-1215,270,-30),(198,786,-945),(-186,-927,-810)),0,4,30⟩
/-- Rotation entry 4780 in the panel certificates modulo 83. -/
def e83_4780 : Entry := ⟨((-945,510,630),(666,-63,1050),(-462,-1134,225)),0,4,43⟩
/-- Rotation entry 4781 in the panel certificates modulo 83. -/
def e83_4781 : Entry := ⟨((-1062,-159,630),(591,-738,810),(270,990,705)),0,4,62⟩
/-- Rotation entry 4782 in the panel certificates modulo 83. -/
def e83_4782 : Entry := ⟨((-954,-753,-270),(378,-54,-1185),(705,-990,270)),0,4,73⟩
/-- Rotation entry 4783 in the panel certificates modulo 83. -/
def e83_4783 : Entry := ⟨((707,-1024,40),(224,107,-1220),(-1000,-700,-245)),2,1,30⟩
/-- Rotation entry 4784 in the panel certificates modulo 83. -/
def e83_4784 : Entry := ⟨((0,1245,0),(-996,0,747),(-747,0,-996)),0,2,0⟩
/-- Rotation entry 4785 in the panel certificates modulo 83. -/
def e83_4785 : Entry := ⟨((-270,1215,30),(1185,270,-270),(270,30,1215)),0,0,2⟩
/-- Rotation entry 4786 in the panel certificates modulo 83. -/
def e83_4786 : Entry := ⟨((-450,975,630),(1050,630,-225),(495,-450,1050)),0,0,16⟩
/-- Rotation entry 4787 in the panel certificates modulo 83. -/
def e83_4787 : Entry := ⟨((630,1050,-225),(-450,495,1050),(-975,450,-630)),0,0,24⟩
/-- Rotation entry 4788 in the panel certificates modulo 83. -/
def e83_4788 : Entry := ⟨((450,495,-1050),(975,450,630),(-630,1050,225)),0,0,26⟩
/-- Rotation entry 4789 in the panel certificates modulo 83. -/
def e83_4789 : Entry := ⟨((30,1215,270),(-1215,-30,270),(-270,270,-1185)),0,0,33⟩
/-- Rotation entry 4790 in the panel certificates modulo 83. -/
def e83_4790 : Entry := ⟨((-630,705,810),(510,-630,945),(945,810,30)),0,0,48⟩
/-- Rotation entry 4791 in the panel certificates modulo 83. -/
def e83_4791 : Entry := ⟨((-30,945,810),(-810,-630,705),(-945,510,-630)),0,0,53⟩
/-- Rotation entry 4792 in the panel certificates modulo 83. -/
def e83_4792 : Entry := ⟨((-945,30,810),(-630,-810,-705),(-510,945,-630)),0,0,54⟩
/-- Rotation entry 4793 in the panel certificates modulo 83. -/
def e83_4793 : Entry := ⟨((-510,-630,-945),(630,705,-810),(-945,810,-30)),0,0,55⟩
/-- Rotation entry 4794 in the panel certificates modulo 83. -/
def e83_4794 : Entry := ⟨((-270,990,-705),(495,-570,-990),(1110,495,270)),0,0,84⟩
/-- Rotation entry 4795 in the panel certificates modulo 83. -/
def e83_4795 : Entry := ⟨((35,880,880),(-880,-605,640),(-880,640,-605)),4,0,1⟩
/-- Rotation entry 4796 in the panel certificates modulo 83. -/
def e83_4796 : Entry := ⟨((-700,1000,-245),(755,700,700),(-700,-245,1000)),4,0,4⟩
/-- Rotation entry 4797 in the panel certificates modulo 83. -/
def e83_4797 : Entry := ⟨((-620,920,-565),(1060,395,-520),(205,740,980)),4,0,8⟩
/-- Rotation entry 4798 in the panel certificates modulo 83. -/
def e83_4798 : Entry := ⟨((-640,220,1045),(220,-1165,380),(-1045,-380,-560)),4,0,12⟩
/-- Rotation entry 4799 in the panel certificates modulo 83. -/
def e83_4799 : Entry := ⟨((-235,-80,-1220),(1180,-340,-205),(320,1195,-140)),4,0,13⟩
/-- Rotation entry 4800 in the panel certificates modulo 83. -/
def e83_4800 : Entry := ⟨((-835,-920,-80),(880,-760,-445),(-280,355,-1160)),4,0,14⟩
/-- Rotation entry 4801 in the panel certificates modulo 83. -/
def e83_4801 : Entry := ⟨((235,1220,80),(320,-140,1195),(-1180,205,340)),4,0,15⟩
/-- Rotation entry 4802 in the panel certificates modulo 83. -/
def e83_4802 : Entry := ⟨((-980,-205,740),(520,-1060,395),(-565,-620,-920)),4,0,19⟩
/-- Rotation entry 4803 in the panel certificates modulo 83. -/
def e83_4803 : Entry := ⟨((-725,500,-880),(800,-380,-875),(-620,-1075,-100)),4,0,38⟩
/-- Rotation entry 4804 in the panel certificates modulo 83. -/
def e83_4804 : Entry := ⟨((100,620,-1075),(875,-800,-380),(880,725,500)),4,0,47⟩
/-- Rotation entry 4805 in the panel certificates modulo 83. -/
def e83_4805 : Entry := ⟨((320,1180,235),(140,205,-1220),(-1195,340,-80)),4,0,59⟩
/-- Rotation entry 4806 in the panel certificates modulo 83. -/
def e83_4806 : Entry := ⟨((-980,140,755),(-280,-1205,-140),(-715,280,-980)),4,0,75⟩
/-- Rotation entry 4807 in the panel certificates modulo 83. -/
def e83_4807 : Entry := ⟨((-980,-715,-280),(755,-980,-140),(140,280,-1205)),4,0,82⟩
/-- Rotation entry 4808 in the panel certificates modulo 83. -/
def e83_4808 : Entry := ⟨((-369,270,-1158),(1050,-495,-450),(-558,-1110,-81)),0,3,6⟩
/-- Rotation entry 4809 in the panel certificates modulo 83. -/
def e83_4809 : Entry := ⟨((-1218,-225,-126),(225,-630,-1050),(126,-1050,657)),0,3,10⟩
/-- Rotation entry 4810 in the panel certificates modulo 83. -/
def e83_4810 : Entry := ⟨((-630,945,-510),(1071,510,-378),(78,630,1071)),0,3,37⟩
/-- Rotation entry 4811 in the panel certificates modulo 83. -/
def e83_4811 : Entry := ⟨((-510,945,630),(1071,630,-78),(-378,510,-1071)),0,3,44⟩
/-- Rotation entry 4812 in the panel certificates modulo 83. -/
def e83_4812 : Entry := ⟨((-630,705,-810),(-159,-990,-738),(-1062,-270,591)),0,3,50⟩
/-- Rotation entry 4813 in the panel certificates modulo 83. -/
def e83_4813 : Entry := ⟨((30,945,810),(81,-810,942),(-1242,-30,81)),0,3,52⟩
/-- Rotation entry 4814 in the panel certificates modulo 83. -/
def e83_4814 : Entry := ⟨((-591,810,738),(-1062,-630,-159),(-270,705,-990)),0,3,63⟩
/-- Rotation entry 4815 in the panel certificates modulo 83. -/
def e83_4815 : Entry := ⟨((-1108,-320,469),(565,-520,980),(-56,1085,608)),4,3,35⟩
/-- Rotation entry 4816 in the panel certificates modulo 83. -/
def e83_4816 : Entry := ⟨((-844,205,892),(115,-1180,380),(-908,-340,-781)),4,3,57⟩
/-- Rotation entry 4817 in the panel certificates modulo 83. -/
def e83_4817 : Entry := ⟨((415,830,830),(166,830,-913),(-1162,415,166)),4,3,0⟩
/-- Rotation entry 4818 in the panel certificates modulo 83. -/
def e83_4818 : Entry := ⟨((-415,-830,-830),(1162,-415,-166),(166,830,-913)),4,3,0⟩
/-- Rotation entry 4819 in the panel certificates modulo 83. -/
def e83_4819 : Entry := ⟨((630,450,-975),(225,1050,630),(-1050,495,-450)),0,0,5⟩
/-- Rotation entry 4820 in the panel certificates modulo 83. -/
def e83_4820 : Entry := ⟨((-450,-630,-975),(495,-1050,450),(1050,225,-630)),0,0,14⟩
/-- Rotation entry 4821 in the panel certificates modulo 83. -/
def e83_4821 : Entry := ⟨((-1180,205,340),(-235,-1220,-80),(320,-140,1195)),4,0,15⟩
/-- Rotation entry 4822 in the panel certificates modulo 83. -/
def e83_4822 : Entry := ⟨((-620,-1060,-205),(920,-395,-740),(-565,520,-980)),4,0,35⟩
/-- Rotation entry 4823 in the panel certificates modulo 83. -/
def e83_4823 : Entry := ⟨((-920,-355,-760),(-835,280,880),(80,-1160,445)),4,0,42⟩
/-- Rotation entry 4824 in the panel certificates modulo 83. -/
def e83_4824 : Entry := ⟨((-880,835,280),(445,80,1160),(-760,-920,355)),4,0,45⟩
/-- Rotation entry 4825 in the panel certificates modulo 83. -/
def e83_4825 : Entry := ⟨((-1085,320,-520),(-320,605,1040),(520,1040,-445)),4,0,63⟩
/-- Rotation entry 4826 in the panel certificates modulo 83. -/
def e83_4826 : Entry := ⟨((380,-245,-1160),(-115,-1220,220),(-1180,40,-395)),4,0,65⟩
/-- Rotation entry 4827 in the panel certificates modulo 83. -/
def e83_4827 : Entry := ⟨((-1110,-513,-234),(495,-1134,138),(270,-30,-1215)),0,5,3⟩
/-- Rotation entry 4828 in the panel certificates modulo 83. -/
def e83_4828 : Entry := ⟨((-975,-234,738),(630,450,975),(-450,1137,-234)),0,5,6⟩
/-- Rotation entry 4829 in the panel certificates modulo 83. -/
def e83_4829 : Entry := ⟨((-495,450,-1050),(1110,-81,-558),(-270,-1158,-369)),0,5,16⟩
/-- Rotation entry 4830 in the panel certificates modulo 83. -/
def e83_4830 : Entry := ⟨((-810,-186,927),(-30,-1215,-270),(-945,198,-786)),0,5,33⟩
/-- Rotation entry 4831 in the panel certificates modulo 83. -/
def e83_4831 : Entry := ⟨((-630,705,-810),(975,-18,-774),(450,1026,543)),0,5,50⟩
/-- Rotation entry 4832 in the panel certificates modulo 83. -/
def e83_4832 : Entry := ⟨((-225,462,-1134),(630,-945,-510),(1050,666,63)),0,5,59⟩
/-- Rotation entry 4833 in the panel certificates modulo 83. -/
def e83_4833 : Entry := ⟨((-605,-880,-640),(1040,-683,-44),(320,556,-1067)),4,5,30⟩
/-- Rotation entry 4834 in the panel certificates modulo 83. -/
def e83_4834 : Entry := ⟨((-920,821,-172),(-835,-872,304),(80,340,1195)),4,5,44⟩
/-- Rotation entry 4835 in the panel certificates modulo 83. -/
def e83_4835 : Entry := ⟨((830,415,-830),(-415,1162,166),(-830,-166,-913)),4,5,0⟩
/-- Rotation entry 4836 in the panel certificates modulo 83. -/
def e83_4836 : Entry := ⟨((395,-740,-920),(-520,-980,565),(-1060,205,-620)),4,0,2⟩
/-- Rotation entry 4837 in the panel certificates modulo 83. -/
def e83_4837 : Entry := ⟨((-1195,-320,-140),(-340,1180,205),(-80,-235,1220)),4,0,6⟩
/-- Rotation entry 4838 in the panel certificates modulo 83. -/
def e83_4838 : Entry := ⟨((-395,-40,-1180),(220,1220,-115),(-1160,245,380)),4,0,66⟩
/-- Rotation entry 4839 in the panel certificates modulo 83. -/
def e83_4839 : Entry := ⟨((495,-450,-1050),(570,1089,-198),(-990,402,-639)),0,5,15⟩
/-- Rotation entry 4840 in the panel certificates modulo 83. -/
def e83_4840 : Entry := ⟨((-1050,657,126),(225,126,1218),(630,1050,-225)),0,5,24⟩
/-- Rotation entry 4841 in the panel certificates modulo 83. -/
def e83_4841 : Entry := ⟨((225,1218,-126),(630,-225,-1050),(-1050,126,-657)),0,5,28⟩
/-- Rotation entry 4842 in the panel certificates modulo 83. -/
def e83_4842 : Entry := ⟨((-270,-1185,270),(705,-378,-954),(-990,54,-753)),0,5,30⟩
/-- Rotation entry 4843 in the panel certificates modulo 83. -/
def e83_4843 : Entry := ⟨((-450,1089,402),(495,570,-990),(-1050,-198,-639)),0,5,62⟩
/-- Rotation entry 4844 in the panel certificates modulo 83. -/
def e83_4844 : Entry := ⟨((-80,-340,-1195),(920,-821,172),(835,872,-304)),4,5,44⟩
/-- Rotation entry 4845 in the panel certificates modulo 83. -/
def e83_4845 : Entry := ⟨((-990,495,570),(270,1110,-495),(705,270,990)),0,0,76⟩
/-- Rotation entry 4846 in the panel certificates modulo 83. -/
def e83_4846 : Entry := ⟨((-755,700,700),(700,1000,-245),(700,-245,1000)),1,0,1⟩
/-- Rotation entry 4847 in the panel certificates modulo 83. -/
def e83_4847 : Entry := ⟨((-1060,395,-520),(620,920,-565),(-205,740,980)),1,0,9⟩
/-- Rotation entry 4848 in the panel certificates modulo 83. -/
def e83_4848 : Entry := ⟨((-1165,-220,380),(-220,-640,-1045),(380,-1045,560)),1,0,13⟩
/-- Rotation entry 4849 in the panel certificates modulo 83. -/
def e83_4849 : Entry := ⟨((-520,-1060,395),(565,-620,-920),(-980,205,-740)),1,0,14⟩
/-- Rotation entry 4850 in the panel certificates modulo 83. -/
def e83_4850 : Entry := ⟨((-920,355,760),(835,280,880),(-80,-1160,445)),1,0,47⟩
/-- Rotation entry 4851 in the panel certificates modulo 83. -/
def e83_4851 : Entry := ⟨((-875,-380,-800),(-100,-1075,620),(-880,500,725)),1,0,52⟩
/-- Rotation entry 4852 in the panel certificates modulo 83. -/
def e83_4852 : Entry := ⟨((-1045,-560,-380),(-220,-380,1165),(640,-1045,-220)),4,0,10⟩
/-- Rotation entry 4853 in the panel certificates modulo 83. -/
def e83_4853 : Entry := ⟨((-1160,80,-445),(355,920,-760),(280,-835,-880)),4,0,37⟩
/-- Rotation entry 4854 in the panel certificates modulo 83. -/
def e83_4854 : Entry := ⟨((100,620,-1075),(875,-800,-380),(-880,-725,-500)),4,0,47⟩
/-- Rotation entry 4855 in the panel certificates modulo 83. -/
def e83_4855 : Entry := ⟨((-835,880,280),(80,445,-1160),(920,760,355)),4,0,52⟩
/-- Rotation entry 4856 in the panel certificates modulo 83. -/
def e83_4856 : Entry := ⟨((-927,-810,186),(786,-945,-198),(270,-30,1215)),0,3,4⟩
/-- Rotation entry 4857 in the panel certificates modulo 83. -/
def e83_4857 : Entry := ⟨((-462,945,666),(1134,510,63),(225,-630,1050)),0,3,9⟩
/-- Rotation entry 4858 in the panel certificates modulo 83. -/
def e83_4858 : Entry := ⟨((-975,630,450),(-18,705,-1026),(774,810,543)),0,3,21⟩
/-- Rotation entry 4859 in the panel certificates modulo 83. -/
def e83_4859 : Entry := ⟨((-450,495,1050),(-402,990,-639),(-1089,-570,-198)),0,3,24⟩
/-- Rotation entry 4860 in the panel certificates modulo 83. -/
def e83_4860 : Entry := ⟨((-1215,270,-30),(-138,-495,1134),(-234,-1110,-513)),0,3,30⟩
/-- Rotation entry 4861 in the panel certificates modulo 83. -/
def e83_4861 : Entry := ⟨((-810,945,30),(942,810,-81),(81,30,1242)),0,3,38⟩
/-- Rotation entry 4862 in the panel certificates modulo 83. -/
def e83_4862 : Entry := ⟨((-270,705,-990),(591,-810,-738),(-1062,-630,-159)),0,3,63⟩
/-- Rotation entry 4863 in the panel certificates modulo 83. -/
def e83_4863 : Entry := ⟨((-495,138,1134),(270,1215,-30),(-1110,234,-513)),0,5,4⟩
/-- Rotation entry 4864 in the panel certificates modulo 83. -/
def e83_4864 : Entry := ⟨((-705,-630,810),(270,-1062,-591),(-990,159,-738)),0,5,38⟩
/-- Rotation entry 4865 in the panel certificates modulo 83. -/
def e83_4865 : Entry := ⟨((-1220,-235,80),(-140,320,-1195),(205,-1180,-340)),4,0,24⟩
/-- Rotation entry 4866 in the panel certificates modulo 83. -/
def e83_4866 : Entry := ⟨((-639,1050,-198),(402,450,1089),(990,495,-570)),0,3,74⟩
/-- Rotation entry 4867 in the panel certificates modulo 83. -/
def e83_4867 : Entry := ⟨((-880,-445,-760),(-835,80,920),(-280,1160,-355)),1,0,16⟩
/-- Rotation entry 4868 in the panel certificates modulo 83. -/
def e83_4868 : Entry := ⟨((-513,-1110,234),(-30,270,1215),(-1134,495,-138)),0,3,35⟩
/-- Rotation entry 4869 in the panel certificates modulo 83. -/
def e83_4869 : Entry := ⟨((-810,-945,30),(81,-30,1242),(942,-810,-81)),0,3,57⟩
/-- Rotation entry 4870 in the panel certificates modulo 83. -/
def e83_4870 : Entry := ⟨((-705,-378,-954),(990,54,-753),(270,-1185,270)),0,5,35⟩
/-- Rotation entry 4871 in the panel certificates modulo 83. -/
def e83_4871 : Entry := ⟨((-166,-415,-1162),(913,-830,166),(830,830,-415)),1,3,0⟩
/-- Rotation entry 4872 in the panel certificates modulo 83. -/
def e83_4872 : Entry := ⟨((520,565,-980),(395,920,740),(-1060,620,-205)),1,0,2⟩
/-- Rotation entry 4873 in the panel certificates modulo 83. -/
def e83_4873 : Entry := ⟨((-1165,-172,404),(-220,1220,-115),(380,179,1172)),1,5,63⟩
/-- Rotation entry 4874 in the panel certificates modulo 83. -/
def e83_4874 : Entry := ⟨((-280,-880,-835),(1160,-445,80),(355,760,-920)),1,0,57⟩
/-- Rotation entry 4875 in the panel certificates modulo 83. -/
def e83_4875 : Entry := ⟨((-875,784,412),(880,835,280),(100,-488,1141)),1,5,44⟩
/-- Rotation entry 4876 in the panel certificates modulo 83. -/
def e83_4876 : Entry := ⟨((30,-1242,-81),(810,81,-942),(-945,30,-810)),0,5,44⟩
/-- Rotation entry 4877 in the panel certificates modulo 83. -/
def e83_4877 : Entry := ⟨((-220,-640,-1045),(-1165,-220,380),(-380,1045,-560)),1,0,13⟩
/-- Rotation entry 4878 in the panel certificates modulo 83. -/
def e83_4878 : Entry := ⟨((-1060,-620,205),(395,-920,-740),(520,-565,980)),4,0,3⟩
/-- Rotation entry 4879 in the panel certificates modulo 83. -/
def e83_4879 : Entry := ⟨((-220,1220,-115),(1165,172,-404),(-380,-179,-1172)),1,5,63⟩
/-- Rotation entry 4880 in the panel certificates modulo 83. -/
def e83_4880 : Entry := ⟨((395,1180,40),(-520,136,1123),(-1060,373,-536)),4,5,84⟩
/-- Rotation entry 4881 in the panel certificates modulo 83. -/
def e83_4881 : Entry := ⟨((-378,-705,-954),(54,990,-753),(-1185,270,270)),0,2,4⟩
/-- Rotation entry 4882 in the panel certificates modulo 83. -/
def e83_4882 : Entry := ⟨((-520,-445,1040),(-676,1040,107),(-907,-520,-676)),1,2,84⟩
/-- Rotation entry 4883 in the panel certificates modulo 83. -/
def e83_4883 : Entry := ⟨((-1220,205,-140),(80,-340,-1195),(-235,-1180,320)),1,0,45⟩
/-- Rotation entry 4884 in the panel certificates modulo 83. -/
def e83_4884 : Entry := ⟨((-715,980,-280),(280,-140,-1205),(-980,-755,-140)),1,0,76⟩
/-- Rotation entry 4885 in the panel certificates modulo 83. -/
def e83_4885 : Entry := ⟨((-80,1160,-445),(920,355,760),(835,-280,-880)),4,0,42⟩
/-- Rotation entry 4886 in the panel certificates modulo 83. -/
def e83_4886 : Entry := ⟨((-1185,-270,-270),(54,-990,753),(-378,705,954)),0,3,1⟩
/-- Rotation entry 4887 in the panel certificates modulo 83. -/
def e83_4887 : Entry := ⟨((-270,30,-1215),(927,810,-186),(-786,945,198)),0,3,4⟩
/-- Rotation entry 4888 in the panel certificates modulo 83. -/
def e83_4888 : Entry := ⟨((-666,945,-462),(-63,510,1134),(1050,630,-225)),0,3,16⟩
/-- Rotation entry 4889 in the panel certificates modulo 83. -/
def e83_4889 : Entry := ⟨((-975,-630,-450),(234,450,-1137),(-738,975,234)),0,3,28⟩
/-- Rotation entry 4890 in the panel certificates modulo 83. -/
def e83_4890 : Entry := ⟨((-705,18,-1026),(810,774,-543),(630,-975,-450)),0,5,8⟩
/-- Rotation entry 4891 in the panel certificates modulo 83. -/
def e83_4891 : Entry := ⟨((-1215,198,-186),(-270,-786,927),(-30,-945,-810)),0,5,52⟩
/-- Rotation entry 4892 in the panel certificates modulo 83. -/
def e83_4892 : Entry := ⟨((-340,-205,-1180),(1004,620,-397),(653,-1060,-4)),1,3,8⟩
/-- Rotation entry 4893 in the panel certificates modulo 83. -/
def e83_4893 : Entry := ⟨((-1160,280,355),(308,1205,56),(-331,140,-1192)),1,3,24⟩
/-- Rotation entry 4894 in the panel certificates modulo 83. -/
def e83_4894 : Entry := ⟨((-488,-100,-1141),(835,-880,-280),(784,875,-412)),4,3,52⟩
/-- Rotation entry 4895 in the panel certificates modulo 83. -/
def e83_4895 : Entry := ⟨((-1220,-220,-115),(179,-380,-1172),(-172,1165,-404)),4,3,76⟩
/-- Rotation entry 4896 in the panel certificates modulo 83. -/
def e83_4896 : Entry := ⟨((-235,1024,-668),(1180,368,149),(320,-605,-1040)),4,5,63⟩
/-- Rotation entry 4897 in the panel certificates modulo 83. -/
def e83_4897 : Entry := ⟨((-1195,-224,268),(140,568,1099),(320,-1085,520)),4,5,74⟩
/-- Rotation entry 4898 in the panel certificates modulo 83. -/
def e83_4898 : Entry := ⟨((-830,830,-415),(-166,415,1162),(-913,-830,166)),4,2,0⟩
/-- Rotation entry 4899 in the panel certificates modulo 83. -/
def e83_4899 : Entry := ⟨((-225,1218,-126),(-1050,-126,657),(-630,-225,-1050)),0,5,21⟩
/-- Rotation entry 4900 in the panel certificates modulo 83. -/
def e83_4900 : Entry := ⟨((-323,-560,-1064),(-1064,-380,523),(-560,1045,-380)),1,2,21⟩
/-- Rotation entry 4901 in the panel certificates modulo 83. -/
def e83_4901 : Entry := ⟨((-445,-880,-760),(976,-725,268),(-632,-500,949)),1,2,24⟩
/-- Rotation entry 4902 in the panel certificates modulo 83. -/
def e83_4902 : Entry := ⟨((-1141,-100,488),(412,-875,784),(-280,-880,-835)),1,3,57⟩
/-- Rotation entry 4903 in the panel certificates modulo 83. -/
def e83_4903 : Entry := ⟨((830,830,415),(415,-830,830),(-830,415,830)),2,0,0⟩
/-- Rotation entry 4904 in the panel certificates modulo 83. -/
def e83_4904 : Entry := ⟨((415,830,830),(830,-830,415),(-830,-415,830)),4,0,0⟩
/-- Rotation entry 4905 in the panel certificates modulo 83. -/
def e83_4905 : Entry := ⟨((270,1185,270),(-1215,270,30),(30,270,-1215)),0,0,29⟩
/-- Rotation entry 4906 in the panel certificates modulo 83. -/
def e83_4906 : Entry := ⟨((-270,-270,1185),(30,-1215,-270),(-1215,30,-270)),0,0,32⟩
/-- Rotation entry 4907 in the panel certificates modulo 83. -/
def e83_4907 : Entry := ⟨((1215,270,30),(30,-270,1215),(-270,1185,270)),0,0,36⟩
/-- Rotation entry 4908 in the panel certificates modulo 83. -/
def e83_4908 : Entry := ⟨((810,630,705),(945,-510,-630),(30,-945,810)),0,0,43⟩
/-- Rotation entry 4909 in the panel certificates modulo 83. -/
def e83_4909 : Entry := ⟨((-705,630,810),(-630,510,-945),(810,945,-30)),0,0,57⟩
/-- Rotation entry 4910 in the panel certificates modulo 83. -/
def e83_4910 : Entry := ⟨((705,810,-630),(810,30,945),(-630,945,510)),0,0,59⟩
/-- Rotation entry 4911 in the panel certificates modulo 83. -/
def e83_4911 : Entry := ⟨((495,990,570),(270,-705,990),(-1110,270,495)),0,0,63⟩
/-- Rotation entry 4912 in the panel certificates modulo 83. -/
def e83_4912 : Entry := ⟨((990,705,-270),(495,-270,1110),(-570,990,495)),0,0,65⟩
/-- Rotation entry 4913 in the panel certificates modulo 83. -/
def e83_4913 : Entry := ⟨((1110,270,495),(-270,-705,990),(-495,990,570)),0,0,66⟩
/-- Rotation entry 4914 in the panel certificates modulo 83. -/
def e83_4914 : Entry := ⟨((570,495,990),(495,-1110,270),(-990,-270,705)),0,0,69⟩
/-- Rotation entry 4915 in the panel certificates modulo 83. -/
def e83_4915 : Entry := ⟨((990,705,270),(570,-990,495),(-495,270,1110)),0,0,71⟩
/-- Rotation entry 4916 in the panel certificates modulo 83. -/
def e83_4916 : Entry := ⟨((-270,1110,495),(-705,270,-990),(990,495,-570)),0,0,74⟩
/-- Rotation entry 4917 in the panel certificates modulo 83. -/
def e83_4917 : Entry := ⟨((-990,570,495),(-705,-990,-270),(-270,495,-1110)),0,0,78⟩
/-- Rotation entry 4918 in the panel certificates modulo 83. -/
def e83_4918 : Entry := ⟨((270,1110,495),(990,-495,570),(-705,-270,990)),0,0,79⟩
/-- Rotation entry 4919 in the panel certificates modulo 83. -/
def e83_4919 : Entry := ⟨((-270,495,1110),(990,-570,495),(-705,-990,270)),0,0,80⟩
/-- Rotation entry 4920 in the panel certificates modulo 83. -/
def e83_4920 : Entry := ⟨((495,570,990),(1110,-495,-270),(-270,-990,705)),0,0,81⟩
/-- Rotation entry 4921 in the panel certificates modulo 83. -/
def e83_4921 : Entry := ⟨((-1060,-205,620),(-520,980,-565),(395,740,920)),1,0,3⟩
/-- Rotation entry 4922 in the panel certificates modulo 83. -/
def e83_4922 : Entry := ⟨((205,-620,1060),(980,-565,-520),(740,920,395)),1,0,34⟩
/-- Rotation entry 4923 in the panel certificates modulo 83. -/
def e83_4923 : Entry := ⟨((-880,725,500),(-875,-800,-380),(-100,620,-1075)),1,0,42⟩
/-- Rotation entry 4924 in the panel certificates modulo 83. -/
def e83_4924 : Entry := ⟨((835,280,880),(-920,355,760),(80,1160,-445)),1,0,47⟩
/-- Rotation entry 4925 in the panel certificates modulo 83. -/
def e83_4925 : Entry := ⟨((-205,140,1220),(-1180,320,-235),(-340,-1195,80)),1,0,49⟩
/-- Rotation entry 4926 in the panel certificates modulo 83. -/
def e83_4926 : Entry := ⟨((-980,715,280),(-140,280,-1205),(-755,-980,-140)),1,0,83⟩
/-- Rotation entry 4927 in the panel certificates modulo 83. -/
def e83_4927 : Entry := ⟨((30,945,810),(-270,-786,927),(1215,-198,186)),0,5,52⟩
/-- Rotation entry 4928 in the panel certificates modulo 83. -/
def e83_4928 : Entry := ⟨((-270,-495,1110),(-990,-570,-495),(-705,990,270)),0,0,75⟩
/-- Rotation entry 4929 in the panel certificates modulo 83. -/
def e83_4929 : Entry := ⟨((445,880,760),(1160,-280,-355),(-80,835,-920)),1,0,24⟩
/-- Rotation entry 4930 in the panel certificates modulo 83. -/
def e83_4930 : Entry := ⟨((-320,235,1180),(-140,-1220,205),(1195,-80,340)),1,0,38⟩
/-- Rotation entry 4931 in the panel certificates modulo 83. -/
def e83_4931 : Entry := ⟨((340,1195,-80),(205,-140,-1220),(1180,-320,235)),1,0,49⟩
/-- Rotation entry 4932 in the panel certificates modulo 83. -/
def e83_4932 : Entry := ⟨((1060,395,520),(205,740,-980),(-620,920,565)),3,0,7⟩
/-- Rotation entry 4933 in the panel certificates modulo 83. -/
def e83_4933 : Entry := ⟨((380,1165,-220),(-1045,220,-640),(560,-380,-1045)),3,0,25⟩
/-- Rotation entry 4934 in the panel certificates modulo 83. -/
def e83_4934 : Entry := ⟨((-340,1195,80),(1180,320,235),(205,140,-1220)),3,0,42⟩
/-- Rotation entry 4935 in the panel certificates modulo 83. -/
def e83_4935 : Entry := ⟨((-380,-115,1180),(-1160,-220,-395),(-245,1220,40)),3,0,47⟩
/-- Rotation entry 4936 in the panel certificates modulo 83. -/
def e83_4936 : Entry := ⟨((100,620,1075),(880,725,-500),(875,-800,380)),3,0,49⟩
/-- Rotation entry 4937 in the panel certificates modulo 83. -/
def e83_4937 : Entry := ⟨((-80,1160,445),(-835,280,-880),(-920,-355,760)),3,0,56⟩
/-- Rotation entry 4938 in the panel certificates modulo 83. -/
def e83_4938 : Entry := ⟨((-395,-40,1180),(-1160,245,-380),(220,1220,115)),3,0,83⟩
/-- Rotation entry 4939 in the panel certificates modulo 83. -/
def e83_4939 : Entry := ⟨((-927,810,-186),(-786,-945,-198),(270,30,-1215)),0,2,1⟩
/-- Rotation entry 4940 in the panel certificates modulo 83. -/
def e83_4940 : Entry := ⟨((-81,1110,-558),(450,-495,-1050),(1158,270,369)),0,2,24⟩
/-- Rotation entry 4941 in the panel certificates modulo 83. -/
def e83_4941 : Entry := ⟨((-1089,570,198),(-450,-495,-1050),(-402,-990,639)),0,2,25⟩
/-- Rotation entry 4942 in the panel certificates modulo 83. -/
def e83_4942 : Entry := ⟨((1158,-270,369),(-450,-495,1050),(81,1110,558)),0,2,26⟩
/-- Rotation entry 4943 in the panel certificates modulo 83. -/
def e83_4943 : Entry := ⟨((234,1110,-513),(1215,-270,-30),(138,495,1134)),0,2,29⟩
/-- Rotation entry 4944 in the panel certificates modulo 83. -/
def e83_4944 : Entry := ⟨((-1215,-30,-270),(-186,-810,927),(-198,945,786)),0,2,34⟩
/-- Rotation entry 4945 in the panel certificates modulo 83. -/
def e83_4945 : Entry := ⟨((1134,225,462),(63,1050,-666),(-510,630,945)),0,2,50⟩
/-- Rotation entry 4946 in the panel certificates modulo 83. -/
def e83_4946 : Entry := ⟨((-543,450,1026),(-810,630,-705),(-774,-975,18)),0,2,52⟩
/-- Rotation entry 4947 in the panel certificates modulo 83. -/
def e83_4947 : Entry := ⟨((-159,990,738),(-1062,270,-591),(630,705,-810)),0,2,55⟩
/-- Rotation entry 4948 in the panel certificates modulo 83. -/
def e83_4948 : Entry := ⟨((942,810,81),(810,-945,30),(-81,-30,1242)),0,2,60⟩
/-- Rotation entry 4949 in the panel certificates modulo 83. -/
def e83_4949 : Entry := ⟨((882,495,726),(726,-990,-207),(-495,-570,990)),0,2,62⟩
/-- Rotation entry 4950 in the panel certificates modulo 83. -/
def e83_4950 : Entry := ⟨((-270,705,990),(-1062,-630,159),(-591,810,-738)),0,2,82⟩
/-- Rotation entry 4951 in the panel certificates modulo 83. -/
def e83_4951 : Entry := ⟨((270,1215,-30),(1110,-234,513),(-495,138,1134)),0,5,4⟩
/-- Rotation entry 4952 in the panel certificates modulo 83. -/
def e83_4952 : Entry := ⟨((-225,126,1218),(1050,657,126),(-630,1050,-225)),0,5,25⟩
/-- Rotation entry 4953 in the panel certificates modulo 83. -/
def e83_4953 : Entry := ⟨((-705,954,-378),(270,-270,-1185),(990,753,54)),0,5,34⟩
/-- Rotation entry 4954 in the panel certificates modulo 83. -/
def e83_4954 : Entry := ⟨((-570,-495,990),(-990,726,-207),(495,882,726)),0,5,68⟩
/-- Rotation entry 4955 in the panel certificates modulo 83. -/
def e83_4955 : Entry := ⟨((-880,605,-640),(556,-320,-1067),(683,1040,44)),1,2,4⟩
/-- Rotation entry 4956 in the panel certificates modulo 83. -/
def e83_4956 : Entry := ⟨((35,1232,176),(880,-149,868),(880,100,-875)),1,5,82⟩
/-- Rotation entry 4957 in the panel certificates modulo 83. -/
def e83_4957 : Entry := ⟨((-1052,395,-536),(661,740,-752),(-80,920,835)),3,2,21⟩
/-- Rotation entry 4958 in the panel certificates modulo 83. -/
def e83_4958 : Entry := ⟨((875,880,-100),(784,-835,-488),(412,-280,1141)),3,2,68⟩
/-- Rotation entry 4959 in the panel certificates modulo 83. -/
def e83_4959 : Entry := ⟨((-495,450,1050),(1050,630,225),(450,-975,630)),0,0,15⟩
/-- Rotation entry 4960 in the panel certificates modulo 83. -/
def e83_4960 : Entry := ⟨((-1050,225,-630),(495,1050,-450),(-450,630,975)),0,0,19⟩
/-- Rotation entry 4961 in the panel certificates modulo 83. -/
def e83_4961 : Entry := ⟨((-280,980,-715),(1205,140,-280),(-140,-755,-980)),1,0,68⟩
/-- Rotation entry 4962 in the panel certificates modulo 83. -/
def e83_4962 : Entry := ⟨((880,725,-500),(-100,-620,-1075),(-875,800,-380)),3,0,49⟩
/-- Rotation entry 4963 in the panel certificates modulo 83. -/
def e83_4963 : Entry := ⟨((245,40,1220),(380,1180,-115),(-1160,395,220)),3,0,52⟩
/-- Rotation entry 4964 in the panel certificates modulo 83. -/
def e83_4964 : Entry := ⟨((738,975,234),(234,-450,1137),(975,-630,-450)),0,2,21⟩
/-- Rotation entry 4965 in the panel certificates modulo 83. -/
def e83_4965 : Entry := ⟨((-415,-830,830),(-1162,166,-415),(-166,913,830)),3,4,0⟩
/-- Rotation entry 4966 in the panel certificates modulo 83. -/
def e83_4966 : Entry := ⟨((80,445,1160),(835,-880,280),(920,760,-355)),3,0,46⟩
/-- Rotation entry 4967 in the panel certificates modulo 83. -/
def e83_4967 : Entry := ⟨((30,945,-810),(1242,30,81),(-81,810,942)),0,2,46⟩
/-- Rotation entry 4968 in the panel certificates modulo 83. -/
def e83_4968 : Entry := ⟨((1185,270,270),(-54,-753,990),(-378,954,705)),0,4,1⟩
/-- Rotation entry 4969 in the panel certificates modulo 83. -/
def e83_4969 : Entry := ⟨((234,513,-1110),(1215,30,270),(-138,1134,495)),0,4,34⟩
/-- Rotation entry 4970 in the panel certificates modulo 83. -/
def e83_4970 : Entry := ⟨((-810,630,705),(-738,159,-990),(591,1062,-270)),0,4,46⟩
/-- Rotation entry 4971 in the panel certificates modulo 83. -/
def e83_4971 : Entry := ⟨((591,1062,270),(738,-159,-990),(810,-630,705)),0,4,52⟩
/-- Rotation entry 4972 in the panel certificates modulo 83. -/
def e83_4972 : Entry := ⟨((495,990,-570),(-726,-207,-990),(-882,726,495)),0,4,82⟩
/-- Rotation entry 4973 in the panel certificates modulo 83. -/
def e83_4973 : Entry := ⟨((80,1220,-235),(-1195,140,320),(340,205,1180)),1,0,8⟩
/-- Rotation entry 4974 in the panel certificates modulo 83. -/
def e83_4974 : Entry := ⟨((-520,980,-565),(-1060,-205,620),(-395,-740,-920)),1,0,3⟩
/-- Rotation entry 4975 in the panel certificates modulo 83. -/
def e83_4975 : Entry := ⟨((760,880,445),(355,280,-1160),(920,-835,80)),1,0,12⟩
/-- Rotation entry 4976 in the panel certificates modulo 83. -/
def e83_4976 : Entry := ⟨((-340,80,-1195),(-1180,-235,320),(-205,1220,140)),1,0,46⟩
/-- Rotation entry 4977 in the panel certificates modulo 83. -/
def e83_4977 : Entry := ⟨((-1180,-40,395),(115,-1220,220),(380,245,1160)),1,0,64⟩
/-- Rotation entry 4978 in the panel certificates modulo 83. -/
def e83_4978 : Entry := ⟨((755,700,-700),(700,-1000,-245),(700,245,1000)),3,0,3⟩
/-- Rotation entry 4979 in the panel certificates modulo 83. -/
def e83_4979 : Entry := ⟨((205,980,-740),(-620,-565,-920),(1060,-520,-395)),3,0,12⟩
/-- Rotation entry 4980 in the panel certificates modulo 83. -/
def e83_4980 : Entry := ⟨((380,1180,-115),(245,40,1220),(1160,-395,-220)),3,0,52⟩
/-- Rotation entry 4981 in the panel certificates modulo 83. -/
def e83_4981 : Entry := ⟨((-280,715,980),(-1205,-280,-140),(-140,980,-755)),3,0,64⟩
/-- Rotation entry 4982 in the panel certificates modulo 83. -/
def e83_4982 : Entry := ⟨((100,875,880),(1075,380,-500),(620,-800,725)),3,0,75⟩
/-- Rotation entry 4983 in the panel certificates modulo 83. -/
def e83_4983 : Entry := ⟨((54,990,-753),(-378,-705,-954),(1185,-270,-270)),0,2,4⟩
/-- Rotation entry 4984 in the panel certificates modulo 83. -/
def e83_4984 : Entry := ⟨((126,225,1218),(657,-1050,126),(-1050,-630,225)),0,2,16⟩
/-- Rotation entry 4985 in the panel certificates modulo 83. -/
def e83_4985 : Entry := ⟨((-510,630,945),(-63,-1050,666),(-1134,-225,-462)),0,2,50⟩
/-- Rotation entry 4986 in the panel certificates modulo 83. -/
def e83_4986 : Entry := ⟨((-810,630,-705),(-543,450,1026),(774,975,-18)),0,2,52⟩
/-- Rotation entry 4987 in the panel certificates modulo 83. -/
def e83_4987 : Entry := ⟨((54,1185,-378),(-753,-270,-954),(990,-270,-705)),0,2,61⟩
/-- Rotation entry 4988 in the panel certificates modulo 83. -/
def e83_4988 : Entry := ⟨((-1110,81,558),(-495,450,-1050),(270,1158,369)),0,5,16⟩
/-- Rotation entry 4989 in the panel certificates modulo 83. -/
def e83_4989 : Entry := ⟨((-1050,63,-666),(630,510,-945),(-225,1134,462)),0,5,60⟩
/-- Rotation entry 4990 in the panel certificates modulo 83. -/
def e83_4990 : Entry := ⟨((-570,495,-990),(990,726,-207),(-495,882,726)),0,5,61⟩
/-- Rotation entry 4991 in the panel certificates modulo 83. -/
def e83_4991 : Entry := ⟨((-270,705,990),(1185,378,54),(-270,954,-753)),0,5,82⟩
/-- Rotation entry 4992 in the panel certificates modulo 83. -/
def e83_4992 : Entry := ⟨((570,495,-990),(1089,-450,402),(198,1050,639)),0,2,68⟩
/-- Rotation entry 4993 in the panel certificates modulo 83. -/
def e83_4993 : Entry := ⟨((-1045,220,-640),(380,1165,-220),(-560,380,1045)),3,0,25⟩
/-- Rotation entry 4994 in the panel certificates modulo 83. -/
def e83_4994 : Entry := ⟨((-234,1137,450),(738,-234,975),(-975,-450,630)),0,4,25⟩
/-- Rotation entry 4995 in the panel certificates modulo 83. -/
def e83_4995 : Entry := ⟨((186,927,-810),(1215,-270,-30),(-198,-786,-945)),0,4,29⟩
/-- Rotation entry 4996 in the panel certificates modulo 83. -/
def e83_4996 : Entry := ⟨((-975,18,774),(-450,-1026,-543),(630,-705,810)),0,5,50⟩
/-- Rotation entry 4997 in the panel certificates modulo 83. -/
def e83_4997 : Entry := ⟨((-980,404,-653),(-755,-700,700),(-140,947,796)),3,5,3⟩
/-- Rotation entry 4998 in the panel certificates modulo 83. -/
def e83_4998 : Entry := ⟨((225,630,-1050),(-462,-945,-666),(-1134,510,63)),0,2,8⟩
/-- Rotation entry 4999 in the panel certificates modulo 83. -/
def e83_4999 : Entry := ⟨((138,495,1134),(234,1110,-513),(-1215,270,30)),0,2,29⟩
/-- Rotation entry 5000 in the panel certificates modulo 83. -/
def e83_5000 : Entry := ⟨((-639,402,990),(198,-1089,570),(1050,450,495)),0,4,8⟩
/-- Rotation entry 5001 in the panel certificates modulo 83. -/
def e83_5001 : Entry := ⟨((-630,975,450),(-810,-774,543),(-705,18,-1026)),0,5,8⟩
/-- Rotation entry 5002 in the panel certificates modulo 83. -/
def e83_5002 : Entry := ⟨((-1185,-378,-54),(-270,954,-753),(-270,705,990)),0,5,82⟩
/-- Rotation entry 5003 in the panel certificates modulo 83. -/
def e83_5003 : Entry := ⟨((-920,-620,565),(-740,205,-980),(-395,1060,520)),1,0,28⟩
/-- Rotation entry 5004 in the panel certificates modulo 83. -/
def e83_5004 : Entry := ⟨((205,-340,1180),(-1220,80,235),(140,1195,320)),3,0,28⟩
/-- Rotation entry 5005 in the panel certificates modulo 83. -/
def e83_5005 : Entry := ⟨((-810,630,-705),(543,-450,-1026),(774,975,-18)),0,2,52⟩
/-- Rotation entry 5006 in the panel certificates modulo 83. -/
def e83_5006 : Entry := ⟨((225,630,-1050),(1134,-510,-63),(462,945,666)),0,2,8⟩
/-- Rotation entry 5007 in the panel certificates modulo 83. -/
def e83_5007 : Entry := ⟨((880,35,880),(-875,176,868),(100,1232,-149)),3,5,29⟩
/-- Rotation entry 5008 in the panel certificates modulo 83. -/
def e83_5008 : Entry := ⟨((-225,630,1050),(1134,510,-63),(462,-945,666)),0,2,10⟩
/-- Rotation entry 5009 in the panel certificates modulo 83. -/
def e83_5009 : Entry := ⟨((-445,1160,80),(-880,-280,-835),(-760,-355,920)),1,0,50⟩
/-- Rotation entry 5010 in the panel certificates modulo 83. -/
def e83_5010 : Entry := ⟨((-1160,-355,280),(80,-920,-835),(-445,760,-880)),3,0,21⟩
/-- Rotation entry 5011 in the panel certificates modulo 83. -/
def e83_5011 : Entry := ⟨((-1180,-395,-40),(-115,220,1220),(-380,1160,-245)),3,0,61⟩
/-- Rotation entry 5012 in the panel certificates modulo 83. -/
def e83_5012 : Entry := ⟨((415,-830,830),(830,830,415),(830,-415,-830)),2,0,0⟩
/-- Rotation entry 5013 in the panel certificates modulo 83. -/
def e83_5013 : Entry := ⟨((1162,415,166),(166,-830,913),(415,-830,-830)),1,2,0⟩
/-- Rotation entry 5014 in the panel certificates modulo 83. -/
def e83_5014 : Entry := ⟨((1050,-450,-495),(225,-630,1050),(630,975,450)),0,0,9⟩
/-- Rotation entry 5015 in the panel certificates modulo 83. -/
def e83_5015 : Entry := ⟨((630,-225,-1050),(975,630,450),(-450,1050,-495)),0,0,28⟩
/-- Rotation entry 5016 in the panel certificates modulo 83. -/
def e83_5016 : Entry := ⟨((945,-510,-630),(810,630,705),(-30,945,-810)),0,0,43⟩
/-- Rotation entry 5017 in the panel certificates modulo 83. -/
def e83_5017 : Entry := ⟨((570,-990,495),(990,705,270),(495,-270,-1110)),0,0,71⟩
/-- Rotation entry 5018 in the panel certificates modulo 83. -/
def e83_5018 : Entry := ⟨((990,-570,495),(-270,495,1110),(705,990,-270)),0,0,80⟩
/-- Rotation entry 5019 in the panel certificates modulo 83. -/
def e83_5019 : Entry := ⟨((1110,-495,-270),(495,570,990),(270,990,-705)),0,0,81⟩
/-- Rotation entry 5020 in the panel certificates modulo 83. -/
def e83_5020 : Entry := ⟨((1195,320,-140),(-340,1180,-205),(-80,-235,-1220)),3,0,5⟩
/-- Rotation entry 5021 in the panel certificates modulo 83. -/
def e83_5021 : Entry := ⟨((-920,-835,-80),(-760,880,-445),(355,-280,-1160)),3,0,6⟩
/-- Rotation entry 5022 in the panel certificates modulo 83. -/
def e83_5022 : Entry := ⟨((920,-620,-565),(395,1060,-520),(740,205,980)),3,0,22⟩
/-- Rotation entry 5023 in the panel certificates modulo 83. -/
def e83_5023 : Entry := ⟨((205,-1180,340),(-1220,-235,-80),(-140,320,1195)),3,0,23⟩
/-- Rotation entry 5024 in the panel certificates modulo 83. -/
def e83_5024 : Entry := ⟨((1000,-700,-245),(700,755,700),(-245,-700,1000)),3,0,35⟩
/-- Rotation entry 5025 in the panel certificates modulo 83. -/
def e83_5025 : Entry := ⟨((1180,320,235),(205,140,-1220),(340,-1195,-80)),3,0,42⟩
/-- Rotation entry 5026 in the panel certificates modulo 83. -/
def e83_5026 : Entry := ⟨((500,-725,-880),(-380,800,-875),(-1075,-620,-100)),3,0,55⟩
/-- Rotation entry 5027 in the panel certificates modulo 83. -/
def e83_5027 : Entry := ⟨((140,-980,755),(-1205,-280,-140),(280,-715,-980)),3,0,64⟩
/-- Rotation entry 5028 in the panel certificates modulo 83. -/
def e83_5028 : Entry := ⟨((-715,-980,-280),(-980,755,-140),(280,140,-1205)),3,0,74⟩
/-- Rotation entry 5029 in the panel certificates modulo 83. -/
def e83_5029 : Entry := ⟨((495,-1050,450),(-1110,-558,-81),(270,-369,-1158)),0,6,14⟩
/-- Rotation entry 5030 in the panel certificates modulo 83. -/
def e83_5030 : Entry := ⟨((-225,-1218,-126),(-630,225,-1050),(-1050,126,657)),0,6,27⟩
/-- Rotation entry 5031 in the panel certificates modulo 83. -/
def e83_5031 : Entry := ⟨((945,30,810),(-810,81,942),(-30,-1242,81)),0,6,51⟩
/-- Rotation entry 5032 in the panel certificates modulo 83. -/
def e83_5032 : Entry := ⟨((945,-510,630),(630,1071,-78),(510,-378,-1071)),0,6,53⟩
/-- Rotation entry 5033 in the panel certificates modulo 83. -/
def e83_5033 : Entry := ⟨((945,-630,-510),(510,1071,-378),(630,78,1071)),0,6,56⟩
/-- Rotation entry 5034 in the panel certificates modulo 83. -/
def e83_5034 : Entry := ⟨((705,-630,-810),(-990,-159,-738),(-270,-1062,591)),0,6,57⟩
/-- Rotation entry 5035 in the panel certificates modulo 83. -/
def e83_5035 : Entry := ⟨((705,-270,-990),(-810,591,-738),(-630,-1062,-159)),0,6,77⟩
/-- Rotation entry 5036 in the panel certificates modulo 83. -/
def e83_5036 : Entry := ⟨((-320,-1108,469),(-520,565,980),(1085,-56,608)),3,6,4⟩
/-- Rotation entry 5037 in the panel certificates modulo 83. -/
def e83_5037 : Entry := ⟨((205,-844,892),(-1180,115,380),(-340,-908,-781)),3,6,50⟩
/-- Rotation entry 5038 in the panel certificates modulo 83. -/
def e83_5038 : Entry := ⟨((830,415,830),(830,166,-913),(415,-1162,166)),3,6,0⟩
/-- Rotation entry 5039 in the panel certificates modulo 83. -/
def e83_5039 : Entry := ⟨((-1060,-620,-205),(-395,920,-740),(520,-565,-980)),3,0,4⟩
/-- Rotation entry 5040 in the panel certificates modulo 83. -/
def e83_5040 : Entry := ⟨((-80,-235,-1220),(-340,1180,-205),(1195,320,-140)),3,0,5⟩
/-- Rotation entry 5041 in the panel certificates modulo 83. -/
def e83_5041 : Entry := ⟨((640,-880,-605),(-605,-880,640),(880,35,880)),3,0,29⟩
/-- Rotation entry 5042 in the panel certificates modulo 83. -/
def e83_5042 : Entry := ⟨((835,-880,280),(80,445,1160),(-920,-760,355)),3,0,46⟩
/-- Rotation entry 5043 in the panel certificates modulo 83. -/
def e83_5043 : Entry := ⟨((1040,-605,320),(445,1040,520),(520,320,-1085)),3,0,65⟩
/-- Rotation entry 5044 in the panel certificates modulo 83. -/
def e83_5044 : Entry := ⟨((320,-1085,-520),(605,-320,1040),(1040,520,-445)),3,0,77⟩
/-- Rotation entry 5045 in the panel certificates modulo 83. -/
def e83_5045 : Entry := ⟨((-245,380,-1160),(-1220,-115,220),(40,-1180,-395)),3,0,80⟩
/-- Rotation entry 5046 in the panel certificates modulo 83. -/
def e83_5046 : Entry := ⟨((-234,-975,738),(450,630,975),(1137,-450,-234)),0,2,14⟩
/-- Rotation entry 5047 in the panel certificates modulo 83. -/
def e83_5047 : Entry := ⟨((450,-495,-1050),(-81,1110,-558),(-1158,-270,-369)),0,2,24⟩
/-- Rotation entry 5048 in the panel certificates modulo 83. -/
def e83_5048 : Entry := ⟨((-186,-810,927),(-1215,-30,-270),(198,-945,-786)),0,2,34⟩
/-- Rotation entry 5049 in the panel certificates modulo 83. -/
def e83_5049 : Entry := ⟨((-513,-1110,-234),(-1134,495,138),(-30,270,-1215)),0,2,36⟩
/-- Rotation entry 5050 in the panel certificates modulo 83. -/
def e83_5050 : Entry := ⟨((462,-225,-1134),(-945,630,-510),(666,1050,63)),0,2,42⟩
/-- Rotation entry 5051 in the panel certificates modulo 83. -/
def e83_5051 : Entry := ⟨((-63,-1050,666),(-510,630,945),(1134,225,462)),0,2,50⟩
/-- Rotation entry 5052 in the panel certificates modulo 83. -/
def e83_5052 : Entry := ⟨((738,-990,159),(-591,-270,1062),(810,705,630)),0,2,56⟩
/-- Rotation entry 5053 in the panel certificates modulo 83. -/
def e83_5053 : Entry := ⟨((-880,-605,-640),(-683,1040,-44),(556,320,-1067)),3,2,2⟩
/-- Rotation entry 5054 in the panel certificates modulo 83. -/
def e83_5054 : Entry := ⟨((821,-920,-172),(-872,-835,304),(340,80,1195)),3,2,53⟩
/-- Rotation entry 5055 in the panel certificates modulo 83. -/
def e83_5055 : Entry := ⟨((830,-830,415),(415,830,830),(830,415,-830)),4,0,0⟩
/-- Rotation entry 5056 in the panel certificates modulo 83. -/
def e83_5056 : Entry := ⟨((-630,-810,705),(945,-30,810),(510,-945,-630)),0,0,44⟩
/-- Rotation entry 5057 in the panel certificates modulo 83. -/
def e83_5057 : Entry := ⟨((510,-630,-945),(630,-705,810),(945,810,-30)),0,0,50⟩
/-- Rotation entry 5058 in the panel certificates modulo 83. -/
def e83_5058 : Entry := ⟨((-320,-1195,-140),(1180,-340,205),(-235,-80,1220)),3,0,14⟩
/-- Rotation entry 5059 in the panel certificates modulo 83. -/
def e83_5059 : Entry := ⟨((-740,395,-920),(-980,-520,565),(205,-1060,-620)),3,0,30⟩
/-- Rotation entry 5060 in the panel certificates modulo 83. -/
def e83_5060 : Entry := ⟨((1218,225,-126),(-225,630,-1050),(126,-1050,-657)),0,2,9⟩
/-- Rotation entry 5061 in the panel certificates modulo 83. -/
def e83_5061 : Entry := ⟨((657,-1050,126),(126,225,1218),(1050,630,-225)),0,2,16⟩
/-- Rotation entry 5062 in the panel certificates modulo 83. -/
def e83_5062 : Entry := ⟨((-450,495,-1050),(1089,570,-198),(402,-990,-639)),0,2,23⟩
/-- Rotation entry 5063 in the panel certificates modulo 83. -/
def e83_5063 : Entry := ⟨((-753,-270,-954),(54,1185,-378),(-990,270,705)),0,2,61⟩
/-- Rotation entry 5064 in the panel certificates modulo 83. -/
def e83_5064 : Entry := ⟨((1089,-450,402),(570,495,-990),(-198,-1050,-639)),0,2,68⟩
/-- Rotation entry 5065 in the panel certificates modulo 83. -/
def e83_5065 : Entry := ⟨((-340,-80,-1195),(-821,920,172),(872,835,-304)),3,2,53⟩
/-- Rotation entry 5066 in the panel certificates modulo 83. -/
def e83_5066 : Entry := ⟨((30,-270,1215),(1215,270,30),(270,-1185,-270)),0,0,36⟩
/-- Rotation entry 5067 in the panel certificates modulo 83. -/
def e83_5067 : Entry := ⟨((-235,-1220,80),(320,-140,-1195),(-1180,205,-340)),3,0,16⟩
/-- Rotation entry 5068 in the panel certificates modulo 83. -/
def e83_5068 : Entry := ⟨((-560,-1045,-380),(-380,-220,1165),(-1045,640,-220)),3,0,27⟩
/-- Rotation entry 5069 in the panel certificates modulo 83. -/
def e83_5069 : Entry := ⟨((620,100,-1075),(-800,875,-380),(-725,-880,-500)),3,0,40⟩
/-- Rotation entry 5070 in the panel certificates modulo 83. -/
def e83_5070 : Entry := ⟨((80,-1160,-445),(920,355,-760),(-835,280,-880)),3,0,56⟩
/-- Rotation entry 5071 in the panel certificates modulo 83. -/
def e83_5071 : Entry := ⟨((495,138,-1134),(-1110,-234,-513),(270,-1215,-30)),0,6,2⟩
/-- Rotation entry 5072 in the panel certificates modulo 83. -/
def e83_5072 : Entry := ⟨((630,-975,450),(-705,18,1026),(810,774,543)),0,6,7⟩
/-- Rotation entry 5073 in the panel certificates modulo 83. -/
def e83_5073 : Entry := ⟨((-495,-990,570),(450,402,1089),(-1050,639,198)),0,6,82⟩
/-- Rotation entry 5074 in the panel certificates modulo 83. -/
def e83_5074 : Entry := ⟨((-220,-1165,380),(-640,-220,-1045),(-1045,380,560)),1,0,5⟩
/-- Rotation entry 5075 in the panel certificates modulo 83. -/
def e83_5075 : Entry := ⟨((-1060,-520,395),(-620,565,-920),(205,-980,-740)),1,0,6⟩
/-- Rotation entry 5076 in the panel certificates modulo 83. -/
def e83_5076 : Entry := ⟨((140,-1195,320),(1220,80,-235),(205,340,1180)),1,0,22⟩
/-- Rotation entry 5077 in the panel certificates modulo 83. -/
def e83_5077 : Entry := ⟨((-1045,-220,-640),(560,380,-1045),(380,-1165,-220)),1,0,23⟩
/-- Rotation entry 5078 in the panel certificates modulo 83. -/
def e83_5078 : Entry := ⟨((1160,-355,-280),(80,920,-835),(-445,-760,-880)),1,0,27⟩
/-- Rotation entry 5079 in the panel certificates modulo 83. -/
def e83_5079 : Entry := ⟨((395,-1060,-520),(920,620,-565),(740,-205,980)),1,0,28⟩
/-- Rotation entry 5080 in the panel certificates modulo 83. -/
def e83_5080 : Entry := ⟨((-875,-800,-380),(-880,725,500),(100,-620,1075)),1,0,42⟩
/-- Rotation entry 5081 in the panel certificates modulo 83. -/
def e83_5081 : Entry := ⟨((-380,-875,-800),(-1075,-100,620),(500,-880,725)),1,0,51⟩
/-- Rotation entry 5082 in the panel certificates modulo 83. -/
def e83_5082 : Entry := ⟨((138,-495,1134),(1215,270,-30),(234,-1110,-513)),0,2,35⟩
/-- Rotation entry 5083 in the panel certificates modulo 83. -/
def e83_5083 : Entry := ⟨((-630,-705,810),(-1062,270,-591),(159,-990,-738)),0,2,55⟩
/-- Rotation entry 5084 in the panel certificates modulo 83. -/
def e83_5084 : Entry := ⟨((630,-975,450),(705,-18,-1026),(810,774,543)),0,6,7⟩
/-- Rotation entry 5085 in the panel certificates modulo 83. -/
def e83_5085 : Entry := ⟨((495,-450,1050),(990,-402,-639),(-570,-1089,-198)),0,6,16⟩
/-- Rotation entry 5086 in the panel certificates modulo 83. -/
def e83_5086 : Entry := ⟨((-810,-927,186),(-945,786,-198),(-30,270,1215)),0,6,35⟩
/-- Rotation entry 5087 in the panel certificates modulo 83. -/
def e83_5087 : Entry := ⟨((945,-810,30),(810,942,-81),(30,81,1242)),0,6,55⟩
/-- Rotation entry 5088 in the panel certificates modulo 83. -/
def e83_5088 : Entry := ⟨((-640,-220,-1045),(220,1165,-380),(1045,-380,-560)),1,0,5⟩
/-- Rotation entry 5089 in the panel certificates modulo 83. -/
def e83_5089 : Entry := ⟨((205,-1220,-140),(-340,80,-1195),(-1180,-235,320)),1,0,46⟩
/-- Rotation entry 5090 in the panel certificates modulo 83. -/
def e83_5090 : Entry := ⟨((-800,-875,-380),(-725,880,-500),(-620,100,1075)),1,0,59⟩
/-- Rotation entry 5091 in the panel certificates modulo 83. -/
def e83_5091 : Entry := ⟨((980,-715,-280),(-140,280,-1205),(-755,-980,-140)),1,0,83⟩
/-- Rotation entry 5092 in the panel certificates modulo 83. -/
def e83_5092 : Entry := ⟨((1160,-80,-445),(355,920,760),(-280,835,-880)),3,0,59⟩
/-- Rotation entry 5093 in the panel certificates modulo 83. -/
def e83_5093 : Entry := ⟨((198,-1215,-186),(-786,-270,927),(-945,-30,-810)),0,2,51⟩
/-- Rotation entry 5094 in the panel certificates modulo 83. -/
def e83_5094 : Entry := ⟨((-513,30,-1134),(-1110,-270,495),(234,-1215,-138)),0,2,83⟩
/-- Rotation entry 5095 in the panel certificates modulo 83. -/
def e83_5095 : Entry := ⟨((-1110,-513,234),(270,-30,1215),(495,-1134,-138)),0,6,4⟩
/-- Rotation entry 5096 in the panel certificates modulo 83. -/
def e83_5096 : Entry := ⟨((-630,-975,-450),(450,234,-1137),(975,-738,234)),0,6,9⟩
/-- Rotation entry 5097 in the panel certificates modulo 83. -/
def e83_5097 : Entry := ⟨((945,-666,-462),(510,-63,1134),(630,1050,-225)),0,6,24⟩
/-- Rotation entry 5098 in the panel certificates modulo 83. -/
def e83_5098 : Entry := ⟨((-270,-1185,-270),(-990,54,753),(705,-378,954)),0,6,29⟩
/-- Rotation entry 5099 in the panel certificates modulo 83. -/
def e83_5099 : Entry := ⟨((30,-270,-1215),(810,927,-186),(945,-786,198)),0,6,35⟩
/-- Rotation entry 5100 in the panel certificates modulo 83. -/
def e83_5100 : Entry := ⟨((1050,-639,-198),(450,402,1089),(495,990,-570)),0,6,82⟩
/-- Rotation entry 5101 in the panel certificates modulo 83. -/
def e83_5101 : Entry := ⟨((784,-875,412),(835,880,280),(-488,100,1141)),1,2,53⟩
/-- Rotation entry 5102 in the panel certificates modulo 83. -/
def e83_5102 : Entry := ⟨((1220,-220,-115),(172,1165,-404),(-179,-380,-1172)),1,2,77⟩
/-- Rotation entry 5103 in the panel certificates modulo 83. -/
def e83_5103 : Entry := ⟨((280,-1160,355),(1205,308,56),(140,-331,-1192)),1,6,16⟩
/-- Rotation entry 5104 in the panel certificates modulo 83. -/
def e83_5104 : Entry := ⟨((-205,-340,-1180),(620,1004,-397),(-1060,653,-4)),1,6,22⟩
/-- Rotation entry 5105 in the panel certificates modulo 83. -/
def e83_5105 : Entry := ⟨((1024,-235,-668),(368,1180,149),(-605,320,-1040)),3,2,77⟩
/-- Rotation entry 5106 in the panel certificates modulo 83. -/
def e83_5106 : Entry := ⟨((1085,-320,-520),(224,1195,-268),(-568,-140,-1099)),3,2,82⟩
/-- Rotation entry 5107 in the panel certificates modulo 83. -/
def e83_5107 : Entry := ⟨((-100,-488,-1141),(-880,835,-280),(875,784,-412)),3,6,51⟩
/-- Rotation entry 5108 in the panel certificates modulo 83. -/
def e83_5108 : Entry := ⟨((-220,-1220,-115),(-380,179,-1172),(1165,-172,-404)),3,6,83⟩
/-- Rotation entry 5109 in the panel certificates modulo 83. -/
def e83_5109 : Entry := ⟨((-945,-810,30),(-30,81,1242),(-810,942,-81)),0,6,50⟩
/-- Rotation entry 5110 in the panel certificates modulo 83. -/
def e83_5110 : Entry := ⟨((-415,-166,-1162),(-830,913,166),(830,830,-415)),1,6,0⟩
/-- Rotation entry 5111 in the panel certificates modulo 83. -/
def e83_5111 : Entry := ⟨((-880,-280,-835),(-445,1160,80),(760,355,-920)),1,0,50⟩
/-- Rotation entry 5112 in the panel certificates modulo 83. -/
def e83_5112 : Entry := ⟨((1160,-280,-355),(445,880,760),(80,-835,920)),1,0,24⟩
/-- Rotation entry 5113 in the panel certificates modulo 83. -/
def e83_5113 : Entry := ⟨((565,520,-980),(920,395,740),(620,-1060,-205)),1,0,30⟩
/-- Rotation entry 5114 in the panel certificates modulo 83. -/
def e83_5114 : Entry := ⟨((445,520,-1040),(1144,-395,292),(-208,-1060,-619)),1,2,61⟩
/-- Rotation entry 5115 in the panel certificates modulo 83. -/
def e83_5115 : Entry := ⟨((-640,-220,-1045),(-220,-1165,380),(1045,-380,-560)),1,0,5⟩
/-- Rotation entry 5116 in the panel certificates modulo 83. -/
def e83_5116 : Entry := ⟨((-800,-620,-725),(-380,1075,-500),(-875,100,880)),1,0,65⟩
/-- Rotation entry 5117 in the panel certificates modulo 83. -/
def e83_5117 : Entry := ⟨((100,-875,880),(620,800,725),(1075,-380,-500)),1,0,80⟩
/-- Rotation entry 5118 in the panel certificates modulo 83. -/
def e83_5118 : Entry := ⟨((-620,-1060,205),(-920,395,-740),(-565,520,980)),3,0,36⟩
/-- Rotation entry 5119 in the panel certificates modulo 83. -/
def e83_5119 : Entry := ⟨((1180,395,40),(136,-520,1123),(373,-1060,-536)),3,2,61⟩
/-- Rotation entry 5120 in the panel certificates modulo 83. -/
def e83_5120 : Entry := ⟨((-605,-320,-1040),(-1040,520,445),(-320,-1085,520)),1,0,79⟩
/-- Rotation entry 5121 in the panel certificates modulo 83. -/
def e83_5121 : Entry := ⟨((-30,-270,-1215),(1134,495,-138),(-513,1110,-234)),0,2,30⟩
/-- Rotation entry 5122 in the panel certificates modulo 83. -/
def e83_5122 : Entry := ⟨((-1242,30,-81),(81,810,-942),(30,-945,-810)),0,2,53⟩
/-- Rotation entry 5123 in the panel certificates modulo 83. -/
def e83_5123 : Entry := ⟨((-990,-639,-402),(570,-198,-1089),(495,-1050,450)),0,5,14⟩
/-- Rotation entry 5124 in the panel certificates modulo 83. -/
def e83_5124 : Entry := ⟨((270,-927,-786),(-1215,-186,-198),(30,810,-945)),0,5,56⟩
/-- Rotation entry 5125 in the panel certificates modulo 83. -/
def e83_5125 : Entry := ⟨((270,-1110,495),(-1215,-234,138),(-30,-513,-1134)),0,5,77⟩
/-- Rotation entry 5126 in the panel certificates modulo 83. -/
def e83_5126 : Entry := ⟨((-172,-1165,404),(1220,-220,-115),(179,380,1172)),1,2,77⟩
/-- Rotation entry 5127 in the panel certificates modulo 83. -/
def e83_5127 : Entry := ⟨((-445,-520,1040),(1040,-676,107),(-520,-907,-676)),1,5,61⟩
/-- Rotation entry 5128 in the panel certificates modulo 83. -/
def e83_5128 : Entry := ⟨((975,-18,-774),(-630,705,-810),(-450,-1026,-543)),0,5,50⟩
/-- Rotation entry 5129 in the panel certificates modulo 83. -/
def e83_5129 : Entry := ⟨((-880,-445,-760),(-725,976,268),(-500,-632,949)),1,5,16⟩
/-- Rotation entry 5130 in the panel certificates modulo 83. -/
def e83_5130 : Entry := ⟨((-100,-1141,488),(-875,412,784),(-880,-280,-835)),1,6,50⟩
/-- Rotation entry 5131 in the panel certificates modulo 83. -/
def e83_5131 : Entry := ⟨((-830,-830,415),(-830,415,-830),(-415,830,830)),1,0,0⟩
/-- Rotation entry 5132 in the panel certificates modulo 83. -/
def e83_5132 : Entry := ⟨((35,-880,-880),(880,-605,640),(880,640,-605)),1,0,4⟩
/-- Rotation entry 5133 in the panel certificates modulo 83. -/
def e83_5133 : Entry := ⟨((220,115,-1220),(-1160,-380,-245),(395,-1180,-40)),1,0,81⟩
/-- Rotation entry 5134 in the panel certificates modulo 83. -/
def e83_5134 : Entry := ⟨((640,-803,-704),(220,-704,1003),(1045,640,220)),1,5,21⟩
/-- Rotation entry 5135 in the panel certificates modulo 83. -/
def e83_5135 : Entry := ⟨((30,-945,-810),(-1215,-198,186),(-270,786,-927)),0,5,53⟩
/-- Rotation entry 5136 in the panel certificates modulo 83. -/
def e83_5136 : Entry := ⟨((-630,-1050,225),(225,126,1218),(1050,-657,-126)),0,5,24⟩
/-- Rotation entry 5137 in the panel certificates modulo 83. -/
def e83_5137 : Entry := ⟨((565,-980,520),(920,740,395),(-620,205,1060)),1,0,33⟩
/-- Rotation entry 5138 in the panel certificates modulo 83. -/
def e83_5138 : Entry := ⟨((-245,40,-1220),(-1160,-395,220),(380,-1180,-115)),1,0,43⟩
/-- Rotation entry 5139 in the panel certificates modulo 83. -/
def e83_5139 : Entry := ⟨((-1160,220,-395),(245,1220,-40),(380,-115,-1180)),1,0,56⟩
/-- Rotation entry 5140 in the panel certificates modulo 83. -/
def e83_5140 : Entry := ⟨((445,-1040,520),(520,-320,-1085),(-1040,-605,-320)),1,0,70⟩
/-- Rotation entry 5141 in the panel certificates modulo 83. -/
def e83_5141 : Entry := ⟨((913,-830,-166),(166,415,-1162),(-830,-830,-415)),2,2,0⟩
/-- Rotation entry 5142 in the panel certificates modulo 83. -/
def e83_5142 : Entry := ⟨((-913,-830,166),(-830,830,-415),(166,-415,-1162)),4,2,0⟩
/-- Rotation entry 5143 in the panel certificates modulo 83. -/
def e83_5143 : Entry := ⟨((415,-1162,-166),(830,166,913),(-830,-415,830)),4,5,0⟩
/-- Rotation entry 5144 in the panel certificates modulo 83. -/
def e83_5144 : Entry := ⟨((355,-1160,-280),(920,80,835),(760,445,-880)),2,0,9⟩
/-- Rotation entry 5145 in the panel certificates modulo 83. -/
def e83_5145 : Entry := ⟨((-1045,-640,220),(-560,1045,380),(-380,220,-1165)),2,0,22⟩
/-- Rotation entry 5146 in the panel certificates modulo 83. -/
def e83_5146 : Entry := ⟨((620,-1075,100),(725,500,880),(800,380,-875)),2,0,57⟩
/-- Rotation entry 5147 in the panel certificates modulo 83. -/
def e83_5147 : Entry := ⟨((-380,-1160,245),(-1180,395,40),(-115,-220,-1220)),2,0,68⟩
/-- Rotation entry 5148 in the panel certificates modulo 83. -/
def e83_5148 : Entry := ⟨((-980,280,-715),(-755,-140,980),(-140,-1205,-280)),2,0,81⟩
/-- Rotation entry 5149 in the panel certificates modulo 83. -/
def e83_5149 : Entry := ⟨((495,-1134,138),(1110,513,234),(-270,30,1215)),0,5,3⟩
/-- Rotation entry 5150 in the panel certificates modulo 83. -/
def e83_5150 : Entry := ⟨((810,-942,-81),(945,810,30),(30,-81,1242)),0,5,48⟩
/-- Rotation entry 5151 in the panel certificates modulo 83. -/
def e83_5151 : Entry := ⟨((-270,-495,-1110),(-1215,138,234),(-30,-1134,513)),0,5,73⟩
/-- Rotation entry 5152 in the panel certificates modulo 83. -/
def e83_5152 : Entry := ⟨((705,270,-990),(-630,1062,-159),(-810,-591,-738)),0,5,79⟩
/-- Rotation entry 5153 in the panel certificates modulo 83. -/
def e83_5153 : Entry := ⟨((880,280,-835),(-445,1160,-80),(-760,-355,-920)),2,0,48⟩
/-- Rotation entry 5154 in the panel certificates modulo 83. -/
def e83_5154 : Entry := ⟨((-495,450,-1050),(-1110,81,558),(-270,-1158,-369)),0,5,16⟩
/-- Rotation entry 5155 in the panel certificates modulo 83. -/
def e83_5155 : Entry := ⟨((205,-620,-1060),(-980,565,-520),(740,920,-395)),2,0,33⟩
/-- Rotation entry 5156 in the panel certificates modulo 83. -/
def e83_5156 : Entry := ⟨((115,-1220,-220),(-380,-245,1160),(1180,40,395)),2,0,70⟩
/-- Rotation entry 5157 in the panel certificates modulo 83. -/
def e83_5157 : Entry := ⟨((-875,-800,380),(880,-725,500),(-100,620,1075)),2,0,56⟩
/-- Rotation entry 5158 in the panel certificates modulo 83. -/
def e83_5158 : Entry := ⟨((920,-760,355),(835,880,-280),(80,-445,-1160)),2,0,43⟩
/-- Rotation entry 5159 in the panel certificates modulo 83. -/
def e83_5159 : Entry := ⟨((-1160,-11,452),(80,1220,235),(-445,248,-1136)),2,5,7⟩
/-- Rotation entry 5160 in the panel certificates modulo 83. -/
def e83_5160 : Entry := ⟨((760,-920,-355),(880,835,-280),(-445,80,-1160)),2,0,54⟩
/-- Rotation entry 5161 in the panel certificates modulo 83. -/
def e83_5161 : Entry := ⟨((520,-1085,320),(-445,-520,-1040),(-1040,-320,605)),2,0,72⟩
/-- Rotation entry 5162 in the panel certificates modulo 83. -/
def e83_5162 : Entry := ⟨((591,-1062,270),(810,630,705),(-738,-159,990)),0,1,43⟩
/-- Rotation entry 5163 in the panel certificates modulo 83. -/
def e83_5163 : Entry := ⟨((81,-942,-810),(1242,81,30),(-30,810,-945)),0,1,49⟩
/-- Rotation entry 5164 in the panel certificates modulo 83. -/
def e83_5164 : Entry := ⟨((245,-700,1000),(1000,700,245),(700,-755,-700)),2,0,30⟩
/-- Rotation entry 5165 in the panel certificates modulo 83. -/
def e83_5165 : Entry := ⟨((-280,-880,835),(355,760,920),(1160,-445,-80)),2,0,39⟩
/-- Rotation entry 5166 in the panel certificates modulo 83. -/
def e83_5166 : Entry := ⟨((-945,-810,-30),(-786,927,-270),(198,-186,-1215)),0,1,48⟩
/-- Rotation entry 5167 in the panel certificates modulo 83. -/
def e83_5167 : Entry := ⟨((-378,-1071,-510),(1071,-78,-630),(-510,630,-945)),0,4,48⟩
/-- Rotation entry 5168 in the panel certificates modulo 83. -/
def e83_5168 : Entry := ⟨((-954,-753,-270),(378,-54,-1185),(-705,990,-270)),0,4,73⟩
/-- Rotation entry 5169 in the panel certificates modulo 83. -/
def e83_5169 : Entry := ⟨((781,-908,-340),(380,-115,1180),(-892,-844,205)),2,4,42⟩
/-- Rotation entry 5170 in the panel certificates modulo 83. -/
def e83_5170 : Entry := ⟨((-716,-437,920),(437,884,760),(920,-760,355)),2,4,43⟩
/-- Rotation entry 5171 in the panel certificates modulo 83. -/
def e83_5171 : Entry := ⟨((-159,-1062,630),(-738,591,810),(990,270,705)),0,1,68⟩
/-- Rotation entry 5172 in the panel certificates modulo 83. -/
def e83_5172 : Entry := ⟨((-570,-990,495),(1089,-402,450),(-198,639,1050)),0,4,70⟩
/-- Rotation entry 5173 in the panel certificates modulo 83. -/
def e83_5173 : Entry := ⟨((107,224,-1220),(-1024,707,40),(-700,-1000,-245)),2,4,2⟩
/-- Rotation entry 5174 in the panel certificates modulo 83. -/
def e83_5174 : Entry := ⟨((415,830,-830),(-830,-415,-830),(830,-830,-415)),3,0,0⟩
/-- Rotation entry 5175 in the panel certificates modulo 83. -/
def e83_5175 : Entry := ⟨((495,1050,-450),(-1050,225,-630),(450,-630,-975)),0,0,19⟩
/-- Rotation entry 5176 in the panel certificates modulo 83. -/
def e83_5176 : Entry := ⟨((1215,-270,30),(30,270,1215),(270,1185,-270)),0,0,30⟩
/-- Rotation entry 5177 in the panel certificates modulo 83. -/
def e83_5177 : Entry := ⟨((810,30,-945),(630,-945,510),(705,810,630)),0,0,37⟩
/-- Rotation entry 5178 in the panel certificates modulo 83. -/
def e83_5178 : Entry := ⟨((570,990,-495),(-990,705,270),(-495,-270,-1110)),0,0,70⟩
/-- Rotation entry 5179 in the panel certificates modulo 83. -/
def e83_5179 : Entry := ⟨((560,-1045,-380),(-1045,-640,220),(380,-220,1165)),2,0,22⟩
/-- Rotation entry 5180 in the panel certificates modulo 83. -/
def e83_5180 : Entry := ⟨((-205,-1060,-620),(980,-520,565),(-740,-395,920)),2,0,35⟩
/-- Rotation entry 5181 in the panel certificates modulo 83. -/
def e83_5181 : Entry := ⟨((1205,-280,-140),(280,715,980),(140,980,-755)),2,0,65⟩
/-- Rotation entry 5182 in the panel certificates modulo 83. -/
def e83_5182 : Entry := ⟨((-1075,380,-500),(-620,-800,725),(100,-875,-880)),2,0,78⟩
/-- Rotation entry 5183 in the panel certificates modulo 83. -/
def e83_5183 : Entry := ⟨((-495,-450,-1050),(-270,1158,-369),(1110,81,-558)),0,6,18⟩
/-- Rotation entry 5184 in the panel certificates modulo 83. -/
def e83_5184 : Entry := ⟨((270,927,-786),(-30,810,945),(1215,-186,198)),0,6,47⟩
/-- Rotation entry 5185 in the panel certificates modulo 83. -/
def e83_5185 : Entry := ⟨((1050,-558,369),(-495,-1110,-270),(450,81,-1158)),0,6,61⟩
/-- Rotation entry 5186 in the panel certificates modulo 83. -/
def e83_5186 : Entry := ⟨((810,-738,-591),(-705,-990,270),(630,-159,1062)),0,6,80⟩
/-- Rotation entry 5187 in the panel certificates modulo 83. -/
def e83_5187 : Entry := ⟨((700,-653,-796),(-755,-980,140),(700,-404,947)),2,6,66⟩
/-- Rotation entry 5188 in the panel certificates modulo 83. -/
def e83_5188 : Entry := ⟨((1165,380,-220),(-380,560,-1045),(220,-1045,-640)),4,0,18⟩
/-- Rotation entry 5189 in the panel certificates modulo 83. -/
def e83_5189 : Entry := ⟨((-80,920,-835),(-445,760,880),(-1160,-355,-280)),4,0,22⟩
/-- Rotation entry 5190 in the panel certificates modulo 83. -/
def e83_5190 : Entry := ⟨((-980,-565,-520),(205,620,-1060),(740,-920,-395)),4,0,31⟩
/-- Rotation entry 5191 in the panel certificates modulo 83. -/
def e83_5191 : Entry := ⟨((395,220,-1160),(40,1220,245),(-1180,115,-380)),4,0,48⟩
/-- Rotation entry 5192 in the panel certificates modulo 83. -/
def e83_5192 : Entry := ⟨((875,-380,-800),(-100,1075,-620),(-880,-500,-725)),4,0,53⟩
/-- Rotation entry 5193 in the panel certificates modulo 83. -/
def e83_5193 : Entry := ⟨((-760,355,-920),(445,1160,80),(880,-280,-835)),4,0,55⟩
/-- Rotation entry 5194 in the panel certificates modulo 83. -/
def e83_5194 : Entry := ⟨((-1180,40,-395),(-115,-1220,220),(380,-245,-1160)),4,0,65⟩
/-- Rotation entry 5195 in the panel certificates modulo 83. -/
def e83_5195 : Entry := ⟨((620,-725,-800),(-1075,-500,-380),(100,-880,875)),4,0,79⟩
/-- Rotation entry 5196 in the panel certificates modulo 83. -/
def e83_5196 : Entry := ⟨((-495,-1134,-138),(-270,-30,1215),(1110,-513,234)),0,6,1⟩
/-- Rotation entry 5197 in the panel certificates modulo 83. -/
def e83_5197 : Entry := ⟨((-810,-942,81),(945,-810,30),(-30,-81,-1242)),0,6,55⟩
/-- Rotation entry 5198 in the panel certificates modulo 83. -/
def e83_5198 : Entry := ⟨((1220,205,-140),(-140,1148,461),(-205,436,-1148)),4,6,44⟩
/-- Rotation entry 5199 in the panel certificates modulo 83. -/
def e83_5199 : Entry := ⟨((-1000,-707,-224),(-245,-40,1220),(700,-1024,107)),4,6,46⟩
/-- Rotation entry 5200 in the panel certificates modulo 83. -/
def e83_5200 : Entry := ⟨((220,-1045,-640),(1165,380,-220),(380,-560,1045)),4,0,18⟩
/-- Rotation entry 5201 in the panel certificates modulo 83. -/
def e83_5201 : Entry := ⟨((-1160,-355,-280),(-445,760,880),(-80,920,-835)),4,0,22⟩
/-- Rotation entry 5202 in the panel certificates modulo 83. -/
def e83_5202 : Entry := ⟨((1075,620,-100),(500,-725,880),(380,-800,-875)),4,0,41⟩
/-- Rotation entry 5203 in the panel certificates modulo 83. -/
def e83_5203 : Entry := ⟨((-380,500,-1075),(-800,725,620),(-875,-880,-100)),4,0,69⟩
/-- Rotation entry 5204 in the panel certificates modulo 83. -/
def e83_5204 : Entry := ⟨((1040,-605,-320),(520,320,1085),(445,1040,-520)),4,0,71⟩
/-- Rotation entry 5205 in the panel certificates modulo 83. -/
def e83_5205 : Entry := ⟨((-450,-543,-1026),(975,-774,-18),(-630,-810,705)),0,6,44⟩
/-- Rotation entry 5206 in the panel certificates modulo 83. -/
def e83_5206 : Entry := ⟨((-270,-786,-927),(1215,-198,-186),(-30,-945,810)),0,6,46⟩
/-- Rotation entry 5207 in the panel certificates modulo 83. -/
def e83_5207 : Entry := ⟨((810,942,-81),(945,-810,30),(-30,-81,-1242)),0,6,55⟩
/-- Rotation entry 5208 in the panel certificates modulo 83. -/
def e83_5208 : Entry := ⟨((-830,-913,-166),(-415,166,1162),(830,-830,415)),4,6,0⟩
/-- Rotation entry 5209 in the panel certificates modulo 83. -/
def e83_5209 : Entry := ⟨((1045,220,-640),(560,380,1045),(380,-1165,220)),2,0,24⟩
/-- Rotation entry 5210 in the panel certificates modulo 83. -/
def e83_5210 : Entry := ⟨((990,-402,-639),(495,-450,1050),(570,1089,198)),0,6,16⟩
/-- Rotation entry 5211 in the panel certificates modulo 83. -/
def e83_5211 : Entry := ⟨((-755,-980,140),(-700,653,796),(-700,404,-947)),2,6,66⟩
/-- Rotation entry 5212 in the panel certificates modulo 83. -/
def e83_5212 : Entry := ⟨((-340,-1180,205),(-80,235,1220),(1195,-320,140)),2,0,12⟩
/-- Rotation entry 5213 in the panel certificates modulo 83. -/
def e83_5213 : Entry := ⟨((875,380,-800),(-880,500,-725),(100,1075,620)),2,0,46⟩
/-- Rotation entry 5214 in the panel certificates modulo 83. -/
def e83_5214 : Entry := ⟨((980,-715,280),(-140,280,1205),(755,980,-140)),2,0,66⟩
/-- Rotation entry 5215 in the panel certificates modulo 83. -/
def e83_5215 : Entry := ⟨((-630,-1050,-225),(-225,-126,1218),(-1050,657,-126)),0,6,23⟩
/-- Rotation entry 5216 in the panel certificates modulo 83. -/
def e83_5216 : Entry := ⟨((945,786,-198),(-810,927,-186),(-30,-270,-1215)),0,6,30⟩
/-- Rotation entry 5217 in the panel certificates modulo 83. -/
def e83_5217 : Entry := ⟨((740,-973,-236),(205,-140,1220),(980,764,-77)),2,6,47⟩
/-- Rotation entry 5218 in the panel certificates modulo 83. -/
def e83_5218 : Entry := ⟨((-270,-927,786),(1215,-186,198),(30,-810,-945)),0,6,47⟩
/-- Rotation entry 5219 in the panel certificates modulo 83. -/
def e83_5219 : Entry := ⟨((-235,80,-1220),(-320,1195,140),(-1180,-340,205)),2,0,19⟩
/-- Rotation entry 5220 in the panel certificates modulo 83. -/
def e83_5220 : Entry := ⟨((-495,270,-1110),(450,1158,81),(-1050,369,558)),0,6,65⟩
/-- Rotation entry 5221 in the panel certificates modulo 83. -/
def e83_5221 : Entry := ⟨((-205,-1228,4),(620,-100,1075),(-1060,179,628)),2,6,37⟩
/-- Rotation entry 5222 in the panel certificates modulo 83. -/
def e83_5222 : Entry := ⟨((-415,-1162,166),(-830,415,830),(830,-166,913)),2,6,0⟩
/-- Rotation entry 5223 in the panel certificates modulo 83. -/
def e83_5223 : Entry := ⟨((270,30,-1215),(270,-1215,30),(1185,270,270)),0,0,1⟩
/-- Rotation entry 5224 in the panel certificates modulo 83. -/
def e83_5224 : Entry := ⟨((-270,1215,30),(270,30,1215),(1185,270,-270)),0,0,2⟩
/-- Rotation entry 5225 in the panel certificates modulo 83. -/
def e83_5225 : Entry := ⟨((450,630,-975),(495,-1050,-450),(1050,225,630)),0,0,13⟩
/-- Rotation entry 5226 in the panel certificates modulo 83. -/
def e83_5226 : Entry := ⟨((270,1110,-495),(-990,495,570),(-705,-270,-990)),0,0,76⟩
/-- Rotation entry 5227 in the panel certificates modulo 83. -/
def e83_5227 : Entry := ⟨((-1060,-205,-620),(-520,980,565),(-395,-740,920)),2,0,4⟩
/-- Rotation entry 5228 in the panel certificates modulo 83. -/
def e83_5228 : Entry := ⟨((-1045,560,-380),(-640,-1045,220),(-220,380,1165)),2,0,8⟩
/-- Rotation entry 5229 in the panel certificates modulo 83. -/
def e83_5229 : Entry := ⟨((-450,-495,-1050),(1158,-270,-369),(81,1110,-558)),0,3,25⟩
/-- Rotation entry 5230 in the panel certificates modulo 83. -/
def e83_5230 : Entry := ⟨((927,270,-786),(810,-30,945),(-186,1215,198)),0,3,40⟩
/-- Rotation entry 5231 in the panel certificates modulo 83. -/
def e83_5231 : Entry := ⟨((513,-30,-1134),(234,-1215,138),(1110,270,495)),0,3,66⟩
/-- Rotation entry 5232 in the panel certificates modulo 83. -/
def e83_5232 : Entry := ⟨((-558,1050,369),(-1110,-495,-270),(81,450,-1158)),0,3,84⟩
/-- Rotation entry 5233 in the panel certificates modulo 83. -/
def e83_5233 : Entry := ⟨((-653,700,-796),(-980,-755,140),(-404,700,947)),2,3,79⟩
/-- Rotation entry 5234 in the panel certificates modulo 83. -/
def e83_5234 : Entry := ⟨((-740,-980,-205),(395,-520,1060),(920,-565,-620)),2,0,25⟩
/-- Rotation entry 5235 in the panel certificates modulo 83. -/
def e83_5235 : Entry := ⟨((-280,1205,-140),(715,280,980),(980,140,-755)),2,0,80⟩
/-- Rotation entry 5236 in the panel certificates modulo 83. -/
def e83_5236 : Entry := ⟨((-355,-1160,-280),(760,-445,880),(920,-80,-835)),3,0,8⟩
/-- Rotation entry 5237 in the panel certificates modulo 83. -/
def e83_5237 : Entry := ⟨((-1045,640,-220),(-380,-220,1165),(-560,-1045,-380)),3,0,27⟩
/-- Rotation entry 5238 in the panel certificates modulo 83. -/
def e83_5238 : Entry := ⟨((-565,-980,-520),(620,205,-1060),(-920,740,-395)),3,0,31⟩
/-- Rotation entry 5239 in the panel certificates modulo 83. -/
def e83_5239 : Entry := ⟨((355,-760,-920),(1160,445,80),(-280,880,-835)),3,0,38⟩
/-- Rotation entry 5240 in the panel certificates modulo 83. -/
def e83_5240 : Entry := ⟨((220,395,-1160),(1220,40,245),(115,-1180,-380)),3,0,39⟩
/-- Rotation entry 5241 in the panel certificates modulo 83. -/
def e83_5241 : Entry := ⟨((620,1075,-100),(-725,500,880),(-800,380,-875)),3,0,60⟩
/-- Rotation entry 5242 in the panel certificates modulo 83. -/
def e83_5242 : Entry := ⟨((40,-1180,-395),(-1220,-115,220),(-245,380,-1160)),3,0,80⟩
/-- Rotation entry 5243 in the panel certificates modulo 83. -/
def e83_5243 : Entry := ⟨((-1134,-495,-138),(-30,-270,1215),(-513,1110,234)),0,3,29⟩
/-- Rotation entry 5244 in the panel certificates modulo 83. -/
def e83_5244 : Entry := ⟨((942,810,-81),(-810,945,30),(-81,-30,-1242)),0,3,38⟩
/-- Rotation entry 5245 in the panel certificates modulo 83. -/
def e83_5245 : Entry := ⟨((-786,-270,-927),(-198,1215,-186),(-945,-30,810)),0,3,45⟩
/-- Rotation entry 5246 in the panel certificates modulo 83. -/
def e83_5246 : Entry := ⟨((-543,-450,-1026),(-774,975,-18),(-810,-630,705)),0,3,53⟩
/-- Rotation entry 5247 in the panel certificates modulo 83. -/
def e83_5247 : Entry := ⟨((920,-80,-835),(760,-445,880),(-355,-1160,-280)),3,0,8⟩
/-- Rotation entry 5248 in the panel certificates modulo 83. -/
def e83_5248 : Entry := ⟨((-942,-810,81),(-810,945,30),(-81,-30,-1242)),0,3,38⟩
/-- Rotation entry 5249 in the panel certificates modulo 83. -/
def e83_5249 : Entry := ⟨((-707,-1000,-224),(-40,-245,1220),(-1024,700,107)),3,3,45⟩
/-- Rotation entry 5250 in the panel certificates modulo 83. -/
def e83_5250 : Entry := ⟨((205,1220,-140),(1148,-140,461),(436,-205,-1148)),3,3,53⟩
/-- Rotation entry 5251 in the panel certificates modulo 83. -/
def e83_5251 : Entry := ⟨((220,1045,-640),(380,560,1045),(-1165,380,220)),2,0,16⟩
/-- Rotation entry 5252 in the panel certificates modulo 83. -/
def e83_5252 : Entry := ⟨((-402,990,-639),(-1089,-570,-198),(450,-495,-1050)),0,3,24⟩
/-- Rotation entry 5253 in the panel certificates modulo 83. -/
def e83_5253 : Entry := ⟨((-990,-705,270),(738,-810,591),(159,-630,-1062)),0,3,65⟩
/-- Rotation entry 5254 in the panel certificates modulo 83. -/
def e83_5254 : Entry := ⟨((380,875,-800),(500,-880,-725),(1075,100,620)),2,0,45⟩
/-- Rotation entry 5255 in the panel certificates modulo 83. -/
def e83_5255 : Entry := ⟨((-715,980,280),(280,-140,1205),(980,755,-140)),2,0,79⟩
/-- Rotation entry 5256 in the panel certificates modulo 83. -/
def e83_5256 : Entry := ⟨((-1050,-630,-225),(-126,-225,1218),(657,-1050,-126)),0,3,15⟩
/-- Rotation entry 5257 in the panel certificates modulo 83. -/
def e83_5257 : Entry := ⟨((786,945,-198),(927,-810,-186),(-270,-30,-1215)),0,3,2⟩
/-- Rotation entry 5258 in the panel certificates modulo 83. -/
def e83_5258 : Entry := ⟨((-973,740,-236),(-140,205,1220),(764,980,-77)),2,3,40⟩
/-- Rotation entry 5259 in the panel certificates modulo 83. -/
def e83_5259 : Entry := ⟨((-927,-270,786),(-186,1215,198),(-810,30,-945)),0,3,40⟩
/-- Rotation entry 5260 in the panel certificates modulo 83. -/
def e83_5260 : Entry := ⟨((-980,565,-520),(-205,620,1060),(-740,-920,395)),2,0,33⟩
/-- Rotation entry 5261 in the panel certificates modulo 83. -/
def e83_5261 : Entry := ⟨((-369,1050,-558),(1158,450,81),(-270,495,1110)),0,3,80⟩
/-- Rotation entry 5262 in the panel certificates modulo 83. -/
def e83_5262 : Entry := ⟨((-1228,-205,4),(-100,620,1075),(179,-1060,628)),2,3,56⟩
/-- Rotation entry 5263 in the panel certificates modulo 83. -/
def e83_5263 : Entry := ⟨((-1162,-415,166),(415,-830,830),(-166,830,913)),2,3,0⟩
/-- Rotation entry 5264 in the panel certificates modulo 83. -/
def e83_5264 : Entry := ⟨((1165,-380,220),(380,560,-1045),(220,1045,640)),1,0,15⟩
/-- Rotation entry 5265 in the panel certificates modulo 83. -/
def e83_5265 : Entry := ⟨((565,-920,-620),(-520,395,-1060),(-980,-740,205)),1,0,17⟩
/-- Rotation entry 5266 in the panel certificates modulo 83. -/
def e83_5266 : Entry := ⟨((320,-140,1195),(235,1220,80),(1180,-205,-340)),4,0,15⟩
/-- Rotation entry 5267 in the panel certificates modulo 83. -/
def e83_5267 : Entry := ⟨((880,-445,-760),(-835,-80,-920),(-280,-1160,355)),4,0,17⟩
/-- Rotation entry 5268 in the panel certificates modulo 83. -/
def e83_5268 : Entry := ⟨((880,-280,-835),(-760,355,-920),(-445,-1160,-80)),4,0,55⟩
/-- Rotation entry 5269 in the panel certificates modulo 83. -/
def e83_5269 : Entry := ⟨((369,-1158,-270),(-558,81,-1110),(-1050,-450,495)),0,1,7⟩
/-- Rotation entry 5270 in the panel certificates modulo 83. -/
def e83_5270 : Entry := ⟨((402,-639,-990),(450,1050,-495),(1089,-198,570)),0,1,21⟩
/-- Rotation entry 5271 in the panel certificates modulo 83. -/
def e83_5271 : Entry := ⟨((1134,-138,495),(-513,-234,1110),(30,1215,270)),0,1,33⟩
/-- Rotation entry 5272 in the panel certificates modulo 83. -/
def e83_5272 : Entry := ⟨((126,225,1218),(-1050,-630,225),(657,-1050,126)),0,2,16⟩
/-- Rotation entry 5273 in the panel certificates modulo 83. -/
def e83_5273 : Entry := ⟨((510,945,630),(-1071,630,-78),(-378,-510,1071)),0,2,45⟩
/-- Rotation entry 5274 in the panel certificates modulo 83. -/
def e83_5274 : Entry := ⟨((1045,-560,-380),(-380,-1064,523),(-560,-323,-1064)),1,5,7⟩
/-- Rotation entry 5275 in the panel certificates modulo 83. -/
def e83_5275 : Entry := ⟨((500,-380,1075),(-269,-1180,-292),(1108,-115,-556)),4,2,62⟩
/-- Rotation entry 5276 in the panel certificates modulo 83. -/
def e83_5276 : Entry := ⟨((495,450,-1050),(-450,-975,-630),(1050,-630,225)),0,0,17⟩
/-- Rotation entry 5277 in the panel certificates modulo 83. -/
def e83_5277 : Entry := ⟨((640,-605,880),(-880,-880,35),(-605,640,880)),1,0,32⟩
/-- Rotation entry 5278 in the panel certificates modulo 83. -/
def e83_5278 : Entry := ⟨((830,830,-415),(-415,-166,-1162),(830,-913,-166)),1,6,0⟩
/-- Rotation entry 5279 in the panel certificates modulo 83. -/
def e83_5279 : Entry := ⟨((880,35,-880),(605,880,640),(640,-880,605)),4,0,30⟩
/-- Rotation entry 5280 in the panel certificates modulo 83. -/
def e83_5280 : Entry := ⟨((800,-380,-875),(-725,500,-880),(620,1075,100)),4,0,38⟩
/-- Rotation entry 5281 in the panel certificates modulo 83. -/
def e83_5281 : Entry := ⟨((-369,-270,1158),(-558,1110,81),(1050,495,450)),0,2,11⟩
/-- Rotation entry 5282 in the panel certificates modulo 83. -/
def e83_5282 : Entry := ⟨((495,1134,138),(-270,-30,1215),(1110,-513,234)),0,6,1⟩
/-- Rotation entry 5283 in the panel certificates modulo 83. -/
def e83_5283 : Entry := ⟨((1050,630,225),(-495,450,1050),(-450,975,-630)),0,0,15⟩
/-- Rotation entry 5284 in the panel certificates modulo 83. -/
def e83_5284 : Entry := ⟨((80,-445,1160),(-920,760,355),(835,880,280)),1,0,53⟩
/-- Rotation entry 5285 in the panel certificates modulo 83. -/
def e83_5285 : Entry := ⟨((-395,-1160,220),(40,-245,-1220),(1180,-380,115)),1,0,54⟩
/-- Rotation entry 5286 in the panel certificates modulo 83. -/
def e83_5286 : Entry := ⟨((1220,-140,205),(-80,-1195,-340),(235,320,-1180)),4,0,50⟩
/-- Rotation entry 5287 in the panel certificates modulo 83. -/
def e83_5287 : Entry := ⟨((657,126,-1050),(-126,-1218,-225),(1050,-225,630)),0,1,19⟩
/-- Rotation entry 5288 in the panel certificates modulo 83. -/
def e83_5288 : Entry := ⟨((954,-378,705),(-753,-54,990),(270,1185,270)),0,1,29⟩
/-- Rotation entry 5289 in the panel certificates modulo 83. -/
def e83_5289 : Entry := ⟨((186,-927,810),(-1215,-270,-30),(-198,786,945)),0,1,36⟩
/-- Rotation entry 5290 in the panel certificates modulo 83. -/
def e83_5290 : Entry := ⟨((81,-1242,30),(-810,-30,945),(942,81,810)),0,1,37⟩
/-- Rotation entry 5291 in the panel certificates modulo 83. -/
def e83_5291 : Entry := ⟨((945,810,-30),(-198,186,-1215),(-786,927,270)),0,1,50⟩
/-- Rotation entry 5292 in the panel certificates modulo 83. -/
def e83_5292 : Entry := ⟨((-186,-1215,-198),(810,30,-945),(927,-270,786)),0,2,37⟩
/-- Rotation entry 5293 in the panel certificates modulo 83. -/
def e83_5293 : Entry := ⟨((975,-774,18),(450,543,-1026),(630,810,705)),0,5,54⟩
/-- Rotation entry 5294 in the panel certificates modulo 83. -/
def e83_5294 : Entry := ⟨((-700,245,-1000),(184,-1160,-413),(-1013,-380,616)),1,2,1⟩
/-- Rotation entry 5295 in the panel certificates modulo 83. -/
def e83_5295 : Entry := ⟨((-1050,450,495),(-198,-1089,570),(-639,-402,-990)),0,1,9⟩
/-- Rotation entry 5296 in the panel certificates modulo 83. -/
def e83_5296 : Entry := ⟨((80,835,-920),(1160,280,355),(-445,880,760)),4,0,25⟩
/-- Rotation entry 5297 in the panel certificates modulo 83. -/
def e83_5297 : Entry := ⟨((-1075,-500,-380),(620,-725,-800),(-100,880,-875)),4,0,79⟩
/-- Rotation entry 5298 in the panel certificates modulo 83. -/
def e83_5298 : Entry := ⟨((-630,450,-975),(-705,-1026,-18),(810,-543,-774)),0,5,12⟩
/-- Rotation entry 5299 in the panel certificates modulo 83. -/
def e83_5299 : Entry := ⟨((-990,639,402),(570,198,1089),(-495,-1050,450)),0,5,19⟩
/-- Rotation entry 5300 in the panel certificates modulo 83. -/
def e83_5300 : Entry := ⟨((-945,786,198),(30,-270,1215),(810,927,186)),0,5,36⟩
/-- Rotation entry 5301 in the panel certificates modulo 83. -/
def e83_5301 : Entry := ⟨((-1050,369,-558),(495,-270,-1110),(-450,-1158,81)),0,5,71⟩
/-- Rotation entry 5302 in the panel certificates modulo 83. -/
def e83_5302 : Entry := ⟨((-395,220,-1160),(1180,115,-380),(-40,1220,245)),1,0,41⟩
/-- Rotation entry 5303 in the panel certificates modulo 83. -/
def e83_5303 : Entry := ⟨((-445,80,1160),(760,-920,355),(-880,-835,-280)),1,0,44⟩
/-- Rotation entry 5304 in the panel certificates modulo 83. -/
def e83_5304 : Entry := ⟨((-1220,115,220),(-40,-1180,395),(-245,-380,-1160)),1,0,75⟩
/-- Rotation entry 5305 in the panel certificates modulo 83. -/
def e83_5305 : Entry := ⟨((-753,-990,-54),(-270,270,-1185),(-954,705,378)),0,2,33⟩
/-- Rotation entry 5306 in the panel certificates modulo 83. -/
def e83_5306 : Entry := ⟨((-1026,450,-543),(-18,-975,-774),(705,630,-810)),0,2,38⟩
/-- Rotation entry 5307 in the panel certificates modulo 83. -/
def e83_5307 : Entry := ⟨((-234,1215,138),(513,-30,1134),(1110,270,-495)),0,2,83⟩
/-- Rotation entry 5308 in the panel certificates modulo 83. -/
def e83_5308 : Entry := ⟨((-945,-462,-666),(630,225,-1050),(-510,1134,-63)),0,5,22⟩
/-- Rotation entry 5309 in the panel certificates modulo 83. -/
def e83_5309 : Entry := ⟨((-630,-1062,159),(705,-270,990),(-810,591,738)),0,5,74⟩
/-- Rotation entry 5310 in the panel certificates modulo 83. -/
def e83_5310 : Entry := ⟨((0,-1245,0),(747,0,-996),(-996,0,-747)),0,3,0⟩
/-- Rotation entry 5311 in the panel certificates modulo 83. -/
def e83_5311 : Entry := ⟨((270,30,-1215),(-786,-945,-198),(-927,810,-186)),0,2,1⟩
/-- Rotation entry 5312 in the panel certificates modulo 83. -/
def e83_5312 : Entry := ⟨((-234,1110,513),(1215,270,-30),(-138,495,-1134)),0,2,35⟩
/-- Rotation entry 5313 in the panel certificates modulo 83. -/
def e83_5313 : Entry := ⟨((-605,640,880),(-880,-880,35),(640,-605,880)),1,0,32⟩
/-- Rotation entry 5314 in the panel certificates modulo 83. -/
def e83_5314 : Entry := ⟨((-920,565,-620),(395,-520,-1060),(-740,-980,205)),1,0,26⟩
/-- Rotation entry 5315 in the panel certificates modulo 83. -/
def e83_5315 : Entry := ⟨((-380,1165,220),(560,380,-1045),(1045,220,640)),1,0,23⟩
/-- Rotation entry 5316 in the panel certificates modulo 83. -/
def e83_5316 : Entry := ⟨((-140,320,1195),(1220,235,80),(-205,1180,-340)),3,0,23⟩
/-- Rotation entry 5317 in the panel certificates modulo 83. -/
def e83_5317 : Entry := ⟨((-280,880,-835),(355,-760,-920),(-1160,-445,-80)),3,0,38⟩
/-- Rotation entry 5318 in the panel certificates modulo 83. -/
def e83_5318 : Entry := ⟨((-639,402,-990),(1050,450,-495),(-198,1089,570)),0,4,7⟩
/-- Rotation entry 5319 in the panel certificates modulo 83. -/
def e83_5319 : Entry := ⟨((-1158,369,-270),(81,-558,-1110),(-450,-1050,495)),0,4,21⟩
/-- Rotation entry 5320 in the panel certificates modulo 83. -/
def e83_5320 : Entry := ⟨((-138,1134,495),(-234,-513,1110),(1215,30,270)),0,4,34⟩
/-- Rotation entry 5321 in the panel certificates modulo 83. -/
def e83_5321 : Entry := ⟨((-560,1045,-380),(-1064,-380,523),(-323,-560,-1064)),1,2,21⟩
/-- Rotation entry 5322 in the panel certificates modulo 83. -/
def e83_5322 : Entry := ⟨((830,830,-415),(-166,-415,-1162),(-913,830,-166)),1,3,0⟩
/-- Rotation entry 5323 in the panel certificates modulo 83. -/
def e83_5323 : Entry := ⟨((35,880,-880),(880,605,640),(-880,640,605)),3,0,2⟩
/-- Rotation entry 5324 in the panel certificates modulo 83. -/
def e83_5324 : Entry := ⟨((-380,800,-875),(500,-725,-880),(1075,620,100)),3,0,55⟩
/-- Rotation entry 5325 in the panel certificates modulo 83. -/
def e83_5325 : Entry := ⟨((-1185,270,-270),(378,705,-954),(54,990,753)),0,3,3⟩
/-- Rotation entry 5326 in the panel certificates modulo 83. -/
def e83_5326 : Entry := ⟨((-63,510,1134),(-1050,-630,225),(-666,945,-462)),0,3,16⟩
/-- Rotation entry 5327 in the panel certificates modulo 83. -/
def e83_5327 : Entry := ⟨((1134,495,138),(-30,-270,1215),(-513,1110,234)),0,3,29⟩
/-- Rotation entry 5328 in the panel certificates modulo 83. -/
def e83_5328 : Entry := ⟨((159,990,738),(1062,270,-591),(630,-705,810)),0,3,50⟩
/-- Rotation entry 5329 in the panel certificates modulo 83. -/
def e83_5329 : Entry := ⟨((-1026,450,543),(-705,-630,-810),(-18,-975,774)),0,3,60⟩
/-- Rotation entry 5330 in the panel certificates modulo 83. -/
def e83_5330 : Entry := ⟨((-270,-369,1158),(1110,-558,81),(495,1050,450)),0,5,20⟩
/-- Rotation entry 5331 in the panel certificates modulo 83. -/
def e83_5331 : Entry := ⟨((-1160,-395,220),(-245,40,-1220),(-380,1180,115)),1,0,43⟩
/-- Rotation entry 5332 in the panel certificates modulo 83. -/
def e83_5332 : Entry := ⟨((-445,80,1160),(760,-920,355),(880,835,280)),1,0,44⟩
/-- Rotation entry 5333 in the panel certificates modulo 83. -/
def e83_5333 : Entry := ⟨((380,1165,-220),(560,-380,-1045),(-1045,220,-640)),3,0,25⟩
/-- Rotation entry 5334 in the panel certificates modulo 83. -/
def e83_5334 : Entry := ⟨((-140,1220,205),(-1195,-80,-340),(320,235,-1180)),3,0,57⟩
/-- Rotation entry 5335 in the panel certificates modulo 83. -/
def e83_5335 : Entry := ⟨((378,705,954),(54,990,-753),(-1185,270,270)),0,2,4⟩
/-- Rotation entry 5336 in the panel certificates modulo 83. -/
def e83_5336 : Entry := ⟨((198,570,1089),(639,-990,402),(1050,495,-450)),0,2,12⟩
/-- Rotation entry 5337 in the panel certificates modulo 83. -/
def e83_5337 : Entry := ⟨((-774,975,18),(543,450,-1026),(810,630,705)),0,2,43⟩
/-- Rotation entry 5338 in the panel certificates modulo 83. -/
def e83_5338 : Entry := ⟨((1220,235,80),(-140,320,1195),(205,-1180,340)),3,0,23⟩
/-- Rotation entry 5339 in the panel certificates modulo 83. -/
def e83_5339 : Entry := ⟨((786,-945,198),(-270,30,1215),(927,810,186)),0,2,3⟩
/-- Rotation entry 5340 in the panel certificates modulo 83. -/
def e83_5340 : Entry := ⟨((639,-990,402),(198,570,1089),(-1050,-495,450)),0,2,12⟩
/-- Rotation entry 5341 in the panel certificates modulo 83. -/
def e83_5341 : Entry := ⟨((450,-630,-975),(-1026,-705,-18),(-543,810,-774)),0,2,19⟩
/-- Rotation entry 5342 in the panel certificates modulo 83. -/
def e83_5342 : Entry := ⟨((30,-945,-810),(-81,-810,942),(1242,-30,81)),0,2,53⟩
/-- Rotation entry 5343 in the panel certificates modulo 83. -/
def e83_5343 : Entry := ⟨((369,-1050,-558),(-270,495,-1110),(-1158,-450,81)),0,2,78⟩
/-- Rotation entry 5344 in the panel certificates modulo 83. -/
def e83_5344 : Entry := ⟨((80,-445,1160),(-920,760,355),(-835,-880,-280)),1,0,53⟩
/-- Rotation entry 5345 in the panel certificates modulo 83. -/
def e83_5345 : Entry := ⟨((220,-395,-1160),(115,1180,-380),(1220,-40,245)),1,0,60⟩
/-- Rotation entry 5346 in the panel certificates modulo 83. -/
def e83_5346 : Entry := ⟨((115,-1220,220),(-1180,-40,395),(-380,-245,-1160)),1,0,64⟩
/-- Rotation entry 5347 in the panel certificates modulo 83. -/
def e83_5347 : Entry := ⟨((-462,-945,-666),(225,630,-1050),(1134,-510,-63)),0,2,8⟩
/-- Rotation entry 5348 in the panel certificates modulo 83. -/
def e83_5348 : Entry := ⟨((225,-630,1050),(-126,1050,657),(-1218,-225,126)),0,2,9⟩
/-- Rotation entry 5349 in the panel certificates modulo 83. -/
def e83_5349 : Entry := ⟨((975,-630,-450),(234,-450,1137),(738,975,234)),0,2,21⟩
/-- Rotation entry 5350 in the panel certificates modulo 83. -/
def e83_5350 : Entry := ⟨((-1062,-630,159),(-270,705,990),(591,-810,738)),0,2,82⟩
/-- Rotation entry 5351 in the panel certificates modulo 83. -/
def e83_5351 : Entry := ⟨((-990,-753,-54),(270,-270,-1185),(705,-954,378)),0,5,34⟩
/-- Rotation entry 5352 in the panel certificates modulo 83. -/
def e83_5352 : Entry := ⟨((450,-1026,-543),(-975,-18,-774),(630,705,-810)),0,5,55⟩
/-- Rotation entry 5353 in the panel certificates modulo 83. -/
def e83_5353 : Entry := ⟨((1215,-234,138),(-30,513,1134),(270,1110,-495)),0,5,76⟩
/-- Rotation entry 5354 in the panel certificates modulo 83. -/
def e83_5354 : Entry := ⟨((-945,-462,666),(630,225,1050),(510,-1134,-63)),0,6,21⟩
/-- Rotation entry 5355 in the panel certificates modulo 83. -/
def e83_5355 : Entry := ⟨((-705,-270,-990),(-810,-591,738),(630,-1062,-159)),0,6,76⟩
/-- Rotation entry 5356 in the panel certificates modulo 83. -/
def e83_5356 : Entry := ⟨((1110,-234,513),(270,1215,-30),(495,-138,-1134)),0,5,4⟩
/-- Rotation entry 5357 in the panel certificates modulo 83. -/
def e83_5357 : Entry := ⟨((-245,-1220,40),(392,-40,1181),(1156,-245,-392)),1,2,56⟩
/-- Rotation entry 5358 in the panel certificates modulo 83. -/
def e83_5358 : Entry := ⟨((-1040,-605,320),(-445,1040,520),(520,-320,1085)),2,0,64⟩
/-- Rotation entry 5359 in the panel certificates modulo 83. -/
def e83_5359 : Entry := ⟨((-753,-954,-270),(-54,378,-1185),(-990,705,270)),0,1,70⟩
/-- Rotation entry 5360 in the panel certificates modulo 83. -/
def e83_5360 : Entry := ⟨((450,-1050,495),(-1089,-198,570),(-402,-639,-990)),0,4,28⟩
/-- Rotation entry 5361 in the panel certificates modulo 83. -/
def e83_5361 : Entry := ⟨((-990,495,-570),(-207,726,990),(-726,-882,495)),0,4,79⟩
/-- Rotation entry 5362 in the panel certificates modulo 83. -/
def e83_5362 : Entry := ⟨((166,913,830),(-415,830,-830),(1162,166,-415)),2,1,0⟩
/-- Rotation entry 5363 in the panel certificates modulo 83. -/
def e83_5363 : Entry := ⟨((740,-205,-980),(395,-1060,520),(920,620,565)),2,0,27⟩
/-- Rotation entry 5364 in the panel certificates modulo 83. -/
def e83_5364 : Entry := ⟨((270,-495,-1110),(1158,450,81),(369,-1050,558)),0,3,80⟩
/-- Rotation entry 5365 in the panel certificates modulo 83. -/
def e83_5365 : Entry := ⟨((560,-1045,-380),(-1064,-380,-523),(323,560,-1064)),2,3,22⟩
end Sun273568.Panels
