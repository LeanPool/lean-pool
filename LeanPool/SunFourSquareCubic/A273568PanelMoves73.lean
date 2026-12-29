/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Panels

/-! # Panel Moves73 -/

@[expose] public section

namespace Sun273568.Panels


/-- The ds73 data for the panel moves73 construction. -/
def ds73 : List Vec :=
  [(1, 46, 0), (1, 0, 46), (1, 0, 27), (1, 27, 0), (1, 1, 61), (1, 1, 12), (1, 61, 1), (1, 61,
    72), (1, 12, 1), (1, 12, 72), (1, 72, 61), (1, 72, 12), (1, 6, 6), (1, 6, 67), (1, 67, 6),
    (1, 67, 67), (0, 1, 46), (0, 1, 27), (1, 16, 53), (1, 53, 57), (1, 20, 16), (1, 57, 20), (1,
    62, 43), (1, 32, 56), (1, 17, 32), (1, 43, 11), (1, 30, 62), (1, 56, 41), (1, 41, 17), (1,
    11, 30), (1, 41, 56), (1, 11, 43), (1, 30, 11), (1, 56, 32), (1, 17, 41), (1, 43, 62), (1,
    62, 30), (1, 32, 17), (1, 20, 57), (1, 57, 53), (1, 16, 20), (1, 53, 16), (1, 13, 7), (1, 28,
    23), (1, 50, 28), (1, 7, 60), (1, 66, 13), (1, 23, 45), (1, 45, 50), (1, 60, 66), (1, 60, 7),
    (1, 7, 13), (1, 66, 60), (1, 13, 66), (1, 21, 54), (1, 19, 52), (1, 21, 19), (1, 54, 52), (1,
    19, 21), (1, 52, 54), (1, 54, 21), (1, 52, 19), (1, 28, 50), (1, 50, 45), (1, 23, 28), (1,
    45, 23), (1, 8, 9), (1, 9, 65), (1, 64, 8), (1, 65, 64), (1, 65, 9), (1, 9, 8), (1, 64, 65),
    (1, 8, 64)]
/-- Rotation entry 0 in the panel certificates modulo 73. -/
def e73_0 : Entry := ⟨((1095,0,0),(0,0,-1095),(0,1095,0)),0,0,0⟩
/-- Rotation entry 1 in the panel certificates modulo 73. -/
def e73_1 : Entry := ⟨((0,0,-1095),(-1095,0,0),(0,-1095,0)),0,0,0⟩
/-- Rotation entry 2 in the panel certificates modulo 73. -/
def e73_2 : Entry := ⟨((730,-365,730),(-365,730,730),(730,730,-365)),1,0,0⟩
/-- Rotation entry 3 in the panel certificates modulo 73. -/
def e73_3 : Entry := ⟨((730,-730,-365),(365,730,-730),(730,365,730)),3,0,0⟩
/-- Rotation entry 4 in the panel certificates modulo 73. -/
def e73_4 : Entry := ⟨((365,730,730),(-730,-365,730),(730,-730,365)),4,0,0⟩
/-- Rotation entry 5 in the panel certificates modulo 73. -/
def e73_5 : Entry := ⟨((657,876,0),(-876,657,0),(0,0,1095)),0,1,0⟩
/-- Rotation entry 6 in the panel certificates modulo 73. -/
def e73_6 : Entry := ⟨((657,0,876),(0,-1095,0),(876,0,-657)),0,2,0⟩
/-- Rotation entry 7 in the panel certificates modulo 73. -/
def e73_7 : Entry := ⟨((876,657,0),(-657,876,0),(0,0,-1095)),0,4,0⟩
/-- Rotation entry 8 in the panel certificates modulo 73. -/
def e73_8 : Entry := ⟨((1095,0,0),(0,-657,-876),(0,-876,657)),0,5,0⟩
/-- Rotation entry 9 in the panel certificates modulo 73. -/
def e73_9 : Entry := ⟨((365,-730,730),(146,-730,-803),(1022,365,-146)),2,3,0⟩
/-- Rotation entry 10 in the panel certificates modulo 73. -/
def e73_10 : Entry := ⟨((365,1022,-146),(-730,365,730),(-730,146,-803)),2,6,0⟩
/-- Rotation entry 11 in the panel certificates modulo 73. -/
def e73_11 : Entry := ⟨((730,-730,-365),(730,365,730),(365,730,-730)),3,0,0⟩
/-- Rotation entry 12 in the panel certificates modulo 73. -/
def e73_12 : Entry := ⟨((0,-876,-657),(0,-657,876),(1095,0,0)),0,6,0⟩
/-- Rotation entry 13 in the panel certificates modulo 73. -/
def e73_13 : Entry := ⟨((146,730,-803),(-1022,365,146),(365,730,730)),4,3,0⟩
/-- Rotation entry 14 in the panel certificates modulo 73. -/
def e73_14 : Entry := ⟨((-365,730,-730),(-730,-730,-365),(730,-365,-730)),2,0,0⟩
/-- Rotation entry 15 in the panel certificates modulo 73. -/
def e73_15 : Entry := ⟨((730,-730,365),(-730,-803,-146),(365,-146,-1022)),4,6,0⟩
/-- Rotation entry 16 in the panel certificates modulo 73. -/
def e73_16 : Entry := ⟨((-1095,0,0),(0,0,-1095),(0,1095,0)),0,0,0⟩
/-- Rotation entry 17 in the panel certificates modulo 73. -/
def e73_17 : Entry := ⟨((0,0,-1095),(1095,0,0),(0,-1095,0)),0,0,0⟩
/-- Rotation entry 18 in the panel certificates modulo 73. -/
def e73_18 : Entry := ⟨((-365,730,730),(730,-365,730),(-730,-730,365)),1,0,0⟩
/-- Rotation entry 19 in the panel certificates modulo 73. -/
def e73_19 : Entry := ⟨((-730,-730,-365),(-365,730,-730),(-730,365,730)),2,0,0⟩
/-- Rotation entry 20 in the panel certificates modulo 73. -/
def e73_20 : Entry := ⟨((-730,-365,730),(365,730,730),(-730,730,-365)),4,0,0⟩
/-- Rotation entry 21 in the panel certificates modulo 73. -/
def e73_21 : Entry := ⟨((-876,657,0),(657,876,0),(0,0,-1095)),0,1,0⟩
/-- Rotation entry 22 in the panel certificates modulo 73. -/
def e73_22 : Entry := ⟨((-657,0,876),(0,-1095,0),(-876,0,-657)),0,3,0⟩
/-- Rotation entry 23 in the panel certificates modulo 73. -/
def e73_23 : Entry := ⟨((-657,876,0),(876,657,0),(0,0,1095)),0,4,0⟩
/-- Rotation entry 24 in the panel certificates modulo 73. -/
def e73_24 : Entry := ⟨((-1095,0,0),(0,-657,-876),(0,-876,657)),0,5,0⟩
/-- Rotation entry 25 in the panel certificates modulo 73. -/
def e73_25 : Entry := ⟨((-365,-730,730),(-146,-730,-803),(-1022,365,-146)),3,2,0⟩
/-- Rotation entry 26 in the panel certificates modulo 73. -/
def e73_26 : Entry := ⟨((-365,1022,-146),(730,365,730),(730,146,-803)),3,6,0⟩
/-- Rotation entry 27 in the panel certificates modulo 73. -/
def e73_27 : Entry := ⟨((-730,-730,-365),(-730,365,730),(-365,730,-730)),2,0,0⟩
/-- Rotation entry 28 in the panel certificates modulo 73. -/
def e73_28 : Entry := ⟨((0,-876,-657),(0,-657,876),(-1095,0,0)),0,6,0⟩
/-- Rotation entry 29 in the panel certificates modulo 73. -/
def e73_29 : Entry := ⟨((-146,730,-803),(1022,365,146),(-365,730,730)),1,2,0⟩
/-- Rotation entry 30 in the panel certificates modulo 73. -/
def e73_30 : Entry := ⟨((365,730,-730),(730,-730,-365),(-730,-365,-730)),3,0,0⟩
/-- Rotation entry 31 in the panel certificates modulo 73. -/
def e73_31 : Entry := ⟨((-730,-730,365),(730,-803,-146),(-365,-146,-1022)),1,6,0⟩
/-- Rotation entry 32 in the panel certificates modulo 73. -/
def e73_32 : Entry := ⟨((730,730,-365),(365,-730,-730),(-730,365,-730)),1,0,0⟩
/-- Rotation entry 33 in the panel certificates modulo 73. -/
def e73_33 : Entry := ⟨((-730,730,-365),(-365,-730,-730),(730,365,-730)),4,0,0⟩
/-- Rotation entry 34 in the panel certificates modulo 73. -/
def e73_34 : Entry := ⟨((365,-730,-730),(730,730,-365),(730,-365,730)),1,0,0⟩
/-- Rotation entry 35 in the panel certificates modulo 73. -/
def e73_35 : Entry := ⟨((730,365,730),(730,-730,-365),(-365,-730,730)),3,0,0⟩
/-- Rotation entry 36 in the panel certificates modulo 73. -/
def e73_36 : Entry := ⟨((0,0,1095),(-876,657,0),(657,876,0)),0,1,0⟩
/-- Rotation entry 37 in the panel certificates modulo 73. -/
def e73_37 : Entry := ⟨((0,-1095,0),(-657,0,876),(876,0,657)),0,3,0⟩
/-- Rotation entry 38 in the panel certificates modulo 73. -/
def e73_38 : Entry := ⟨((0,-657,876),(0,-876,-657),(1095,0,0)),0,6,0⟩
/-- Rotation entry 39 in the panel certificates modulo 73. -/
def e73_39 : Entry := ⟨((-146,-1022,365),(730,-365,-730),(-803,-146,-730)),2,4,0⟩
/-- Rotation entry 40 in the panel certificates modulo 73. -/
def e73_40 : Entry := ⟨((-803,-730,146),(-146,365,1022),(730,-730,365)),4,2,0⟩
/-- Rotation entry 41 in the panel certificates modulo 73. -/
def e73_41 : Entry := ⟨((720,-825,0),(0,0,-1095),(-825,-720,0)),0,0,1⟩
/-- Rotation entry 42 in the panel certificates modulo 73. -/
def e73_42 : Entry := ⟨((825,0,720),(-720,0,825),(0,-1095,0)),0,0,2⟩
/-- Rotation entry 43 in the panel certificates modulo 73. -/
def e73_43 : Entry := ⟨((-720,-825,0),(0,0,-1095),(825,-720,0)),0,0,4⟩
/-- Rotation entry 44 in the panel certificates modulo 73. -/
def e73_44 : Entry := ⟨((-180,-180,1065),(-15,1080,180),(-1080,15,-180)),0,0,5⟩
/-- Rotation entry 45 in the panel certificates modulo 73. -/
def e73_45 : Entry := ⟨((15,-1080,180),(-1080,15,180),(180,180,1065)),0,0,6⟩
/-- Rotation entry 46 in the panel certificates modulo 73. -/
def e73_46 : Entry := ⟨((180,-1065,180),(15,-180,-1080),(-1080,-180,15)),0,0,7⟩
/-- Rotation entry 47 in the panel certificates modulo 73. -/
def e73_47 : Entry := ⟨((1080,180,15),(-180,1065,180),(15,-180,1080)),0,0,8⟩
/-- Rotation entry 48 in the panel certificates modulo 73. -/
def e73_48 : Entry := ⟨((1080,-180,-15),(15,180,-1080),(180,1065,180)),0,0,9⟩
/-- Rotation entry 49 in the panel certificates modulo 73. -/
def e73_49 : Entry := ⟨((-180,-1065,180),(-15,-180,-1080),(1080,-180,15)),0,0,10⟩
/-- Rotation entry 50 in the panel certificates modulo 73. -/
def e73_50 : Entry := ⟨((1080,15,-180),(180,-180,1065),(-15,-1080,-180)),0,0,12⟩
/-- Rotation entry 51 in the panel certificates modulo 73. -/
def e73_51 : Entry := ⟨((1065,-180,-180),(-180,15,-1080),(-180,-1080,15)),0,0,13⟩
/-- Rotation entry 52 in the panel certificates modulo 73. -/
def e73_52 : Entry := ⟨((1065,180,-180),(-180,-15,-1080),(180,-1080,-15)),0,0,15⟩
/-- Rotation entry 53 in the panel certificates modulo 73. -/
def e73_53 : Entry := ⟨((1095,0,0),(0,825,720),(0,-720,825)),0,0,17⟩
/-- Rotation entry 54 in the panel certificates modulo 73. -/
def e73_54 : Entry := ⟨((0,-825,720),(-1095,0,0),(0,720,825)),0,0,18⟩
/-- Rotation entry 55 in the panel certificates modulo 73. -/
def e73_55 : Entry := ⟨((540,-945,120),(-420,-360,-945),(-855,-420,540)),0,0,20⟩
/-- Rotation entry 56 in the panel certificates modulo 73. -/
def e73_56 : Entry := ⟨((-540,-945,120),(420,-360,-945),(855,-420,540)),0,0,21⟩
/-- Rotation entry 57 in the panel certificates modulo 73. -/
def e73_57 : Entry := ⟨((540,120,945),(420,945,-360),(-855,540,420)),0,0,22⟩
/-- Rotation entry 58 in the panel certificates modulo 73. -/
def e73_58 : Entry := ⟨((-420,-855,-540),(-945,540,-120),(-360,-420,945)),0,0,23⟩
/-- Rotation entry 59 in the panel certificates modulo 73. -/
def e73_59 : Entry := ⟨((945,-360,-420),(120,945,-540),(540,420,855)),0,0,25⟩
/-- Rotation entry 60 in the panel certificates modulo 73. -/
def e73_60 : Entry := ⟨((360,-945,-420),(-945,-120,-540),(420,540,-855)),0,0,26⟩
/-- Rotation entry 61 in the panel certificates modulo 73. -/
def e73_61 : Entry := ⟨((945,-120,-540),(-360,-945,-420),(420,-540,855)),0,0,27⟩
/-- Rotation entry 62 in the panel certificates modulo 73. -/
def e73_62 : Entry := ⟨((420,-855,-540),(945,540,-120),(360,-420,945)),0,0,30⟩
/-- Rotation entry 63 in the panel certificates modulo 73. -/
def e73_63 : Entry := ⟨((540,-855,-420),(-945,-420,-360),(120,540,-945)),0,0,31⟩
/-- Rotation entry 64 in the panel certificates modulo 73. -/
def e73_64 : Entry := ⟨((420,-855,540),(945,540,120),(-360,420,945)),0,0,32⟩
/-- Rotation entry 65 in the panel certificates modulo 73. -/
def e73_65 : Entry := ⟨((945,120,-540),(-420,-540,-855),(360,-945,420)),0,0,36⟩
/-- Rotation entry 66 in the panel certificates modulo 73. -/
def e73_66 : Entry := ⟨((-420,-855,540),(-945,540,120),(360,420,945)),0,0,37⟩
/-- Rotation entry 67 in the panel certificates modulo 73. -/
def e73_67 : Entry := ⟨((945,-420,-360),(-540,-855,-420),(120,-540,945)),0,0,38⟩
/-- Rotation entry 68 in the panel certificates modulo 73. -/
def e73_68 : Entry := ⟨((420,-945,-360),(-855,-540,420),(540,-120,945)),0,0,41⟩
/-- Rotation entry 69 in the panel certificates modulo 73. -/
def e73_69 : Entry := ⟨((540,-945,-120),(420,360,-945),(855,420,540)),0,0,42⟩
/-- Rotation entry 70 in the panel certificates modulo 73. -/
def e73_70 : Entry := ⟨((720,-495,660),(495,960,180),(-660,180,855)),0,0,43⟩
/-- Rotation entry 71 in the panel certificates modulo 73. -/
def e73_71 : Entry := ⟨((660,-855,180),(-720,-660,-495),(-495,-180,960)),0,0,46⟩
/-- Rotation entry 72 in the panel certificates modulo 73. -/
def e73_72 : Entry := ⟨((-660,-855,180),(-720,660,495),(495,-180,960)),0,0,47⟩
/-- Rotation entry 73 in the panel certificates modulo 73. -/
def e73_73 : Entry := ⟨((-720,-495,660),(-495,960,180),(660,180,855)),0,0,50⟩
/-- Rotation entry 74 in the panel certificates modulo 73. -/
def e73_74 : Entry := ⟨((-495,180,960),(-660,-855,-180),(720,-660,495)),0,0,53⟩
/-- Rotation entry 75 in the panel certificates modulo 73. -/
def e73_75 : Entry := ⟨((180,495,960),(-660,-720,495),(855,-660,180)),0,0,55⟩
/-- Rotation entry 76 in the panel certificates modulo 73. -/
def e73_76 : Entry := ⟨((180,-960,-495),(660,495,-720),(-855,180,-660)),0,0,56⟩
/-- Rotation entry 77 in the panel certificates modulo 73. -/
def e73_77 : Entry := ⟨((855,-660,-180),(660,720,495),(-180,-495,960)),0,0,57⟩
/-- Rotation entry 78 in the panel certificates modulo 73. -/
def e73_78 : Entry := ⟨((-180,-960,495),(-855,-180,-660),(-660,495,720)),0,0,58⟩
/-- Rotation entry 79 in the panel certificates modulo 73. -/
def e73_79 : Entry := ⟨((180,-960,495),(-660,-495,-720),(-855,180,660)),0,0,59⟩
/-- Rotation entry 80 in the panel certificates modulo 73. -/
def e73_80 : Entry := ⟨((-180,-960,-495),(-855,-180,660),(660,-495,720)),0,0,61⟩
/-- Rotation entry 81 in the panel certificates modulo 73. -/
def e73_81 : Entry := ⟨((660,-720,495),(-180,495,960),(855,660,-180)),0,0,62⟩
/-- Rotation entry 82 in the panel certificates modulo 73. -/
def e73_82 : Entry := ⟨((960,-180,495),(-180,855,660),(495,660,-720)),0,0,64⟩
/-- Rotation entry 83 in the panel certificates modulo 73. -/
def e73_83 : Entry := ⟨((495,-720,-660),(-180,660,-855),(-960,-495,-180)),0,0,66⟩
/-- Rotation entry 84 in the panel certificates modulo 73. -/
def e73_84 : Entry := ⟨((-135,-1080,-120),(1080,-120,-135),(120,-135,1080)),0,0,67⟩
/-- Rotation entry 85 in the panel certificates modulo 73. -/
def e73_85 : Entry := ⟨((-120,-1080,-135),(135,120,-1080),(-1080,135,-120)),0,0,68⟩
/-- Rotation entry 86 in the panel certificates modulo 73. -/
def e73_86 : Entry := ⟨((120,-1080,-135),(-135,120,-1080),(1080,135,-120)),0,0,69⟩
/-- Rotation entry 87 in the panel certificates modulo 73. -/
def e73_87 : Entry := ⟨((135,-1080,-120),(-1080,-120,-135),(-120,-135,1080)),0,0,70⟩
/-- Rotation entry 88 in the panel certificates modulo 73. -/
def e73_88 : Entry := ⟨((1080,-135,-120),(120,1080,-135),(-135,-120,-1080)),0,0,72⟩
/-- Rotation entry 89 in the panel certificates modulo 73. -/
def e73_89 : Entry := ⟨((1080,135,120),(-120,1080,-135),(135,-120,-1080)),0,0,73⟩
/-- Rotation entry 90 in the panel certificates modulo 73. -/
def e73_90 : Entry := ⟨((-135,-1080,120),(-120,135,1080),(1080,-120,135)),0,0,74⟩
/-- Rotation entry 91 in the panel certificates modulo 73. -/
def e73_91 : Entry := ⟨((-790,-670,355),(-470,835,530),(595,-230,890)),2,0,11⟩
/-- Rotation entry 92 in the panel certificates modulo 73. -/
def e73_92 : Entry := ⟨((115,-770,770),(-770,-605,-490),(-770,490,605)),2,0,14⟩
/-- Rotation entry 93 in the panel certificates modulo 73. -/
def e73_93 : Entry := ⟨((925,-530,-250),(-350,-125,-1030),(-470,-950,275)),2,0,19⟩
/-- Rotation entry 94 in the panel certificates modulo 73. -/
def e73_94 : Entry := ⟨((890,-355,-530),(-230,670,-835),(595,790,470)),2,0,24⟩
/-- Rotation entry 95 in the panel certificates modulo 73. -/
def e73_95 : Entry := ⟨((125,-1030,-350),(-530,250,-925),(950,275,-470)),2,0,28⟩
/-- Rotation entry 96 in the panel certificates modulo 73. -/
def e73_96 : Entry := ⟨((755,-70,790),(-730,365,730),(-310,-1030,205)),2,0,29⟩
/-- Rotation entry 97 in the panel certificates modulo 73. -/
def e73_97 : Entry := ⟨((790,-755,-70),(-730,-730,-365),(-205,-310,1030)),2,0,33⟩
/-- Rotation entry 98 in the panel certificates modulo 73. -/
def e73_98 : Entry := ⟨((755,-790,70),(-730,-730,-365),(310,205,-1030)),2,0,34⟩
/-- Rotation entry 99 in the panel certificates modulo 73. -/
def e73_99 : Entry := ⟨((-470,-275,950),(925,250,530),(350,-1030,-125)),2,0,39⟩
/-- Rotation entry 100 in the panel certificates modulo 73. -/
def e73_100 : Entry := ⟨((1070,35,-230),(-205,-370,-1010),(110,-1030,355)),2,0,40⟩
/-- Rotation entry 101 in the panel certificates modulo 73. -/
def e73_101 : Entry := ⟨((1030,-35,-370),(-355,230,-1010),(-110,-1070,-205)),2,0,48⟩
/-- Rotation entry 102 in the panel certificates modulo 73. -/
def e73_102 : Entry := ⟨((-130,-595,910),(-70,-910,-605),(1085,-130,70)),2,0,54⟩
/-- Rotation entry 103 in the panel certificates modulo 73. -/
def e73_103 : Entry := ⟨((275,-1030,250),(950,125,-530),(-470,-350,-925)),2,0,60⟩
/-- Rotation entry 104 in the panel certificates modulo 73. -/
def e73_104 : Entry := ⟨((130,70,1085),(-910,605,70),(-595,-910,130)),2,0,65⟩
/-- Rotation entry 105 in the panel certificates modulo 73. -/
def e73_105 : Entry := ⟨((530,-470,835),(890,595,-230),(-355,790,670)),4,0,14⟩
/-- Rotation entry 106 in the panel certificates modulo 73. -/
def e73_106 : Entry := ⟨((1030,110,-355),(-370,205,-1010),(35,-1070,-230)),4,0,24⟩
/-- Rotation entry 107 in the panel certificates modulo 73. -/
def e73_107 : Entry := ⟨((125,-350,1030),(530,925,250),(950,-470,-275)),4,0,29⟩
/-- Rotation entry 108 in the panel certificates modulo 73. -/
def e73_108 : Entry := ⟨((470,595,790),(-835,-230,670),(530,-890,355)),4,0,33⟩
/-- Rotation entry 109 in the panel certificates modulo 73. -/
def e73_109 : Entry := ⟨((-370,-1010,205),(35,-230,-1070),(-1030,355,-110)),4,0,34⟩
/-- Rotation entry 110 in the panel certificates modulo 73. -/
def e73_110 : Entry := ⟨((355,530,890),(790,470,-595),(670,-835,230)),4,0,39⟩
/-- Rotation entry 111 in the panel certificates modulo 73. -/
def e73_111 : Entry := ⟨((250,-1030,275),(-925,-350,-470),(-530,125,950)),4,0,44⟩
/-- Rotation entry 112 in the panel certificates modulo 73. -/
def e73_112 : Entry := ⟨((685,-670,530),(370,845,590),(-770,-190,755)),4,0,48⟩
/-- Rotation entry 113 in the panel certificates modulo 73. -/
def e73_113 : Entry := ⟨((-350,-925,470),(-125,530,950),(1030,-250,275)),4,0,51⟩
/-- Rotation entry 114 in the panel certificates modulo 73. -/
def e73_114 : Entry := ⟨((-250,-275,1030),(-530,950,125),(-925,-470,-350)),4,0,65⟩
/-- Rotation entry 115 in the panel certificates modulo 73. -/
def e73_115 : Entry := ⟨((850,-595,350),(595,350,-850),(-350,-850,-595)),4,0,71⟩
/-- Rotation entry 116 in the panel certificates modulo 73. -/
def e73_116 : Entry := ⟨((0,-1095,0),(228,0,-1071),(1071,0,228)),0,2,3⟩
/-- Rotation entry 117 in the panel certificates modulo 73. -/
def e73_117 : Entry := ⟨((744,135,792),(-180,1080,-15),(783,120,-756)),0,2,16⟩
/-- Rotation entry 118 in the panel certificates modulo 73. -/
def e73_118 : Entry := ⟨((-540,-420,855),(-663,-540,-684),(684,-855,12)),0,2,35⟩
/-- Rotation entry 119 in the panel certificates modulo 73. -/
def e73_119 : Entry := ⟨((-153,-1080,96),(-960,180,495),(-504,-15,-972)),0,2,45⟩
/-- Rotation entry 120 in the panel certificates modulo 73. -/
def e73_120 : Entry := ⟨((792,-660,-369),(-720,-495,-660),(231,720,-792)),0,2,51⟩
/-- Rotation entry 121 in the panel certificates modulo 73. -/
def e73_121 : Entry := ⟨((96,-1080,153),(-495,-180,-960),(972,15,-504)),0,2,52⟩
/-- Rotation entry 122 in the panel certificates modulo 73. -/
def e73_122 : Entry := ⟨((876,0,-657),(-495,-720,-660),(432,-825,576)),0,2,63⟩
/-- Rotation entry 123 in the panel certificates modulo 73. -/
def e73_123 : Entry := ⟨((36,-945,-552),(-177,540,-936),(-1080,-120,135)),0,2,71⟩
/-- Rotation entry 124 in the panel certificates modulo 73. -/
def e73_124 : Entry := ⟨((576,657,660),(825,0,-720),(432,-876,495)),0,4,3⟩
/-- Rotation entry 125 in the panel certificates modulo 73. -/
def e73_125 : Entry := ⟨((972,-96,-495),(15,1080,-180),(504,153,960)),0,4,11⟩
/-- Rotation entry 126 in the panel certificates modulo 73. -/
def e73_126 : Entry := ⟨((849,-432,540),(540,-120,-945),(432,999,120)),0,4,19⟩
/-- Rotation entry 127 in the panel certificates modulo 73. -/
def e73_127 : Entry := ⟨((945,-360,420),(-228,504,945),(-504,-903,360)),0,4,35⟩
/-- Rotation entry 128 in the panel certificates modulo 73. -/
def e73_128 : Entry := ⟨((441,-288,960),(288,1041,180),(960,-180,-495)),0,4,45⟩
/-- Rotation entry 129 in the panel certificates modulo 73. -/
def e73_129 : Entry := ⟨((153,96,1080),(-960,-495,180),(504,-972,15)),0,4,49⟩
/-- Rotation entry 130 in the panel certificates modulo 73. -/
def e73_130 : Entry := ⟨((-36,-252,1065),(-660,855,180),(873,636,180)),0,4,52⟩
/-- Rotation entry 131 in the panel certificates modulo 73. -/
def e73_131 : Entry := ⟨((660,-180,855),(828,471,-540),(279,-972,-420)),0,4,54⟩
/-- Rotation entry 132 in the panel certificates modulo 73. -/
def e73_132 : Entry := ⟨((471,-828,-540),(972,279,420),(-180,-660,855)),0,4,63⟩
/-- Rotation entry 133 in the panel certificates modulo 73. -/
def e73_133 : Entry := ⟨((838,250,659),(-685,530,670),(-166,-925,562)),2,2,44⟩
/-- Rotation entry 134 in the panel certificates modulo 73. -/
def e73_134 : Entry := ⟨((547,-946,-70),(-770,-490,605),(-554,-253,-910)),4,4,16⟩
/-- Rotation entry 135 in the panel certificates modulo 73. -/
def e73_135 : Entry := ⟨((-179,-1078,-70),(-350,125,-1030),(-1022,146,365)),4,4,40⟩
/-- Rotation entry 136 in the panel certificates modulo 73. -/
def e73_136 : Entry := ⟨((1078,-154,-115),(29,778,-770),(190,755,770)),4,4,60⟩
/-- Rotation entry 137 in the panel certificates modulo 73. -/
def e73_137 : Entry := ⟨((876,0,-657),(0,1095,0),(-657,0,-876)),0,2,0⟩
/-- Rotation entry 138 in the panel certificates modulo 73. -/
def e73_138 : Entry := ⟨((876,657,0),(0,0,1095),(657,-876,0)),0,4,0⟩
/-- Rotation entry 139 in the panel certificates modulo 73. -/
def e73_139 : Entry := ⟨((720,0,825),(-825,0,720),(0,1095,0)),0,0,3⟩
/-- Rotation entry 140 in the panel certificates modulo 73. -/
def e73_140 : Entry := ⟨((855,420,-540),(420,360,945),(540,-945,120)),0,0,20⟩
/-- Rotation entry 141 in the panel certificates modulo 73. -/
def e73_141 : Entry := ⟨((120,-540,-945),(540,855,-420),(945,-420,360)),0,0,24⟩
/-- Rotation entry 142 in the panel certificates modulo 73. -/
def e73_142 : Entry := ⟨((420,-540,-855),(-945,120,-540),(360,945,-420)),0,0,33⟩
/-- Rotation entry 143 in the panel certificates modulo 73. -/
def e73_143 : Entry := ⟨((945,360,-420),(-120,945,540),(540,-420,855)),0,0,34⟩
/-- Rotation entry 144 in the panel certificates modulo 73. -/
def e73_144 : Entry := ⟨((420,-360,945),(-540,-945,-120),(855,-420,-540)),0,0,39⟩
/-- Rotation entry 145 in the panel certificates modulo 73. -/
def e73_145 : Entry := ⟨((-180,-660,-855),(-495,-720,660),(960,-495,180)),0,0,44⟩
/-- Rotation entry 146 in the panel certificates modulo 73. -/
def e73_146 : Entry := ⟨((960,-180,-495),(-180,855,-660),(-495,-660,-720)),0,0,45⟩
/-- Rotation entry 147 in the panel certificates modulo 73. -/
def e73_147 : Entry := ⟨((660,-855,180),(720,660,495),(-495,-180,960)),0,0,46⟩
/-- Rotation entry 148 in the panel certificates modulo 73. -/
def e73_148 : Entry := ⟨((495,-660,-720),(180,855,-660),(-960,-180,-495)),0,0,48⟩
/-- Rotation entry 149 in the panel certificates modulo 73. -/
def e73_149 : Entry := ⟨((960,495,-180),(-495,720,-660),(180,-660,-855)),0,0,49⟩
/-- Rotation entry 150 in the panel certificates modulo 73. -/
def e73_150 : Entry := ⟨((-660,-855,-180),(-495,180,960),(720,-660,495)),0,0,53⟩
/-- Rotation entry 151 in the panel certificates modulo 73. -/
def e73_151 : Entry := ⟨((-495,-720,-660),(180,660,-855),(960,-495,-180)),0,0,63⟩
/-- Rotation entry 152 in the panel certificates modulo 73. -/
def e73_152 : Entry := ⟨((-135,-1080,-120),(120,-135,1080),(1080,-120,-135)),0,0,67⟩
/-- Rotation entry 153 in the panel certificates modulo 73. -/
def e73_153 : Entry := ⟨((135,-1080,-120),(-120,-135,1080),(-1080,-120,-135)),0,0,70⟩
/-- Rotation entry 154 in the panel certificates modulo 73. -/
def e73_154 : Entry := ⟨((135,-1080,120),(120,135,1080),(-1080,-120,135)),0,0,71⟩
/-- Rotation entry 155 in the panel certificates modulo 73. -/
def e73_155 : Entry := ⟨((530,470,835),(-355,-790,670),(890,-595,-230)),2,0,16⟩
/-- Rotation entry 156 in the panel certificates modulo 73. -/
def e73_156 : Entry := ⟨((1030,310,-205),(-70,755,790),(365,-730,730)),2,0,22⟩
/-- Rotation entry 157 in the panel certificates modulo 73. -/
def e73_157 : Entry := ⟨((790,70,755),(205,1030,-310),(730,-365,-730)),2,0,23⟩
/-- Rotation entry 158 in the panel certificates modulo 73. -/
def e73_158 : Entry := ⟨((-590,-845,-370),(-530,670,-685),(755,-190,-770)),2,0,52⟩
/-- Rotation entry 159 in the panel certificates modulo 73. -/
def e73_159 : Entry := ⟨((190,-755,770),(-670,530,685),(-845,-590,-370)),2,0,55⟩
/-- Rotation entry 160 in the panel certificates modulo 73. -/
def e73_160 : Entry := ⟨((595,230,890),(-790,670,355),(-470,-835,530)),4,0,5⟩
/-- Rotation entry 161 in the panel certificates modulo 73. -/
def e73_161 : Entry := ⟨((845,250,-650),(-250,-845,-650),(650,-650,595)),4,0,11⟩
/-- Rotation entry 162 in the panel certificates modulo 73. -/
def e73_162 : Entry := ⟨((-115,-770,-770),(-770,605,-490),(770,490,-605)),4,0,16⟩
/-- Rotation entry 163 in the panel certificates modulo 73. -/
def e73_163 : Entry := ⟨((205,-370,1010),(-110,-1030,-355),(1070,-35,-230)),4,0,19⟩
/-- Rotation entry 164 in the panel certificates modulo 73. -/
def e73_164 : Entry := ⟨((890,-530,355),(-595,-470,790),(230,835,670)),4,0,28⟩
/-- Rotation entry 165 in the panel certificates modulo 73. -/
def e73_165 : Entry := ⟨((70,-910,605),(-1085,-130,-70),(130,-595,-910)),4,0,50⟩
/-- Rotation entry 166 in the panel certificates modulo 73. -/
def e73_166 : Entry := ⟨((470,-350,925),(-950,125,530),(-275,-1030,-250)),4,0,55⟩
/-- Rotation entry 167 in the panel certificates modulo 73. -/
def e73_167 : Entry := ⟨((530,-950,-125),(-925,-470,-350),(-250,-275,1030)),4,0,65⟩
/-- Rotation entry 168 in the panel certificates modulo 73. -/
def e73_168 : Entry := ⟨((1065,-180,180),(252,636,-855),(36,873,660)),0,1,14⟩
/-- Rotation entry 169 in the panel certificates modulo 73. -/
def e73_169 : Entry := ⟨((-540,-420,855),(828,279,660),(471,-972,-180)),0,1,35⟩
/-- Rotation entry 170 in the panel certificates modulo 73. -/
def e73_170 : Entry := ⟨((849,432,540),(-540,-120,945),(432,-999,120)),0,1,40⟩
/-- Rotation entry 171 in the panel certificates modulo 73. -/
def e73_171 : Entry := ⟨((828,-471,-540),(-660,-180,-855),(279,972,-420)),0,1,50⟩
/-- Rotation entry 172 in the panel certificates modulo 73. -/
def e73_172 : Entry := ⟨((828,-471,540),(279,972,420),(660,180,-855)),0,1,51⟩
/-- Rotation entry 173 in the panel certificates modulo 73. -/
def e73_173 : Entry := ⟨((-495,-960,180),(-96,-153,-1080),(972,-504,-15)),0,1,54⟩
/-- Rotation entry 174 in the panel certificates modulo 73. -/
def e73_174 : Entry := ⟨((-369,-792,660),(792,231,720),(660,-720,-495)),0,1,60⟩
/-- Rotation entry 175 in the panel certificates modulo 73. -/
def e73_175 : Entry := ⟨((960,180,-495),(-441,-288,-960),(288,-1041,180)),0,1,65⟩
/-- Rotation entry 176 in the panel certificates modulo 73. -/
def e73_176 : Entry := ⟨((-194,-317,-1030),(790,670,-355),(733,-806,110)),2,1,11⟩
/-- Rotation entry 177 in the panel certificates modulo 73. -/
def e73_177 : Entry := ⟨((-355,-890,-530),(-1034,338,125),(-62,-541,950)),4,1,22⟩
/-- Rotation entry 178 in the panel certificates modulo 73. -/
def e73_178 : Entry := ⟨((250,-925,530),(-838,166,685),(-659,-562,-670)),4,1,23⟩
/-- Rotation entry 179 in the panel certificates modulo 73. -/
def e73_179 : Entry := ⟨((-540,-945,-120),(-420,360,-945),(-855,420,540)),0,0,39⟩
/-- Rotation entry 180 in the panel certificates modulo 73. -/
def e73_180 : Entry := ⟨((-495,-660,-720),(-180,855,-660),(960,-180,-495)),0,0,45⟩
/-- Rotation entry 181 in the panel certificates modulo 73. -/
def e73_181 : Entry := ⟨((660,-855,-180),(495,180,960),(720,660,-495)),0,0,52⟩
/-- Rotation entry 182 in the panel certificates modulo 73. -/
def e73_182 : Entry := ⟨((-130,-595,910),(1085,-130,70),(-70,-910,-605)),2,0,54⟩
/-- Rotation entry 183 in the panel certificates modulo 73. -/
def e73_183 : Entry := ⟨((-180,-15,1080),(-744,-792,-135),(783,-756,120)),0,1,16⟩
/-- Rotation entry 184 in the panel certificates modulo 73. -/
def e73_184 : Entry := ⟨((972,-279,420),(-180,660,855),(471,828,-540)),0,1,49⟩
/-- Rotation entry 185 in the panel certificates modulo 73. -/
def e73_185 : Entry := ⟨((15,-1080,-180),(-792,-135,744),(-756,120,-783)),0,2,5⟩
/-- Rotation entry 186 in the panel certificates modulo 73. -/
def e73_186 : Entry := ⟨((540,420,-855),(-663,-540,-684),(684,-855,12)),0,2,35⟩
/-- Rotation entry 187 in the panel certificates modulo 73. -/
def e73_187 : Entry := ⟨((-432,-825,-576),(-495,720,-660),(876,0,-657)),0,2,49⟩
/-- Rotation entry 188 in the panel certificates modulo 73. -/
def e73_188 : Entry := ⟨((-36,-1065,252),(-660,-180,-855),(-873,180,636)),0,2,50⟩
/-- Rotation entry 189 in the panel certificates modulo 73. -/
def e73_189 : Entry := ⟨((657,0,876),(-660,720,495),(-576,-825,432)),0,2,60⟩
/-- Rotation entry 190 in the panel certificates modulo 73. -/
def e73_190 : Entry := ⟨((70,-365,-1030),(179,1022,-350),(1078,-146,125)),2,1,3⟩
/-- Rotation entry 191 in the panel certificates modulo 73. -/
def e73_191 : Entry := ⟨((-365,-730,-730),(-730,730,-365),(-730,-365,730)),4,0,0⟩
/-- Rotation entry 192 in the panel certificates modulo 73. -/
def e73_192 : Entry := ⟨((15,-180,-1080),(1080,180,-15),(180,-1065,180)),0,0,7⟩
/-- Rotation entry 193 in the panel certificates modulo 73. -/
def e73_193 : Entry := ⟨((-15,-180,-1080),(-1080,180,-15),(-180,-1065,180)),0,0,10⟩
/-- Rotation entry 194 in the panel certificates modulo 73. -/
def e73_194 : Entry := ⟨((-120,-540,-945),(-540,855,-420),(945,420,-360)),0,0,29⟩
/-- Rotation entry 195 in the panel certificates modulo 73. -/
def e73_195 : Entry := ⟨((540,-945,-120),(-420,-360,945),(855,420,540)),0,0,42⟩
/-- Rotation entry 196 in the panel certificates modulo 73. -/
def e73_196 : Entry := ⟨((825,0,-720),(-576,657,-660),(432,876,495)),0,1,3⟩
/-- Rotation entry 197 in the panel certificates modulo 73. -/
def e73_197 : Entry := ⟨((540,420,-855),(828,279,660),(471,-972,-180)),0,1,35⟩
/-- Rotation entry 198 in the panel certificates modulo 73. -/
def e73_198 : Entry := ⟨((-790,-730,205),(-755,730,-310),(70,-365,-1030)),2,0,3⟩
/-- Rotation entry 199 in the panel certificates modulo 73. -/
def e73_199 : Entry := ⟨((660,-873,-36),(855,636,252),(-180,-180,1065)),0,6,5⟩
/-- Rotation entry 200 in the panel certificates modulo 73. -/
def e73_200 : Entry := ⟨((-120,-945,-540),(-1080,36,177),(135,-552,936)),0,6,35⟩
/-- Rotation entry 201 in the panel certificates modulo 73. -/
def e73_201 : Entry := ⟨((720,-231,-792),(-660,-792,-369),(495,-720,660)),0,6,49⟩
/-- Rotation entry 202 in the panel certificates modulo 73. -/
def e73_202 : Entry := ⟨((0,-876,-657),(-825,432,-576),(720,495,-660)),0,6,50⟩
/-- Rotation entry 203 in the panel certificates modulo 73. -/
def e73_203 : Entry := ⟨((495,-960,180),(960,441,-288),(180,288,1041)),0,6,51⟩
/-- Rotation entry 204 in the panel certificates modulo 73. -/
def e73_204 : Entry := ⟨((15,-972,-504),(-180,495,-960),(1080,96,-153)),0,6,60⟩
/-- Rotation entry 205 in the panel certificates modulo 73. -/
def e73_205 : Entry := ⟨((-180,-855,-660),(-1065,252,-36),(180,636,-873)),0,6,65⟩
/-- Rotation entry 206 in the panel certificates modulo 73. -/
def e73_206 : Entry := ⟨((-855,-660,-180),(-660,720,495),(180,-495,960)),0,0,60⟩
/-- Rotation entry 207 in the panel certificates modulo 73. -/
def e73_207 : Entry := ⟨((-730,-365,730),(-146,1022,365),(803,-146,730)),4,1,0⟩
/-- Rotation entry 208 in the panel certificates modulo 73. -/
def e73_208 : Entry := ⟨((650,650,595),(-845,250,650),(250,-845,650)),2,0,5⟩
/-- Rotation entry 209 in the panel certificates modulo 73. -/
def e73_209 : Entry := ⟨((252,-636,-855),(-36,873,-660),(-1065,-180,-180)),0,4,16⟩
/-- Rotation entry 210 in the panel certificates modulo 73. -/
def e73_210 : Entry := ⟨((495,-960,180),(96,-153,-1080),(-972,-504,-15)),0,4,51⟩
/-- Rotation entry 211 in the panel certificates modulo 73. -/
def e73_211 : Entry := ⟨((-355,-790,670),(530,470,835),(-890,595,230)),2,0,16⟩
/-- Rotation entry 212 in the panel certificates modulo 73. -/
def e73_212 : Entry := ⟨((-660,-657,576),(-720,0,-825),(-495,876,432)),0,6,3⟩
/-- Rotation entry 213 in the panel certificates modulo 73. -/
def e73_213 : Entry := ⟨((420,-945,360),(360,504,903),(-945,-228,504)),0,6,19⟩
/-- Rotation entry 214 in the panel certificates modulo 73. -/
def e73_214 : Entry := ⟨((855,-540,420),(-180,471,972),(660,828,-279)),0,6,40⟩
/-- Rotation entry 215 in the panel certificates modulo 73. -/
def e73_215 : Entry := ⟨((420,-540,-855),(-360,-945,420),(945,-120,540)),0,0,33⟩
/-- Rotation entry 216 in the panel certificates modulo 73. -/
def e73_216 : Entry := ⟨((540,-420,-855),(-471,-972,180),(828,-279,660)),0,4,28⟩
/-- Rotation entry 217 in the panel certificates modulo 73. -/
def e73_217 : Entry := ⟨((180,-1080,15),(960,153,-504),(495,96,972)),0,6,16⟩
/-- Rotation entry 218 in the panel certificates modulo 73. -/
def e73_218 : Entry := ⟨((420,-1008,-81),(360,231,-1008),(-945,-360,-420)),0,6,28⟩
/-- Rotation entry 219 in the panel certificates modulo 73. -/
def e73_219 : Entry := ⟨((-180,-1041,288),(-960,288,441),(-495,-180,-960)),0,6,52⟩
/-- Rotation entry 220 in the panel certificates modulo 73. -/
def e73_220 : Entry := ⟨((180,-1080,15),(1065,180,180),(180,15,-1080)),0,0,16⟩
/-- Rotation entry 221 in the panel certificates modulo 73. -/
def e73_221 : Entry := ⟨((-360,-945,420),(420,-540,-855),(-945,120,-540)),0,0,33⟩
/-- Rotation entry 222 in the panel certificates modulo 73. -/
def e73_222 : Entry := ⟨((-595,-850,-350),(-850,350,595),(350,-595,850)),2,0,73⟩
/-- Rotation entry 223 in the panel certificates modulo 73. -/
def e73_223 : Entry := ⟨((-925,-530,250),(-470,950,275),(350,-125,1030)),4,0,40⟩
/-- Rotation entry 224 in the panel certificates modulo 73. -/
def e73_224 : Entry := ⟨((530,-755,-590),(-685,-770,370),(670,-190,845)),4,0,73⟩
/-- Rotation entry 225 in the panel certificates modulo 73. -/
def e73_225 : Entry := ⟨((-120,-756,783),(-1080,-15,-180),(135,-792,-744)),0,6,11⟩
/-- Rotation entry 226 in the panel certificates modulo 73. -/
def e73_226 : Entry := ⟨((720,231,792),(660,-792,-369),(-495,-720,660)),0,6,44⟩
/-- Rotation entry 227 in the panel certificates modulo 73. -/
def e73_227 : Entry := ⟨((495,-720,660),(876,0,-657),(-432,-825,-576)),0,2,49⟩
/-- Rotation entry 228 in the panel certificates modulo 73. -/
def e73_228 : Entry := ⟨((0,-825,720),(1095,0,0),(0,720,825)),0,0,18⟩
/-- Rotation entry 229 in the panel certificates modulo 73. -/
def e73_229 : Entry := ⟨((595,-350,-850),(-350,850,-595),(-850,-595,-350)),2,0,67⟩
/-- Rotation entry 230 in the panel certificates modulo 73. -/
def e73_230 : Entry := ⟨((-825,0,720),(-720,0,-825),(0,-1095,0)),0,0,3⟩
/-- Rotation entry 231 in the panel certificates modulo 73. -/
def e73_231 : Entry := ⟨((-945,-360,-420),(540,-420,-855),(120,-945,540)),0,0,28⟩
/-- Rotation entry 232 in the panel certificates modulo 73. -/
def e73_232 : Entry := ⟨((-605,-770,-490),(-490,770,-605),(-770,115,770)),2,0,8⟩
/-- Rotation entry 233 in the panel certificates modulo 73. -/
def e73_233 : Entry := ⟨((595,-890,230),(790,355,-670),(-470,-530,-835)),2,0,9⟩
/-- Rotation entry 234 in the panel certificates modulo 73. -/
def e73_234 : Entry := ⟨((-730,-730,-365),(-310,-205,1030),(755,-790,70)),2,0,34⟩
/-- Rotation entry 235 in the panel certificates modulo 73. -/
def e73_235 : Entry := ⟨((350,-850,595),(595,-350,-850),(850,595,350)),2,0,67⟩
/-- Rotation entry 236 in the panel certificates modulo 73. -/
def e73_236 : Entry := ⟨((180,-960,495),(855,-180,-660),(660,495,720)),0,0,59⟩
/-- Rotation entry 237 in the panel certificates modulo 73. -/
def e73_237 : Entry := ⟨((1080,-120,135),(135,1080,-120),(-120,135,1080)),0,0,74⟩
/-- Rotation entry 238 in the panel certificates modulo 73. -/
def e73_238 : Entry := ⟨((190,-845,-670),(-755,-590,530),(770,-370,685)),2,0,72⟩
/-- Rotation entry 239 in the panel certificates modulo 73. -/
def e73_239 : Entry := ⟨((1080,180,15),(96,-495,-972),(153,-960,504)),0,2,8⟩
/-- Rotation entry 240 in the panel certificates modulo 73. -/
def e73_240 : Entry := ⟨((-288,-180,1041),(441,960,288),(-960,495,-180)),0,2,44⟩
/-- Rotation entry 241 in the panel certificates modulo 73. -/
def e73_241 : Entry := ⟨((660,-36,873),(-855,-252,636),(180,-1065,-180)),0,6,8⟩
/-- Rotation entry 242 in the panel certificates modulo 73. -/
def e73_242 : Entry := ⟨((720,-792,231),(495,660,720),(660,369,-792)),0,6,45⟩
/-- Rotation entry 243 in the panel certificates modulo 73. -/
def e73_243 : Entry := ⟨((495,-960,-180),(972,504,-15),(96,-153,1080)),0,4,50⟩
/-- Rotation entry 244 in the panel certificates modulo 73. -/
def e73_244 : Entry := ⟨((-120,-540,-945),(-540,855,-420),(-945,-420,360)),0,0,29⟩
/-- Rotation entry 245 in the panel certificates modulo 73. -/
def e73_245 : Entry := ⟨((-730,-730,-365),(205,310,-1030),(790,-755,-70)),2,0,33⟩
/-- Rotation entry 246 in the panel certificates modulo 73. -/
def e73_246 : Entry := ⟨((355,-890,530),(-790,-595,-470),(-670,230,835)),2,0,41⟩
/-- Rotation entry 247 in the panel certificates modulo 73. -/
def e73_247 : Entry := ⟨((177,-1080,36),(936,135,-552),(540,120,945)),0,2,22⟩
/-- Rotation entry 248 in the panel certificates modulo 73. -/
def e73_248 : Entry := ⟨((855,-540,-420),(12,684,-855),(-684,-663,-540)),0,4,22⟩
/-- Rotation entry 249 in the panel certificates modulo 73. -/
def e73_249 : Entry := ⟨((-420,-945,360),(-360,504,903),(945,-228,504)),0,6,22⟩
/-- Rotation entry 250 in the panel certificates modulo 73. -/
def e73_250 : Entry := ⟨((674,-418,-755),(-365,730,-730),(782,701,310)),2,1,22⟩
/-- Rotation entry 251 in the panel certificates modulo 73. -/
def e73_251 : Entry := ⟨((-730,365,730),(-730,-730,-365),(365,-730,730)),2,0,0⟩
/-- Rotation entry 252 in the panel certificates modulo 73. -/
def e73_252 : Entry := ⟨((0,0,1095),(876,657,0),(-657,876,0)),0,4,0⟩
/-- Rotation entry 253 in the panel certificates modulo 73. -/
def e73_253 : Entry := ⟨((0,-657,876),(0,-876,-657),(-1095,0,0)),0,6,0⟩
/-- Rotation entry 254 in the panel certificates modulo 73. -/
def e73_254 : Entry := ⟨((180,-180,1065),(15,1080,180),(1080,15,-180)),0,0,12⟩
/-- Rotation entry 255 in the panel certificates modulo 73. -/
def e73_255 : Entry := ⟨((-540,-120,945),(-855,540,-420),(420,945,360)),0,0,40⟩
/-- Rotation entry 256 in the panel certificates modulo 73. -/
def e73_256 : Entry := ⟨((-495,-720,660),(-180,-660,-855),(-960,495,-180)),0,0,44⟩
/-- Rotation entry 257 in the panel certificates modulo 73. -/
def e73_257 : Entry := ⟨((495,-720,660),(180,-660,-855),(960,495,-180)),0,0,49⟩
/-- Rotation entry 258 in the panel certificates modulo 73. -/
def e73_258 : Entry := ⟨((660,-855,-180),(495,180,960),(-720,-660,495)),0,0,52⟩
/-- Rotation entry 259 in the panel certificates modulo 73. -/
def e73_259 : Entry := ⟨((-845,-250,650),(-650,650,-595),(-250,-845,-650)),4,0,11⟩
/-- Rotation entry 260 in the panel certificates modulo 73. -/
def e73_260 : Entry := ⟨((-495,-960,180),(-960,441,-288),(-180,288,1041)),0,6,54⟩
/-- Rotation entry 261 in the panel certificates modulo 73. -/
def e73_261 : Entry := ⟨((-15,-756,-792),(1080,120,-135),(180,-783,744)),0,6,71⟩
/-- Rotation entry 262 in the panel certificates modulo 73. -/
def e73_262 : Entry := ⟨((-825,0,720),(720,0,825),(0,-1095,0)),0,0,3⟩
/-- Rotation entry 263 in the panel certificates modulo 73. -/
def e73_263 : Entry := ⟨((495,180,960),(660,-855,-180),(-720,-660,495)),0,0,52⟩
/-- Rotation entry 264 in the panel certificates modulo 73. -/
def e73_264 : Entry := ⟨((890,-355,-530),(-230,670,-835),(-595,-790,-470)),2,0,24⟩
/-- Rotation entry 265 in the panel certificates modulo 73. -/
def e73_265 : Entry := ⟨((-35,-1070,230),(-370,-205,-1010),(1030,-110,-355)),2,0,31⟩
/-- Rotation entry 266 in the panel certificates modulo 73. -/
def e73_266 : Entry := ⟨((-845,-670,-190),(-590,530,755),(370,-685,770)),4,0,72⟩
/-- Rotation entry 267 in the panel certificates modulo 73. -/
def e73_267 : Entry := ⟨((36,-1065,-252),(873,180,-636),(-660,180,-855)),0,2,54⟩
/-- Rotation entry 268 in the panel certificates modulo 73. -/
def e73_268 : Entry := ⟨((-540,-855,420),(663,-684,-540),(684,-12,855)),0,4,24⟩
/-- Rotation entry 269 in the panel certificates modulo 73. -/
def e73_269 : Entry := ⟨((999,-432,-120),(120,540,-945),(-432,-849,-540)),0,4,31⟩
/-- Rotation entry 270 in the panel certificates modulo 73. -/
def e73_270 : Entry := ⟨((-360,-1008,-231),(-945,420,-360),(420,81,-1008)),0,6,24⟩
/-- Rotation entry 271 in the panel certificates modulo 73. -/
def e73_271 : Entry := ⟨((180,-960,-495),(855,-180,660),(-660,-495,720)),0,0,56⟩
/-- Rotation entry 272 in the panel certificates modulo 73. -/
def e73_272 : Entry := ⟨((-670,355,790),(-835,-530,-470),(230,-890,595)),4,0,9⟩
/-- Rotation entry 273 in the panel certificates modulo 73. -/
def e73_273 : Entry := ⟨((360,504,903),(945,228,-504),(420,-945,360)),0,6,19⟩
/-- Rotation entry 274 in the panel certificates modulo 73. -/
def e73_274 : Entry := ⟨((-120,-540,945),(1080,-177,36),(135,936,552)),0,6,31⟩
/-- Rotation entry 275 in the panel certificates modulo 73. -/
def e73_275 : Entry := ⟨((-540,120,945),(-420,945,-360),(855,540,420)),0,0,19⟩
/-- Rotation entry 276 in the panel certificates modulo 73. -/
def e73_276 : Entry := ⟨((945,-360,-420),(-540,-420,-855),(-120,-945,540)),0,0,25⟩
/-- Rotation entry 277 in the panel certificates modulo 73. -/
def e73_277 : Entry := ⟨((360,-945,420),(-420,-540,-855),(945,120,-540)),0,0,36⟩
/-- Rotation entry 278 in the panel certificates modulo 73. -/
def e73_278 : Entry := ⟨((-660,-720,495),(180,495,960),(-855,660,-180)),0,0,55⟩
/-- Rotation entry 279 in the panel certificates modulo 73. -/
def e73_279 : Entry := ⟨((355,-1030,110),(230,-35,-1070),(-1010,-370,-205)),4,0,27⟩
/-- Rotation entry 280 in the panel certificates modulo 73. -/
def e73_280 : Entry := ⟨((-495,-972,96),(-960,504,153),(-180,-15,-1080)),0,6,15⟩
/-- Rotation entry 281 in the panel certificates modulo 73. -/
def e73_281 : Entry := ⟨((365,-730,730),(-1022,-365,146),(-146,730,803)),2,3,0⟩
/-- Rotation entry 282 in the panel certificates modulo 73. -/
def e73_282 : Entry := ⟨((470,-835,-530),(595,-230,890),(-790,-670,355)),2,0,11⟩
/-- Rotation entry 283 in the panel certificates modulo 73. -/
def e73_283 : Entry := ⟨((595,-650,650),(-650,250,845),(-650,-845,-250)),2,0,15⟩
/-- Rotation entry 284 in the panel certificates modulo 73. -/
def e73_284 : Entry := ⟨((-275,-950,470),(250,-530,-925),(1030,-125,350)),2,0,27⟩
/-- Rotation entry 285 in the panel certificates modulo 73. -/
def e73_285 : Entry := ⟨((945,-420,360),(228,945,504),(-504,-360,903)),0,2,24⟩
/-- Rotation entry 286 in the panel certificates modulo 73. -/
def e73_286 : Entry := ⟨((-471,-540,-828),(-972,420,279),(-180,-855,660)),0,2,48⟩
/-- Rotation entry 287 in the panel certificates modulo 73. -/
def e73_287 : Entry := ⟨((-720,-792,231),(-495,660,720),(-660,369,-792)),0,6,48⟩
/-- Rotation entry 288 in the panel certificates modulo 73. -/
def e73_288 : Entry := ⟨((0,-1095,0),(657,0,876),(-876,0,657)),0,2,0⟩
/-- Rotation entry 289 in the panel certificates modulo 73. -/
def e73_289 : Entry := ⟨((803,-730,146),(146,365,1022),(-730,-730,365)),1,3,0⟩
/-- Rotation entry 290 in the panel certificates modulo 73. -/
def e73_290 : Entry := ⟨((-365,-730,730),(1022,-365,146),(146,730,803)),3,2,0⟩
/-- Rotation entry 291 in the panel certificates modulo 73. -/
def e73_291 : Entry := ⟨((-15,-1080,180),(1080,15,180),(-180,180,1065)),0,0,11⟩
/-- Rotation entry 292 in the panel certificates modulo 73. -/
def e73_292 : Entry := ⟨((-180,-1080,15),(-1065,180,180),(-180,15,-1080)),0,0,13⟩
/-- Rotation entry 293 in the panel certificates modulo 73. -/
def e73_293 : Entry := ⟨((-1065,-180,-180),(180,15,-1080),(180,-1080,15)),0,0,16⟩
/-- Rotation entry 294 in the panel certificates modulo 73. -/
def e73_294 : Entry := ⟨((-1095,0,0),(0,825,720),(0,-720,825)),0,0,17⟩
/-- Rotation entry 295 in the panel certificates modulo 73. -/
def e73_295 : Entry := ⟨((-360,-945,-420),(945,-120,-540),(-420,540,-855)),0,0,27⟩
/-- Rotation entry 296 in the panel certificates modulo 73. -/
def e73_296 : Entry := ⟨((-945,-420,-360),(540,-855,-420),(-120,-540,945)),0,0,31⟩
/-- Rotation entry 297 in the panel certificates modulo 73. -/
def e73_297 : Entry := ⟨((-420,-945,-360),(855,-540,420),(-540,-120,945)),0,0,40⟩
/-- Rotation entry 298 in the panel certificates modulo 73. -/
def e73_298 : Entry := ⟨((540,-120,945),(855,540,-420),(-420,945,360)),0,0,41⟩
/-- Rotation entry 299 in the panel certificates modulo 73. -/
def e73_299 : Entry := ⟨((-960,-180,495),(180,855,660),(-495,660,-720)),0,0,65⟩
/-- Rotation entry 300 in the panel certificates modulo 73. -/
def e73_300 : Entry := ⟨((-1080,-120,135),(-135,1080,-120),(120,135,1080)),0,0,71⟩
/-- Rotation entry 301 in the panel certificates modulo 73. -/
def e73_301 : Entry := ⟨((-470,-835,-530),(-595,-230,890),(790,-670,355)),3,0,6⟩
/-- Rotation entry 302 in the panel certificates modulo 73. -/
def e73_302 : Entry := ⟨((-595,-890,230),(-790,355,-670),(470,-530,-835)),3,0,8⟩
/-- Rotation entry 303 in the panel certificates modulo 73. -/
def e73_303 : Entry := ⟨((605,-770,-490),(490,770,-605),(770,115,770)),3,0,9⟩
/-- Rotation entry 304 in the panel certificates modulo 73. -/
def e73_304 : Entry := ⟨((-595,-650,650),(650,250,845),(650,-845,-250)),3,0,14⟩
/-- Rotation entry 305 in the panel certificates modulo 73. -/
def e73_305 : Entry := ⟨((-115,-770,770),(770,-605,-490),(770,490,605)),3,0,15⟩
/-- Rotation entry 306 in the panel certificates modulo 73. -/
def e73_306 : Entry := ⟨((-925,-530,-250),(350,-125,-1030),(470,-950,275)),3,0,22⟩
/-- Rotation entry 307 in the panel certificates modulo 73. -/
def e73_307 : Entry := ⟨((-755,-70,790),(730,365,730),(310,-1030,205)),3,0,24⟩
/-- Rotation entry 308 in the panel certificates modulo 73. -/
def e73_308 : Entry := ⟨((275,-950,470),(-250,-530,-925),(-1030,-125,350)),3,0,26⟩
/-- Rotation entry 309 in the panel certificates modulo 73. -/
def e73_309 : Entry := ⟨((-755,-790,70),(730,-730,-365),(-310,205,-1030)),3,0,35⟩
/-- Rotation entry 310 in the panel certificates modulo 73. -/
def e73_310 : Entry := ⟨((35,-1070,230),(370,-205,-1010),(-1030,-110,-355)),3,0,38⟩
/-- Rotation entry 311 in the panel certificates modulo 73. -/
def e73_311 : Entry := ⟨((130,-595,910),(-1085,-130,70),(70,-910,-605)),3,0,51⟩
/-- Rotation entry 312 in the panel certificates modulo 73. -/
def e73_312 : Entry := ⟨((-130,70,1085),(910,605,70),(595,-910,130)),3,0,64⟩
/-- Rotation entry 313 in the panel certificates modulo 73. -/
def e73_313 : Entry := ⟨((595,-850,-350),(850,350,595),(-350,-595,850)),3,0,72⟩
/-- Rotation entry 314 in the panel certificates modulo 73. -/
def e73_314 : Entry := ⟨((-190,-845,-670),(755,-590,530),(-770,-370,685)),3,0,73⟩
/-- Rotation entry 315 in the panel certificates modulo 73. -/
def e73_315 : Entry := ⟨((-945,-420,360),(-228,945,504),(504,-360,903)),0,3,29⟩
/-- Rotation entry 316 in the panel certificates modulo 73. -/
def e73_316 : Entry := ⟨((540,-420,855),(663,-540,-684),(-684,-855,12)),0,3,34⟩
/-- Rotation entry 317 in the panel certificates modulo 73. -/
def e73_317 : Entry := ⟨((471,-540,-828),(972,420,279),(180,-855,660)),0,3,45⟩
/-- Rotation entry 318 in the panel certificates modulo 73. -/
def e73_318 : Entry := ⟨((153,-1080,96),(960,180,495),(504,-15,-972)),0,3,48⟩
/-- Rotation entry 319 in the panel certificates modulo 73. -/
def e73_319 : Entry := ⟨((-36,-945,-552),(177,540,-936),(1080,-120,135)),0,3,74⟩
/-- Rotation entry 320 in the panel certificates modulo 73. -/
def e73_320 : Entry := ⟨((360,-1008,-231),(945,420,-360),(-420,81,-1008)),0,6,29⟩
/-- Rotation entry 321 in the panel certificates modulo 73. -/
def e73_321 : Entry := ⟨((120,-945,-540),(1080,36,177),(-135,-552,936)),0,6,34⟩
/-- Rotation entry 322 in the panel certificates modulo 73. -/
def e73_322 : Entry := ⟨((845,-250,650),(650,650,-595),(250,-845,-650)),1,0,6⟩
/-- Rotation entry 323 in the panel certificates modulo 73. -/
def e73_323 : Entry := ⟨((670,355,790),(835,-530,-470),(-230,-890,595)),1,0,8⟩
/-- Rotation entry 324 in the panel certificates modulo 73. -/
def e73_324 : Entry := ⟨((-530,-470,835),(-890,595,-230),(355,790,670)),1,0,15⟩
/-- Rotation entry 325 in the panel certificates modulo 73. -/
def e73_325 : Entry := ⟨((-125,-350,1030),(-530,925,250),(-950,-470,-275)),1,0,24⟩
/-- Rotation entry 326 in the panel certificates modulo 73. -/
def e73_326 : Entry := ⟨((-355,-1030,110),(-230,-35,-1070),(1010,-370,-205)),1,0,26⟩
/-- Rotation entry 327 in the panel certificates modulo 73. -/
def e73_327 : Entry := ⟨((370,-1010,205),(-35,-230,-1070),(1030,355,-110)),1,0,35⟩
/-- Rotation entry 328 in the panel certificates modulo 73. -/
def e73_328 : Entry := ⟨((-685,-670,530),(-370,845,590),(770,-190,755)),1,0,45⟩
/-- Rotation entry 329 in the panel certificates modulo 73. -/
def e73_329 : Entry := ⟨((350,-925,470),(125,530,950),(-1030,-250,275)),1,0,54⟩
/-- Rotation entry 330 in the panel certificates modulo 73. -/
def e73_330 : Entry := ⟨((250,-275,1030),(530,950,125),(925,-470,-350)),1,0,64⟩
/-- Rotation entry 331 in the panel certificates modulo 73. -/
def e73_331 : Entry := ⟨((-530,-755,-590),(685,-770,370),(-670,-190,845)),1,0,72⟩
/-- Rotation entry 332 in the panel certificates modulo 73. -/
def e73_332 : Entry := ⟨((845,-670,-190),(590,530,755),(-370,-685,770)),1,0,73⟩
/-- Rotation entry 333 in the panel certificates modulo 73. -/
def e73_333 : Entry := ⟨((-850,-595,350),(-595,350,-850),(350,-850,-595)),1,0,74⟩
/-- Rotation entry 334 in the panel certificates modulo 73. -/
def e73_334 : Entry := ⟨((-660,-36,873),(855,-252,636),(-180,-1065,-180)),0,6,9⟩
/-- Rotation entry 335 in the panel certificates modulo 73. -/
def e73_335 : Entry := ⟨((495,-972,96),(960,504,153),(180,-15,-1080)),0,6,14⟩
/-- Rotation entry 336 in the panel certificates modulo 73. -/
def e73_336 : Entry := ⟨((120,-540,945),(-1080,-177,36),(-135,936,552)),0,6,38⟩
/-- Rotation entry 337 in the panel certificates modulo 73. -/
def e73_337 : Entry := ⟨((-1080,180,15),(180,1065,180),(-15,-180,1080)),0,0,9⟩
/-- Rotation entry 338 in the panel certificates modulo 73. -/
def e73_338 : Entry := ⟨((-1065,180,-180),(180,-15,-1080),(-180,-1080,-15)),0,0,14⟩
/-- Rotation entry 339 in the panel certificates modulo 73. -/
def e73_339 : Entry := ⟨((-945,-120,-540),(360,-945,-420),(-420,-540,855)),0,0,26⟩
/-- Rotation entry 340 in the panel certificates modulo 73. -/
def e73_340 : Entry := ⟨((-945,-360,-420),(-120,945,-540),(-540,420,855)),0,0,28⟩
/-- Rotation entry 341 in the panel certificates modulo 73. -/
def e73_341 : Entry := ⟨((-945,120,-540),(420,-540,-855),(-360,-945,420)),0,0,33⟩
/-- Rotation entry 342 in the panel certificates modulo 73. -/
def e73_342 : Entry := ⟨((-470,-350,925),(950,125,530),(275,-1030,-250)),1,0,62⟩
/-- Rotation entry 343 in the panel certificates modulo 73. -/
def e73_343 : Entry := ⟨((-360,504,903),(-945,228,-504),(-420,-945,360)),0,6,22⟩
/-- Rotation entry 344 in the panel certificates modulo 73. -/
def e73_344 : Entry := ⟨((146,-1022,365),(-730,-365,-730),(803,-146,-730)),3,1,0⟩
/-- Rotation entry 345 in the panel certificates modulo 73. -/
def e73_345 : Entry := ⟨((-1080,-180,-15),(-15,180,-1080),(-180,1065,180)),0,0,8⟩
/-- Rotation entry 346 in the panel certificates modulo 73. -/
def e73_346 : Entry := ⟨((-180,-960,-495),(-660,495,-720),(855,180,-660)),0,0,61⟩
/-- Rotation entry 347 in the panel certificates modulo 73. -/
def e73_347 : Entry := ⟨((925,-530,250),(470,950,275),(-350,-125,1030)),1,0,41⟩
/-- Rotation entry 348 in the panel certificates modulo 73. -/
def e73_348 : Entry := ⟨((790,-670,355),(470,835,530),(-595,-230,890)),3,0,6⟩
/-- Rotation entry 349 in the panel certificates modulo 73. -/
def e73_349 : Entry := ⟨((-890,-355,-530),(230,670,-835),(595,-790,-470)),3,0,29⟩
/-- Rotation entry 350 in the panel certificates modulo 73. -/
def e73_350 : Entry := ⟨((-1070,35,-230),(205,-370,-1010),(-110,-1030,355)),3,0,41⟩
/-- Rotation entry 351 in the panel certificates modulo 73. -/
def e73_351 : Entry := ⟨((-1030,-35,-370),(355,230,-1010),(110,-1070,-205)),3,0,45⟩
/-- Rotation entry 352 in the panel certificates modulo 73. -/
def e73_352 : Entry := ⟨((-190,-755,770),(670,530,685),(845,-590,-370)),3,0,62⟩
/-- Rotation entry 353 in the panel certificates modulo 73. -/
def e73_353 : Entry := ⟨((-849,-432,540),(-540,-120,-945),(-432,999,120)),0,1,22⟩
/-- Rotation entry 354 in the panel certificates modulo 73. -/
def e73_354 : Entry := ⟨((540,-855,420),(-663,-684,-540),(-684,-12,855)),0,1,29⟩
/-- Rotation entry 355 in the panel certificates modulo 73. -/
def e73_355 : Entry := ⟨((-945,-360,420),(228,504,945),(504,-903,360)),0,1,34⟩
/-- Rotation entry 356 in the panel certificates modulo 73. -/
def e73_356 : Entry := ⟨((-999,-432,-120),(-120,540,-945),(432,-849,-540)),0,1,38⟩
/-- Rotation entry 357 in the panel certificates modulo 73. -/
def e73_357 : Entry := ⟨((-441,-288,960),(-288,1041,180),(-960,-180,-495)),0,1,48⟩
/-- Rotation entry 358 in the panel certificates modulo 73. -/
def e73_358 : Entry := ⟨((-36,-1065,-252),(-873,180,-636),(660,180,-855)),0,3,51⟩
/-- Rotation entry 359 in the panel certificates modulo 73. -/
def e73_359 : Entry := ⟨((825,0,720),(720,0,-825),(0,-1095,0)),0,0,2⟩
/-- Rotation entry 360 in the panel certificates modulo 73. -/
def e73_360 : Entry := ⟨((-1080,15,-180),(-180,-180,1065),(15,-1080,-180)),0,0,5⟩
/-- Rotation entry 361 in the panel certificates modulo 73. -/
def e73_361 : Entry := ⟨((-540,-855,-420),(945,-420,-360),(-120,540,-945)),0,0,38⟩
/-- Rotation entry 362 in the panel certificates modulo 73. -/
def e73_362 : Entry := ⟨((-180,-960,495),(660,-495,-720),(855,180,660)),0,0,58⟩
/-- Rotation entry 363 in the panel certificates modulo 73. -/
def e73_363 : Entry := ⟨((-1080,-135,-120),(-120,1080,-135),(135,-120,-1080)),0,0,73⟩
/-- Rotation entry 364 in the panel certificates modulo 73. -/
def e73_364 : Entry := ⟨((-250,-1030,275),(925,-350,-470),(530,125,950)),1,0,49⟩
/-- Rotation entry 365 in the panel certificates modulo 73. -/
def e73_365 : Entry := ⟨((-125,-1030,-350),(530,250,-925),(-950,275,-470)),3,0,25⟩
/-- Rotation entry 366 in the panel certificates modulo 73. -/
def e73_366 : Entry := ⟨((130,-595,910),(70,-910,-605),(-1085,-130,70)),3,0,51⟩
/-- Rotation entry 367 in the panel certificates modulo 73. -/
def e73_367 : Entry := ⟨((-972,-96,-495),(-15,1080,-180),(-504,153,960)),0,1,6⟩
/-- Rotation entry 368 in the panel certificates modulo 73. -/
def e73_368 : Entry := ⟨((-660,-180,855),(-828,471,-540),(-279,-972,-420)),0,1,51⟩
/-- Rotation entry 369 in the panel certificates modulo 73. -/
def e73_369 : Entry := ⟨((-471,-828,-540),(-972,279,420),(180,-660,855)),0,1,66⟩
/-- Rotation entry 370 in the panel certificates modulo 73. -/
def e73_370 : Entry := ⟨((288,-180,1041),(-441,960,288),(960,495,-180)),0,3,49⟩
/-- Rotation entry 371 in the panel certificates modulo 73. -/
def e73_371 : Entry := ⟨((-792,-660,-369),(720,-495,-660),(-231,720,-792)),0,3,54⟩
/-- Rotation entry 372 in the panel certificates modulo 73. -/
def e73_372 : Entry := ⟨((-876,0,-657),(495,-720,-660),(-432,-825,576)),0,3,66⟩
/-- Rotation entry 373 in the panel certificates modulo 73. -/
def e73_373 : Entry := ⟨((120,-756,783),(1080,-15,-180),(-135,-792,-744)),0,6,6⟩
/-- Rotation entry 374 in the panel certificates modulo 73. -/
def e73_374 : Entry := ⟨((-420,-1008,-81),(-360,231,-1008),(945,-360,-420)),0,6,25⟩
/-- Rotation entry 375 in the panel certificates modulo 73. -/
def e73_375 : Entry := ⟨((-720,231,792),(-660,-792,-369),(495,-720,660)),0,6,49⟩
/-- Rotation entry 376 in the panel certificates modulo 73. -/
def e73_376 : Entry := ⟨((15,-756,-792),(-1080,120,-135),(-180,-783,744)),0,6,74⟩
/-- Rotation entry 377 in the panel certificates modulo 73. -/
def e73_377 : Entry := ⟨((-180,495,960),(660,-720,495),(-855,-660,180)),0,0,62⟩
/-- Rotation entry 378 in the panel certificates modulo 73. -/
def e73_378 : Entry := ⟨((-1030,110,-355),(370,205,-1010),(-35,-1070,-230)),1,0,29⟩
/-- Rotation entry 379 in the panel certificates modulo 73. -/
def e73_379 : Entry := ⟨((180,-660,-855),(495,-720,660),(-960,-495,180)),0,0,49⟩
/-- Rotation entry 380 in the panel certificates modulo 73. -/
def e73_380 : Entry := ⟨((-660,-855,-180),(-495,180,960),(-720,660,-495)),0,0,53⟩
/-- Rotation entry 381 in the panel certificates modulo 73. -/
def e73_381 : Entry := ⟨((790,-730,205),(755,730,-310),(-70,-365,-1030)),3,0,2⟩
/-- Rotation entry 382 in the panel certificates modulo 73. -/
def e73_382 : Entry := ⟨((730,-730,-365),(310,-205,1030),(-755,-790,70)),3,0,35⟩
/-- Rotation entry 383 in the panel certificates modulo 73. -/
def e73_383 : Entry := ⟨((730,-730,-365),(-205,310,-1030),(-790,-755,-70)),3,0,36⟩
/-- Rotation entry 384 in the panel certificates modulo 73. -/
def e73_384 : Entry := ⟨((-355,-890,530),(790,-595,-470),(670,230,835)),3,0,40⟩
/-- Rotation entry 385 in the panel certificates modulo 73. -/
def e73_385 : Entry := ⟨((-595,-350,-850),(350,850,-595),(850,-595,-350)),3,0,70⟩
/-- Rotation entry 386 in the panel certificates modulo 73. -/
def e73_386 : Entry := ⟨((-855,-540,-420),(-12,684,-855),(684,-663,-540)),0,1,19⟩
/-- Rotation entry 387 in the panel certificates modulo 73. -/
def e73_387 : Entry := ⟨((-153,96,1080),(960,-495,180),(-504,-972,15)),0,1,44⟩
/-- Rotation entry 388 in the panel certificates modulo 73. -/
def e73_388 : Entry := ⟨((-15,-1080,-180),(792,-135,744),(756,120,-783)),0,3,12⟩
/-- Rotation entry 389 in the panel certificates modulo 73. -/
def e73_389 : Entry := ⟨((-177,-1080,36),(-936,135,-552),(-540,120,945)),0,3,19⟩
/-- Rotation entry 390 in the panel certificates modulo 73. -/
def e73_390 : Entry := ⟨((-495,-720,660),(-876,0,-657),(432,-825,-576)),0,3,44⟩
/-- Rotation entry 391 in the panel certificates modulo 73. -/
def e73_391 : Entry := ⟨((540,-420,855),(-828,279,660),(-471,-972,-180)),0,4,34⟩
/-- Rotation entry 392 in the panel certificates modulo 73. -/
def e73_392 : Entry := ⟨((-972,-279,420),(180,660,855),(471,-828,540)),0,4,44⟩
/-- Rotation entry 393 in the panel certificates modulo 73. -/
def e73_393 : Entry := ⟨((-828,-471,540),(-279,972,420),(-660,180,-855)),0,4,54⟩
/-- Rotation entry 394 in the panel certificates modulo 73. -/
def e73_394 : Entry := ⟨((-660,-873,-36),(-855,636,252),(180,-180,1065)),0,6,12⟩
/-- Rotation entry 395 in the panel certificates modulo 73. -/
def e73_395 : Entry := ⟨((-720,-231,-792),(660,-792,-369),(-495,-720,660)),0,6,44⟩
/-- Rotation entry 396 in the panel certificates modulo 73. -/
def e73_396 : Entry := ⟨((-674,-418,-755),(365,730,-730),(-782,701,310)),3,4,19⟩
/-- Rotation entry 397 in the panel certificates modulo 73. -/
def e73_397 : Entry := ⟨((-855,420,-540),(-420,360,945),(-540,-945,120)),0,0,21⟩
/-- Rotation entry 398 in the panel certificates modulo 73. -/
def e73_398 : Entry := ⟨((-420,-540,-855),(945,120,-540),(-360,945,-420)),0,0,36⟩
/-- Rotation entry 399 in the panel certificates modulo 73. -/
def e73_399 : Entry := ⟨((355,-790,670),(-530,470,835),(890,595,230)),3,0,13⟩
/-- Rotation entry 400 in the panel certificates modulo 73. -/
def e73_400 : Entry := ⟨((-1030,310,-205),(70,755,790),(-365,-730,730)),3,0,19⟩
/-- Rotation entry 401 in the panel certificates modulo 73. -/
def e73_401 : Entry := ⟨((-495,-960,-180),(-972,504,-15),(-96,-153,1080)),0,1,43⟩
/-- Rotation entry 402 in the panel certificates modulo 73. -/
def e73_402 : Entry := ⟨((36,-1065,252),(660,-180,-855),(873,180,636)),0,3,43⟩
/-- Rotation entry 403 in the panel certificates modulo 73. -/
def e73_403 : Entry := ⟨((-828,-471,-540),(660,-180,-855),(-279,972,-420)),0,4,43⟩
/-- Rotation entry 404 in the panel certificates modulo 73. -/
def e73_404 : Entry := ⟨((0,-876,-657),(825,432,-576),(-720,495,-660)),0,6,43⟩
/-- Rotation entry 405 in the panel certificates modulo 73. -/
def e73_405 : Entry := ⟨((-1080,180,15),(-96,-495,-972),(-153,-960,504)),0,3,9⟩
/-- Rotation entry 406 in the panel certificates modulo 73. -/
def e73_406 : Entry := ⟨((-350,-850,595),(-595,-350,-850),(-850,595,350)),3,0,70⟩
/-- Rotation entry 407 in the panel certificates modulo 73. -/
def e73_407 : Entry := ⟨((-960,-180,-495),(180,855,-660),(495,-660,-720)),0,0,48⟩
/-- Rotation entry 408 in the panel certificates modulo 73. -/
def e73_408 : Entry := ⟨((-1080,135,120),(120,1080,-135),(-135,-120,-1080)),0,0,72⟩
/-- Rotation entry 409 in the panel certificates modulo 73. -/
def e73_409 : Entry := ⟨((432,-825,-576),(495,720,-660),(-876,0,-657)),0,3,44⟩
/-- Rotation entry 410 in the panel certificates modulo 73. -/
def e73_410 : Entry := ⟨((-576,657,660),(-825,0,-720),(-432,-876,495)),0,1,2⟩
/-- Rotation entry 411 in the panel certificates modulo 73. -/
def e73_411 : Entry := ⟨((660,-657,576),(720,0,-825),(495,876,432)),0,6,2⟩
/-- Rotation entry 412 in the panel certificates modulo 73. -/
def e73_412 : Entry := ⟨((730,-365,730),(146,1022,365),(-803,-146,730)),1,4,0⟩
/-- Rotation entry 413 in the panel certificates modulo 73. -/
def e73_413 : Entry := ⟨((-420,-540,-855),(360,-945,420),(-945,-120,540)),0,0,36⟩
/-- Rotation entry 414 in the panel certificates modulo 73. -/
def e73_414 : Entry := ⟨((-845,250,-650),(250,-845,-650),(-650,-650,595)),1,0,6⟩
/-- Rotation entry 415 in the panel certificates modulo 73. -/
def e73_415 : Entry := ⟨((590,-845,-370),(530,670,-685),(-755,-190,-770)),3,0,53⟩
/-- Rotation entry 416 in the panel certificates modulo 73. -/
def e73_416 : Entry := ⟨((-540,-420,-855),(471,-972,180),(-828,-279,660)),0,1,25⟩
/-- Rotation entry 417 in the panel certificates modulo 73. -/
def e73_417 : Entry := ⟨((36,-252,1065),(660,855,180),(-873,636,180)),0,1,53⟩
/-- Rotation entry 418 in the panel certificates modulo 73. -/
def e73_418 : Entry := ⟨((0,-1095,0),(-228,0,-1071),(-1071,0,228)),0,3,2⟩
/-- Rotation entry 419 in the panel certificates modulo 73. -/
def e73_419 : Entry := ⟨((-744,135,792),(180,1080,-15),(-783,120,-756)),0,3,13⟩
/-- Rotation entry 420 in the panel certificates modulo 73. -/
def e73_420 : Entry := ⟨((180,-15,1080),(744,-792,-135),(-783,-756,120)),0,4,13⟩
/-- Rotation entry 421 in the panel certificates modulo 73. -/
def e73_421 : Entry := ⟨((-180,-1080,15),(-960,153,-504),(-495,96,972)),0,6,13⟩
/-- Rotation entry 422 in the panel certificates modulo 73. -/
def e73_422 : Entry := ⟨((-855,-540,420),(180,471,972),(-660,828,-279)),0,6,41⟩
/-- Rotation entry 423 in the panel certificates modulo 73. -/
def e73_423 : Entry := ⟨((-547,-946,-70),(770,-490,605),(554,-253,-910)),1,1,13⟩
/-- Rotation entry 424 in the panel certificates modulo 73. -/
def e73_424 : Entry := ⟨((-945,360,-420),(120,945,540),(-540,-420,855)),0,0,35⟩
/-- Rotation entry 425 in the panel certificates modulo 73. -/
def e73_425 : Entry := ⟨((-595,230,890),(790,670,355),(470,-835,530)),1,0,12⟩
/-- Rotation entry 426 in the panel certificates modulo 73. -/
def e73_426 : Entry := ⟨((115,-770,-770),(770,605,-490),(-770,490,-605)),1,0,13⟩
/-- Rotation entry 427 in the panel certificates modulo 73. -/
def e73_427 : Entry := ⟨((-890,-530,355),(595,-470,790),(-230,835,670)),1,0,25⟩
/-- Rotation entry 428 in the panel certificates modulo 73. -/
def e73_428 : Entry := ⟨((-650,650,595),(845,250,650),(-250,-845,650)),3,0,12⟩
/-- Rotation entry 429 in the panel certificates modulo 73. -/
def e73_429 : Entry := ⟨((-252,-636,-855),(36,873,-660),(1065,-180,-180)),0,1,13⟩
/-- Rotation entry 430 in the panel certificates modulo 73. -/
def e73_430 : Entry := ⟨((-876,657,0),(0,0,1095),(-657,-876,0)),0,1,0⟩
/-- Rotation entry 431 in the panel certificates modulo 73. -/
def e73_431 : Entry := ⟨((-960,180,-495),(-441,288,960),(-288,-1041,180)),0,4,64⟩
/-- Rotation entry 432 in the panel certificates modulo 73. -/
def e73_432 : Entry := ⟨((180,-855,-660),(1065,252,-36),(-180,636,-873)),0,6,64⟩
/-- Rotation entry 433 in the panel certificates modulo 73. -/
def e73_433 : Entry := ⟨((-540,420,-855),(663,-540,-684),(-684,-855,12)),0,3,34⟩
/-- Rotation entry 434 in the panel certificates modulo 73. -/
def e73_434 : Entry := ⟨((-657,0,876),(660,720,495),(576,-825,432)),0,3,57⟩
/-- Rotation entry 435 in the panel certificates modulo 73. -/
def e73_435 : Entry := ⟨((369,-792,660),(-792,231,720),(-660,-720,-495)),0,4,57⟩
/-- Rotation entry 436 in the panel certificates modulo 73. -/
def e73_436 : Entry := ⟨((-15,-972,-504),(180,495,-960),(-1080,96,-153)),0,6,57⟩
/-- Rotation entry 437 in the panel certificates modulo 73. -/
def e73_437 : Entry := ⟨((-876,0,-657),(0,1095,0),(657,0,-876)),0,3,0⟩
/-- Rotation entry 438 in the panel certificates modulo 73. -/
def e73_438 : Entry := ⟨((120,-540,-945),(540,855,-420),(-945,420,-360)),0,0,24⟩
/-- Rotation entry 439 in the panel certificates modulo 73. -/
def e73_439 : Entry := ⟨((-540,-945,-120),(420,-360,945),(-855,420,540)),0,0,39⟩
/-- Rotation entry 440 in the panel certificates modulo 73. -/
def e73_440 : Entry := ⟨((-825,0,-720),(576,657,-660),(-432,876,495)),0,4,2⟩
/-- Rotation entry 441 in the panel certificates modulo 73. -/
def e73_441 : Entry := ⟨((-540,420,-855),(-828,279,660),(-471,-972,-180)),0,4,34⟩
/-- Rotation entry 442 in the panel certificates modulo 73. -/
def e73_442 : Entry := ⟨((194,-317,-1030),(-790,670,-355),(-733,-806,110)),3,4,6⟩
/-- Rotation entry 443 in the panel certificates modulo 73. -/
def e73_443 : Entry := ⟨((-205,-370,1010),(110,-1030,-355),(-1070,-35,-230)),1,0,22⟩
/-- Rotation entry 444 in the panel certificates modulo 73. -/
def e73_444 : Entry := ⟨((-70,-910,605),(1085,-130,-70),(-130,-595,-910)),1,0,43⟩
/-- Rotation entry 445 in the panel certificates modulo 73. -/
def e73_445 : Entry := ⟨((-530,-950,-125),(925,-470,-350),(250,-275,1030)),1,0,64⟩
/-- Rotation entry 446 in the panel certificates modulo 73. -/
def e73_446 : Entry := ⟨((-849,432,540),(540,-120,945),(-432,-999,120)),0,4,41⟩
/-- Rotation entry 447 in the panel certificates modulo 73. -/
def e73_447 : Entry := ⟨((355,-890,-530),(1034,338,125),(62,-541,950)),1,4,19⟩
/-- Rotation entry 448 in the panel certificates modulo 73. -/
def e73_448 : Entry := ⟨((-70,-365,-1030),(-179,1022,-350),(-1078,-146,125)),3,4,2⟩
/-- Rotation entry 449 in the panel certificates modulo 73. -/
def e73_449 : Entry := ⟨((-720,0,825),(825,0,720),(0,1095,0)),0,0,2⟩
/-- Rotation entry 450 in the panel certificates modulo 73. -/
def e73_450 : Entry := ⟨((-420,-360,945),(540,-945,-120),(-855,-420,-540)),0,0,42⟩
/-- Rotation entry 451 in the panel certificates modulo 73. -/
def e73_451 : Entry := ⟨((-960,495,-180),(495,720,-660),(-180,-660,-855)),0,0,44⟩
/-- Rotation entry 452 in the panel certificates modulo 73. -/
def e73_452 : Entry := ⟨((-530,470,835),(355,-790,670),(-890,-595,-230)),3,0,13⟩
/-- Rotation entry 453 in the panel certificates modulo 73. -/
def e73_453 : Entry := ⟨((-790,70,755),(-205,1030,-310),(-730,-365,-730)),3,0,30⟩
/-- Rotation entry 454 in the panel certificates modulo 73. -/
def e73_454 : Entry := ⟨((-1065,-180,180),(-252,636,-855),(-36,873,660)),0,4,15⟩
/-- Rotation entry 455 in the panel certificates modulo 73. -/
def e73_455 : Entry := ⟨((-250,-925,530),(838,166,685),(659,-562,-670)),1,4,30⟩
/-- Rotation entry 456 in the panel certificates modulo 73. -/
def e73_456 : Entry := ⟨((-660,-855,180),(720,-660,-495),(495,-180,960)),0,0,47⟩
/-- Rotation entry 457 in the panel certificates modulo 73. -/
def e73_457 : Entry := ⟨((-470,595,790),(835,-230,670),(-530,-890,355)),1,0,36⟩
/-- Rotation entry 458 in the panel certificates modulo 73. -/
def e73_458 : Entry := ⟨((-355,530,890),(-790,470,-595),(-670,-835,230)),1,0,42⟩
/-- Rotation entry 459 in the panel certificates modulo 73. -/
def e73_459 : Entry := ⟨((-790,-755,-70),(730,-730,-365),(205,-310,1030)),3,0,36⟩
/-- Rotation entry 460 in the panel certificates modulo 73. -/
def e73_460 : Entry := ⟨((470,-275,950),(-925,250,530),(-350,-1030,-125)),3,0,42⟩
/-- Rotation entry 461 in the panel certificates modulo 73. -/
def e73_461 : Entry := ⟨((-275,-1030,250),(-950,125,-530),(470,-350,-925)),3,0,57⟩
/-- Rotation entry 462 in the panel certificates modulo 73. -/
def e73_462 : Entry := ⟨((-96,-1080,153),(495,-180,-960),(-972,15,-504)),0,3,53⟩
/-- Rotation entry 463 in the panel certificates modulo 73. -/
def e73_463 : Entry := ⟨((179,-1078,-70),(350,125,-1030),(1022,146,365)),1,1,41⟩
/-- Rotation entry 464 in the panel certificates modulo 73. -/
def e73_464 : Entry := ⟨((-1078,-154,-115),(-29,778,-770),(-190,755,770)),1,1,57⟩
/-- Rotation entry 465 in the panel certificates modulo 73. -/
def e73_465 : Entry := ⟨((-910,70,605),(-461,-790,-602),(398,-755,686)),3,3,44⟩
/-- Rotation entry 466 in the panel certificates modulo 73. -/
def e73_466 : Entry := ⟨((-730,146,803),(-730,365,-730),(365,1022,146)),1,5,0⟩
/-- Rotation entry 467 in the panel certificates modulo 73. -/
def e73_467 : Entry := ⟨((730,146,803),(730,365,-730),(-365,1022,146)),4,5,0⟩
/-- Rotation entry 468 in the panel certificates modulo 73. -/
def e73_468 : Entry := ⟨((720,825,0),(0,0,-1095),(825,-720,0)),0,0,4⟩
/-- Rotation entry 469 in the panel certificates modulo 73. -/
def e73_469 : Entry := ⟨((-180,-180,1065),(-1080,15,-180),(-15,1080,180)),0,0,5⟩
/-- Rotation entry 470 in the panel certificates modulo 73. -/
def e73_470 : Entry := ⟨((180,180,1065),(1080,-15,-180),(-15,1080,-180)),0,0,6⟩
/-- Rotation entry 471 in the panel certificates modulo 73. -/
def e73_471 : Entry := ⟨((180,1065,180),(-1080,180,15),(15,180,-1080)),0,0,9⟩
/-- Rotation entry 472 in the panel certificates modulo 73. -/
def e73_472 : Entry := ⟨((-180,180,1065),(-1080,-15,-180),(15,1080,-180)),0,0,11⟩
/-- Rotation entry 473 in the panel certificates modulo 73. -/
def e73_473 : Entry := ⟨((180,-180,1065),(1080,15,-180),(15,1080,180)),0,0,12⟩
/-- Rotation entry 474 in the panel certificates modulo 73. -/
def e73_474 : Entry := ⟨((-1065,180,180),(-180,-1080,15),(180,-15,1080)),0,0,13⟩
/-- Rotation entry 475 in the panel certificates modulo 73. -/
def e73_475 : Entry := ⟨((180,1080,15),(180,-15,-1080),(1065,-180,180)),0,0,14⟩
/-- Rotation entry 476 in the panel certificates modulo 73. -/
def e73_476 : Entry := ⟨((-180,1080,15),(-180,-15,-1080),(-1065,-180,180)),0,0,15⟩
/-- Rotation entry 477 in the panel certificates modulo 73. -/
def e73_477 : Entry := ⟨((1065,180,180),(180,-1080,15),(-180,-15,1080)),0,0,16⟩
/-- Rotation entry 478 in the panel certificates modulo 73. -/
def e73_478 : Entry := ⟨((0,825,720),(1095,0,0),(0,720,-825)),0,0,17⟩
/-- Rotation entry 479 in the panel certificates modulo 73. -/
def e73_479 : Entry := ⟨((855,540,420),(-420,945,-360),(-540,120,945)),0,0,19⟩
/-- Rotation entry 480 in the panel certificates modulo 73. -/
def e73_480 : Entry := ⟨((420,360,945),(855,420,-540),(-540,945,-120)),0,0,20⟩
/-- Rotation entry 481 in the panel certificates modulo 73. -/
def e73_481 : Entry := ⟨((-420,360,945),(-855,420,-540),(540,945,-120)),0,0,21⟩
/-- Rotation entry 482 in the panel certificates modulo 73. -/
def e73_482 : Entry := ⟨((-855,540,420),(420,945,-360),(540,120,945)),0,0,22⟩
/-- Rotation entry 483 in the panel certificates modulo 73. -/
def e73_483 : Entry := ⟨((-360,945,420),(420,540,-855),(945,120,540)),0,0,26⟩
/-- Rotation entry 484 in the panel certificates modulo 73. -/
def e73_484 : Entry := ⟨((360,945,420),(-420,540,-855),(-945,120,540)),0,0,27⟩
/-- Rotation entry 485 in the panel certificates modulo 73. -/
def e73_485 : Entry := ⟨((-360,420,945),(-420,855,-540),(945,540,120)),0,0,32⟩
/-- Rotation entry 486 in the panel certificates modulo 73. -/
def e73_486 : Entry := ⟨((-120,945,540),(945,360,-420),(-540,420,-855)),0,0,34⟩
/-- Rotation entry 487 in the panel certificates modulo 73. -/
def e73_487 : Entry := ⟨((120,945,540),(-945,360,-420),(540,420,-855)),0,0,35⟩
/-- Rotation entry 488 in the panel certificates modulo 73. -/
def e73_488 : Entry := ⟨((495,960,180),(-720,495,-660),(660,-180,-855)),0,0,43⟩
/-- Rotation entry 489 in the panel certificates modulo 73. -/
def e73_489 : Entry := ⟨((495,720,-660),(-960,495,-180),(180,660,855)),0,0,44⟩
/-- Rotation entry 490 in the panel certificates modulo 73. -/
def e73_490 : Entry := ⟨((-180,855,-660),(960,-180,-495),(495,660,720)),0,0,45⟩
/-- Rotation entry 491 in the panel certificates modulo 73. -/
def e73_491 : Entry := ⟨((720,660,495),(660,-855,180),(495,180,-960)),0,0,46⟩
/-- Rotation entry 492 in the panel certificates modulo 73. -/
def e73_492 : Entry := ⟨((-720,660,495),(-660,-855,180),(-495,180,-960)),0,0,47⟩
/-- Rotation entry 493 in the panel certificates modulo 73. -/
def e73_493 : Entry := ⟨((180,855,-660),(-960,-180,-495),(-495,660,720)),0,0,48⟩
/-- Rotation entry 494 in the panel certificates modulo 73. -/
def e73_494 : Entry := ⟨((-495,960,-180),(660,180,-855),(720,495,660)),0,0,51⟩
/-- Rotation entry 495 in the panel certificates modulo 73. -/
def e73_495 : Entry := ⟨((495,180,960),(660,-855,-180),(720,660,-495)),0,0,52⟩
/-- Rotation entry 496 in the panel certificates modulo 73. -/
def e73_496 : Entry := ⟨((-495,180,960),(-660,-855,-180),(-720,660,-495)),0,0,53⟩
/-- Rotation entry 497 in the panel certificates modulo 73. -/
def e73_497 : Entry := ⟨((495,960,-180),(-660,180,-855),(720,-495,-660)),0,0,54⟩
/-- Rotation entry 498 in the panel certificates modulo 73. -/
def e73_498 : Entry := ⟨((-855,660,-180),(660,720,-495),(180,495,960)),0,0,55⟩
/-- Rotation entry 499 in the panel certificates modulo 73. -/
def e73_499 : Entry := ⟨((855,-180,660),(180,-960,-495),(660,495,-720)),0,0,56⟩
/-- Rotation entry 500 in the panel certificates modulo 73. -/
def e73_500 : Entry := ⟨((-180,-495,960),(-660,-720,-495),(-855,660,180)),0,0,57⟩
/-- Rotation entry 501 in the panel certificates modulo 73. -/
def e73_501 : Entry := ⟨((180,-495,960),(660,-720,-495),(855,660,180)),0,0,60⟩
/-- Rotation entry 502 in the panel certificates modulo 73. -/
def e73_502 : Entry := ⟨((855,660,-180),(-660,720,-495),(-180,495,960)),0,0,62⟩
/-- Rotation entry 503 in the panel certificates modulo 73. -/
def e73_503 : Entry := ⟨((495,720,660),(960,-495,-180),(-180,-660,855)),0,0,63⟩
/-- Rotation entry 504 in the panel certificates modulo 73. -/
def e73_504 : Entry := ⟨((-180,855,660),(495,660,-720),(-960,180,-495)),0,0,64⟩
/-- Rotation entry 505 in the panel certificates modulo 73. -/
def e73_505 : Entry := ⟨((180,855,660),(-495,660,-720),(960,180,-495)),0,0,65⟩
/-- Rotation entry 506 in the panel certificates modulo 73. -/
def e73_506 : Entry := ⟨((-495,720,660),(-960,-495,-180),(180,-660,855)),0,0,66⟩
/-- Rotation entry 507 in the panel certificates modulo 73. -/
def e73_507 : Entry := ⟨((120,-135,1080),(-135,-1080,-120),(-1080,120,135)),0,0,67⟩
/-- Rotation entry 508 in the panel certificates modulo 73. -/
def e73_508 : Entry := ⟨((120,1080,135),(135,120,-1080),(-1080,135,-120)),0,0,68⟩
/-- Rotation entry 509 in the panel certificates modulo 73. -/
def e73_509 : Entry := ⟨((-120,1080,135),(-135,120,-1080),(1080,135,-120)),0,0,69⟩
/-- Rotation entry 510 in the panel certificates modulo 73. -/
def e73_510 : Entry := ⟨((-120,-135,1080),(135,-1080,-120),(1080,120,135)),0,0,70⟩
/-- Rotation entry 511 in the panel certificates modulo 73. -/
def e73_511 : Entry := ⟨((120,135,1080),(135,-1080,120),(1080,120,-135)),0,0,71⟩
/-- Rotation entry 512 in the panel certificates modulo 73. -/
def e73_512 : Entry := ⟨((120,1080,-135),(-1080,135,120),(135,120,1080)),0,0,72⟩
/-- Rotation entry 513 in the panel certificates modulo 73. -/
def e73_513 : Entry := ⟨((-120,1080,-135),(1080,135,120),(-135,120,1080)),0,0,73⟩
/-- Rotation entry 514 in the panel certificates modulo 73. -/
def e73_514 : Entry := ⟨((-120,135,1080),(-135,-1080,120),(-1080,120,-135)),0,0,74⟩
/-- Rotation entry 515 in the panel certificates modulo 73. -/
def e73_515 : Entry := ⟨((-755,310,730),(70,1030,-365),(790,205,730)),1,0,1⟩
/-- Rotation entry 516 in the panel certificates modulo 73. -/
def e73_516 : Entry := ⟨((-490,770,605),(605,770,-490),(770,-115,770)),1,0,7⟩
/-- Rotation entry 517 in the panel certificates modulo 73. -/
def e73_517 : Entry := ⟨((790,355,670),(595,-890,-230),(-470,-530,835)),1,0,10⟩
/-- Rotation entry 518 in the panel certificates modulo 73. -/
def e73_518 : Entry := ⟨((530,-355,890),(470,-790,-595),(835,670,-230)),1,0,23⟩
/-- Rotation entry 519 in the panel certificates modulo 73. -/
def e73_519 : Entry := ⟨((-125,-350,1030),(-950,-470,-275),(-530,925,250)),1,0,24⟩
/-- Rotation entry 520 in the panel certificates modulo 73. -/
def e73_520 : Entry := ⟨((-755,790,70),(-310,-205,-1030),(730,730,-365)),1,0,28⟩
/-- Rotation entry 521 in the panel certificates modulo 73. -/
def e73_521 : Entry := ⟨((275,470,950),(250,925,-530),(1030,-350,-125)),1,0,30⟩
/-- Rotation entry 522 in the panel certificates modulo 73. -/
def e73_522 : Entry := ⟨((730,-365,730),(-310,-1030,-205),(-755,70,790)),1,0,31⟩
/-- Rotation entry 523 in the panel certificates modulo 73. -/
def e73_523 : Entry := ⟨((275,950,470),(-1030,125,350),(-250,530,-925)),1,0,33⟩
/-- Rotation entry 524 in the panel certificates modulo 73. -/
def e73_524 : Entry := ⟨((-790,-70,755),(-205,-1030,-310),(730,-365,730)),1,0,37⟩
/-- Rotation entry 525 in the panel certificates modulo 73. -/
def e73_525 : Entry := ⟨((595,790,-470),(-890,355,-530),(-230,670,835)),1,0,38⟩
/-- Rotation entry 526 in the panel certificates modulo 73. -/
def e73_526 : Entry := ⟨((-205,110,1070),(-1010,355,-230),(370,1030,-35)),1,0,50⟩
/-- Rotation entry 527 in the panel certificates modulo 73. -/
def e73_527 : Entry := ⟨((-35,1030,370),(-230,355,-1010),(-1070,-110,205)),1,0,58⟩
/-- Rotation entry 528 in the panel certificates modulo 73. -/
def e73_528 : Entry := ⟨((-605,910,70),(910,595,130),(-70,-130,1085)),1,0,61⟩
/-- Rotation entry 529 in the panel certificates modulo 73. -/
def e73_529 : Entry := ⟨((-205,790,730),(-310,-755,730),(-1030,70,-365)),4,0,1⟩
/-- Rotation entry 530 in the panel certificates modulo 73. -/
def e73_530 : Entry := ⟨((-790,355,670),(-595,-890,-230),(470,-530,835)),4,0,7⟩
/-- Rotation entry 531 in the panel certificates modulo 73. -/
def e73_531 : Entry := ⟨((250,650,845),(650,595,-650),(-845,650,-250)),4,0,8⟩
/-- Rotation entry 532 in the panel certificates modulo 73. -/
def e73_532 : Entry := ⟨((490,770,605),(-605,770,-490),(-770,-115,770)),4,0,10⟩
/-- Rotation entry 533 in the panel certificates modulo 73. -/
def e73_533 : Entry := ⟨((-275,470,950),(-250,925,-530),(-1030,-350,-125)),4,0,23⟩
/-- Rotation entry 534 in the panel certificates modulo 73. -/
def e73_534 : Entry := ⟨((755,790,70),(310,-205,-1030),(-730,730,-365)),4,0,25⟩
/-- Rotation entry 535 in the panel certificates modulo 73. -/
def e73_535 : Entry := ⟨((125,-350,1030),(950,-470,-275),(530,925,250)),4,0,29⟩
/-- Rotation entry 536 in the panel certificates modulo 73. -/
def e73_536 : Entry := ⟨((-530,-355,890),(-470,-790,-595),(-835,670,-230)),4,0,30⟩
/-- Rotation entry 537 in the panel certificates modulo 73. -/
def e73_537 : Entry := ⟨((-595,790,-470),(890,355,-530),(230,670,835)),4,0,31⟩
/-- Rotation entry 538 in the panel certificates modulo 73. -/
def e73_538 : Entry := ⟨((-355,-110,1030),(-1010,-205,-370),(-230,1070,35)),4,0,37⟩
/-- Rotation entry 539 in the panel certificates modulo 73. -/
def e73_539 : Entry := ⟨((-730,-365,730),(310,-1030,-205),(755,70,790)),4,0,38⟩
/-- Rotation entry 540 in the panel certificates modulo 73. -/
def e73_540 : Entry := ⟨((-1070,230,35),(205,1010,-370),(110,355,1030)),4,0,42⟩
/-- Rotation entry 541 in the panel certificates modulo 73. -/
def e73_541 : Entry := ⟨((355,1010,230),(110,205,-1070),(1030,-370,35)),4,0,49⟩
/-- Rotation entry 542 in the panel certificates modulo 73. -/
def e73_542 : Entry := ⟨((-130,595,910),(-1085,-130,-70),(-70,910,-605)),4,0,50⟩
/-- Rotation entry 543 in the panel certificates modulo 73. -/
def e73_543 : Entry := ⟨((35,1030,370),(230,355,-1010),(1070,-110,205)),4,0,59⟩
/-- Rotation entry 544 in the panel certificates modulo 73. -/
def e73_544 : Entry := ⟨((275,250,1030),(950,-530,-125),(470,925,-350)),4,0,61⟩
/-- Rotation entry 545 in the panel certificates modulo 73. -/
def e73_545 : Entry := ⟨((-945,360,420),(-360,231,-1008),(420,1008,81)),0,6,25⟩
/-- Rotation entry 546 in the panel certificates modulo 73. -/
def e73_546 : Entry := ⟨((-420,540,855),(-855,-684,12),(-540,663,-684)),0,6,33⟩
/-- Rotation entry 547 in the panel certificates modulo 73. -/
def e73_547 : Entry := ⟨((420,540,855),(855,-684,12),(540,663,-684)),0,6,36⟩
/-- Rotation entry 548 in the panel certificates modulo 73. -/
def e73_548 : Entry := ⟨((855,180,660),(540,471,-828),(-420,972,279)),0,6,58⟩
/-- Rotation entry 549 in the panel certificates modulo 73. -/
def e73_549 : Entry := ⟨((-855,180,660),(-540,471,-828),(420,972,279)),0,6,59⟩
/-- Rotation entry 550 in the panel certificates modulo 73. -/
def e73_550 : Entry := ⟨((420,855,540),(-945,540,-120),(-360,-420,945)),0,0,23⟩
/-- Rotation entry 551 in the panel certificates modulo 73. -/
def e73_551 : Entry := ⟨((-420,855,540),(945,540,-120),(360,-420,945)),0,0,30⟩
/-- Rotation entry 552 in the panel certificates modulo 73. -/
def e73_552 : Entry := ⟨((-120,-540,945),(540,-855,-420),(-945,-420,-360)),0,0,31⟩
/-- Rotation entry 553 in the panel certificates modulo 73. -/
def e73_553 : Entry := ⟨((-120,945,540),(945,360,-420),(540,-420,855)),0,0,34⟩
/-- Rotation entry 554 in the panel certificates modulo 73. -/
def e73_554 : Entry := ⟨((120,945,540),(-945,360,-420),(-540,-420,855)),0,0,35⟩
/-- Rotation entry 555 in the panel certificates modulo 73. -/
def e73_555 : Entry := ⟨((120,-540,945),(-540,-855,-420),(945,-420,-360)),0,0,38⟩
/-- Rotation entry 556 in the panel certificates modulo 73. -/
def e73_556 : Entry := ⟨((855,-540,420),(-420,-945,-360),(540,120,-945)),0,0,40⟩
/-- Rotation entry 557 in the panel certificates modulo 73. -/
def e73_557 : Entry := ⟨((595,-470,790),(-890,-530,355),(230,-835,-670)),1,0,25⟩
/-- Rotation entry 558 in the panel certificates modulo 73. -/
def e73_558 : Entry := ⟨((310,205,1030),(730,730,-365),(-755,790,70)),1,0,28⟩
/-- Rotation entry 559 in the panel certificates modulo 73. -/
def e73_559 : Entry := ⟨((-130,-70,1085),(-595,-910,-130),(-910,605,-70)),1,0,48⟩
/-- Rotation entry 560 in the panel certificates modulo 73. -/
def e73_560 : Entry := ⟨((350,-925,470),(-1030,-250,275),(125,530,950)),1,0,54⟩
/-- Rotation entry 561 in the panel certificates modulo 73. -/
def e73_561 : Entry := ⟨((-190,-670,845),(770,-685,-370),(-755,-530,-590)),1,0,71⟩
/-- Rotation entry 562 in the panel certificates modulo 73. -/
def e73_562 : Entry := ⟨((685,-770,370),(-530,-755,-590),(670,190,-845)),1,0,72⟩
/-- Rotation entry 563 in the panel certificates modulo 73. -/
def e73_563 : Entry := ⟨((590,530,755),(845,-670,-190),(370,685,-770)),1,0,73⟩
/-- Rotation entry 564 in the panel certificates modulo 73. -/
def e73_564 : Entry := ⟨((825,-720,0),(-576,-660,-657),(-432,-495,876)),0,3,4⟩
/-- Rotation entry 565 in the panel certificates modulo 73. -/
def e73_565 : Entry := ⟨((783,-120,756),(180,1080,-15),(744,-135,-792)),0,3,13⟩
/-- Rotation entry 566 in the panel certificates modulo 73. -/
def e73_566 : Entry := ⟨((-36,660,873),(-1065,180,-180),(252,855,-636)),0,3,14⟩
/-- Rotation entry 567 in the panel certificates modulo 73. -/
def e73_567 : Entry := ⟨((945,-120,540),(552,135,-936),(36,1080,177)),0,3,33⟩
/-- Rotation entry 568 in the panel certificates modulo 73. -/
def e73_568 : Entry := ⟨((-660,-180,855),(36,1065,252),(873,-180,636)),0,3,51⟩
/-- Rotation entry 569 in the panel certificates modulo 73. -/
def e73_569 : Entry := ⟨((660,-495,720),(369,-660,-792),(792,720,-231)),0,3,61⟩
/-- Rotation entry 570 in the panel certificates modulo 73. -/
def e73_570 : Entry := ⟨((-657,0,876),(-660,720,-495),(576,825,432)),0,3,62⟩
/-- Rotation entry 571 in the panel certificates modulo 73. -/
def e73_571 : Entry := ⟨((-135,-120,1080),(-552,945,36),(-936,-540,-177)),0,3,68⟩
/-- Rotation entry 572 in the panel certificates modulo 73. -/
def e73_572 : Entry := ⟨((910,130,595),(-419,910,442),(442,595,-806)),1,3,55⟩
/-- Rotation entry 573 in the panel certificates modulo 73. -/
def e73_573 : Entry := ⟨((323,-790,686),(350,-595,-850),(986,470,77)),1,3,69⟩
/-- Rotation entry 574 in the panel certificates modulo 73. -/
def e73_574 : Entry := ⟨((120,1080,-135),(1080,-135,-120),(135,120,1080)),0,0,72⟩
/-- Rotation entry 575 in the panel certificates modulo 73. -/
def e73_575 : Entry := ⟨((-250,650,845),(-650,595,-650),(845,650,-250)),1,0,9⟩
/-- Rotation entry 576 in the panel certificates modulo 73. -/
def e73_576 : Entry := ⟨((-770,370,685),(190,-845,670),(755,590,530)),1,0,68⟩
/-- Rotation entry 577 in the panel certificates modulo 73. -/
def e73_577 : Entry := ⟨((590,530,755),(370,685,-770),(845,-670,-190)),1,0,73⟩
/-- Rotation entry 578 in the panel certificates modulo 73. -/
def e73_578 : Entry := ⟨((910,130,595),(442,595,-806),(-419,910,442)),1,3,55⟩
/-- Rotation entry 579 in the panel certificates modulo 73. -/
def e73_579 : Entry := ⟨((-180,855,660),(960,-180,495),(-495,-660,720)),0,0,64⟩
/-- Rotation entry 580 in the panel certificates modulo 73. -/
def e73_580 : Entry := ⟨((180,855,660),(-960,-180,495),(495,-660,720)),0,0,65⟩
/-- Rotation entry 581 in the panel certificates modulo 73. -/
def e73_581 : Entry := ⟨((595,-470,790),(-230,835,670),(890,530,-355)),1,0,25⟩
/-- Rotation entry 582 in the panel certificates modulo 73. -/
def e73_582 : Entry := ⟨((790,-755,70),(-205,-310,-1030),(-730,-730,365)),1,0,27⟩
/-- Rotation entry 583 in the panel certificates modulo 73. -/
def e73_583 : Entry := ⟨((-1041,-180,288),(-180,-495,-960),(288,-960,441)),0,3,55⟩
/-- Rotation entry 584 in the panel certificates modulo 73. -/
def e73_584 : Entry := ⟨((-720,825,0),(0,0,-1095),(-825,-720,0)),0,0,1⟩
/-- Rotation entry 585 in the panel certificates modulo 73. -/
def e73_585 : Entry := ⟨((-180,1065,180),(1080,180,15),(-15,180,-1080)),0,0,8⟩
/-- Rotation entry 586 in the panel certificates modulo 73. -/
def e73_586 : Entry := ⟨((360,420,945),(420,855,-540),(-945,540,120)),0,0,37⟩
/-- Rotation entry 587 in the panel certificates modulo 73. -/
def e73_587 : Entry := ⟨((-495,720,-660),(960,495,-180),(-180,660,855)),0,0,49⟩
/-- Rotation entry 588 in the panel certificates modulo 73. -/
def e73_588 : Entry := ⟨((-495,960,180),(720,495,-660),(-660,-180,-855)),0,0,50⟩
/-- Rotation entry 589 in the panel certificates modulo 73. -/
def e73_589 : Entry := ⟨((-495,960,-180),(660,180,-855),(-720,-495,-660)),0,0,51⟩
/-- Rotation entry 590 in the panel certificates modulo 73. -/
def e73_590 : Entry := ⟨((495,960,-180),(-660,180,-855),(-720,495,660)),0,0,54⟩
/-- Rotation entry 591 in the panel certificates modulo 73. -/
def e73_591 : Entry := ⟨((-855,-180,660),(-180,-960,-495),(-660,495,-720)),0,0,61⟩
/-- Rotation entry 592 in the panel certificates modulo 73. -/
def e73_592 : Entry := ⟨((205,790,730),(310,-755,730),(1030,70,-365)),1,0,4⟩
/-- Rotation entry 593 in the panel certificates modulo 73. -/
def e73_593 : Entry := ⟨((355,-110,1030),(1010,-205,-370),(230,1070,35)),1,0,32⟩
/-- Rotation entry 594 in the panel certificates modulo 73. -/
def e73_594 : Entry := ⟨((1070,230,35),(-205,1010,-370),(-110,355,1030)),1,0,39⟩
/-- Rotation entry 595 in the panel certificates modulo 73. -/
def e73_595 : Entry := ⟨((130,595,910),(1085,-130,-70),(70,910,-605)),1,0,43⟩
/-- Rotation entry 596 in the panel certificates modulo 73. -/
def e73_596 : Entry := ⟨((-355,1010,230),(-110,205,-1070),(-1030,-370,35)),1,0,44⟩
/-- Rotation entry 597 in the panel certificates modulo 73. -/
def e73_597 : Entry := ⟨((-275,250,1030),(-950,-530,-125),(-470,925,-350)),1,0,56⟩
/-- Rotation entry 598 in the panel certificates modulo 73. -/
def e73_598 : Entry := ⟨((755,310,730),(-70,1030,-365),(-790,205,730)),4,0,4⟩
/-- Rotation entry 599 in the panel certificates modulo 73. -/
def e73_599 : Entry := ⟨((790,-70,755),(205,-1030,-310),(-730,-365,730)),4,0,32⟩
/-- Rotation entry 600 in the panel certificates modulo 73. -/
def e73_600 : Entry := ⟨((-275,950,470),(1030,125,350),(250,530,-925)),4,0,36⟩
/-- Rotation entry 601 in the panel certificates modulo 73. -/
def e73_601 : Entry := ⟨((205,110,1070),(1010,355,-230),(-370,1030,-35)),4,0,43⟩
/-- Rotation entry 602 in the panel certificates modulo 73. -/
def e73_602 : Entry := ⟨((605,910,70),(-910,595,130),(70,-130,1085)),4,0,56⟩
/-- Rotation entry 603 in the panel certificates modulo 73. -/
def e73_603 : Entry := ⟨((945,360,420),(360,231,-1008),(-420,1008,81)),0,6,28⟩
/-- Rotation entry 604 in the panel certificates modulo 73. -/
def e73_604 : Entry := ⟨((-855,-540,420),(420,-945,-360),(-540,120,-945)),0,0,41⟩
/-- Rotation entry 605 in the panel certificates modulo 73. -/
def e73_605 : Entry := ⟨((-120,1080,-135),(-1080,-135,-120),(-135,120,1080)),0,0,73⟩
/-- Rotation entry 606 in the panel certificates modulo 73. -/
def e73_606 : Entry := ⟨((-310,205,1030),(-730,730,-365),(755,790,70)),4,0,25⟩
/-- Rotation entry 607 in the panel certificates modulo 73. -/
def e73_607 : Entry := ⟨((-595,-470,790),(890,-530,355),(-230,-835,-670)),4,0,28⟩
/-- Rotation entry 608 in the panel certificates modulo 73. -/
def e73_608 : Entry := ⟨((130,-70,1085),(595,-910,-130),(910,605,-70)),4,0,45⟩
/-- Rotation entry 609 in the panel certificates modulo 73. -/
def e73_609 : Entry := ⟨((-350,-925,470),(1030,-250,275),(-125,530,950)),4,0,51⟩
/-- Rotation entry 610 in the panel certificates modulo 73. -/
def e73_610 : Entry := ⟨((770,370,685),(-190,-845,670),(-755,590,530)),4,0,69⟩
/-- Rotation entry 611 in the panel certificates modulo 73. -/
def e73_611 : Entry := ⟨((-590,530,755),(-845,-670,-190),(-370,685,-770)),4,0,72⟩
/-- Rotation entry 612 in the panel certificates modulo 73. -/
def e73_612 : Entry := ⟨((-825,-720,0),(576,-660,-657),(432,-495,876)),0,2,1⟩
/-- Rotation entry 613 in the panel certificates modulo 73. -/
def e73_613 : Entry := ⟨((36,660,873),(1065,180,-180),(-252,855,-636)),0,2,15⟩
/-- Rotation entry 614 in the panel certificates modulo 73. -/
def e73_614 : Entry := ⟨((660,-180,855),(-36,1065,252),(-873,-180,636)),0,2,54⟩
/-- Rotation entry 615 in the panel certificates modulo 73. -/
def e73_615 : Entry := ⟨((657,0,876),(660,720,-495),(-576,825,432)),0,2,55⟩
/-- Rotation entry 616 in the panel certificates modulo 73. -/
def e73_616 : Entry := ⟨((-660,-495,720),(-369,-660,-792),(-792,720,-231)),0,2,56⟩
/-- Rotation entry 617 in the panel certificates modulo 73. -/
def e73_617 : Entry := ⟨((-910,130,595),(419,910,442),(-442,595,-806)),4,2,62⟩
/-- Rotation entry 618 in the panel certificates modulo 73. -/
def e73_618 : Entry := ⟨((-590,530,755),(-370,685,-770),(-845,-670,-190)),4,0,72⟩
/-- Rotation entry 619 in the panel certificates modulo 73. -/
def e73_619 : Entry := ⟨((-685,-770,370),(530,-755,-590),(-670,190,-845)),4,0,73⟩
/-- Rotation entry 620 in the panel certificates modulo 73. -/
def e73_620 : Entry := ⟨((135,-120,1080),(552,945,36),(936,-540,-177)),0,2,69⟩
/-- Rotation entry 621 in the panel certificates modulo 73. -/
def e73_621 : Entry := ⟨((-910,130,595),(-442,595,-806),(419,910,442)),4,2,62⟩
/-- Rotation entry 622 in the panel certificates modulo 73. -/
def e73_622 : Entry := ⟨((-790,-755,70),(205,-310,-1030),(730,-730,365)),4,0,26⟩
/-- Rotation entry 623 in the panel certificates modulo 73. -/
def e73_623 : Entry := ⟨((-595,-470,790),(230,835,670),(-890,530,-355)),4,0,28⟩
/-- Rotation entry 624 in the panel certificates modulo 73. -/
def e73_624 : Entry := ⟨((1041,-180,288),(180,-495,-960),(-288,-960,441)),0,2,62⟩
/-- Rotation entry 625 in the panel certificates modulo 73. -/
def e73_625 : Entry := ⟨((-120,-1080,-135),(756,15,-792),(783,-180,744)),0,2,68⟩
/-- Rotation entry 626 in the panel certificates modulo 73. -/
def e73_626 : Entry := ⟨((190,-670,845),(-770,-685,-370),(755,-530,-590)),4,0,74⟩
/-- Rotation entry 627 in the panel certificates modulo 73. -/
def e73_627 : Entry := ⟨((-783,-120,756),(-180,1080,-15),(-744,-135,-792)),0,2,16⟩
/-- Rotation entry 628 in the panel certificates modulo 73. -/
def e73_628 : Entry := ⟨((-945,-120,540),(-552,135,-936),(-36,1080,177)),0,2,36⟩
/-- Rotation entry 629 in the panel certificates modulo 73. -/
def e73_629 : Entry := ⟨((-323,-790,686),(-350,-595,-850),(-986,470,77)),4,2,68⟩
/-- Rotation entry 630 in the panel certificates modulo 73. -/
def e73_630 : Entry := ⟨((730,730,365),(-365,-146,1022),(730,-803,146)),2,5,0⟩
/-- Rotation entry 631 in the panel certificates modulo 73. -/
def e73_631 : Entry := ⟨((803,-146,-730),(-730,-365,-730),(146,-1022,365)),3,1,0⟩
/-- Rotation entry 632 in the panel certificates modulo 73. -/
def e73_632 : Entry := ⟨((803,-146,730),(146,-1022,-365),(730,365,-730)),4,1,0⟩
/-- Rotation entry 633 in the panel certificates modulo 73. -/
def e73_633 : Entry := ⟨((420,945,-360),(540,120,945),(855,-540,-420)),0,0,22⟩
/-- Rotation entry 634 in the panel certificates modulo 73. -/
def e73_634 : Entry := ⟨((540,855,-420),(120,-540,-945),(945,-420,360)),0,0,24⟩
/-- Rotation entry 635 in the panel certificates modulo 73. -/
def e73_635 : Entry := ⟨((540,-420,-855),(-945,-360,-420),(-120,945,-540)),0,0,28⟩
/-- Rotation entry 636 in the panel certificates modulo 73. -/
def e73_636 : Entry := ⟨((945,540,-120),(-420,855,540),(-360,420,-945)),0,0,30⟩
/-- Rotation entry 637 in the panel certificates modulo 73. -/
def e73_637 : Entry := ⟨((945,360,-420),(-120,945,540),(-540,420,-855)),0,0,34⟩
/-- Rotation entry 638 in the panel certificates modulo 73. -/
def e73_638 : Entry := ⟨((420,855,-540),(360,420,945),(945,-540,-120)),0,0,37⟩
/-- Rotation entry 639 in the panel certificates modulo 73. -/
def e73_639 : Entry := ⟨((720,-660,-495),(-660,-855,180),(-495,180,-960)),0,0,47⟩
/-- Rotation entry 640 in the panel certificates modulo 73. -/
def e73_640 : Entry := ⟨((720,495,-660),(-495,960,180),(660,180,855)),0,0,50⟩
/-- Rotation entry 641 in the panel certificates modulo 73. -/
def e73_641 : Entry := ⟨((660,180,-855),(-495,960,-180),(-720,-495,-660)),0,0,51⟩
/-- Rotation entry 642 in the panel certificates modulo 73. -/
def e73_642 : Entry := ⟨((660,720,-495),(-855,660,-180),(-180,-495,-960)),0,0,55⟩
/-- Rotation entry 643 in the panel certificates modulo 73. -/
def e73_643 : Entry := ⟨((660,-495,-720),(-180,-960,495),(-855,-180,-660)),0,0,58⟩
/-- Rotation entry 644 in the panel certificates modulo 73. -/
def e73_644 : Entry := ⟨((495,660,-720),(-180,855,660),(960,-180,495)),0,0,64⟩
/-- Rotation entry 645 in the panel certificates modulo 73. -/
def e73_645 : Entry := ⟨((135,120,-1080),(120,1080,135),(1080,-135,120)),0,0,68⟩
/-- Rotation entry 646 in the panel certificates modulo 73. -/
def e73_646 : Entry := ⟨((835,470,-530),(-230,-595,-890),(670,-790,355)),3,0,5⟩
/-- Rotation entry 647 in the panel certificates modulo 73. -/
def e73_647 : Entry := ⟨((845,-650,-250),(-650,-595,-650),(-250,-650,845)),3,0,7⟩
/-- Rotation entry 648 in the panel certificates modulo 73. -/
def e73_648 : Entry := ⟨((605,-770,-490),(-490,-770,605),(770,115,770)),3,0,9⟩
/-- Rotation entry 649 in the panel certificates modulo 73. -/
def e73_649 : Entry := ⟨((670,-355,790),(-230,890,595),(835,530,-470)),3,0,10⟩
/-- Rotation entry 650 in the panel certificates modulo 73. -/
def e73_650 : Entry := ⟨((845,250,650),(-650,650,595),(250,845,-650)),3,0,12⟩
/-- Rotation entry 651 in the panel certificates modulo 73. -/
def e73_651 : Entry := ⟨((650,250,845),(-595,-650,650),(650,-845,-250)),3,0,14⟩
/-- Rotation entry 652 in the panel certificates modulo 73. -/
def e73_652 : Entry := ⟨((770,-605,-490),(-115,-770,770),(-770,-490,-605)),3,0,15⟩
/-- Rotation entry 653 in the panel certificates modulo 73. -/
def e73_653 : Entry := ⟨((365,70,-1030),(-730,790,-205),(730,755,310)),3,0,18⟩
/-- Rotation entry 654 in the panel certificates modulo 73. -/
def e73_654 : Entry := ⟨((365,730,-730),(70,755,790),(1030,-310,205)),3,0,19⟩
/-- Rotation entry 655 in the panel certificates modulo 73. -/
def e73_655 : Entry := ⟨((670,-835,-230),(-790,-470,-595),(355,530,-890)),3,0,21⟩
/-- Rotation entry 656 in the panel certificates modulo 73. -/
def e73_656 : Entry := ⟨((230,-1070,35),(-355,-110,-1030),(1010,205,-370)),3,0,23⟩
/-- Rotation entry 657 in the panel certificates modulo 73. -/
def e73_657 : Entry := ⟨((835,230,670),(-530,890,355),(470,595,-790)),3,0,27⟩
/-- Rotation entry 658 in the panel certificates modulo 73. -/
def e73_658 : Entry := ⟨((835,-670,-230),(-530,-355,-890),(-470,-790,595)),3,0,32⟩
/-- Rotation entry 659 in the panel certificates modulo 73. -/
def e73_659 : Entry := ⟨((730,-730,-365),(-755,-790,70),(310,-205,1030)),3,0,35⟩
/-- Rotation entry 660 in the panel certificates modulo 73. -/
def e73_660 : Entry := ⟨((910,-70,-605),(130,1085,70),(-595,130,-910)),3,0,44⟩
/-- Rotation entry 661 in the panel certificates modulo 73. -/
def e73_661 : Entry := ⟨((925,470,-350),(-250,-275,-1030),(530,-950,125)),3,0,48⟩
/-- Rotation entry 662 in the panel certificates modulo 73. -/
def e73_662 : Entry := ⟨((1030,275,250),(125,-950,530),(350,-470,-925)),3,0,52⟩
/-- Rotation entry 663 in the panel certificates modulo 73. -/
def e73_663 : Entry := ⟨((530,670,-685),(755,190,770),(590,-845,-370)),3,0,53⟩
/-- Rotation entry 664 in the panel certificates modulo 73. -/
def e73_664 : Entry := ⟨((910,-130,595),(-70,-1085,-130),(605,70,-910)),3,0,60⟩
/-- Rotation entry 665 in the panel certificates modulo 73. -/
def e73_665 : Entry := ⟨((845,370,590),(-670,685,530),(-190,-770,755)),3,0,61⟩
/-- Rotation entry 666 in the panel certificates modulo 73. -/
def e73_666 : Entry := ⟨((685,-670,-530),(-770,-190,-755),(370,845,-590)),3,0,65⟩
/-- Rotation entry 667 in the panel certificates modulo 73. -/
def e73_667 : Entry := ⟨((850,350,595),(350,595,-850),(595,-850,-350)),3,0,72⟩
/-- Rotation entry 668 in the panel certificates modulo 73. -/
def e73_668 : Entry := ⟨((755,-590,530),(-190,-845,-670),(770,370,-685)),3,0,73⟩
/-- Rotation entry 669 in the panel certificates modulo 73. -/
def e73_669 : Entry := ⟨((70,365,-1030),(-755,-730,-310),(790,-730,-205)),4,0,3⟩
/-- Rotation entry 670 in the panel certificates modulo 73. -/
def e73_670 : Entry := ⟨((790,-355,-670),(-595,-890,-230),(470,-530,835)),4,0,7⟩
/-- Rotation entry 671 in the panel certificates modulo 73. -/
def e73_671 : Entry := ⟨((770,-770,115),(-490,-605,-770),(-605,-490,770)),4,0,12⟩
/-- Rotation entry 672 in the panel certificates modulo 73. -/
def e73_672 : Entry := ⟨((890,595,-230),(-530,470,-835),(355,-790,-670)),4,0,14⟩
/-- Rotation entry 673 in the panel certificates modulo 73. -/
def e73_673 : Entry := ⟨((950,-470,-275),(125,-350,1030),(-530,-925,-250)),4,0,29⟩
/-- Rotation entry 674 in the panel certificates modulo 73. -/
def e73_674 : Entry := ⟨((1010,355,-230),(205,110,1070),(370,-1030,35)),4,0,43⟩
/-- Rotation entry 675 in the panel certificates modulo 73. -/
def e73_675 : Entry := ⟨((925,350,470),(250,-1030,275),(530,-125,-950)),4,0,44⟩
/-- Rotation entry 676 in the panel certificates modulo 73. -/
def e73_676 : Entry := ⟨((370,35,-1030),(-1010,230,-355),(-205,-1070,-110)),4,0,52⟩
/-- Rotation entry 677 in the panel certificates modulo 73. -/
def e73_677 : Entry := ⟨((950,-530,-125),(275,250,1030),(-470,-925,350)),4,0,61⟩
/-- Rotation entry 678 in the panel certificates modulo 73. -/
def e73_678 : Entry := ⟨((595,-130,-910),(-910,70,-605),(130,1085,-70)),4,0,63⟩
/-- Rotation entry 679 in the panel certificates modulo 73. -/
def e73_679 : Entry := ⟨((685,530,-670),(-370,-590,-845),(770,-755,190)),4,0,66⟩
/-- Rotation entry 680 in the panel certificates modulo 73. -/
def e73_680 : Entry := ⟨((685,-370,770),(-670,-845,190),(530,-590,-755)),4,0,70⟩
/-- Rotation entry 681 in the panel certificates modulo 73. -/
def e73_681 : Entry := ⟨((850,-595,350),(-595,-350,850),(-350,-850,-595)),4,0,71⟩
/-- Rotation entry 682 in the panel certificates modulo 73. -/
def e73_682 : Entry := ⟨((825,720,0),(-432,495,876),(576,-660,657)),0,3,1⟩
/-- Rotation entry 683 in the panel certificates modulo 73. -/
def e73_683 : Entry := ⟨((873,-660,36),(-636,-855,-252),(-180,-180,1065)),0,3,5⟩
/-- Rotation entry 684 in the panel certificates modulo 73. -/
def e73_684 : Entry := ⟨((756,-120,-783),(-792,-135,-744),(15,-1080,180)),0,3,6⟩
/-- Rotation entry 685 in the panel certificates modulo 73. -/
def e73_685 : Entry := ⟨((972,495,-96),(-504,960,-153),(-15,-180,-1080)),0,3,10⟩
/-- Rotation entry 686 in the panel certificates modulo 73. -/
def e73_686 : Entry := ⟨((180,-180,-1065),(-873,-660,-36),(636,-855,252)),0,3,11⟩
/-- Rotation entry 687 in the panel certificates modulo 73. -/
def e73_687 : Entry := ⟨((783,120,756),(-180,1080,15),(744,135,-792)),0,3,15⟩
/-- Rotation entry 688 in the panel certificates modulo 73. -/
def e73_688 : Entry := ⟨((1065,180,180),(36,660,-873),(-252,855,636)),0,3,16⟩
/-- Rotation entry 689 in the panel certificates modulo 73. -/
def e73_689 : Entry := ⟨((657,660,-576),(0,720,825),(876,-495,432)),0,3,18⟩
/-- Rotation entry 690 in the panel certificates modulo 73. -/
def e73_690 : Entry := ⟨((972,-180,-471),(-279,660,-828),(-420,-855,-540)),0,3,23⟩
/-- Rotation entry 691 in the panel certificates modulo 73. -/
def e73_691 : Entry := ⟨((945,420,-360),(-228,945,504),(504,-360,903)),0,3,29⟩
/-- Rotation entry 692 in the panel certificates modulo 73. -/
def e73_692 : Entry := ⟨((420,-855,540),(279,660,828),(972,180,-471)),0,3,32⟩
/-- Rotation entry 693 in the panel certificates modulo 73. -/
def e73_693 : Entry := ⟨((-120,-945,-540),(-432,540,-849),(999,120,-432)),0,3,35⟩
/-- Rotation entry 694 in the panel certificates modulo 73. -/
def e73_694 : Entry := ⟨((873,180,636),(-660,180,855),(-36,1065,-252)),0,3,43⟩
/-- Rotation entry 695 in the panel certificates modulo 73. -/
def e73_695 : Entry := ⟨((960,180,495),(-153,1080,-96),(-504,15,972)),0,3,48⟩
/-- Rotation entry 696 in the panel certificates modulo 73. -/
def e73_696 : Entry := ⟨((495,-180,-960),(-96,-1080,153),(972,-15,504)),0,3,53⟩
/-- Rotation entry 697 in the panel certificates modulo 73. -/
def e73_697 : Entry := ⟨((576,-825,432),(-660,-720,-495),(657,0,-876)),0,3,57⟩
/-- Rotation entry 698 in the panel certificates modulo 73. -/
def e73_698 : Entry := ⟨((369,660,-792),(660,495,720),(792,-720,-231)),0,3,59⟩
/-- Rotation entry 699 in the panel certificates modulo 73. -/
def e73_699 : Entry := ⟨((495,-720,-660),(-876,0,-657),(432,825,-576)),0,3,66⟩
/-- Rotation entry 700 in the panel certificates modulo 73. -/
def e73_700 : Entry := ⟨((783,-180,-744),(-756,-15,-792),(120,1080,-135)),0,3,72⟩
/-- Rotation entry 701 in the panel certificates modulo 73. -/
def e73_701 : Entry := ⟨((660,-657,-576),(-495,-876,432),(720,0,825)),0,5,3⟩
/-- Rotation entry 702 in the panel certificates modulo 73. -/
def e73_702 : Entry := ⟨((855,540,420),(180,471,-972),(660,-828,-279)),0,5,19⟩
/-- Rotation entry 703 in the panel certificates modulo 73. -/
def e73_703 : Entry := ⟨((855,684,12),(-420,540,-855),(540,-663,-684)),0,5,27⟩
/-- Rotation entry 704 in the panel certificates modulo 73. -/
def e73_704 : Entry := ⟨((720,231,-792),(-660,792,-369),(-495,-720,-660)),0,5,63⟩
/-- Rotation entry 705 in the panel certificates modulo 73. -/
def e73_705 : Entry := ⟨((614,-890,173),(-877,-530,386),(230,355,1010)),3,3,56⟩
/-- Rotation entry 706 in the panel certificates modulo 73. -/
def e73_706 : Entry := ⟨((950,211,-502),(125,898,614),(-530,590,-755)),3,5,71⟩
/-- Rotation entry 707 in the panel certificates modulo 73. -/
def e73_707 : Entry := ⟨((835,530,470),(-398,-250,989),(586,-925,2)),4,3,9⟩
/-- Rotation entry 708 in the panel certificates modulo 73. -/
def e73_708 : Entry := ⟨((674,-755,418),(-782,-310,701),(365,730,730)),4,3,21⟩
/-- Rotation entry 709 in the panel certificates modulo 73. -/
def e73_709 : Entry := ⟨((365,-1022,-146),(70,-130,1085),(1030,371,-22)),4,5,56⟩
/-- Rotation entry 710 in the panel certificates modulo 73. -/
def e73_710 : Entry := ⟨((730,365,-730),(730,146,803),(365,-1022,-146)),4,5,0⟩
/-- Rotation entry 711 in the panel certificates modulo 73. -/
def e73_711 : Entry := ⟨((730,146,-803),(-365,1022,-146),(-730,-365,-730)),3,6,0⟩
/-- Rotation entry 712 in the panel certificates modulo 73. -/
def e73_712 : Entry := ⟨((-803,-146,730),(-146,-1022,-365),(-730,365,-730)),1,4,0⟩
/-- Rotation entry 713 in the panel certificates modulo 73. -/
def e73_713 : Entry := ⟨((-803,-146,-730),(730,-365,-730),(-146,-1022,365)),2,4,0⟩
/-- Rotation entry 714 in the panel certificates modulo 73. -/
def e73_714 : Entry := ⟨((-730,730,365),(365,-146,1022),(-730,-803,146)),3,5,0⟩
/-- Rotation entry 715 in the panel certificates modulo 73. -/
def e73_715 : Entry := ⟨((-420,945,-360),(-540,120,945),(-855,-540,-420)),0,0,19⟩
/-- Rotation entry 716 in the panel certificates modulo 73. -/
def e73_716 : Entry := ⟨((-945,540,-120),(420,855,540),(360,420,-945)),0,0,23⟩
/-- Rotation entry 717 in the panel certificates modulo 73. -/
def e73_717 : Entry := ⟨((-540,-420,-855),(945,-360,-420),(120,945,-540)),0,0,25⟩
/-- Rotation entry 718 in the panel certificates modulo 73. -/
def e73_718 : Entry := ⟨((-540,855,-420),(-120,-540,-945),(-945,-420,360)),0,0,29⟩
/-- Rotation entry 719 in the panel certificates modulo 73. -/
def e73_719 : Entry := ⟨((-420,855,-540),(-360,420,945),(-945,-540,-120)),0,0,32⟩
/-- Rotation entry 720 in the panel certificates modulo 73. -/
def e73_720 : Entry := ⟨((-945,360,-420),(120,945,540),(540,420,-855)),0,0,35⟩
/-- Rotation entry 721 in the panel certificates modulo 73. -/
def e73_721 : Entry := ⟨((-720,495,-660),(495,960,180),(-660,180,855)),0,0,43⟩
/-- Rotation entry 722 in the panel certificates modulo 73. -/
def e73_722 : Entry := ⟨((-720,-660,-495),(660,-855,180),(495,180,-960)),0,0,46⟩
/-- Rotation entry 723 in the panel certificates modulo 73. -/
def e73_723 : Entry := ⟨((-660,180,-855),(495,960,-180),(720,-495,-660)),0,0,54⟩
/-- Rotation entry 724 in the panel certificates modulo 73. -/
def e73_724 : Entry := ⟨((-660,-495,-720),(180,-960,495),(855,-180,-660)),0,0,59⟩
/-- Rotation entry 725 in the panel certificates modulo 73. -/
def e73_725 : Entry := ⟨((-660,720,-495),(855,660,-180),(180,-495,-960)),0,0,62⟩
/-- Rotation entry 726 in the panel certificates modulo 73. -/
def e73_726 : Entry := ⟨((-495,660,-720),(180,855,660),(-960,-180,495)),0,0,65⟩
/-- Rotation entry 727 in the panel certificates modulo 73. -/
def e73_727 : Entry := ⟨((-135,120,-1080),(-120,1080,135),(-1080,-135,120)),0,0,69⟩
/-- Rotation entry 728 in the panel certificates modulo 73. -/
def e73_728 : Entry := ⟨((-70,365,-1030),(755,-730,-310),(-790,-730,-205)),1,0,2⟩
/-- Rotation entry 729 in the panel certificates modulo 73. -/
def e73_729 : Entry := ⟨((-770,-770,115),(490,-605,-770),(605,-490,770)),1,0,5⟩
/-- Rotation entry 730 in the panel certificates modulo 73. -/
def e73_730 : Entry := ⟨((-790,-355,-670),(595,-890,-230),(-470,-530,835)),1,0,10⟩
/-- Rotation entry 731 in the panel certificates modulo 73. -/
def e73_731 : Entry := ⟨((-890,595,-230),(530,470,-835),(-355,-790,-670)),1,0,15⟩
/-- Rotation entry 732 in the panel certificates modulo 73. -/
def e73_732 : Entry := ⟨((-950,-470,-275),(-125,-350,1030),(530,-925,-250)),1,0,24⟩
/-- Rotation entry 733 in the panel certificates modulo 73. -/
def e73_733 : Entry := ⟨((-925,350,470),(-250,-1030,275),(-530,-125,-950)),1,0,49⟩
/-- Rotation entry 734 in the panel certificates modulo 73. -/
def e73_734 : Entry := ⟨((-1010,355,-230),(-205,110,1070),(-370,-1030,35)),1,0,50⟩
/-- Rotation entry 735 in the panel certificates modulo 73. -/
def e73_735 : Entry := ⟨((-370,35,-1030),(1010,230,-355),(205,-1070,-110)),1,0,53⟩
/-- Rotation entry 736 in the panel certificates modulo 73. -/
def e73_736 : Entry := ⟨((-950,-530,-125),(-275,250,1030),(470,-925,350)),1,0,56⟩
/-- Rotation entry 737 in the panel certificates modulo 73. -/
def e73_737 : Entry := ⟨((-685,530,-670),(370,-590,-845),(-770,-755,190)),1,0,63⟩
/-- Rotation entry 738 in the panel certificates modulo 73. -/
def e73_738 : Entry := ⟨((-595,-130,-910),(910,70,-605),(-130,1085,-70)),1,0,66⟩
/-- Rotation entry 739 in the panel certificates modulo 73. -/
def e73_739 : Entry := ⟨((-685,-370,770),(670,-845,190),(-530,-590,-755)),1,0,67⟩
/-- Rotation entry 740 in the panel certificates modulo 73. -/
def e73_740 : Entry := ⟨((-850,-595,350),(595,-350,850),(350,-850,-595)),1,0,74⟩
/-- Rotation entry 741 in the panel certificates modulo 73. -/
def e73_741 : Entry := ⟨((-845,250,650),(650,650,595),(-250,845,-650)),2,0,5⟩
/-- Rotation entry 742 in the panel certificates modulo 73. -/
def e73_742 : Entry := ⟨((-670,-355,790),(230,890,595),(-835,530,-470)),2,0,7⟩
/-- Rotation entry 743 in the panel certificates modulo 73. -/
def e73_743 : Entry := ⟨((-605,-770,-490),(490,-770,605),(-770,115,770)),2,0,8⟩
/-- Rotation entry 744 in the panel certificates modulo 73. -/
def e73_744 : Entry := ⟨((-845,-650,-250),(650,-595,-650),(250,-650,845)),2,0,10⟩
/-- Rotation entry 745 in the panel certificates modulo 73. -/
def e73_745 : Entry := ⟨((-835,470,-530),(230,-595,-890),(-670,-790,355)),2,0,12⟩
/-- Rotation entry 746 in the panel certificates modulo 73. -/
def e73_746 : Entry := ⟨((-770,-605,-490),(115,-770,770),(770,-490,-605)),2,0,14⟩
/-- Rotation entry 747 in the panel certificates modulo 73. -/
def e73_747 : Entry := ⟨((-650,250,845),(595,-650,650),(-650,-845,-250)),2,0,15⟩
/-- Rotation entry 748 in the panel certificates modulo 73. -/
def e73_748 : Entry := ⟨((-365,70,-1030),(730,790,-205),(-730,755,310)),2,0,18⟩
/-- Rotation entry 749 in the panel certificates modulo 73. -/
def e73_749 : Entry := ⟨((-670,-835,-230),(790,-470,-595),(-355,530,-890)),2,0,20⟩
/-- Rotation entry 750 in the panel certificates modulo 73. -/
def e73_750 : Entry := ⟨((-365,730,-730),(-70,755,790),(-1030,-310,205)),2,0,22⟩
/-- Rotation entry 751 in the panel certificates modulo 73. -/
def e73_751 : Entry := ⟨((-835,230,670),(530,890,355),(-470,595,-790)),2,0,26⟩
/-- Rotation entry 752 in the panel certificates modulo 73. -/
def e73_752 : Entry := ⟨((-230,-1070,35),(355,-110,-1030),(-1010,205,-370)),2,0,30⟩
/-- Rotation entry 753 in the panel certificates modulo 73. -/
def e73_753 : Entry := ⟨((-730,-730,-365),(755,-790,70),(-310,-205,1030)),2,0,34⟩
/-- Rotation entry 754 in the panel certificates modulo 73. -/
def e73_754 : Entry := ⟨((-835,-670,-230),(530,-355,-890),(470,-790,595)),2,0,37⟩
/-- Rotation entry 755 in the panel certificates modulo 73. -/
def e73_755 : Entry := ⟨((-925,470,-350),(250,-275,-1030),(-530,-950,125)),2,0,45⟩
/-- Rotation entry 756 in the panel certificates modulo 73. -/
def e73_756 : Entry := ⟨((-910,-70,-605),(-130,1085,70),(595,130,-910)),2,0,49⟩
/-- Rotation entry 757 in the panel certificates modulo 73. -/
def e73_757 : Entry := ⟨((-530,670,-685),(-755,190,770),(-590,-845,-370)),2,0,52⟩
/-- Rotation entry 758 in the panel certificates modulo 73. -/
def e73_758 : Entry := ⟨((-1030,275,250),(-125,-950,530),(-350,-470,-925)),2,0,53⟩
/-- Rotation entry 759 in the panel certificates modulo 73. -/
def e73_759 : Entry := ⟨((-845,370,590),(670,685,530),(190,-770,755)),2,0,56⟩
/-- Rotation entry 760 in the panel certificates modulo 73. -/
def e73_760 : Entry := ⟨((-910,-130,595),(70,-1085,-130),(-605,70,-910)),2,0,57⟩
/-- Rotation entry 761 in the panel certificates modulo 73. -/
def e73_761 : Entry := ⟨((-685,-670,-530),(770,-190,-755),(-370,845,-590)),2,0,64⟩
/-- Rotation entry 762 in the panel certificates modulo 73. -/
def e73_762 : Entry := ⟨((-755,-590,530),(190,-845,-670),(-770,370,-685)),2,0,72⟩
/-- Rotation entry 763 in the panel certificates modulo 73. -/
def e73_763 : Entry := ⟨((-850,350,595),(-350,595,-850),(-595,-850,-350)),2,0,73⟩
/-- Rotation entry 764 in the panel certificates modulo 73. -/
def e73_764 : Entry := ⟨((-825,720,0),(432,495,876),(-576,-660,657)),0,2,4⟩
/-- Rotation entry 765 in the panel certificates modulo 73. -/
def e73_765 : Entry := ⟨((-180,-180,-1065),(873,-660,-36),(-636,-855,252)),0,2,6⟩
/-- Rotation entry 766 in the panel certificates modulo 73. -/
def e73_766 : Entry := ⟨((-972,495,-96),(504,960,-153),(15,-180,-1080)),0,2,7⟩
/-- Rotation entry 767 in the panel certificates modulo 73. -/
def e73_767 : Entry := ⟨((-756,-120,-783),(792,-135,-744),(-15,-1080,180)),0,2,11⟩
/-- Rotation entry 768 in the panel certificates modulo 73. -/
def e73_768 : Entry := ⟨((-873,-660,36),(636,-855,-252),(180,-180,1065)),0,2,12⟩
/-- Rotation entry 769 in the panel certificates modulo 73. -/
def e73_769 : Entry := ⟨((-1065,180,180),(-36,660,-873),(252,855,636)),0,2,13⟩
/-- Rotation entry 770 in the panel certificates modulo 73. -/
def e73_770 : Entry := ⟨((-783,120,756),(180,1080,15),(-744,135,-792)),0,2,14⟩
/-- Rotation entry 771 in the panel certificates modulo 73. -/
def e73_771 : Entry := ⟨((-657,660,-576),(0,720,825),(-876,-495,432)),0,2,18⟩
/-- Rotation entry 772 in the panel certificates modulo 73. -/
def e73_772 : Entry := ⟨((-945,420,-360),(228,945,504),(-504,-360,903)),0,2,24⟩
/-- Rotation entry 773 in the panel certificates modulo 73. -/
def e73_773 : Entry := ⟨((-972,-180,-471),(279,660,-828),(420,-855,-540)),0,2,30⟩
/-- Rotation entry 774 in the panel certificates modulo 73. -/
def e73_774 : Entry := ⟨((120,-945,-540),(432,540,-849),(-999,120,-432)),0,2,34⟩
/-- Rotation entry 775 in the panel certificates modulo 73. -/
def e73_775 : Entry := ⟨((-420,-855,540),(-279,660,828),(-972,180,-471)),0,2,37⟩
/-- Rotation entry 776 in the panel certificates modulo 73. -/
def e73_776 : Entry := ⟨((-960,180,495),(153,1080,-96),(504,15,972)),0,2,45⟩
/-- Rotation entry 777 in the panel certificates modulo 73. -/
def e73_777 : Entry := ⟨((-873,180,636),(660,180,855),(36,1065,-252)),0,2,50⟩
/-- Rotation entry 778 in the panel certificates modulo 73. -/
def e73_778 : Entry := ⟨((-495,-180,-960),(96,-1080,153),(-972,-15,504)),0,2,52⟩
/-- Rotation entry 779 in the panel certificates modulo 73. -/
def e73_779 : Entry := ⟨((-369,660,-792),(-660,495,720),(-792,-720,-231)),0,2,58⟩
/-- Rotation entry 780 in the panel certificates modulo 73. -/
def e73_780 : Entry := ⟨((-576,-825,432),(660,-720,-495),(-657,0,-876)),0,2,60⟩
/-- Rotation entry 781 in the panel certificates modulo 73. -/
def e73_781 : Entry := ⟨((-495,-720,-660),(876,0,-657),(-432,825,-576)),0,2,63⟩
/-- Rotation entry 782 in the panel certificates modulo 73. -/
def e73_782 : Entry := ⟨((-783,-180,-744),(756,-15,-792),(-120,1080,-135)),0,2,73⟩
/-- Rotation entry 783 in the panel certificates modulo 73. -/
def e73_783 : Entry := ⟨((-660,-657,-576),(495,-876,432),(-720,0,825)),0,5,2⟩
/-- Rotation entry 784 in the panel certificates modulo 73. -/
def e73_784 : Entry := ⟨((-855,540,420),(-180,471,-972),(-660,-828,-279)),0,5,22⟩
/-- Rotation entry 785 in the panel certificates modulo 73. -/
def e73_785 : Entry := ⟨((-855,684,12),(420,540,-855),(-540,-663,-684)),0,5,26⟩
/-- Rotation entry 786 in the panel certificates modulo 73. -/
def e73_786 : Entry := ⟨((-720,231,-792),(660,792,-369),(495,-720,-660)),0,5,66⟩
/-- Rotation entry 787 in the panel certificates modulo 73. -/
def e73_787 : Entry := ⟨((-835,530,470),(398,-250,989),(-586,-925,2)),1,2,8⟩
/-- Rotation entry 788 in the panel certificates modulo 73. -/
def e73_788 : Entry := ⟨((-674,-755,418),(782,-310,701),(-365,730,730)),1,2,20⟩
/-- Rotation entry 789 in the panel certificates modulo 73. -/
def e73_789 : Entry := ⟨((-670,530,-685),(790,19,-758),(-355,-958,-394)),1,5,57⟩
/-- Rotation entry 790 in the panel certificates modulo 73. -/
def e73_790 : Entry := ⟨((-614,-890,173),(877,-530,386),(-230,355,1010)),2,2,61⟩
/-- Rotation entry 791 in the panel certificates modulo 73. -/
def e73_791 : Entry := ⟨((-950,211,-502),(-125,898,614),(530,590,-755)),2,5,74⟩
/-- Rotation entry 792 in the panel certificates modulo 73. -/
def e73_792 : Entry := ⟨((-730,365,-730),(-730,146,803),(-365,-1022,-146)),1,5,0⟩
/-- Rotation entry 793 in the panel certificates modulo 73. -/
def e73_793 : Entry := ⟨((-730,146,-803),(365,1022,-146),(730,-365,-730)),2,6,0⟩
/-- Rotation entry 794 in the panel certificates modulo 73. -/
def e73_794 : Entry := ⟨((-530,-125,950),(250,1030,275),(925,-350,470)),2,0,66⟩
/-- Rotation entry 795 in the panel certificates modulo 73. -/
def e73_795 : Entry := ⟨((-504,-945,228),(360,-420,-945),(903,-360,504)),0,2,32⟩
/-- Rotation entry 796 in the panel certificates modulo 73. -/
def e73_796 : Entry := ⟨((180,660,855),(-972,-279,420),(471,-828,540)),0,4,44⟩
/-- Rotation entry 797 in the panel certificates modulo 73. -/
def e73_797 : Entry := ⟨((554,-205,922),(-845,370,590),(-422,-1010,29)),2,2,56⟩
/-- Rotation entry 798 in the panel certificates modulo 73. -/
def e73_798 : Entry := ⟨((-470,-835,530),(-790,670,355),(595,230,890)),4,0,5⟩
/-- Rotation entry 799 in the panel certificates modulo 73. -/
def e73_799 : Entry := ⟨((540,-120,-945),(-849,432,-540),(-432,-999,-120)),0,4,19⟩
/-- Rotation entry 800 in the panel certificates modulo 73. -/
def e73_800 : Entry := ⟨((96,-153,1080),(972,504,-15),(495,-960,-180)),0,4,50⟩
/-- Rotation entry 801 in the panel certificates modulo 73. -/
def e73_801 : Entry := ⟨((252,-36,-1065),(855,660,180),(636,-873,180)),0,4,60⟩
/-- Rotation entry 802 in the panel certificates modulo 73. -/
def e73_802 : Entry := ⟨((720,0,825),(-660,-657,576),(495,-876,-432)),0,6,3⟩
/-- Rotation entry 803 in the panel certificates modulo 73. -/
def e73_803 : Entry := ⟨((1080,15,180),(-135,792,744),(120,756,-783)),0,6,11⟩
/-- Rotation entry 804 in the panel certificates modulo 73. -/
def e73_804 : Entry := ⟨((-670,-230,835),(-355,-890,-530),(790,-595,470)),4,0,22⟩
/-- Rotation entry 805 in the panel certificates modulo 73. -/
def e73_805 : Entry := ⟨((370,-590,845),(-770,-755,-190),(685,-530,-670)),2,0,44⟩
/-- Rotation entry 806 in the panel certificates modulo 73. -/
def e73_806 : Entry := ⟨((792,-744,-135),(-15,180,-1080),(756,783,120)),0,1,8⟩
/-- Rotation entry 807 in the panel certificates modulo 73. -/
def e73_807 : Entry := ⟨((960,-495,180),(504,972,-15),(-153,96,1080)),0,1,44⟩
/-- Rotation entry 808 in the panel certificates modulo 73. -/
def e73_808 : Entry := ⟨((-432,-576,825),(-876,657,0),(-495,-660,-720)),0,1,45⟩
/-- Rotation entry 809 in the panel certificates modulo 73. -/
def e73_809 : Entry := ⟨((-783,-744,180),(-756,792,-15),(-120,-135,-1080)),0,1,71⟩
/-- Rotation entry 810 in the panel certificates modulo 73. -/
def e73_810 : Entry := ⟨((-177,-540,-936),(-1080,120,135),(-36,-945,552)),0,2,67⟩
/-- Rotation entry 811 in the panel certificates modulo 73. -/
def e73_811 : Entry := ⟨((903,-504,-360),(360,945,-420),(-504,-228,-945)),0,4,33⟩
/-- Rotation entry 812 in the panel certificates modulo 73. -/
def e73_812 : Entry := ⟨((783,-744,-180),(756,792,15),(-120,135,-1080)),0,4,67⟩
/-- Rotation entry 813 in the panel certificates modulo 73. -/
def e73_813 : Entry := ⟨((-552,36,945),(936,177,540),(135,-1080,120)),0,4,71⟩
/-- Rotation entry 814 in the panel certificates modulo 73. -/
def e73_814 : Entry := ⟨((660,-792,-369),(-720,-231,-792),(495,720,-660)),0,6,44⟩
/-- Rotation entry 815 in the panel certificates modulo 73. -/
def e73_815 : Entry := ⟨((-670,-835,-230),(-790,470,595),(-355,530,-890)),2,0,20⟩
/-- Rotation entry 816 in the panel certificates modulo 73. -/
def e73_816 : Entry := ⟨((-744,-792,-135),(-180,-15,1080),(783,-756,120)),0,1,16⟩
/-- Rotation entry 817 in the panel certificates modulo 73. -/
def e73_817 : Entry := ⟨((540,120,945),(936,135,-552),(177,-1080,36)),0,2,22⟩
/-- Rotation entry 818 in the panel certificates modulo 73. -/
def e73_818 : Entry := ⟨((595,-650,650),(-650,250,845),(650,845,250)),2,0,15⟩
/-- Rotation entry 819 in the panel certificates modulo 73. -/
def e73_819 : Entry := ⟨((-530,-125,950),(-925,350,-470),(-250,-1030,-275)),2,0,66⟩
/-- Rotation entry 820 in the panel certificates modulo 73. -/
def e73_820 : Entry := ⟨((910,-595,-130),(-70,130,-1085),(-605,-910,-70)),4,0,56⟩
/-- Rotation entry 821 in the panel certificates modulo 73. -/
def e73_821 : Entry := ⟨((110,-1070,205),(-1030,-35,370),(-355,-230,-1010)),4,0,64⟩
/-- Rotation entry 822 in the panel certificates modulo 73. -/
def e73_822 : Entry := ⟨((-685,-530,670),(-770,755,-190),(-370,-590,-845)),4,0,66⟩
/-- Rotation entry 823 in the panel certificates modulo 73. -/
def e73_823 : Entry := ⟨((360,-945,-420),(-231,360,-1008),(-1008,-420,81)),0,2,26⟩
/-- Rotation entry 824 in the panel certificates modulo 73. -/
def e73_824 : Entry := ⟨((1008,-360,-231),(420,945,360),(81,-420,1008)),0,2,40⟩
/-- Rotation entry 825 in the panel certificates modulo 73. -/
def e73_825 : Entry := ⟨((-180,-855,660),(-471,-540,-828),(972,-420,-279)),0,2,48⟩
/-- Rotation entry 826 in the panel certificates modulo 73. -/
def e73_826 : Entry := ⟨((180,-855,-660),(972,420,-279),(471,-540,828)),0,2,64⟩
/-- Rotation entry 827 in the panel certificates modulo 73. -/
def e73_827 : Entry := ⟨((15,-180,1080),(-972,495,96),(-504,-960,-153)),0,3,8⟩
/-- Rotation entry 828 in the panel certificates modulo 73. -/
def e73_828 : Entry := ⟨((-873,-660,-36),(180,-180,-1065),(636,-855,252)),0,3,11⟩
/-- Rotation entry 829 in the panel certificates modulo 73. -/
def e73_829 : Entry := ⟨((-540,-855,420),(-471,-180,-972),(-828,660,279)),0,3,24⟩
/-- Rotation entry 830 in the panel certificates modulo 73. -/
def e73_830 : Entry := ⟨((-360,-945,-420),(231,360,-1008),(1008,-420,81)),0,3,27⟩
/-- Rotation entry 831 in the panel certificates modulo 73. -/
def e73_831 : Entry := ⟨((720,-495,-660),(-792,-660,-369),(231,-720,792)),0,3,54⟩
/-- Rotation entry 832 in the panel certificates modulo 73. -/
def e73_832 : Entry := ⟨((-252,-1065,36),(-855,180,-660),(636,-180,-873)),0,3,56⟩
/-- Rotation entry 833 in the panel certificates modulo 73. -/
def e73_833 : Entry := ⟨((-441,-960,288),(-960,495,180),(-288,-180,-1041)),0,3,63⟩
/-- Rotation entry 834 in the panel certificates modulo 73. -/
def e73_834 : Entry := ⟨((960,-180,495),(-504,-15,972),(-153,-1080,-96)),0,3,64⟩
/-- Rotation entry 835 in the panel certificates modulo 73. -/
def e73_835 : Entry := ⟨((744,180,783),(-135,1080,-120),(-792,-15,756)),0,3,71⟩
/-- Rotation entry 836 in the panel certificates modulo 73. -/
def e73_836 : Entry := ⟨((-120,-1080,135),(783,-180,-744),(-756,-15,-792)),0,3,72⟩
/-- Rotation entry 837 in the panel certificates modulo 73. -/
def e73_837 : Entry := ⟨((1080,135,120),(-177,936,540),(-36,-552,945)),0,4,73⟩
/-- Rotation entry 838 in the panel certificates modulo 73. -/
def e73_838 : Entry := ⟨((945,120,540),(540,-432,-849),(-120,-999,432)),0,6,26⟩
/-- Rotation entry 839 in the panel certificates modulo 73. -/
def e73_839 : Entry := ⟨((-660,-828,279),(-855,540,-420),(180,-471,-972)),0,6,40⟩
/-- Rotation entry 840 in the panel certificates modulo 73. -/
def e73_840 : Entry := ⟨((-15,-792,756),(180,744,783),(-1080,135,120)),0,6,72⟩
/-- Rotation entry 841 in the panel certificates modulo 73. -/
def e73_841 : Entry := ⟨((15,-792,756),(-180,744,783),(-1080,-135,-120)),0,6,73⟩
/-- Rotation entry 842 in the panel certificates modulo 73. -/
def e73_842 : Entry := ⟨((659,-670,562),(838,685,-166),(-250,530,925)),2,2,27⟩
/-- Rotation entry 843 in the panel certificates modulo 73. -/
def e73_843 : Entry := ⟨((-530,-835,470),(-499,-218,-950),(818,-674,-275)),4,4,15⟩
/-- Rotation entry 844 in the panel certificates modulo 73. -/
def e73_844 : Entry := ⟨((670,-230,835),(355,-890,-530),(-790,-595,470)),1,0,19⟩
/-- Rotation entry 845 in the panel certificates modulo 73. -/
def e73_845 : Entry := ⟨((-910,-595,-130),(70,130,-1085),(605,-910,-70)),1,0,61⟩
/-- Rotation entry 846 in the panel certificates modulo 73. -/
def e73_846 : Entry := ⟨((685,-530,670),(770,755,-190),(370,-590,-845)),1,0,63⟩
/-- Rotation entry 847 in the panel certificates modulo 73. -/
def e73_847 : Entry := ⟨((-110,-1070,205),(1030,-35,370),(355,-230,-1010)),1,0,65⟩
/-- Rotation entry 848 in the panel certificates modulo 73. -/
def e73_848 : Entry := ⟨((-595,-650,650),(650,250,845),(-650,845,250)),3,0,14⟩
/-- Rotation entry 849 in the panel certificates modulo 73. -/
def e73_849 : Entry := ⟨((530,-125,950),(925,350,-470),(250,-1030,-275)),3,0,63⟩
/-- Rotation entry 850 in the panel certificates modulo 73. -/
def e73_850 : Entry := ⟨((-1080,135,120),(177,936,540),(36,-552,945)),0,1,72⟩
/-- Rotation entry 851 in the panel certificates modulo 73. -/
def e73_851 : Entry := ⟨((873,-660,-36),(-180,-180,-1065),(-636,-855,252)),0,2,6⟩
/-- Rotation entry 852 in the panel certificates modulo 73. -/
def e73_852 : Entry := ⟨((-15,-180,1080),(972,495,96),(504,-960,-153)),0,2,9⟩
/-- Rotation entry 853 in the panel certificates modulo 73. -/
def e73_853 : Entry := ⟨((540,-855,420),(471,-180,-972),(828,660,279)),0,2,29⟩
/-- Rotation entry 854 in the panel certificates modulo 73. -/
def e73_854 : Entry := ⟨((-720,-495,-660),(792,-660,-369),(-231,-720,792)),0,2,51⟩
/-- Rotation entry 855 in the panel certificates modulo 73. -/
def e73_855 : Entry := ⟨((252,-1065,36),(855,180,-660),(-636,-180,-873)),0,2,61⟩
/-- Rotation entry 856 in the panel certificates modulo 73. -/
def e73_856 : Entry := ⟨((-960,-180,495),(504,-15,972),(153,-1080,-96)),0,2,65⟩
/-- Rotation entry 857 in the panel certificates modulo 73. -/
def e73_857 : Entry := ⟨((441,-960,288),(960,495,180),(288,-180,-1041)),0,2,66⟩
/-- Rotation entry 858 in the panel certificates modulo 73. -/
def e73_858 : Entry := ⟨((120,-1080,135),(-783,-180,-744),(756,-15,-792)),0,2,73⟩
/-- Rotation entry 859 in the panel certificates modulo 73. -/
def e73_859 : Entry := ⟨((-744,180,783),(135,1080,-120),(792,-15,756)),0,2,74⟩
/-- Rotation entry 860 in the panel certificates modulo 73. -/
def e73_860 : Entry := ⟨((-1008,-360,-231),(-420,945,360),(-81,-420,1008)),0,3,41⟩
/-- Rotation entry 861 in the panel certificates modulo 73. -/
def e73_861 : Entry := ⟨((180,-855,660),(471,-540,-828),(-972,-420,-279)),0,3,45⟩
/-- Rotation entry 862 in the panel certificates modulo 73. -/
def e73_862 : Entry := ⟨((-180,-855,-660),(-972,420,-279),(-471,-540,828)),0,3,65⟩
/-- Rotation entry 863 in the panel certificates modulo 73. -/
def e73_863 : Entry := ⟨((-945,120,540),(-540,-432,-849),(120,-999,432)),0,6,27⟩
/-- Rotation entry 864 in the panel certificates modulo 73. -/
def e73_864 : Entry := ⟨((660,-828,279),(855,540,-420),(-180,-471,-972)),0,6,41⟩
/-- Rotation entry 865 in the panel certificates modulo 73. -/
def e73_865 : Entry := ⟨((-15,-792,756),(180,744,783),(1080,-135,-120)),0,6,72⟩
/-- Rotation entry 866 in the panel certificates modulo 73. -/
def e73_866 : Entry := ⟨((15,-792,756),(-180,744,783),(1080,135,120)),0,6,73⟩
/-- Rotation entry 867 in the panel certificates modulo 73. -/
def e73_867 : Entry := ⟨((530,-835,470),(499,-218,-950),(-818,-674,-275)),1,1,14⟩
/-- Rotation entry 868 in the panel certificates modulo 73. -/
def e73_868 : Entry := ⟨((-659,-670,562),(-838,685,-166),(250,530,925)),3,3,26⟩
/-- Rotation entry 869 in the panel certificates modulo 73. -/
def e73_869 : Entry := ⟨((-554,-205,922),(845,370,590),(422,-1010,29)),3,3,61⟩
/-- Rotation entry 870 in the panel certificates modulo 73. -/
def e73_870 : Entry := ⟨((670,-835,-230),(790,470,595),(355,530,-890)),3,0,21⟩
/-- Rotation entry 871 in the panel certificates modulo 73. -/
def e73_871 : Entry := ⟨((-540,120,945),(-936,135,-552),(-177,-1080,36)),0,3,19⟩
/-- Rotation entry 872 in the panel certificates modulo 73. -/
def e73_872 : Entry := ⟨((-792,-744,-135),(15,180,-1080),(-756,783,120)),0,4,9⟩
/-- Rotation entry 873 in the panel certificates modulo 73. -/
def e73_873 : Entry := ⟨((744,-792,-135),(180,-15,1080),(-783,-756,120)),0,4,13⟩
/-- Rotation entry 874 in the panel certificates modulo 73. -/
def e73_874 : Entry := ⟨((-903,-504,-360),(-360,945,-420),(504,-228,-945)),0,1,36⟩
/-- Rotation entry 875 in the panel certificates modulo 73. -/
def e73_875 : Entry := ⟨((972,-279,420),(-180,660,855),(-471,-828,540)),0,1,49⟩
/-- Rotation entry 876 in the panel certificates modulo 73. -/
def e73_876 : Entry := ⟨((-783,-744,-180),(-756,792,15),(120,135,-1080)),0,1,70⟩
/-- Rotation entry 877 in the panel certificates modulo 73. -/
def e73_877 : Entry := ⟨((552,36,945),(-936,177,540),(-135,-1080,120)),0,1,74⟩
/-- Rotation entry 878 in the panel certificates modulo 73. -/
def e73_878 : Entry := ⟨((177,-540,-936),(1080,120,135),(36,-945,552)),0,3,70⟩
/-- Rotation entry 879 in the panel certificates modulo 73. -/
def e73_879 : Entry := ⟨((432,-576,825),(876,657,0),(495,-660,-720)),0,4,48⟩
/-- Rotation entry 880 in the panel certificates modulo 73. -/
def e73_880 : Entry := ⟨((-960,-495,180),(-504,972,-15),(153,96,1080)),0,4,49⟩
/-- Rotation entry 881 in the panel certificates modulo 73. -/
def e73_881 : Entry := ⟨((783,-744,180),(756,792,-15),(120,-135,-1080)),0,4,74⟩
/-- Rotation entry 882 in the panel certificates modulo 73. -/
def e73_882 : Entry := ⟨((-720,0,825),(660,-657,576),(-495,-876,-432)),0,6,2⟩
/-- Rotation entry 883 in the panel certificates modulo 73. -/
def e73_883 : Entry := ⟨((-660,-792,-369),(720,-231,-792),(-495,720,-660)),0,6,49⟩
/-- Rotation entry 884 in the panel certificates modulo 73. -/
def e73_884 : Entry := ⟨((-370,-590,845),(770,-755,-190),(-685,-530,-670)),3,0,49⟩
/-- Rotation entry 885 in the panel certificates modulo 73. -/
def e73_885 : Entry := ⟨((470,-835,530),(790,670,355),(-595,230,890)),1,0,12⟩
/-- Rotation entry 886 in the panel certificates modulo 73. -/
def e73_886 : Entry := ⟨((-540,-120,-945),(849,432,-540),(432,-999,-120)),0,1,22⟩
/-- Rotation entry 887 in the panel certificates modulo 73. -/
def e73_887 : Entry := ⟨((-96,-153,1080),(-972,504,-15),(-495,-960,-180)),0,1,43⟩
/-- Rotation entry 888 in the panel certificates modulo 73. -/
def e73_888 : Entry := ⟨((-252,-36,-1065),(-855,660,180),(-636,-873,180)),0,1,57⟩
/-- Rotation entry 889 in the panel certificates modulo 73. -/
def e73_889 : Entry := ⟨((-1080,15,180),(135,792,744),(-120,756,-783)),0,6,6⟩
/-- Rotation entry 890 in the panel certificates modulo 73. -/
def e73_890 : Entry := ⟨((-650,650,595),(-845,-250,-650),(-250,-845,650)),3,0,12⟩
/-- Rotation entry 891 in the panel certificates modulo 73. -/
def e73_891 : Entry := ⟨((530,-125,950),(-250,1030,275),(-925,-350,470)),3,0,63⟩
/-- Rotation entry 892 in the panel certificates modulo 73. -/
def e73_892 : Entry := ⟨((-945,540,120),(-36,177,-1080),(-552,-936,-135)),0,1,37⟩
/-- Rotation entry 893 in the panel certificates modulo 73. -/
def e73_893 : Entry := ⟨((-180,660,855),(972,-279,420),(-471,-828,540)),0,1,49⟩
/-- Rotation entry 894 in the panel certificates modulo 73. -/
def e73_894 : Entry := ⟨((-898,-614,125),(-590,755,-530),(-211,502,950)),3,1,74⟩
/-- Rotation entry 895 in the panel certificates modulo 73. -/
def e73_895 : Entry := ⟨((0,1095,0),(-876,0,-657),(-657,0,876)),0,3,0⟩
/-- Rotation entry 896 in the panel certificates modulo 73. -/
def e73_896 : Entry := ⟨((365,730,730),(-146,803,-730),(1022,-146,-365)),4,4,0⟩
/-- Rotation entry 897 in the panel certificates modulo 73. -/
def e73_897 : Entry := ⟨((0,825,720),(-1095,0,0),(0,720,-825)),0,0,17⟩
/-- Rotation entry 898 in the panel certificates modulo 73. -/
def e73_898 : Entry := ⟨((1030,-365,70),(310,730,-755),(205,730,790)),1,0,3⟩
/-- Rotation entry 899 in the panel certificates modulo 73. -/
def e73_899 : Entry := ⟨((-115,770,770),(770,605,-490),(-770,490,-605)),1,0,13⟩
/-- Rotation entry 900 in the panel certificates modulo 73. -/
def e73_900 : Entry := ⟨((-365,730,730),(70,790,-755),(1030,205,310)),1,0,20⟩
/-- Rotation entry 901 in the panel certificates modulo 73. -/
def e73_901 : Entry := ⟨((-1030,350,125),(-250,-925,530),(275,470,950)),1,0,30⟩
/-- Rotation entry 902 in the panel certificates modulo 73. -/
def e73_902 : Entry := ⟨((-370,845,590),(-685,-670,530),(-770,190,-755)),1,0,45⟩
/-- Rotation entry 903 in the panel certificates modulo 73. -/
def e73_903 : Entry := ⟨((125,950,530),(350,470,-925),(-1030,275,-250)),1,0,47⟩
/-- Rotation entry 904 in the panel certificates modulo 73. -/
def e73_904 : Entry := ⟨((96,972,495),(-153,504,-960),(-1080,15,180)),0,4,6⟩
/-- Rotation entry 905 in the panel certificates modulo 73. -/
def e73_905 : Entry := ⟨((504,903,360),(-228,504,-945),(945,-360,-420)),0,4,25⟩
/-- Rotation entry 906 in the panel certificates modulo 73. -/
def e73_906 : Entry := ⟨((432,849,-540),(999,-432,120),(120,540,945)),0,4,29⟩
/-- Rotation entry 907 in the panel certificates modulo 73. -/
def e73_907 : Entry := ⟨((420,540,855),(972,-471,-180),(-279,-828,660)),0,4,36⟩
/-- Rotation entry 908 in the panel certificates modulo 73. -/
def e73_908 : Entry := ⟨((-576,-432,825),(-657,876,0),(660,495,720)),0,4,59⟩
/-- Rotation entry 909 in the panel certificates modulo 73. -/
def e73_909 : Entry := ⟨((180,960,495),(-1041,288,-180),(-288,-441,960)),0,4,61⟩
/-- Rotation entry 910 in the panel certificates modulo 73. -/
def e73_910 : Entry := ⟨((-365,70,1030),(-730,755,-310),(730,790,205)),1,0,17⟩
/-- Rotation entry 911 in the panel certificates modulo 73. -/
def e73_911 : Entry := ⟨((825,-720,0),(576,660,-657),(432,495,876)),0,2,4⟩
/-- Rotation entry 912 in the panel certificates modulo 73. -/
def e73_912 : Entry := ⟨((-783,120,756),(-744,135,-792),(180,1080,15)),0,2,14⟩
/-- Rotation entry 913 in the panel certificates modulo 73. -/
def e73_913 : Entry := ⟨((999,120,432),(-432,540,849),(-120,-945,540)),0,2,25⟩
/-- Rotation entry 914 in the panel certificates modulo 73. -/
def e73_914 : Entry := ⟨((-471,180,972),(-828,-660,-279),(-540,855,-420)),0,2,29⟩
/-- Rotation entry 915 in the panel certificates modulo 73. -/
def e73_915 : Entry := ⟨((720,495,660),(792,-660,-369),(-231,-720,792)),0,2,51⟩
/-- Rotation entry 916 in the panel certificates modulo 73. -/
def e73_916 : Entry := ⟨((-650,-250,845),(-595,-650,-650),(650,-845,250)),4,0,13⟩
/-- Rotation entry 917 in the panel certificates modulo 73. -/
def e73_917 : Entry := ⟨((250,-925,530),(1030,350,125),(275,-470,-950)),4,0,23⟩
/-- Rotation entry 918 in the panel certificates modulo 73. -/
def e73_918 : Entry := ⟨((-730,-365,730),(-790,70,-755),(205,-1030,-310)),4,0,32⟩
/-- Rotation entry 919 in the panel certificates modulo 73. -/
def e73_919 : Entry := ⟨((-770,-190,755),(370,845,590),(685,-670,530)),4,0,48⟩
/-- Rotation entry 920 in the panel certificates modulo 73. -/
def e73_920 : Entry := ⟨((-670,-530,685),(-845,590,-370),(190,755,770)),4,0,60⟩
/-- Rotation entry 921 in the panel certificates modulo 73. -/
def e73_921 : Entry := ⟨((-850,-350,595),(350,595,850),(595,-850,350)),4,0,68⟩
/-- Rotation entry 922 in the panel certificates modulo 73. -/
def e73_922 : Entry := ⟨((-540,420,855),(684,855,12),(663,-540,684)),0,2,28⟩
/-- Rotation entry 923 in the panel certificates modulo 73. -/
def e73_923 : Entry := ⟨((-504,360,903),(945,420,360),(228,-945,504)),0,2,31⟩
/-- Rotation entry 924 in the panel certificates modulo 73. -/
def e73_924 : Entry := ⟨((783,120,756),(744,135,-792),(-180,1080,15)),0,3,15⟩
/-- Rotation entry 925 in the panel certificates modulo 73. -/
def e73_925 : Entry := ⟨((-58,-230,1069),(845,670,190),(-694,835,142)),4,3,72⟩
/-- Rotation entry 926 in the panel certificates modulo 73. -/
def e73_926 : Entry := ⟨((0,1095,0),(876,0,-657),(657,0,876)),0,2,0⟩
/-- Rotation entry 927 in the panel certificates modulo 73. -/
def e73_927 : Entry := ⟨((-365,730,730),(146,803,-730),(-1022,-146,-365)),1,1,0⟩
/-- Rotation entry 928 in the panel certificates modulo 73. -/
def e73_928 : Entry := ⟨((-1030,-365,70),(-310,730,-755),(-205,730,790)),4,0,2⟩
/-- Rotation entry 929 in the panel certificates modulo 73. -/
def e73_929 : Entry := ⟨((115,770,770),(-770,605,-490),(770,490,-605)),4,0,16⟩
/-- Rotation entry 930 in the panel certificates modulo 73. -/
def e73_930 : Entry := ⟨((365,730,730),(-70,790,-755),(-1030,205,310)),4,0,21⟩
/-- Rotation entry 931 in the panel certificates modulo 73. -/
def e73_931 : Entry := ⟨((1030,350,125),(250,-925,530),(-275,470,950)),4,0,23⟩
/-- Rotation entry 932 in the panel certificates modulo 73. -/
def e73_932 : Entry := ⟨((-125,950,530),(-350,470,-925),(1030,275,-250)),4,0,46⟩
/-- Rotation entry 933 in the panel certificates modulo 73. -/
def e73_933 : Entry := ⟨((370,845,590),(685,-670,530),(770,190,-755)),4,0,48⟩
/-- Rotation entry 934 in the panel certificates modulo 73. -/
def e73_934 : Entry := ⟨((-96,972,495),(153,504,-960),(1080,15,180)),0,1,11⟩
/-- Rotation entry 935 in the panel certificates modulo 73. -/
def e73_935 : Entry := ⟨((-432,849,-540),(-999,-432,120),(-120,540,945)),0,1,24⟩
/-- Rotation entry 936 in the panel certificates modulo 73. -/
def e73_936 : Entry := ⟨((-504,903,360),(228,504,-945),(-945,-360,-420)),0,1,28⟩
/-- Rotation entry 937 in the panel certificates modulo 73. -/
def e73_937 : Entry := ⟨((-420,540,855),(-972,-471,-180),(279,-828,660)),0,1,33⟩
/-- Rotation entry 938 in the panel certificates modulo 73. -/
def e73_938 : Entry := ⟨((-180,960,495),(1041,288,-180),(288,-441,960)),0,1,56⟩
/-- Rotation entry 939 in the panel certificates modulo 73. -/
def e73_939 : Entry := ⟨((576,-432,825),(657,876,0),(-660,495,720)),0,1,58⟩
/-- Rotation entry 940 in the panel certificates modulo 73. -/
def e73_940 : Entry := ⟨((365,70,1030),(730,755,-310),(-730,790,205)),4,0,17⟩
/-- Rotation entry 941 in the panel certificates modulo 73. -/
def e73_941 : Entry := ⟨((36,660,873),(-252,855,-636),(1065,180,-180)),0,2,15⟩
/-- Rotation entry 942 in the panel certificates modulo 73. -/
def e73_942 : Entry := ⟨((650,-250,845),(595,-650,-650),(-650,-845,250)),1,0,16⟩
/-- Rotation entry 943 in the panel certificates modulo 73. -/
def e73_943 : Entry := ⟨((-250,-925,530),(-1030,350,125),(-275,-470,-950)),1,0,30⟩
/-- Rotation entry 944 in the panel certificates modulo 73. -/
def e73_944 : Entry := ⟨((730,-365,730),(790,70,-755),(-205,-1030,-310)),1,0,37⟩
/-- Rotation entry 945 in the panel certificates modulo 73. -/
def e73_945 : Entry := ⟨((770,-190,755),(-370,845,590),(-685,-670,530)),1,0,45⟩
/-- Rotation entry 946 in the panel certificates modulo 73. -/
def e73_946 : Entry := ⟨((670,-530,685),(845,590,-370),(-190,755,770)),1,0,57⟩
/-- Rotation entry 947 in the panel certificates modulo 73. -/
def e73_947 : Entry := ⟨((850,-350,595),(-350,595,850),(-595,-850,350)),1,0,69⟩
/-- Rotation entry 948 in the panel certificates modulo 73. -/
def e73_948 : Entry := ⟨((-252,-855,-636),(1065,-180,-180),(36,-660,873)),0,2,13⟩
/-- Rotation entry 949 in the panel certificates modulo 73. -/
def e73_949 : Entry := ⟨((279,-420,972),(828,-540,-471),(660,855,180)),0,2,53⟩
/-- Rotation entry 950 in the panel certificates modulo 73. -/
def e73_950 : Entry := ⟨((-660,-495,720),(369,660,792),(-792,720,-231)),0,2,56⟩
/-- Rotation entry 951 in the panel certificates modulo 73. -/
def e73_951 : Entry := ⟨((540,420,855),(-684,855,12),(-663,-540,684)),0,3,25⟩
/-- Rotation entry 952 in the panel certificates modulo 73. -/
def e73_952 : Entry := ⟨((504,360,903),(-945,420,360),(-228,-945,504)),0,3,38⟩
/-- Rotation entry 953 in the panel certificates modulo 73. -/
def e73_953 : Entry := ⟨((58,-230,1069),(-845,670,190),(694,835,142)),1,2,73⟩
/-- Rotation entry 954 in the panel certificates modulo 73. -/
def e73_954 : Entry := ⟨((0,1095,0),(0,0,1095),(1095,0,0)),0,0,0⟩
/-- Rotation entry 955 in the panel certificates modulo 73. -/
def e73_955 : Entry := ⟨((0,0,1095),(0,1095,0),(1095,0,0)),0,0,0⟩
/-- Rotation entry 956 in the panel certificates modulo 73. -/
def e73_956 : Entry := ⟨((365,-730,-730),(-730,365,-730),(-730,-730,365)),1,0,0⟩
/-- Rotation entry 957 in the panel certificates modulo 73. -/
def e73_957 : Entry := ⟨((730,730,365),(-730,365,730),(365,-730,730)),2,0,0⟩
/-- Rotation entry 958 in the panel certificates modulo 73. -/
def e73_958 : Entry := ⟨((730,365,730),(-730,730,365),(365,730,-730)),3,0,0⟩
/-- Rotation entry 959 in the panel certificates modulo 73. -/
def e73_959 : Entry := ⟨((730,365,-730),(-365,-730,-730),(-730,730,-365)),4,0,0⟩
/-- Rotation entry 960 in the panel certificates modulo 73. -/
def e73_960 : Entry := ⟨((0,0,-1095),(657,876,0),(876,-657,0)),0,1,0⟩
/-- Rotation entry 961 in the panel certificates modulo 73. -/
def e73_961 : Entry := ⟨((0,-1095,0),(657,0,876),(876,0,-657)),0,2,0⟩
/-- Rotation entry 962 in the panel certificates modulo 73. -/
def e73_962 : Entry := ⟨((1095,0,0),(0,-876,657),(0,-657,-876)),0,5,0⟩
/-- Rotation entry 963 in the panel certificates modulo 73. -/
def e73_963 : Entry := ⟨((1095,0,0),(0,657,-876),(0,-876,-657)),0,6,0⟩
/-- Rotation entry 964 in the panel certificates modulo 73. -/
def e73_964 : Entry := ⟨((365,-730,730),(-1022,-365,146),(146,-730,-803)),2,3,0⟩
/-- Rotation entry 965 in the panel certificates modulo 73. -/
def e73_965 : Entry := ⟨((365,730,-730),(-1022,146,-365),(146,-803,-730)),3,4,0⟩
/-- Rotation entry 966 in the panel certificates modulo 73. -/
def e73_966 : Entry := ⟨((146,730,-803),(365,730,730),(1022,-365,-146)),4,3,0⟩
/-- Rotation entry 967 in the panel certificates modulo 73. -/
def e73_967 : Entry := ⟨((146,-803,730),(365,730,730),(1022,-146,-365)),4,4,0⟩
/-- Rotation entry 968 in the panel certificates modulo 73. -/
def e73_968 : Entry := ⟨((825,0,-720),(0,1095,0),(720,0,825)),0,0,3⟩
/-- Rotation entry 969 in the panel certificates modulo 73. -/
def e73_969 : Entry := ⟨((825,-720,0),(0,0,1095),(720,825,0)),0,0,4⟩
/-- Rotation entry 970 in the panel certificates modulo 73. -/
def e73_970 : Entry := ⟨((180,180,-1065),(-15,1080,180),(1080,-15,180)),0,0,5⟩
/-- Rotation entry 971 in the panel certificates modulo 73. -/
def e73_971 : Entry := ⟨((1080,-15,-180),(-15,1080,-180),(-180,-180,-1065)),0,0,6⟩
/-- Rotation entry 972 in the panel certificates modulo 73. -/
def e73_972 : Entry := ⟨((180,-1065,180),(-15,180,1080),(1080,180,-15)),0,0,7⟩
/-- Rotation entry 973 in the panel certificates modulo 73. -/
def e73_973 : Entry := ⟨((180,-1065,-180),(-1080,-180,-15),(-15,180,-1080)),0,0,8⟩
/-- Rotation entry 974 in the panel certificates modulo 73. -/
def e73_974 : Entry := ⟨((1080,-180,-15),(-15,-180,1080),(-180,-1065,-180)),0,0,9⟩
/-- Rotation entry 975 in the panel certificates modulo 73. -/
def e73_975 : Entry := ⟨((-180,-1065,180),(15,180,1080),(1080,-180,15)),0,0,10⟩
/-- Rotation entry 976 in the panel certificates modulo 73. -/
def e73_976 : Entry := ⟨((180,-180,-1065),(-1080,-15,-180),(-15,-1080,180)),0,0,11⟩
/-- Rotation entry 977 in the panel certificates modulo 73. -/
def e73_977 : Entry := ⟨((-180,180,-1065),(15,1080,180),(1080,15,-180)),0,0,12⟩
/-- Rotation entry 978 in the panel certificates modulo 73. -/
def e73_978 : Entry := ⟨((1065,-180,-180),(180,-15,1080),(180,1080,-15)),0,0,13⟩
/-- Rotation entry 979 in the panel certificates modulo 73. -/
def e73_979 : Entry := ⟨((0,-825,-720),(0,-720,825),(1095,0,0)),0,0,17⟩
/-- Rotation entry 980 in the panel certificates modulo 73. -/
def e73_980 : Entry := ⟨((0,-720,-825),(0,825,-720),(1095,0,0)),0,0,18⟩
/-- Rotation entry 981 in the panel certificates modulo 73. -/
def e73_981 : Entry := ⟨((855,540,420),(-540,120,945),(420,-945,360)),0,0,19⟩
/-- Rotation entry 982 in the panel certificates modulo 73. -/
def e73_982 : Entry := ⟨((855,420,-540),(-540,945,-120),(-420,-360,-945)),0,0,20⟩
/-- Rotation entry 983 in the panel certificates modulo 73. -/
def e73_983 : Entry := ⟨((360,420,-945),(420,855,540),(945,-540,120)),0,0,23⟩
/-- Rotation entry 984 in the panel certificates modulo 73. -/
def e73_984 : Entry := ⟨((945,-420,360),(540,855,-420),(120,-540,-945)),0,0,24⟩
/-- Rotation entry 985 in the panel certificates modulo 73. -/
def e73_985 : Entry := ⟨((-120,-945,540),(540,420,855),(945,-360,-420)),0,0,25⟩
/-- Rotation entry 986 in the panel certificates modulo 73. -/
def e73_986 : Entry := ⟨((945,120,540),(-360,945,420),(-420,-540,855)),0,0,26⟩
/-- Rotation entry 987 in the panel certificates modulo 73. -/
def e73_987 : Entry := ⟨((945,-120,-540),(360,945,420),(420,-540,855)),0,0,27⟩
/-- Rotation entry 988 in the panel certificates modulo 73. -/
def e73_988 : Entry := ⟨((120,-945,540),(945,360,420),(540,-420,-855)),0,0,28⟩
/-- Rotation entry 989 in the panel certificates modulo 73. -/
def e73_989 : Entry := ⟨((120,540,-945),(945,420,360),(540,-855,-420)),0,0,31⟩
/-- Rotation entry 990 in the panel certificates modulo 73. -/
def e73_990 : Entry := ⟨((945,540,120),(-360,420,945),(-420,855,-540)),0,0,32⟩
/-- Rotation entry 991 in the panel certificates modulo 73. -/
def e73_991 : Entry := ⟨((945,360,-420),(540,-420,855),(120,-945,-540)),0,0,34⟩
/-- Rotation entry 992 in the panel certificates modulo 73. -/
def e73_992 : Entry := ⟨((360,-945,420),(420,540,855),(945,120,-540)),0,0,36⟩
/-- Rotation entry 993 in the panel certificates modulo 73. -/
def e73_993 : Entry := ⟨((945,-540,-120),(360,420,945),(420,855,-540)),0,0,37⟩
/-- Rotation entry 994 in the panel certificates modulo 73. -/
def e73_994 : Entry := ⟨((-120,540,-945),(540,855,420),(945,-420,-360)),0,0,38⟩
/-- Rotation entry 995 in the panel certificates modulo 73. -/
def e73_995 : Entry := ⟨((855,-540,420),(-540,-120,945),(-420,-945,-360)),0,0,40⟩
/-- Rotation entry 996 in the panel certificates modulo 73. -/
def e73_996 : Entry := ⟨((855,420,540),(-540,945,120),(420,360,-945)),0,0,42⟩
/-- Rotation entry 997 in the panel certificates modulo 73. -/
def e73_997 : Entry := ⟨((720,-495,660),(-660,180,855),(495,960,180)),0,0,43⟩
/-- Rotation entry 998 in the panel certificates modulo 73. -/
def e73_998 : Entry := ⟨((495,720,-660),(-960,495,-180),(-180,-660,-855)),0,0,44⟩
/-- Rotation entry 999 in the panel certificates modulo 73. -/
def e73_999 : Entry := ⟨((960,-180,-495),(495,660,720),(-180,855,-660)),0,0,45⟩
/-- Rotation entry 1000 in the panel certificates modulo 73. -/
def e73_1000 : Entry := ⟨((495,180,-960),(-720,-660,-495),(-660,855,-180)),0,0,46⟩
/-- Rotation entry 1001 in the panel certificates modulo 73. -/
def e73_1001 : Entry := ⟨((720,-660,-495),(-495,180,-960),(-660,-855,180)),0,0,47⟩
/-- Rotation entry 1002 in the panel certificates modulo 73. -/
def e73_1002 : Entry := ⟨((960,180,495),(180,855,-660),(495,-660,-720)),0,0,48⟩
/-- Rotation entry 1003 in the panel certificates modulo 73. -/
def e73_1003 : Entry := ⟨((960,495,-180),(-495,720,-660),(-180,660,855)),0,0,49⟩
/-- Rotation entry 1004 in the panel certificates modulo 73. -/
def e73_1004 : Entry := ⟨((660,180,855),(-720,-495,660),(495,-960,-180)),0,0,50⟩
/-- Rotation entry 1005 in the panel certificates modulo 73. -/
def e73_1005 : Entry := ⟨((495,-960,180),(-720,-495,-660),(-660,-180,855)),0,0,51⟩
/-- Rotation entry 1006 in the panel certificates modulo 73. -/
def e73_1006 : Entry := ⟨((720,660,-495),(-660,855,180),(495,180,960)),0,0,52⟩
/-- Rotation entry 1007 in the panel certificates modulo 73. -/
def e73_1007 : Entry := ⟨((660,855,180),(-720,660,-495),(495,-180,-960)),0,0,53⟩
/-- Rotation entry 1008 in the panel certificates modulo 73. -/
def e73_1008 : Entry := ⟨((720,-495,-660),(-495,-960,180),(-660,180,-855)),0,0,54⟩
/-- Rotation entry 1009 in the panel certificates modulo 73. -/
def e73_1009 : Entry := ⟨((855,-660,180),(-180,-495,-960),(-660,-720,495)),0,0,55⟩
/-- Rotation entry 1010 in the panel certificates modulo 73. -/
def e73_1010 : Entry := ⟨((855,-180,660),(-660,-495,720),(180,-960,-495)),0,0,56⟩
/-- Rotation entry 1011 in the panel certificates modulo 73. -/
def e73_1011 : Entry := ⟨((855,180,660),(-180,-960,495),(660,-495,-720)),0,0,58⟩
/-- Rotation entry 1012 in the panel certificates modulo 73. -/
def e73_1012 : Entry := ⟨((855,660,180),(-180,495,-960),(660,-720,-495)),0,0,60⟩
/-- Rotation entry 1013 in the panel certificates modulo 73. -/
def e73_1013 : Entry := ⟨((855,180,-660),(-180,-960,-495),(-660,495,-720)),0,0,61⟩
/-- Rotation entry 1014 in the panel certificates modulo 73. -/
def e73_1014 : Entry := ⟨((855,660,-180),(-660,720,-495),(180,-495,-960)),0,0,62⟩
/-- Rotation entry 1015 in the panel certificates modulo 73. -/
def e73_1015 : Entry := ⟨((960,-495,-180),(495,720,660),(-180,-660,855)),0,0,63⟩
/-- Rotation entry 1016 in the panel certificates modulo 73. -/
def e73_1016 : Entry := ⟨((960,-180,495),(-495,-660,720),(-180,855,660)),0,0,64⟩
/-- Rotation entry 1017 in the panel certificates modulo 73. -/
def e73_1017 : Entry := ⟨((495,-660,720),(-960,-180,495),(-180,-855,-660)),0,0,65⟩
/-- Rotation entry 1018 in the panel certificates modulo 73. -/
def e73_1018 : Entry := ⟨((960,495,180),(180,-660,855),(495,-720,-660)),0,0,66⟩
/-- Rotation entry 1019 in the panel certificates modulo 73. -/
def e73_1019 : Entry := ⟨((1080,-135,120),(120,1080,135),(135,120,-1080)),0,0,68⟩
/-- Rotation entry 1020 in the panel certificates modulo 73. -/
def e73_1020 : Entry := ⟨((1080,120,135),(-120,-135,1080),(-135,1080,120)),0,0,70⟩
/-- Rotation entry 1021 in the panel certificates modulo 73. -/
def e73_1021 : Entry := ⟨((1080,120,-135),(120,135,1080),(135,-1080,120)),0,0,71⟩
/-- Rotation entry 1022 in the panel certificates modulo 73. -/
def e73_1022 : Entry := ⟨((1080,135,120),(-120,1080,-135),(-135,120,1080)),0,0,73⟩
/-- Rotation entry 1023 in the panel certificates modulo 73. -/
def e73_1023 : Entry := ⟨((790,205,-730),(-755,310,-730),(70,1030,365)),2,0,1⟩
/-- Rotation entry 1024 in the panel certificates modulo 73. -/
def e73_1024 : Entry := ⟨((890,-595,-230),(-355,-790,670),(530,470,835)),2,0,16⟩
/-- Rotation entry 1025 in the panel certificates modulo 73. -/
def e73_1025 : Entry := ⟨((-110,355,-1030),(-205,1010,370),(1070,230,-35)),2,0,21⟩
/-- Rotation entry 1026 in the panel certificates modulo 73. -/
def e73_1026 : Entry := ⟨((1010,-205,370),(230,1070,-35),(-355,110,1030)),2,0,30⟩
/-- Rotation entry 1027 in the panel certificates modulo 73. -/
def e73_1027 : Entry := ⟨((205,310,-1030),(730,730,365),(790,-755,-70)),2,0,33⟩
/-- Rotation entry 1028 in the panel certificates modulo 73. -/
def e73_1028 : Entry := ⟨((350,-1030,-125),(-925,-250,-530),(470,275,-950)),2,0,39⟩
/-- Rotation entry 1029 in the panel certificates modulo 73. -/
def e73_1029 : Entry := ⟨((355,-890,530),(-670,230,835),(790,595,470)),2,0,41⟩
/-- Rotation entry 1030 in the panel certificates modulo 73. -/
def e73_1030 : Entry := ⟨((910,130,-595),(605,-70,910),(-70,1085,130)),2,0,57⟩
/-- Rotation entry 1031 in the panel certificates modulo 73. -/
def e73_1031 : Entry := ⟨((595,-350,-850),(-350,850,-595),(850,595,350)),2,0,67⟩
/-- Rotation entry 1032 in the panel certificates modulo 73. -/
def e73_1032 : Entry := ⟨((845,-670,190),(-370,-685,-770),(590,530,-755)),2,0,69⟩
/-- Rotation entry 1033 in the panel certificates modulo 73. -/
def e73_1033 : Entry := ⟨((755,590,-530),(770,-370,685),(190,-845,-670)),2,0,72⟩
/-- Rotation entry 1034 in the panel certificates modulo 73. -/
def e73_1034 : Entry := ⟨((530,590,-755),(-670,845,190),(685,370,770)),2,0,74⟩
/-- Rotation entry 1035 in the panel certificates modulo 73. -/
def e73_1035 : Entry := ⟨((790,-730,205),(-755,-730,310),(70,365,1030)),3,0,2⟩
/-- Rotation entry 1036 in the panel certificates modulo 73. -/
def e73_1036 : Entry := ⟨((890,-230,-595),(-355,670,-790),(530,835,470)),3,0,16⟩
/-- Rotation entry 1037 in the panel certificates modulo 73. -/
def e73_1037 : Entry := ⟨((355,530,-890),(-670,835,230),(790,470,595)),3,0,21⟩
/-- Rotation entry 1038 in the panel certificates modulo 73. -/
def e73_1038 : Entry := ⟨((350,-125,-1030),(-925,-530,-250),(470,-950,275)),3,0,22⟩
/-- Rotation entry 1039 in the panel certificates modulo 73. -/
def e73_1039 : Entry := ⟨((205,-1030,310),(730,365,730),(790,-70,-755)),3,0,30⟩
/-- Rotation entry 1040 in the panel certificates modulo 73. -/
def e73_1040 : Entry := ⟨((1010,370,-205),(230,-35,1070),(-355,1030,110)),3,0,33⟩
/-- Rotation entry 1041 in the panel certificates modulo 73. -/
def e73_1041 : Entry := ⟨((1070,-35,230),(110,1030,-355),(-205,370,1010)),3,0,41⟩
/-- Rotation entry 1042 in the panel certificates modulo 73. -/
def e73_1042 : Entry := ⟨((910,-595,130),(605,910,-70),(-70,130,1085)),3,0,59⟩
/-- Rotation entry 1043 in the panel certificates modulo 73. -/
def e73_1043 : Entry := ⟨((755,-530,590),(770,685,-370),(190,-670,-845)),3,0,67⟩
/-- Rotation entry 1044 in the panel certificates modulo 73. -/
def e73_1044 : Entry := ⟨((530,-755,590),(-670,190,845),(685,770,370)),3,0,69⟩
/-- Rotation entry 1045 in the panel certificates modulo 73. -/
def e73_1045 : Entry := ⟨((595,-850,-350),(-350,-595,850),(850,350,595)),3,0,72⟩
/-- Rotation entry 1046 in the panel certificates modulo 73. -/
def e73_1046 : Entry := ⟨((845,190,-670),(-370,-770,-685),(590,-755,530)),3,0,74⟩
/-- Rotation entry 1047 in the panel certificates modulo 73. -/
def e73_1047 : Entry := ⟨((825,720,0),(-432,495,876),(-576,660,-657)),0,3,1⟩
/-- Rotation entry 1048 in the panel certificates modulo 73. -/
def e73_1048 : Entry := ⟨((1065,-180,180),(-252,-855,636),(36,-660,-873)),0,3,14⟩
/-- Rotation entry 1049 in the panel certificates modulo 73. -/
def e73_1049 : Entry := ⟨((180,-1080,-15),(783,120,756),(744,135,-792)),0,3,15⟩
/-- Rotation entry 1050 in the panel certificates modulo 73. -/
def e73_1050 : Entry := ⟨((945,420,-360),(-504,360,-903),(228,-945,-504)),0,3,29⟩
/-- Rotation entry 1051 in the panel certificates modulo 73. -/
def e73_1051 : Entry := ⟨((-120,-945,-540),(432,-540,849),(999,120,-432)),0,3,35⟩
/-- Rotation entry 1052 in the panel certificates modulo 73. -/
def e73_1052 : Entry := ⟨((657,0,-876),(-576,825,-432),(-660,-720,-495)),0,3,57⟩
/-- Rotation entry 1053 in the panel certificates modulo 73. -/
def e73_1053 : Entry := ⟨((825,0,720),(-432,876,495),(-576,-657,660)),0,4,2⟩
/-- Rotation entry 1054 in the panel certificates modulo 73. -/
def e73_1054 : Entry := ⟨((180,-15,-1080),(783,756,120),(744,-792,135)),0,4,14⟩
/-- Rotation entry 1055 in the panel certificates modulo 73. -/
def e73_1055 : Entry := ⟨((1065,180,-180),(-252,636,-855),(36,-873,-660)),0,4,15⟩
/-- Rotation entry 1056 in the panel certificates modulo 73. -/
def e73_1056 : Entry := ⟨((-120,-540,-945),(432,849,-540),(999,-432,120)),0,4,29⟩
/-- Rotation entry 1057 in the panel certificates modulo 73. -/
def e73_1057 : Entry := ⟨((945,-360,420),(-504,-903,360),(228,-504,-945)),0,4,35⟩
/-- Rotation entry 1058 in the panel certificates modulo 73. -/
def e73_1058 : Entry := ⟨((657,-876,0),(-576,-432,825),(-660,-495,-720)),0,4,59⟩
/-- Rotation entry 1059 in the panel certificates modulo 73. -/
def e73_1059 : Entry := ⟨((730,-730,365),(-365,-730,-730),(-730,-365,730)),4,0,0⟩
/-- Rotation entry 1060 in the panel certificates modulo 73. -/
def e73_1060 : Entry := ⟨((0,-1095,0),(-657,0,876),(-876,0,-657)),0,3,0⟩
/-- Rotation entry 1061 in the panel certificates modulo 73. -/
def e73_1061 : Entry := ⟨((0,0,-1095),(-657,876,0),(-876,-657,0)),0,4,0⟩
/-- Rotation entry 1062 in the panel certificates modulo 73. -/
def e73_1062 : Entry := ⟨((-365,-730,-730),(730,-730,365),(730,365,-730)),4,0,0⟩
/-- Rotation entry 1063 in the panel certificates modulo 73. -/
def e73_1063 : Entry := ⟨((876,657,0),(657,-876,0),(0,0,-1095)),0,4,0⟩
/-- Rotation entry 1064 in the panel certificates modulo 73. -/
def e73_1064 : Entry := ⟨((180,180,-1065),(-15,1080,180),(-1080,15,-180)),0,0,5⟩
/-- Rotation entry 1065 in the panel certificates modulo 73. -/
def e73_1065 : Entry := ⟨((0,825,-720),(0,-720,-825),(1095,0,0)),0,0,18⟩
/-- Rotation entry 1066 in the panel certificates modulo 73. -/
def e73_1066 : Entry := ⟨((945,360,-420),(540,-420,855),(-120,945,540)),0,0,34⟩
/-- Rotation entry 1067 in the panel certificates modulo 73. -/
def e73_1067 : Entry := ⟨((-120,540,-945),(-945,420,360),(-540,-855,-420)),0,0,38⟩
/-- Rotation entry 1068 in the panel certificates modulo 73. -/
def e73_1068 : Entry := ⟨((495,180,-960),(720,660,495),(-660,855,-180)),0,0,46⟩
/-- Rotation entry 1069 in the panel certificates modulo 73. -/
def e73_1069 : Entry := ⟨((720,495,-660),(660,180,855),(-495,960,180)),0,0,50⟩
/-- Rotation entry 1070 in the panel certificates modulo 73. -/
def e73_1070 : Entry := ⟨((720,495,660),(495,-960,180),(660,180,-855)),0,0,51⟩
/-- Rotation entry 1071 in the panel certificates modulo 73. -/
def e73_1071 : Entry := ⟨((-180,-495,-960),(855,-660,180),(660,720,-495)),0,0,55⟩
/-- Rotation entry 1072 in the panel certificates modulo 73. -/
def e73_1072 : Entry := ⟨((855,-660,-180),(660,720,495),(180,495,-960)),0,0,57⟩
/-- Rotation entry 1073 in the panel certificates modulo 73. -/
def e73_1073 : Entry := ⟨((855,-180,-660),(660,495,720),(180,-960,495)),0,0,59⟩
/-- Rotation entry 1074 in the panel certificates modulo 73. -/
def e73_1074 : Entry := ⟨((960,180,-495),(180,855,660),(-495,660,-720)),0,0,65⟩
/-- Rotation entry 1075 in the panel certificates modulo 73. -/
def e73_1075 : Entry := ⟨((135,120,-1080),(-1080,135,-120),(120,1080,135)),0,0,68⟩
/-- Rotation entry 1076 in the panel certificates modulo 73. -/
def e73_1076 : Entry := ⟨((1080,120,135),(135,-1080,-120),(120,135,-1080)),0,0,70⟩
/-- Rotation entry 1077 in the panel certificates modulo 73. -/
def e73_1077 : Entry := ⟨((-135,-120,-1080),(-1080,135,120),(120,1080,-135)),0,0,72⟩
/-- Rotation entry 1078 in the panel certificates modulo 73. -/
def e73_1078 : Entry := ⟨((1080,-120,135),(-135,-1080,120),(120,-135,-1080)),0,0,74⟩
/-- Rotation entry 1079 in the panel certificates modulo 73. -/
def e73_1079 : Entry := ⟨((205,730,-790),(-1030,365,70),(-310,-730,-755)),2,0,2⟩
/-- Rotation entry 1080 in the panel certificates modulo 73. -/
def e73_1080 : Entry := ⟨((650,-595,-650),(-250,650,-845),(-845,-650,-250)),2,0,10⟩
/-- Rotation entry 1081 in the panel certificates modulo 73. -/
def e73_1081 : Entry := ⟨((35,230,-1070),(-370,1010,205),(-1030,-355,-110)),2,0,25⟩
/-- Rotation entry 1082 in the panel certificates modulo 73. -/
def e73_1082 : Entry := ⟨((230,1070,-35),(-1010,205,-370),(355,-110,-1030)),2,0,30⟩
/-- Rotation entry 1083 in the panel certificates modulo 73. -/
def e73_1083 : Entry := ⟨((790,595,470),(355,-890,530),(670,-230,-835)),2,0,41⟩
/-- Rotation entry 1084 in the panel certificates modulo 73. -/
def e73_1084 : Entry := ⟨((670,-355,790),(-835,-530,470),(230,-890,-595)),3,0,10⟩
/-- Rotation entry 1085 in the panel certificates modulo 73. -/
def e73_1085 : Entry := ⟨((950,-275,470),(-530,-250,925),(125,1030,350)),3,0,25⟩
/-- Rotation entry 1086 in the panel certificates modulo 73. -/
def e73_1086 : Entry := ⟨((-35,230,-1070),(370,1010,205),(1030,-355,-110)),3,0,28⟩
/-- Rotation entry 1087 in the panel certificates modulo 73. -/
def e73_1087 : Entry := ⟨((1030,-205,310),(70,-790,-755),(365,730,-730)),3,0,39⟩
/-- Rotation entry 1088 in the panel certificates modulo 73. -/
def e73_1088 : Entry := ⟨((1008,-360,231),(-81,420,1008),(-420,-945,360)),0,3,22⟩
/-- Rotation entry 1089 in the panel certificates modulo 73. -/
def e73_1089 : Entry := ⟨((999,-120,-432),(432,540,849),(120,-945,540)),0,3,28⟩
/-- Rotation entry 1090 in the panel certificates modulo 73. -/
def e73_1090 : Entry := ⟨((657,0,-876),(876,0,657),(0,1095,0)),0,3,0⟩
/-- Rotation entry 1091 in the panel certificates modulo 73. -/
def e73_1091 : Entry := ⟨((0,657,-876),(-1095,0,0),(0,876,657)),0,6,0⟩
/-- Rotation entry 1092 in the panel certificates modulo 73. -/
def e73_1092 : Entry := ⟨((420,-945,360),(855,540,420),(540,-120,-945)),0,0,19⟩
/-- Rotation entry 1093 in the panel certificates modulo 73. -/
def e73_1093 : Entry := ⟨((-495,180,-960),(-720,660,495),(660,855,-180)),0,0,47⟩
/-- Rotation entry 1094 in the panel certificates modulo 73. -/
def e73_1094 : Entry := ⟨((-530,-890,-355),(-470,595,-790),(835,-230,-670)),2,0,26⟩
/-- Rotation entry 1095 in the panel certificates modulo 73. -/
def e73_1095 : Entry := ⟨((125,530,-950),(-1030,-250,-275),(350,-925,-470)),2,0,43⟩
/-- Rotation entry 1096 in the panel certificates modulo 73. -/
def e73_1096 : Entry := ⟨((-370,845,-590),(-685,-670,-530),(770,-190,-755)),2,0,64⟩
/-- Rotation entry 1097 in the panel certificates modulo 73. -/
def e73_1097 : Entry := ⟨((850,595,350),(-350,850,-595),(595,-350,-850)),2,0,67⟩
/-- Rotation entry 1098 in the panel certificates modulo 73. -/
def e73_1098 : Entry := ⟨((190,770,-755),(-845,-370,-590),(670,-685,-530)),3,0,61⟩
/-- Rotation entry 1099 in the panel certificates modulo 73. -/
def e73_1099 : Entry := ⟨((595,-910,130),(-130,70,1085),(910,605,70)),3,0,64⟩
/-- Rotation entry 1100 in the panel certificates modulo 73. -/
def e73_1100 : Entry := ⟨((-15,-180,-1080),(504,-960,153),(972,495,-96)),0,3,10⟩
/-- Rotation entry 1101 in the panel certificates modulo 73. -/
def e73_1101 : Entry := ⟨((1065,180,180),(-36,-660,873),(252,-855,-636)),0,3,16⟩
/-- Rotation entry 1102 in the panel certificates modulo 73. -/
def e73_1102 : Entry := ⟨((945,120,540),(-36,1080,-177),(552,-135,-936)),0,3,26⟩
/-- Rotation entry 1103 in the panel certificates modulo 73. -/
def e73_1103 : Entry := ⟨((420,-945,-360),(1008,360,231),(81,420,-1008)),0,3,41⟩
/-- Rotation entry 1104 in the panel certificates modulo 73. -/
def e73_1104 : Entry := ⟨((-36,1065,-252),(873,180,636),(660,-180,-855)),0,3,43⟩
/-- Rotation entry 1105 in the panel certificates modulo 73. -/
def e73_1105 : Entry := ⟨((-135,-1080,-120),(-744,180,-783),(792,-15,-756)),0,3,67⟩
/-- Rotation entry 1106 in the panel certificates modulo 73. -/
def e73_1106 : Entry := ⟨((660,720,-495),(-855,660,-180),(180,495,960)),0,0,55⟩
/-- Rotation entry 1107 in the panel certificates modulo 73. -/
def e73_1107 : Entry := ⟨((1010,-355,-230),(205,-110,1070),(-370,-1030,-35)),2,0,51⟩
/-- Rotation entry 1108 in the panel certificates modulo 73. -/
def e73_1108 : Entry := ⟨((275,-950,470),(-250,-530,-925),(1030,125,-350)),3,0,26⟩
/-- Rotation entry 1109 in the panel certificates modulo 73. -/
def e73_1109 : Entry := ⟨((1030,-250,-275),(350,925,470),(-125,530,-950)),3,0,50⟩
/-- Rotation entry 1110 in the panel certificates modulo 73. -/
def e73_1110 : Entry := ⟨((1085,130,-70),(130,-595,910),(70,-910,-605)),3,0,51⟩
/-- Rotation entry 1111 in the panel certificates modulo 73. -/
def e73_1111 : Entry := ⟨((903,-360,-504),(504,945,228),(-360,420,-945)),0,3,30⟩
/-- Rotation entry 1112 in the panel certificates modulo 73. -/
def e73_1112 : Entry := ⟨((855,-420,-540),(684,540,663),(12,-855,684)),0,3,39⟩
/-- Rotation entry 1113 in the panel certificates modulo 73. -/
def e73_1113 : Entry := ⟨((-231,-720,-792),(792,-660,369),(720,495,-660)),0,3,50⟩
/-- Rotation entry 1114 in the panel certificates modulo 73. -/
def e73_1114 : Entry := ⟨((-365,-730,-730),(730,365,-730),(730,-730,365)),4,0,0⟩
/-- Rotation entry 1115 in the panel certificates modulo 73. -/
def e73_1115 : Entry := ⟨((180,-1065,180),(-15,180,1080),(-1080,-180,15)),0,0,7⟩
/-- Rotation entry 1116 in the panel certificates modulo 73. -/
def e73_1116 : Entry := ⟨((945,-420,360),(540,855,-420),(-120,540,945)),0,0,24⟩
/-- Rotation entry 1117 in the panel certificates modulo 73. -/
def e73_1117 : Entry := ⟨((-120,-945,540),(-945,360,420),(-540,-420,-855)),0,0,25⟩
/-- Rotation entry 1118 in the panel certificates modulo 73. -/
def e73_1118 : Entry := ⟨((960,-495,180),(180,660,855),(-495,-720,660)),0,0,44⟩
/-- Rotation entry 1119 in the panel certificates modulo 73. -/
def e73_1119 : Entry := ⟨((720,660,495),(495,180,-960),(660,-855,180)),0,0,46⟩
/-- Rotation entry 1120 in the panel certificates modulo 73. -/
def e73_1120 : Entry := ⟨((660,180,855),(720,495,-660),(495,-960,-180)),0,0,50⟩
/-- Rotation entry 1121 in the panel certificates modulo 73. -/
def e73_1121 : Entry := ⟨((720,-660,495),(660,855,180),(-495,180,960)),0,0,53⟩
/-- Rotation entry 1122 in the panel certificates modulo 73. -/
def e73_1122 : Entry := ⟨((660,-495,720),(-855,-180,660),(180,960,495)),0,0,61⟩
/-- Rotation entry 1123 in the panel certificates modulo 73. -/
def e73_1123 : Entry := ⟨((-135,-1080,-120),(-1080,120,135),(120,-135,1080)),0,0,67⟩
/-- Rotation entry 1124 in the panel certificates modulo 73. -/
def e73_1124 : Entry := ⟨((1080,135,-120),(-135,120,-1080),(120,-1080,-135)),0,0,69⟩
/-- Rotation entry 1125 in the panel certificates modulo 73. -/
def e73_1125 : Entry := ⟨((135,-1080,120),(-1080,-120,135),(120,135,1080)),0,0,71⟩
/-- Rotation entry 1126 in the panel certificates modulo 73. -/
def e73_1126 : Entry := ⟨((1080,135,120),(135,-120,-1080),(120,-1080,135)),0,0,73⟩
/-- Rotation entry 1127 in the panel certificates modulo 73. -/
def e73_1127 : Entry := ⟨((670,790,-355),(-835,470,-530),(230,-595,-890)),2,0,12⟩
/-- Rotation entry 1128 in the panel certificates modulo 73. -/
def e73_1128 : Entry := ⟨((1070,230,-35),(110,-355,1030),(-205,1010,370)),2,0,21⟩
/-- Rotation entry 1129 in the panel certificates modulo 73. -/
def e73_1129 : Entry := ⟨((70,-755,-790),(1030,310,-205),(365,-730,730)),2,0,22⟩
/-- Rotation entry 1130 in the panel certificates modulo 73. -/
def e73_1130 : Entry := ⟨((-35,-1070,230),(370,205,1010),(1030,-110,-355)),2,0,31⟩
/-- Rotation entry 1131 in the panel certificates modulo 73. -/
def e73_1131 : Entry := ⟨((530,-925,250),(125,350,1030),(950,470,-275)),2,0,38⟩
/-- Rotation entry 1132 in the panel certificates modulo 73. -/
def e73_1132 : Entry := ⟨((205,-790,730),(-1030,70,365),(-310,-755,-730)),3,0,1⟩
/-- Rotation entry 1133 in the panel certificates modulo 73. -/
def e73_1133 : Entry := ⟨((-250,-845,650),(845,250,650),(650,-650,-595)),3,0,12⟩
/-- Rotation entry 1134 in the panel certificates modulo 73. -/
def e73_1134 : Entry := ⟨((790,470,595),(355,530,-890),(670,-835,-230)),3,0,21⟩
/-- Rotation entry 1135 in the panel certificates modulo 73. -/
def e73_1135 : Entry := ⟨((230,-35,1070),(-1010,-370,205),(355,-1030,-110)),3,0,33⟩
/-- Rotation entry 1136 in the panel certificates modulo 73. -/
def e73_1136 : Entry := ⟨((35,-1070,230),(-370,205,1010),(-1030,-110,-355)),3,0,38⟩
/-- Rotation entry 1137 in the panel certificates modulo 73. -/
def e73_1137 : Entry := ⟨((999,-432,-120),(432,849,540),(120,540,-945)),0,4,31⟩
/-- Rotation entry 1138 in the panel certificates modulo 73. -/
def e73_1138 : Entry := ⟨((657,-876,0),(876,657,0),(0,0,1095)),0,4,0⟩
/-- Rotation entry 1139 in the panel certificates modulo 73. -/
def e73_1139 : Entry := ⟨((275,470,-950),(-250,-925,-530),(1030,-350,125)),2,0,32⟩
/-- Rotation entry 1140 in the panel certificates modulo 73. -/
def e73_1140 : Entry := ⟨((1085,-70,130),(130,910,-595),(70,-605,-910)),2,0,46⟩
/-- Rotation entry 1141 in the panel certificates modulo 73. -/
def e73_1141 : Entry := ⟨((1030,-275,-250),(350,470,925),(-125,-950,530)),2,0,53⟩
/-- Rotation entry 1142 in the panel certificates modulo 73. -/
def e73_1142 : Entry := ⟨((190,-755,770),(-845,-590,-370),(670,-530,-685)),2,0,55⟩
/-- Rotation entry 1143 in the panel certificates modulo 73. -/
def e73_1143 : Entry := ⟨((-530,-355,-890),(-470,-790,595),(835,-670,-230)),3,0,32⟩
/-- Rotation entry 1144 in the panel certificates modulo 73. -/
def e73_1144 : Entry := ⟨((1010,-230,-355),(205,1070,-110),(-370,-35,-1030)),3,0,46⟩
/-- Rotation entry 1145 in the panel certificates modulo 73. -/
def e73_1145 : Entry := ⟨((855,-540,-420),(684,663,540),(12,684,-855)),0,4,22⟩
/-- Rotation entry 1146 in the panel certificates modulo 73. -/
def e73_1146 : Entry := ⟨((903,-504,-360),(504,228,945),(-360,-945,420)),0,4,33⟩
/-- Rotation entry 1147 in the panel certificates modulo 73. -/
def e73_1147 : Entry := ⟨((1008,231,-360),(-81,1008,420),(-420,360,-945)),0,4,39⟩
/-- Rotation entry 1148 in the panel certificates modulo 73. -/
def e73_1148 : Entry := ⟨((-231,-792,-720),(792,369,-660),(720,-660,495)),0,4,53⟩
/-- Rotation entry 1149 in the panel certificates modulo 73. -/
def e73_1149 : Entry := ⟨((0,-876,657),(-1095,0,0),(0,657,876)),0,5,0⟩
/-- Rotation entry 1150 in the panel certificates modulo 73. -/
def e73_1150 : Entry := ⟨((420,360,-945),(855,420,540),(540,-945,-120)),0,0,42⟩
/-- Rotation entry 1151 in the panel certificates modulo 73. -/
def e73_1151 : Entry := ⟨((-495,-960,180),(-720,495,660),(660,-180,855)),0,0,54⟩
/-- Rotation entry 1152 in the panel certificates modulo 73. -/
def e73_1152 : Entry := ⟨((595,130,-910),(-130,1085,70),(910,70,605)),2,0,49⟩
/-- Rotation entry 1153 in the panel certificates modulo 73. -/
def e73_1153 : Entry := ⟨((-370,-590,845),(-685,-530,-670),(770,-755,-190)),3,0,49⟩
/-- Rotation entry 1154 in the panel certificates modulo 73. -/
def e73_1154 : Entry := ⟨((125,-950,530),(-1030,-275,-250),(350,-470,-925)),3,0,52⟩
/-- Rotation entry 1155 in the panel certificates modulo 73. -/
def e73_1155 : Entry := ⟨((850,350,595),(-350,-595,850),(595,-850,-350)),3,0,72⟩
/-- Rotation entry 1156 in the panel certificates modulo 73. -/
def e73_1156 : Entry := ⟨((-15,-1080,-180),(504,153,-960),(972,-96,495)),0,4,12⟩
/-- Rotation entry 1157 in the panel certificates modulo 73. -/
def e73_1157 : Entry := ⟨((1065,180,180),(-36,873,-660),(252,-636,-855)),0,4,16⟩
/-- Rotation entry 1158 in the panel certificates modulo 73. -/
def e73_1158 : Entry := ⟨((420,-360,-945),(1008,231,360),(81,-1008,420)),0,4,21⟩
/-- Rotation entry 1159 in the panel certificates modulo 73. -/
def e73_1159 : Entry := ⟨((945,540,120),(-36,-177,1080),(552,-936,-135)),0,4,32⟩
/-- Rotation entry 1160 in the panel certificates modulo 73. -/
def e73_1160 : Entry := ⟨((-36,-252,1065),(873,636,180),(660,-855,-180)),0,4,52⟩
/-- Rotation entry 1161 in the panel certificates modulo 73. -/
def e73_1161 : Entry := ⟨((-135,-120,-1080),(-744,-783,180),(792,-756,-15)),0,4,72⟩
/-- Rotation entry 1162 in the panel certificates modulo 73. -/
def e73_1162 : Entry := ⟨((0,1095,0),(0,0,1095),(-1095,0,0)),0,0,0⟩
/-- Rotation entry 1163 in the panel certificates modulo 73. -/
def e73_1163 : Entry := ⟨((0,0,1095),(0,1095,0),(-1095,0,0)),0,0,0⟩
/-- Rotation entry 1164 in the panel certificates modulo 73. -/
def e73_1164 : Entry := ⟨((-730,365,-730),(365,-730,-730),(730,730,-365)),1,0,0⟩
/-- Rotation entry 1165 in the panel certificates modulo 73. -/
def e73_1165 : Entry := ⟨((-730,365,730),(730,730,365),(365,-730,730)),2,0,0⟩
/-- Rotation entry 1166 in the panel certificates modulo 73. -/
def e73_1166 : Entry := ⟨((-730,730,365),(730,365,730),(365,730,-730)),3,0,0⟩
/-- Rotation entry 1167 in the panel certificates modulo 73. -/
def e73_1167 : Entry := ⟨((-1095,0,0),(0,-876,657),(0,-657,-876)),0,5,0⟩
/-- Rotation entry 1168 in the panel certificates modulo 73. -/
def e73_1168 : Entry := ⟨((-1095,0,0),(0,657,-876),(0,-876,-657)),0,6,0⟩
/-- Rotation entry 1169 in the panel certificates modulo 73. -/
def e73_1169 : Entry := ⟨((-146,-803,730),(-365,730,730),(-1022,-146,-365)),1,1,0⟩
/-- Rotation entry 1170 in the panel certificates modulo 73. -/
def e73_1170 : Entry := ⟨((-146,730,-803),(-365,730,730),(-1022,-365,-146)),1,2,0⟩
/-- Rotation entry 1171 in the panel certificates modulo 73. -/
def e73_1171 : Entry := ⟨((-365,730,-730),(1022,146,-365),(-146,-803,-730)),2,1,0⟩
/-- Rotation entry 1172 in the panel certificates modulo 73. -/
def e73_1172 : Entry := ⟨((-365,-730,730),(1022,-365,146),(-146,-730,-803)),3,2,0⟩
/-- Rotation entry 1173 in the panel certificates modulo 73. -/
def e73_1173 : Entry := ⟨((-825,-720,0),(0,0,1095),(-720,825,0)),0,0,1⟩
/-- Rotation entry 1174 in the panel certificates modulo 73. -/
def e73_1174 : Entry := ⟨((-825,0,-720),(0,1095,0),(-720,0,825)),0,0,2⟩
/-- Rotation entry 1175 in the panel certificates modulo 73. -/
def e73_1175 : Entry := ⟨((-180,-180,-1065),(1080,-15,-180),(15,-1080,180)),0,0,6⟩
/-- Rotation entry 1176 in the panel certificates modulo 73. -/
def e73_1176 : Entry := ⟨((-1080,-180,-15),(15,-180,1080),(180,-1065,-180)),0,0,8⟩
/-- Rotation entry 1177 in the panel certificates modulo 73. -/
def e73_1177 : Entry := ⟨((-180,-1065,-180),(1080,-180,-15),(15,180,-1080)),0,0,9⟩
/-- Rotation entry 1178 in the panel certificates modulo 73. -/
def e73_1178 : Entry := ⟨((-180,-1065,180),(15,180,1080),(-1080,180,-15)),0,0,10⟩
/-- Rotation entry 1179 in the panel certificates modulo 73. -/
def e73_1179 : Entry := ⟨((-1080,-15,-180),(15,1080,-180),(180,-180,-1065)),0,0,11⟩
/-- Rotation entry 1180 in the panel certificates modulo 73. -/
def e73_1180 : Entry := ⟨((-180,180,-1065),(15,1080,180),(-1080,-15,180)),0,0,12⟩
/-- Rotation entry 1181 in the panel certificates modulo 73. -/
def e73_1181 : Entry := ⟨((-1065,-180,-180),(-180,-15,1080),(-180,1080,-15)),0,0,16⟩
/-- Rotation entry 1182 in the panel certificates modulo 73. -/
def e73_1182 : Entry := ⟨((0,-825,-720),(0,-720,825),(-1095,0,0)),0,0,17⟩
/-- Rotation entry 1183 in the panel certificates modulo 73. -/
def e73_1183 : Entry := ⟨((0,-720,-825),(0,825,-720),(-1095,0,0)),0,0,18⟩
/-- Rotation entry 1184 in the panel certificates modulo 73. -/
def e73_1184 : Entry := ⟨((-855,420,-540),(540,945,-120),(420,-360,-945)),0,0,21⟩
/-- Rotation entry 1185 in the panel certificates modulo 73. -/
def e73_1185 : Entry := ⟨((-855,540,420),(540,120,945),(-420,-945,360)),0,0,22⟩
/-- Rotation entry 1186 in the panel certificates modulo 73. -/
def e73_1186 : Entry := ⟨((-945,-120,-540),(-360,945,420),(-420,-540,855)),0,0,26⟩
/-- Rotation entry 1187 in the panel certificates modulo 73. -/
def e73_1187 : Entry := ⟨((-945,120,540),(360,945,420),(420,-540,855)),0,0,27⟩
/-- Rotation entry 1188 in the panel certificates modulo 73. -/
def e73_1188 : Entry := ⟨((120,-945,540),(-540,420,855),(-945,-360,-420)),0,0,28⟩
/-- Rotation entry 1189 in the panel certificates modulo 73. -/
def e73_1189 : Entry := ⟨((-945,-420,360),(-540,855,-420),(-120,-540,-945)),0,0,29⟩
/-- Rotation entry 1190 in the panel certificates modulo 73. -/
def e73_1190 : Entry := ⟨((-360,420,-945),(-420,855,540),(-945,-540,120)),0,0,30⟩
/-- Rotation entry 1191 in the panel certificates modulo 73. -/
def e73_1191 : Entry := ⟨((120,540,-945),(-540,855,420),(-945,-420,-360)),0,0,31⟩
/-- Rotation entry 1192 in the panel certificates modulo 73. -/
def e73_1192 : Entry := ⟨((-945,-540,-120),(-360,420,945),(-420,855,-540)),0,0,32⟩
/-- Rotation entry 1193 in the panel certificates modulo 73. -/
def e73_1193 : Entry := ⟨((-360,-945,420),(-420,540,855),(-945,120,-540)),0,0,33⟩
/-- Rotation entry 1194 in the panel certificates modulo 73. -/
def e73_1194 : Entry := ⟨((-945,360,-420),(-540,-420,855),(-120,-945,-540)),0,0,35⟩
/-- Rotation entry 1195 in the panel certificates modulo 73. -/
def e73_1195 : Entry := ⟨((-945,540,120),(360,420,945),(420,855,-540)),0,0,37⟩
/-- Rotation entry 1196 in the panel certificates modulo 73. -/
def e73_1196 : Entry := ⟨((-855,420,540),(540,945,120),(-420,360,-945)),0,0,39⟩
/-- Rotation entry 1197 in the panel certificates modulo 73. -/
def e73_1197 : Entry := ⟨((-855,-540,420),(540,-120,945),(420,-945,-360)),0,0,41⟩
/-- Rotation entry 1198 in the panel certificates modulo 73. -/
def e73_1198 : Entry := ⟨((-660,180,855),(720,-495,660),(-495,-960,-180)),0,0,43⟩
/-- Rotation entry 1199 in the panel certificates modulo 73. -/
def e73_1199 : Entry := ⟨((-960,495,-180),(495,720,-660),(180,660,855)),0,0,44⟩
/-- Rotation entry 1200 in the panel certificates modulo 73. -/
def e73_1200 : Entry := ⟨((-960,180,495),(-180,855,-660),(-495,-660,-720)),0,0,45⟩
/-- Rotation entry 1201 in the panel certificates modulo 73. -/
def e73_1201 : Entry := ⟨((-720,-660,-495),(495,180,-960),(660,-855,180)),0,0,46⟩
/-- Rotation entry 1202 in the panel certificates modulo 73. -/
def e73_1202 : Entry := ⟨((-495,180,-960),(720,-660,-495),(660,855,-180)),0,0,47⟩
/-- Rotation entry 1203 in the panel certificates modulo 73. -/
def e73_1203 : Entry := ⟨((-960,-180,-495),(-495,660,720),(180,855,-660)),0,0,48⟩
/-- Rotation entry 1204 in the panel certificates modulo 73. -/
def e73_1204 : Entry := ⟨((-495,720,-660),(960,495,-180),(180,-660,-855)),0,0,49⟩
/-- Rotation entry 1205 in the panel certificates modulo 73. -/
def e73_1205 : Entry := ⟨((-720,-495,660),(660,180,855),(-495,960,180)),0,0,50⟩
/-- Rotation entry 1206 in the panel certificates modulo 73. -/
def e73_1206 : Entry := ⟨((-720,-495,-660),(495,-960,180),(660,180,-855)),0,0,51⟩
/-- Rotation entry 1207 in the panel certificates modulo 73. -/
def e73_1207 : Entry := ⟨((-660,855,180),(720,660,-495),(-495,-180,-960)),0,0,52⟩
/-- Rotation entry 1208 in the panel certificates modulo 73. -/
def e73_1208 : Entry := ⟨((-720,660,-495),(660,855,180),(-495,180,960)),0,0,53⟩
/-- Rotation entry 1209 in the panel certificates modulo 73. -/
def e73_1209 : Entry := ⟨((-495,-960,180),(720,-495,-660),(660,-180,855)),0,0,54⟩
/-- Rotation entry 1210 in the panel certificates modulo 73. -/
def e73_1210 : Entry := ⟨((-855,660,-180),(660,720,-495),(-180,-495,-960)),0,0,55⟩
/-- Rotation entry 1211 in the panel certificates modulo 73. -/
def e73_1211 : Entry := ⟨((-855,180,-660),(180,-960,-495),(660,495,-720)),0,0,56⟩
/-- Rotation entry 1212 in the panel certificates modulo 73. -/
def e73_1212 : Entry := ⟨((-855,660,180),(180,495,-960),(-660,-720,-495)),0,0,57⟩
/-- Rotation entry 1213 in the panel certificates modulo 73. -/
def e73_1213 : Entry := ⟨((-855,180,660),(180,-960,495),(-660,-495,-720)),0,0,59⟩
/-- Rotation entry 1214 in the panel certificates modulo 73. -/
def e73_1214 : Entry := ⟨((-855,-180,660),(660,-495,720),(-180,-960,-495)),0,0,61⟩
/-- Rotation entry 1215 in the panel certificates modulo 73. -/
def e73_1215 : Entry := ⟨((-855,-660,180),(180,-495,-960),(660,-720,495)),0,0,62⟩
/-- Rotation entry 1216 in the panel certificates modulo 73. -/
def e73_1216 : Entry := ⟨((-960,495,180),(-180,-660,855),(-495,-720,-660)),0,0,63⟩
/-- Rotation entry 1217 in the panel certificates modulo 73. -/
def e73_1217 : Entry := ⟨((-495,-660,720),(960,-180,495),(180,-855,-660)),0,0,64⟩
/-- Rotation entry 1218 in the panel certificates modulo 73. -/
def e73_1218 : Entry := ⟨((-960,-180,495),(495,-660,720),(180,855,660)),0,0,65⟩
/-- Rotation entry 1219 in the panel certificates modulo 73. -/
def e73_1219 : Entry := ⟨((-960,-495,-180),(-495,720,660),(180,-660,855)),0,0,66⟩
/-- Rotation entry 1220 in the panel certificates modulo 73. -/
def e73_1220 : Entry := ⟨((-1080,120,135),(120,-135,1080),(135,1080,120)),0,0,67⟩
/-- Rotation entry 1221 in the panel certificates modulo 73. -/
def e73_1221 : Entry := ⟨((-1080,-135,120),(-120,1080,135),(-135,120,-1080)),0,0,69⟩
/-- Rotation entry 1222 in the panel certificates modulo 73. -/
def e73_1222 : Entry := ⟨((-1080,135,120),(120,1080,-135),(135,120,1080)),0,0,72⟩
/-- Rotation entry 1223 in the panel certificates modulo 73. -/
def e73_1223 : Entry := ⟨((-1080,120,-135),(-120,135,1080),(-135,-1080,120)),0,0,74⟩
/-- Rotation entry 1224 in the panel certificates modulo 73. -/
def e73_1224 : Entry := ⟨((-790,-730,205),(755,-730,310),(-70,365,1030)),2,0,3⟩
/-- Rotation entry 1225 in the panel certificates modulo 73. -/
def e73_1225 : Entry := ⟨((-890,-230,-595),(355,670,-790),(-530,835,470)),2,0,13⟩
/-- Rotation entry 1226 in the panel certificates modulo 73. -/
def e73_1226 : Entry := ⟨((-350,-125,-1030),(925,-530,-250),(-470,-950,275)),2,0,19⟩
/-- Rotation entry 1227 in the panel certificates modulo 73. -/
def e73_1227 : Entry := ⟨((-355,530,-890),(670,835,230),(-790,470,595)),2,0,20⟩
/-- Rotation entry 1228 in the panel certificates modulo 73. -/
def e73_1228 : Entry := ⟨((-205,-1030,310),(-730,365,730),(-790,-70,-755)),2,0,23⟩
/-- Rotation entry 1229 in the panel certificates modulo 73. -/
def e73_1229 : Entry := ⟨((-1010,370,-205),(-230,-35,1070),(355,1030,110)),2,0,36⟩
/-- Rotation entry 1230 in the panel certificates modulo 73. -/
def e73_1230 : Entry := ⟨((-1070,-35,230),(-110,1030,-355),(205,370,1010)),2,0,40⟩
/-- Rotation entry 1231 in the panel certificates modulo 73. -/
def e73_1231 : Entry := ⟨((-910,-595,130),(-605,910,-70),(70,130,1085)),2,0,58⟩
/-- Rotation entry 1232 in the panel certificates modulo 73. -/
def e73_1232 : Entry := ⟨((-530,-755,590),(670,190,845),(-685,770,370)),2,0,68⟩
/-- Rotation entry 1233 in the panel certificates modulo 73. -/
def e73_1233 : Entry := ⟨((-755,-530,590),(-770,685,-370),(-190,-670,-845)),2,0,70⟩
/-- Rotation entry 1234 in the panel certificates modulo 73. -/
def e73_1234 : Entry := ⟨((-845,190,-670),(370,-770,-685),(-590,-755,530)),2,0,71⟩
/-- Rotation entry 1235 in the panel certificates modulo 73. -/
def e73_1235 : Entry := ⟨((-595,-850,-350),(350,-595,850),(-850,350,595)),2,0,73⟩
/-- Rotation entry 1236 in the panel certificates modulo 73. -/
def e73_1236 : Entry := ⟨((-790,205,-730),(755,310,-730),(-70,1030,365)),3,0,4⟩
/-- Rotation entry 1237 in the panel certificates modulo 73. -/
def e73_1237 : Entry := ⟨((-890,-595,-230),(355,-790,670),(-530,470,835)),3,0,13⟩
/-- Rotation entry 1238 in the panel certificates modulo 73. -/
def e73_1238 : Entry := ⟨((110,355,-1030),(205,1010,370),(-1070,230,-35)),3,0,20⟩
/-- Rotation entry 1239 in the panel certificates modulo 73. -/
def e73_1239 : Entry := ⟨((-1010,-205,370),(-230,1070,-35),(355,110,1030)),3,0,23⟩
/-- Rotation entry 1240 in the panel certificates modulo 73. -/
def e73_1240 : Entry := ⟨((-205,310,-1030),(-730,730,365),(-790,-755,-70)),3,0,36⟩
/-- Rotation entry 1241 in the panel certificates modulo 73. -/
def e73_1241 : Entry := ⟨((-355,-890,530),(670,230,835),(-790,595,470)),3,0,40⟩
/-- Rotation entry 1242 in the panel certificates modulo 73. -/
def e73_1242 : Entry := ⟨((-350,-1030,-125),(925,-250,-530),(-470,275,-950)),3,0,42⟩
/-- Rotation entry 1243 in the panel certificates modulo 73. -/
def e73_1243 : Entry := ⟨((-910,130,-595),(-605,-70,910),(70,1085,130)),3,0,60⟩
/-- Rotation entry 1244 in the panel certificates modulo 73. -/
def e73_1244 : Entry := ⟨((-845,-670,190),(370,-685,-770),(-590,530,-755)),3,0,68⟩
/-- Rotation entry 1245 in the panel certificates modulo 73. -/
def e73_1245 : Entry := ⟨((-595,-350,-850),(350,850,-595),(-850,595,350)),3,0,70⟩
/-- Rotation entry 1246 in the panel certificates modulo 73. -/
def e73_1246 : Entry := ⟨((-530,590,-755),(670,845,190),(-685,370,770)),3,0,71⟩
/-- Rotation entry 1247 in the panel certificates modulo 73. -/
def e73_1247 : Entry := ⟨((-755,590,-530),(-770,-370,685),(-190,-845,-670)),3,0,73⟩
/-- Rotation entry 1248 in the panel certificates modulo 73. -/
def e73_1248 : Entry := ⟨((-825,0,720),(432,876,495),(576,-657,660)),0,1,3⟩
/-- Rotation entry 1249 in the panel certificates modulo 73. -/
def e73_1249 : Entry := ⟨((-1065,180,-180),(252,636,-855),(-36,-873,-660)),0,1,14⟩
/-- Rotation entry 1250 in the panel certificates modulo 73. -/
def e73_1250 : Entry := ⟨((-180,-15,-1080),(-783,756,120),(-744,-792,135)),0,1,15⟩
/-- Rotation entry 1251 in the panel certificates modulo 73. -/
def e73_1251 : Entry := ⟨((120,-540,-945),(-432,849,-540),(-999,-432,120)),0,1,24⟩
/-- Rotation entry 1252 in the panel certificates modulo 73. -/
def e73_1252 : Entry := ⟨((-945,-360,420),(504,-903,360),(-228,-504,-945)),0,1,34⟩
/-- Rotation entry 1253 in the panel certificates modulo 73. -/
def e73_1253 : Entry := ⟨((-657,-876,0),(576,-432,825),(660,-495,-720)),0,1,58⟩
/-- Rotation entry 1254 in the panel certificates modulo 73. -/
def e73_1254 : Entry := ⟨((-825,720,0),(432,495,876),(576,660,-657)),0,2,4⟩
/-- Rotation entry 1255 in the panel certificates modulo 73. -/
def e73_1255 : Entry := ⟨((-180,-1080,-15),(-783,120,756),(-744,135,-792)),0,2,14⟩
/-- Rotation entry 1256 in the panel certificates modulo 73. -/
def e73_1256 : Entry := ⟨((-1065,-180,180),(252,-855,636),(-36,-660,-873)),0,2,15⟩
/-- Rotation entry 1257 in the panel certificates modulo 73. -/
def e73_1257 : Entry := ⟨((-945,420,-360),(504,360,-903),(-228,-945,-504)),0,2,24⟩
/-- Rotation entry 1258 in the panel certificates modulo 73. -/
def e73_1258 : Entry := ⟨((120,-945,-540),(-432,-540,849),(-999,120,-432)),0,2,34⟩
/-- Rotation entry 1259 in the panel certificates modulo 73. -/
def e73_1259 : Entry := ⟨((-657,0,-876),(576,825,-432),(660,-720,-495)),0,2,60⟩
/-- Rotation entry 1260 in the panel certificates modulo 73. -/
def e73_1260 : Entry := ⟨((-730,365,730),(730,730,365),(-365,730,-730)),2,0,0⟩
/-- Rotation entry 1261 in the panel certificates modulo 73. -/
def e73_1261 : Entry := ⟨((-730,-730,365),(365,-730,-730),(730,-365,730)),1,0,0⟩
/-- Rotation entry 1262 in the panel certificates modulo 73. -/
def e73_1262 : Entry := ⟨((-730,730,365),(730,365,730),(-365,-730,730)),3,0,0⟩
/-- Rotation entry 1263 in the panel certificates modulo 73. -/
def e73_1263 : Entry := ⟨((365,-730,-730),(-730,-730,365),(-730,365,-730)),1,0,0⟩
/-- Rotation entry 1264 in the panel certificates modulo 73. -/
def e73_1264 : Entry := ⟨((-876,657,0),(-657,-876,0),(0,0,-1095)),0,1,0⟩
/-- Rotation entry 1265 in the panel certificates modulo 73. -/
def e73_1265 : Entry := ⟨((0,825,-720),(0,-720,-825),(-1095,0,0)),0,0,18⟩
/-- Rotation entry 1266 in the panel certificates modulo 73. -/
def e73_1266 : Entry := ⟨((-945,360,-420),(-540,-420,855),(120,945,540)),0,0,35⟩
/-- Rotation entry 1267 in the panel certificates modulo 73. -/
def e73_1267 : Entry := ⟨((-720,495,-660),(-660,180,855),(495,960,180)),0,0,43⟩
/-- Rotation entry 1268 in the panel certificates modulo 73. -/
def e73_1268 : Entry := ⟨((-720,495,660),(-495,-960,180),(-660,180,-855)),0,0,54⟩
/-- Rotation entry 1269 in the panel certificates modulo 73. -/
def e73_1269 : Entry := ⟨((-855,-180,-660),(-660,495,720),(-180,-960,495)),0,0,58⟩
/-- Rotation entry 1270 in the panel certificates modulo 73. -/
def e73_1270 : Entry := ⟨((-855,-660,-180),(-660,720,495),(-180,495,-960)),0,0,60⟩
/-- Rotation entry 1271 in the panel certificates modulo 73. -/
def e73_1271 : Entry := ⟨((180,-495,-960),(-855,-660,180),(-660,720,-495)),0,0,62⟩
/-- Rotation entry 1272 in the panel certificates modulo 73. -/
def e73_1272 : Entry := ⟨((-960,180,-495),(-180,855,660),(495,660,-720)),0,0,64⟩
/-- Rotation entry 1273 in the panel certificates modulo 73. -/
def e73_1273 : Entry := ⟨((-1080,120,135),(-135,-1080,-120),(-120,135,-1080)),0,0,67⟩
/-- Rotation entry 1274 in the panel certificates modulo 73. -/
def e73_1274 : Entry := ⟨((-135,120,-1080),(1080,135,-120),(-120,1080,135)),0,0,69⟩
/-- Rotation entry 1275 in the panel certificates modulo 73. -/
def e73_1275 : Entry := ⟨((-1080,-120,135),(135,-1080,120),(-120,-135,-1080)),0,0,71⟩
/-- Rotation entry 1276 in the panel certificates modulo 73. -/
def e73_1276 : Entry := ⟨((135,-120,-1080),(1080,135,120),(-120,1080,-135)),0,0,73⟩
/-- Rotation entry 1277 in the panel certificates modulo 73. -/
def e73_1277 : Entry := ⟨((-670,-355,790),(835,-530,470),(-230,-890,-595)),2,0,7⟩
/-- Rotation entry 1278 in the panel certificates modulo 73. -/
def e73_1278 : Entry := ⟨((-950,-275,470),(530,-250,925),(-125,1030,350)),2,0,28⟩
/-- Rotation entry 1279 in the panel certificates modulo 73. -/
def e73_1279 : Entry := ⟨((-1030,-205,310),(-70,-790,-755),(-365,730,-730)),2,0,42⟩
/-- Rotation entry 1280 in the panel certificates modulo 73. -/
def e73_1280 : Entry := ⟨((-205,730,-790),(1030,365,70),(310,-730,-755)),3,0,3⟩
/-- Rotation entry 1281 in the panel certificates modulo 73. -/
def e73_1281 : Entry := ⟨((-650,-595,-650),(250,650,-845),(845,-650,-250)),3,0,7⟩
/-- Rotation entry 1282 in the panel certificates modulo 73. -/
def e73_1282 : Entry := ⟨((-230,1070,-35),(1010,205,-370),(-355,-110,-1030)),3,0,23⟩
/-- Rotation entry 1283 in the panel certificates modulo 73. -/
def e73_1283 : Entry := ⟨((-790,595,470),(-355,-890,530),(-670,-230,-835)),3,0,40⟩
/-- Rotation entry 1284 in the panel certificates modulo 73. -/
def e73_1284 : Entry := ⟨((-1008,-360,231),(81,420,1008),(420,-945,360)),0,2,19⟩
/-- Rotation entry 1285 in the panel certificates modulo 73. -/
def e73_1285 : Entry := ⟨((-999,-120,-432),(-432,540,849),(-120,-945,540)),0,2,25⟩
/-- Rotation entry 1286 in the panel certificates modulo 73. -/
def e73_1286 : Entry := ⟨((-657,0,-876),(-876,0,657),(0,1095,0)),0,2,0⟩
/-- Rotation entry 1287 in the panel certificates modulo 73. -/
def e73_1287 : Entry := ⟨((0,657,-876),(1095,0,0),(0,876,657)),0,6,0⟩
/-- Rotation entry 1288 in the panel certificates modulo 73. -/
def e73_1288 : Entry := ⟨((-420,-945,360),(-855,540,420),(-540,-120,-945)),0,0,22⟩
/-- Rotation entry 1289 in the panel certificates modulo 73. -/
def e73_1289 : Entry := ⟨((-190,770,-755),(845,-370,-590),(-670,-685,-530)),2,0,56⟩
/-- Rotation entry 1290 in the panel certificates modulo 73. -/
def e73_1290 : Entry := ⟨((-595,-910,130),(130,70,1085),(-910,605,70)),2,0,65⟩
/-- Rotation entry 1291 in the panel certificates modulo 73. -/
def e73_1291 : Entry := ⟨((530,-890,-355),(470,595,-790),(-835,-230,-670)),3,0,27⟩
/-- Rotation entry 1292 in the panel certificates modulo 73. -/
def e73_1292 : Entry := ⟨((-125,530,-950),(1030,-250,-275),(-350,-925,-470)),3,0,50⟩
/-- Rotation entry 1293 in the panel certificates modulo 73. -/
def e73_1293 : Entry := ⟨((370,845,-590),(685,-670,-530),(-770,-190,-755)),3,0,65⟩
/-- Rotation entry 1294 in the panel certificates modulo 73. -/
def e73_1294 : Entry := ⟨((-850,595,350),(350,850,-595),(-595,-350,-850)),3,0,70⟩
/-- Rotation entry 1295 in the panel certificates modulo 73. -/
def e73_1295 : Entry := ⟨((15,-180,-1080),(-504,-960,153),(-972,495,-96)),0,2,7⟩
/-- Rotation entry 1296 in the panel certificates modulo 73. -/
def e73_1296 : Entry := ⟨((-1065,180,180),(36,-660,873),(-252,-855,-636)),0,2,13⟩
/-- Rotation entry 1297 in the panel certificates modulo 73. -/
def e73_1297 : Entry := ⟨((-945,120,540),(36,1080,-177),(-552,-135,-936)),0,2,27⟩
/-- Rotation entry 1298 in the panel certificates modulo 73. -/
def e73_1298 : Entry := ⟨((-420,-945,-360),(-1008,360,231),(-81,420,-1008)),0,2,40⟩
/-- Rotation entry 1299 in the panel certificates modulo 73. -/
def e73_1299 : Entry := ⟨((36,1065,-252),(-873,180,636),(-660,-180,-855)),0,2,50⟩
/-- Rotation entry 1300 in the panel certificates modulo 73. -/
def e73_1300 : Entry := ⟨((-783,180,-744),(756,15,-792),(120,1080,135)),0,2,68⟩
/-- Rotation entry 1301 in the panel certificates modulo 73. -/
def e73_1301 : Entry := ⟨((-660,720,-495),(855,660,-180),(-180,495,960)),0,0,62⟩
/-- Rotation entry 1302 in the panel certificates modulo 73. -/
def e73_1302 : Entry := ⟨((-275,-950,470),(250,-530,-925),(-1030,125,-350)),2,0,27⟩
/-- Rotation entry 1303 in the panel certificates modulo 73. -/
def e73_1303 : Entry := ⟨((-1030,-250,-275),(-350,925,470),(125,530,-950)),2,0,43⟩
/-- Rotation entry 1304 in the panel certificates modulo 73. -/
def e73_1304 : Entry := ⟨((-1085,130,-70),(-130,-595,910),(-70,-910,-605)),2,0,54⟩
/-- Rotation entry 1305 in the panel certificates modulo 73. -/
def e73_1305 : Entry := ⟨((-1010,-355,-230),(-205,-110,1070),(370,-1030,-35)),3,0,54⟩
/-- Rotation entry 1306 in the panel certificates modulo 73. -/
def e73_1306 : Entry := ⟨((-903,-360,-504),(-504,945,228),(360,420,-945)),0,2,23⟩
/-- Rotation entry 1307 in the panel certificates modulo 73. -/
def e73_1307 : Entry := ⟨((-855,-420,-540),(-684,540,663),(-12,-855,684)),0,2,42⟩
/-- Rotation entry 1308 in the panel certificates modulo 73. -/
def e73_1308 : Entry := ⟨((231,-720,-792),(-792,-660,369),(-720,495,-660)),0,2,43⟩
/-- Rotation entry 1309 in the panel certificates modulo 73. -/
def e73_1309 : Entry := ⟨((-945,-420,360),(-540,855,-420),(120,540,945)),0,0,29⟩
/-- Rotation entry 1310 in the panel certificates modulo 73. -/
def e73_1310 : Entry := ⟨((-660,180,855),(-720,495,-660),(-495,-960,-180)),0,0,43⟩
/-- Rotation entry 1311 in the panel certificates modulo 73. -/
def e73_1311 : Entry := ⟨((-720,660,495),(-495,180,-960),(-660,-855,180)),0,0,47⟩
/-- Rotation entry 1312 in the panel certificates modulo 73. -/
def e73_1312 : Entry := ⟨((-960,-495,180),(-180,660,855),(495,-720,660)),0,0,49⟩
/-- Rotation entry 1313 in the panel certificates modulo 73. -/
def e73_1313 : Entry := ⟨((-720,-660,495),(-660,855,180),(495,180,960)),0,0,52⟩
/-- Rotation entry 1314 in the panel certificates modulo 73. -/
def e73_1314 : Entry := ⟨((-660,-495,720),(855,-180,660),(-180,960,495)),0,0,56⟩
/-- Rotation entry 1315 in the panel certificates modulo 73. -/
def e73_1315 : Entry := ⟨((-1080,135,-120),(135,120,-1080),(-120,-1080,-135)),0,0,68⟩
/-- Rotation entry 1316 in the panel certificates modulo 73. -/
def e73_1316 : Entry := ⟨((135,-1080,-120),(1080,120,135),(-120,-135,1080)),0,0,70⟩
/-- Rotation entry 1317 in the panel certificates modulo 73. -/
def e73_1317 : Entry := ⟨((-1080,135,120),(-135,-120,-1080),(-120,-1080,135)),0,0,72⟩
/-- Rotation entry 1318 in the panel certificates modulo 73. -/
def e73_1318 : Entry := ⟨((-135,-1080,120),(1080,-120,135),(-120,135,1080)),0,0,74⟩
/-- Rotation entry 1319 in the panel certificates modulo 73. -/
def e73_1319 : Entry := ⟨((-205,-790,730),(1030,70,365),(310,-755,-730)),2,0,4⟩
/-- Rotation entry 1320 in the panel certificates modulo 73. -/
def e73_1320 : Entry := ⟨((250,-845,650),(-845,250,650),(-650,-650,-595)),2,0,5⟩
/-- Rotation entry 1321 in the panel certificates modulo 73. -/
def e73_1321 : Entry := ⟨((-790,470,595),(-355,530,-890),(-670,-835,-230)),2,0,20⟩
/-- Rotation entry 1322 in the panel certificates modulo 73. -/
def e73_1322 : Entry := ⟨((-230,-35,1070),(1010,-370,205),(-355,-1030,-110)),2,0,36⟩
/-- Rotation entry 1323 in the panel certificates modulo 73. -/
def e73_1323 : Entry := ⟨((-670,790,-355),(835,470,-530),(-230,-595,-890)),3,0,5⟩
/-- Rotation entry 1324 in the panel certificates modulo 73. -/
def e73_1324 : Entry := ⟨((-70,-755,-790),(-1030,310,-205),(-365,-730,730)),3,0,19⟩
/-- Rotation entry 1325 in the panel certificates modulo 73. -/
def e73_1325 : Entry := ⟨((-1070,230,-35),(-110,-355,1030),(205,1010,370)),3,0,20⟩
/-- Rotation entry 1326 in the panel certificates modulo 73. -/
def e73_1326 : Entry := ⟨((-530,-925,250),(-125,350,1030),(-950,470,-275)),3,0,31⟩
/-- Rotation entry 1327 in the panel certificates modulo 73. -/
def e73_1327 : Entry := ⟨((-999,-432,-120),(-432,849,540),(-120,540,-945)),0,1,38⟩
/-- Rotation entry 1328 in the panel certificates modulo 73. -/
def e73_1328 : Entry := ⟨((-657,-876,0),(-876,657,0),(0,0,1095)),0,1,0⟩
/-- Rotation entry 1329 in the panel certificates modulo 73. -/
def e73_1329 : Entry := ⟨((530,-355,-890),(470,-790,595),(-835,-670,-230)),2,0,37⟩
/-- Rotation entry 1330 in the panel certificates modulo 73. -/
def e73_1330 : Entry := ⟨((-1010,-230,-355),(-205,1070,-110),(370,-35,-1030)),2,0,47⟩
/-- Rotation entry 1331 in the panel certificates modulo 73. -/
def e73_1331 : Entry := ⟨((-275,470,-950),(250,-925,-530),(-1030,-350,125)),3,0,37⟩
/-- Rotation entry 1332 in the panel certificates modulo 73. -/
def e73_1332 : Entry := ⟨((-1085,-70,130),(-130,910,-595),(-70,-605,-910)),3,0,47⟩
/-- Rotation entry 1333 in the panel certificates modulo 73. -/
def e73_1333 : Entry := ⟨((-1030,-275,-250),(-350,470,925),(125,-950,530)),3,0,52⟩
/-- Rotation entry 1334 in the panel certificates modulo 73. -/
def e73_1334 : Entry := ⟨((-190,-755,770),(845,-590,-370),(-670,-530,-685)),3,0,62⟩
/-- Rotation entry 1335 in the panel certificates modulo 73. -/
def e73_1335 : Entry := ⟨((-855,-540,-420),(-684,663,540),(-12,684,-855)),0,1,19⟩
/-- Rotation entry 1336 in the panel certificates modulo 73. -/
def e73_1336 : Entry := ⟨((-903,-504,-360),(-504,228,945),(360,-945,420)),0,1,36⟩
/-- Rotation entry 1337 in the panel certificates modulo 73. -/
def e73_1337 : Entry := ⟨((-1008,231,-360),(81,1008,420),(420,360,-945)),0,1,42⟩
/-- Rotation entry 1338 in the panel certificates modulo 73. -/
def e73_1338 : Entry := ⟨((231,-792,-720),(-792,369,-660),(-720,-660,495)),0,1,52⟩
/-- Rotation entry 1339 in the panel certificates modulo 73. -/
def e73_1339 : Entry := ⟨((0,-876,657),(1095,0,0),(0,657,876)),0,5,0⟩
/-- Rotation entry 1340 in the panel certificates modulo 73. -/
def e73_1340 : Entry := ⟨((-420,360,-945),(-855,420,540),(-540,-945,-120)),0,0,39⟩
/-- Rotation entry 1341 in the panel certificates modulo 73. -/
def e73_1341 : Entry := ⟨((495,-960,180),(720,495,660),(-660,-180,855)),0,0,51⟩
/-- Rotation entry 1342 in the panel certificates modulo 73. -/
def e73_1342 : Entry := ⟨((370,-590,845),(685,-530,-670),(-770,-755,-190)),2,0,44⟩
/-- Rotation entry 1343 in the panel certificates modulo 73. -/
def e73_1343 : Entry := ⟨((-125,-950,530),(1030,-275,-250),(-350,-470,-925)),2,0,53⟩
/-- Rotation entry 1344 in the panel certificates modulo 73. -/
def e73_1344 : Entry := ⟨((-850,350,595),(350,-595,850),(-595,-850,-350)),2,0,73⟩
/-- Rotation entry 1345 in the panel certificates modulo 73. -/
def e73_1345 : Entry := ⟨((-595,130,-910),(130,1085,70),(-910,70,605)),3,0,44⟩
/-- Rotation entry 1346 in the panel certificates modulo 73. -/
def e73_1346 : Entry := ⟨((15,-1080,-180),(-504,153,-960),(-972,-96,495)),0,1,5⟩
/-- Rotation entry 1347 in the panel certificates modulo 73. -/
def e73_1347 : Entry := ⟨((-1065,180,180),(36,873,-660),(-252,-636,-855)),0,1,13⟩
/-- Rotation entry 1348 in the panel certificates modulo 73. -/
def e73_1348 : Entry := ⟨((-420,-360,-945),(-1008,231,360),(-81,-1008,420)),0,1,20⟩
/-- Rotation entry 1349 in the panel certificates modulo 73. -/
def e73_1349 : Entry := ⟨((-945,540,120),(36,-177,1080),(-552,-936,-135)),0,1,37⟩
/-- Rotation entry 1350 in the panel certificates modulo 73. -/
def e73_1350 : Entry := ⟨((36,-252,1065),(-873,636,180),(-660,-855,-180)),0,1,53⟩
/-- Rotation entry 1351 in the panel certificates modulo 73. -/
def e73_1351 : Entry := ⟨((-783,-744,180),(756,-792,15),(120,135,1080)),0,1,71⟩
/-- Rotation entry 1352 in the panel certificates modulo 73. -/
def e73_1352 : Entry := ⟨((657,876,0),(0,0,-1095),(-876,657,0)),0,1,0⟩
/-- Rotation entry 1353 in the panel certificates modulo 73. -/
def e73_1353 : Entry := ⟨((657,0,876),(0,-1095,0),(-876,0,657)),0,2,0⟩
/-- Rotation entry 1354 in the panel certificates modulo 73. -/
def e73_1354 : Entry := ⟨((876,0,657),(657,0,-876),(0,-1095,0)),0,3,0⟩
/-- Rotation entry 1355 in the panel certificates modulo 73. -/
def e73_1355 : Entry := ⟨((-657,876,0),(0,0,-1095),(876,657,0)),0,4,0⟩
/-- Rotation entry 1356 in the panel certificates modulo 73. -/
def e73_1356 : Entry := ⟨((365,-146,1022),(730,-730,-365),(730,803,-146)),3,5,0⟩
/-- Rotation entry 1357 in the panel certificates modulo 73. -/
def e73_1357 : Entry := ⟨((730,146,803),(365,-1022,-146),(730,365,-730)),4,5,0⟩
/-- Rotation entry 1358 in the panel certificates modulo 73. -/
def e73_1358 : Entry := ⟨((0,0,1095),(-825,-720,0),(-720,825,0)),0,0,1⟩
/-- Rotation entry 1359 in the panel certificates modulo 73. -/
def e73_1359 : Entry := ⟨((0,1095,0),(-825,0,-720),(-720,0,825)),0,0,2⟩
/-- Rotation entry 1360 in the panel certificates modulo 73. -/
def e73_1360 : Entry := ⟨((0,1095,0),(825,0,-720),(720,0,825)),0,0,3⟩
/-- Rotation entry 1361 in the panel certificates modulo 73. -/
def e73_1361 : Entry := ⟨((0,0,1095),(825,-720,0),(720,825,0)),0,0,4⟩
/-- Rotation entry 1362 in the panel certificates modulo 73. -/
def e73_1362 : Entry := ⟨((-15,1080,180),(180,180,-1065),(-1080,15,-180)),0,0,5⟩
/-- Rotation entry 1363 in the panel certificates modulo 73. -/
def e73_1363 : Entry := ⟨((-15,1080,-180),(1080,-15,-180),(180,180,1065)),0,0,6⟩
/-- Rotation entry 1364 in the panel certificates modulo 73. -/
def e73_1364 : Entry := ⟨((-15,180,1080),(180,-1065,180),(-1080,-180,15)),0,0,7⟩
/-- Rotation entry 1365 in the panel certificates modulo 73. -/
def e73_1365 : Entry := ⟨((15,-180,1080),(-1080,-180,-15),(-180,1065,180)),0,0,8⟩
/-- Rotation entry 1366 in the panel certificates modulo 73. -/
def e73_1366 : Entry := ⟨((-15,-180,1080),(1080,-180,-15),(180,1065,180)),0,0,9⟩
/-- Rotation entry 1367 in the panel certificates modulo 73. -/
def e73_1367 : Entry := ⟨((15,180,1080),(-180,-1065,180),(1080,-180,15)),0,0,10⟩
/-- Rotation entry 1368 in the panel certificates modulo 73. -/
def e73_1368 : Entry := ⟨((15,1080,-180),(-1080,-15,-180),(-180,180,1065)),0,0,11⟩
/-- Rotation entry 1369 in the panel certificates modulo 73. -/
def e73_1369 : Entry := ⟨((15,1080,180),(-180,180,-1065),(1080,15,-180)),0,0,12⟩
/-- Rotation entry 1370 in the panel certificates modulo 73. -/
def e73_1370 : Entry := ⟨((-180,1080,-15),(-1065,-180,-180),(180,15,-1080)),0,0,16⟩
/-- Rotation entry 1371 in the panel certificates modulo 73. -/
def e73_1371 : Entry := ⟨((855,540,420),(420,-945,360),(-540,120,945)),0,0,19⟩
/-- Rotation entry 1372 in the panel certificates modulo 73. -/
def e73_1372 : Entry := ⟨((-540,945,-120),(855,420,-540),(420,360,945)),0,0,20⟩
/-- Rotation entry 1373 in the panel certificates modulo 73. -/
def e73_1373 : Entry := ⟨((540,945,-120),(-855,420,-540),(-420,360,945)),0,0,21⟩
/-- Rotation entry 1374 in the panel certificates modulo 73. -/
def e73_1374 : Entry := ⟨((-855,540,420),(-420,-945,360),(540,120,945)),0,0,22⟩
/-- Rotation entry 1375 in the panel certificates modulo 73. -/
def e73_1375 : Entry := ⟨((420,855,540),(360,420,-945),(-945,540,-120)),0,0,23⟩
/-- Rotation entry 1376 in the panel certificates modulo 73. -/
def e73_1376 : Entry := ⟨((540,855,-420),(945,-420,360),(-120,540,945)),0,0,24⟩
/-- Rotation entry 1377 in the panel certificates modulo 73. -/
def e73_1377 : Entry := ⟨((-945,360,420),(-120,-945,540),(540,420,855)),0,0,25⟩
/-- Rotation entry 1378 in the panel certificates modulo 73. -/
def e73_1378 : Entry := ⟨((-360,945,420),(-945,-120,-540),(420,540,-855)),0,0,26⟩
/-- Rotation entry 1379 in the panel certificates modulo 73. -/
def e73_1379 : Entry := ⟨((360,945,420),(945,-120,-540),(-420,540,-855)),0,0,27⟩
/-- Rotation entry 1380 in the panel certificates modulo 73. -/
def e73_1380 : Entry := ⟨((945,360,420),(120,-945,540),(-540,420,855)),0,0,28⟩
/-- Rotation entry 1381 in the panel certificates modulo 73. -/
def e73_1381 : Entry := ⟨((-540,855,-420),(-945,-420,360),(120,540,945)),0,0,29⟩
/-- Rotation entry 1382 in the panel certificates modulo 73. -/
def e73_1382 : Entry := ⟨((-420,855,540),(-360,420,-945),(945,540,-120)),0,0,30⟩
/-- Rotation entry 1383 in the panel certificates modulo 73. -/
def e73_1383 : Entry := ⟨((945,420,360),(120,540,-945),(-540,855,420)),0,0,31⟩
/-- Rotation entry 1384 in the panel certificates modulo 73. -/
def e73_1384 : Entry := ⟨((-360,420,945),(-945,-540,-120),(420,-855,540)),0,0,32⟩
/-- Rotation entry 1385 in the panel certificates modulo 73. -/
def e73_1385 : Entry := ⟨((-420,540,855),(-360,-945,420),(945,-120,540)),0,0,33⟩
/-- Rotation entry 1386 in the panel certificates modulo 73. -/
def e73_1386 : Entry := ⟨((420,540,855),(360,-945,420),(-945,-120,540)),0,0,36⟩
/-- Rotation entry 1387 in the panel certificates modulo 73. -/
def e73_1387 : Entry := ⟨((360,420,945),(945,-540,-120),(-420,-855,540)),0,0,37⟩
/-- Rotation entry 1388 in the panel certificates modulo 73. -/
def e73_1388 : Entry := ⟨((-945,420,360),(-120,540,-945),(540,855,420)),0,0,38⟩
/-- Rotation entry 1389 in the panel certificates modulo 73. -/
def e73_1389 : Entry := ⟨((-855,420,540),(-420,360,-945),(540,945,120)),0,0,39⟩
/-- Rotation entry 1390 in the panel certificates modulo 73. -/
def e73_1390 : Entry := ⟨((-540,-120,945),(855,-540,420),(420,945,360)),0,0,40⟩
/-- Rotation entry 1391 in the panel certificates modulo 73. -/
def e73_1391 : Entry := ⟨((540,-120,945),(-855,-540,420),(-420,945,360)),0,0,41⟩
/-- Rotation entry 1392 in the panel certificates modulo 73. -/
def e73_1392 : Entry := ⟨((855,420,540),(420,360,-945),(-540,945,120)),0,0,42⟩
/-- Rotation entry 1393 in the panel certificates modulo 73. -/
def e73_1393 : Entry := ⟨((180,660,855),(960,-495,180),(495,720,-660)),0,0,44⟩
/-- Rotation entry 1394 in the panel certificates modulo 73. -/
def e73_1394 : Entry := ⟨((495,660,720),(960,-180,-495),(180,-855,660)),0,0,45⟩
/-- Rotation entry 1395 in the panel certificates modulo 73. -/
def e73_1395 : Entry := ⟨((-495,660,720),(-960,-180,-495),(-180,-855,660)),0,0,48⟩
/-- Rotation entry 1396 in the panel certificates modulo 73. -/
def e73_1396 : Entry := ⟨((-660,855,180),(-720,-660,495),(-495,-180,-960)),0,0,52⟩
/-- Rotation entry 1397 in the panel certificates modulo 73. -/
def e73_1397 : Entry := ⟨((180,495,-960),(-855,660,180),(660,720,495)),0,0,57⟩
/-- Rotation entry 1398 in the panel certificates modulo 73. -/
def e73_1398 : Entry := ⟨((660,495,720),(855,-180,-660),(-180,960,-495)),0,0,59⟩
/-- Rotation entry 1399 in the panel certificates modulo 73. -/
def e73_1399 : Entry := ⟨((495,720,660),(960,-495,-180),(180,660,-855)),0,0,63⟩
/-- Rotation entry 1400 in the panel certificates modulo 73. -/
def e73_1400 : Entry := ⟨((-180,855,660),(-960,180,-495),(-495,-660,720)),0,0,64⟩
/-- Rotation entry 1401 in the panel certificates modulo 73. -/
def e73_1401 : Entry := ⟨((-495,720,660),(-960,-495,-180),(-180,660,-855)),0,0,66⟩
/-- Rotation entry 1402 in the panel certificates modulo 73. -/
def e73_1402 : Entry := ⟨((120,135,1080),(1080,120,-135),(-135,1080,-120)),0,0,71⟩
/-- Rotation entry 1403 in the panel certificates modulo 73. -/
def e73_1403 : Entry := ⟨((120,1080,-135),(-1080,135,120),(-135,-120,-1080)),0,0,72⟩
/-- Rotation entry 1404 in the panel certificates modulo 73. -/
def e73_1404 : Entry := ⟨((-120,135,1080),(-1080,120,-135),(135,1080,-120)),0,0,74⟩
/-- Rotation entry 1405 in the panel certificates modulo 73. -/
def e73_1405 : Entry := ⟨((890,230,-595),(-355,-670,-790),(-530,835,-470)),1,0,14⟩
/-- Rotation entry 1406 in the panel certificates modulo 73. -/
def e73_1406 : Entry := ⟨((1030,355,-110),(-35,-230,-1070),(370,-1010,205)),1,0,35⟩
/-- Rotation entry 1407 in the panel certificates modulo 73. -/
def e73_1407 : Entry := ⟨((-350,925,-470),(1030,250,-275),(125,530,950)),1,0,54⟩
/-- Rotation entry 1408 in the panel certificates modulo 73. -/
def e73_1408 : Entry := ⟨((-275,250,1030),(470,-925,350),(950,530,125)),1,0,56⟩
/-- Rotation entry 1409 in the panel certificates modulo 73. -/
def e73_1409 : Entry := ⟨((-355,230,1010),(-110,-1070,205),(1030,-35,370)),1,0,65⟩
/-- Rotation entry 1410 in the panel certificates modulo 73. -/
def e73_1410 : Entry := ⟨((-190,845,-670),(-755,-590,-530),(-770,370,685)),1,0,68⟩
/-- Rotation entry 1411 in the panel certificates modulo 73. -/
def e73_1411 : Entry := ⟨((-365,1030,-70),(730,205,-790),(730,310,755)),2,0,17⟩
/-- Rotation entry 1412 in the panel certificates modulo 73. -/
def e73_1412 : Entry := ⟨((-595,470,790),(-890,-530,-355),(-230,835,-670)),2,0,35⟩
/-- Rotation entry 1413 in the panel certificates modulo 73. -/
def e73_1413 : Entry := ⟨((-205,1070,-110),(-1010,-230,-355),(-370,35,1030)),2,0,47⟩
/-- Rotation entry 1414 in the panel certificates modulo 73. -/
def e73_1414 : Entry := ⟨((70,910,605),(130,595,-910),(-1085,130,-70)),2,0,54⟩
/-- Rotation entry 1415 in the panel certificates modulo 73. -/
def e73_1415 : Entry := ⟨((670,685,530),(190,-770,755),(-845,370,590)),2,0,56⟩
/-- Rotation entry 1416 in the panel certificates modulo 73. -/
def e73_1416 : Entry := ⟨((130,70,1085),(-595,-910,130),(910,-605,-70)),2,0,65⟩
/-- Rotation entry 1417 in the panel certificates modulo 73. -/
def e73_1417 : Entry := ⟨((670,190,845),(-530,-755,590),(685,-770,-370)),2,0,68⟩
/-- Rotation entry 1418 in the panel certificates modulo 73. -/
def e73_1418 : Entry := ⟨((495,-96,972),(-180,-1080,-15),(-960,153,504)),0,5,14⟩
/-- Rotation entry 1419 in the panel certificates modulo 73. -/
def e73_1419 : Entry := ⟨((-495,-96,972),(180,-1080,-15),(960,153,504)),0,5,15⟩
/-- Rotation entry 1420 in the panel certificates modulo 73. -/
def e73_1420 : Entry := ⟨((1095,0,0),(0,81,-1092),(0,1092,81)),0,5,17⟩
/-- Rotation entry 1421 in the panel certificates modulo 73. -/
def e73_1421 : Entry := ⟨((495,-180,960),(180,-1041,-288),(-960,-288,441)),0,5,47⟩
/-- Rotation entry 1422 in the panel certificates modulo 73. -/
def e73_1422 : Entry := ⟨((-657,0,876),(0,-1095,0),(876,0,657)),0,3,0⟩
/-- Rotation entry 1423 in the panel certificates modulo 73. -/
def e73_1423 : Entry := ⟨((-180,-15,1080),(-1065,-180,-180),(180,-1080,15)),0,0,16⟩
/-- Rotation entry 1424 in the panel certificates modulo 73. -/
def e73_1424 : Entry := ⟨((-770,370,685),(-755,-590,-530),(-190,845,-670)),1,0,68⟩
/-- Rotation entry 1425 in the panel certificates modulo 73. -/
def e73_1425 : Entry := ⟨((-130,-595,910),(-1085,130,-70),(70,910,605)),2,0,54⟩
/-- Rotation entry 1426 in the panel certificates modulo 73. -/
def e73_1426 : Entry := ⟨((365,1022,-146),(730,-365,-730),(730,-146,803)),2,6,0⟩
/-- Rotation entry 1427 in the panel certificates modulo 73. -/
def e73_1427 : Entry := ⟨((-365,1022,-146),(-730,-365,-730),(-730,-146,803)),3,6,0⟩
/-- Rotation entry 1428 in the panel certificates modulo 73. -/
def e73_1428 : Entry := ⟨((730,803,146),(365,-146,-1022),(730,-730,365)),4,6,0⟩
/-- Rotation entry 1429 in the panel certificates modulo 73. -/
def e73_1429 : Entry := ⟨((180,1080,-15),(1065,-180,-180),(-180,15,-1080)),0,0,13⟩
/-- Rotation entry 1430 in the panel certificates modulo 73. -/
def e73_1430 : Entry := ⟨((-540,-420,855),(-945,360,-420),(120,945,540)),0,0,35⟩
/-- Rotation entry 1431 in the panel certificates modulo 73. -/
def e73_1431 : Entry := ⟨((660,720,495),(855,-660,-180),(-180,-495,960)),0,0,57⟩
/-- Rotation entry 1432 in the panel certificates modulo 73. -/
def e73_1432 : Entry := ⟨((-355,1010,230),(-110,205,-1070),(1030,370,-35)),1,0,44⟩
/-- Rotation entry 1433 in the panel certificates modulo 73. -/
def e73_1433 : Entry := ⟨((-350,-470,925),(1030,-275,250),(125,950,530)),1,0,47⟩
/-- Rotation entry 1434 in the panel certificates modulo 73. -/
def e73_1434 : Entry := ⟨((-275,1030,250),(470,350,-925),(950,125,530)),1,0,62⟩
/-- Rotation entry 1435 in the panel certificates modulo 73. -/
def e73_1435 : Entry := ⟨((365,-70,1030),(-730,-790,205),(-730,755,310)),2,0,18⟩
/-- Rotation entry 1436 in the panel certificates modulo 73. -/
def e73_1436 : Entry := ⟨((770,755,190),(370,-590,845),(685,-530,-670)),2,0,44⟩
/-- Rotation entry 1437 in the panel certificates modulo 73. -/
def e73_1437 : Entry := ⟨((230,1010,355),(-35,370,-1030),(1070,-205,-110)),2,0,62⟩
/-- Rotation entry 1438 in the panel certificates modulo 73. -/
def e73_1438 : Entry := ⟨((0,1071,228),(-1095,0,0),(0,228,-1071)),0,5,18⟩
/-- Rotation entry 1439 in the panel certificates modulo 73. -/
def e73_1439 : Entry := ⟨((180,783,744),(15,-756,792),(-1080,120,135)),0,5,67⟩
/-- Rotation entry 1440 in the panel certificates modulo 73. -/
def e73_1440 : Entry := ⟨((-495,972,-96),(180,-15,-1080),(960,504,153)),0,6,14⟩
/-- Rotation entry 1441 in the panel certificates modulo 73. -/
def e73_1441 : Entry := ⟨((495,972,-96),(-180,-15,-1080),(-960,504,153)),0,6,15⟩
/-- Rotation entry 1442 in the panel certificates modulo 73. -/
def e73_1442 : Entry := ⟨((0,228,1071),(-1095,0,0),(0,-1071,228)),0,6,17⟩
/-- Rotation entry 1443 in the panel certificates modulo 73. -/
def e73_1443 : Entry := ⟨((1095,0,0),(0,-1092,81),(0,81,1092)),0,6,18⟩
/-- Rotation entry 1444 in the panel certificates modulo 73. -/
def e73_1444 : Entry := ⟨((945,552,-36),(-540,936,177),(120,-135,1080)),0,6,67⟩
/-- Rotation entry 1445 in the panel certificates modulo 73. -/
def e73_1445 : Entry := ⟨((730,730,-365),(803,-730,146),(146,365,1022)),1,3,0⟩
/-- Rotation entry 1446 in the panel certificates modulo 73. -/
def e73_1446 : Entry := ⟨((803,730,146),(730,-730,-365),(146,-365,1022)),3,3,0⟩
/-- Rotation entry 1447 in the panel certificates modulo 73. -/
def e73_1447 : Entry := ⟨((180,1080,15),(-180,15,1080),(-1065,180,-180)),0,0,14⟩
/-- Rotation entry 1448 in the panel certificates modulo 73. -/
def e73_1448 : Entry := ⟨((855,420,-540),(540,-945,120),(-420,-360,-945)),0,0,20⟩
/-- Rotation entry 1449 in the panel certificates modulo 73. -/
def e73_1449 : Entry := ⟨((-120,1080,135),(-1080,-135,120),(135,-120,1080)),0,0,69⟩
/-- Rotation entry 1450 in the panel certificates modulo 73. -/
def e73_1450 : Entry := ⟨((530,755,-590),(670,190,845),(-685,770,370)),2,0,68⟩
/-- Rotation entry 1451 in the panel certificates modulo 73. -/
def e73_1451 : Entry := ⟨((783,120,756),(180,-1080,-15),(-744,-135,792)),0,3,15⟩
/-- Rotation entry 1452 in the panel certificates modulo 73. -/
def e73_1452 : Entry := ⟨((180,855,660),(960,180,-495),(495,-660,720)),0,0,65⟩
/-- Rotation entry 1453 in the panel certificates modulo 73. -/
def e73_1453 : Entry := ⟨((-730,365,-730),(-730,146,803),(365,1022,146)),1,5,0⟩
/-- Rotation entry 1454 in the panel certificates modulo 73. -/
def e73_1454 : Entry := ⟨((-936,540,-177),(-135,120,1080),(552,945,-36)),0,3,73⟩
/-- Rotation entry 1455 in the panel certificates modulo 73. -/
def e73_1455 : Entry := ⟨((-365,-146,1022),(-730,-730,-365),(-730,803,-146)),2,5,0⟩
/-- Rotation entry 1456 in the panel certificates modulo 73. -/
def e73_1456 : Entry := ⟨((730,365,-730),(730,146,803),(-365,1022,146)),4,5,0⟩
/-- Rotation entry 1457 in the panel certificates modulo 73. -/
def e73_1457 : Entry := ⟨((360,420,-945),(945,-540,120),(420,855,540)),0,0,23⟩
/-- Rotation entry 1458 in the panel certificates modulo 73. -/
def e73_1458 : Entry := ⟨((-120,1080,-135),(1080,135,120),(135,-120,-1080)),0,0,73⟩
/-- Rotation entry 1459 in the panel certificates modulo 73. -/
def e73_1459 : Entry := ⟨((-803,730,146),(-730,-730,-365),(-146,-365,1022)),2,2,0⟩
/-- Rotation entry 1460 in the panel certificates modulo 73. -/
def e73_1460 : Entry := ⟨((-730,730,-365),(-803,-730,146),(-146,365,1022)),4,2,0⟩
/-- Rotation entry 1461 in the panel certificates modulo 73. -/
def e73_1461 : Entry := ⟨((660,855,180),(720,-660,495),(495,-180,-960)),0,0,53⟩
/-- Rotation entry 1462 in the panel certificates modulo 73. -/
def e73_1462 : Entry := ⟨((-660,495,720),(-855,-180,-660),(180,960,-495)),0,0,58⟩
/-- Rotation entry 1463 in the panel certificates modulo 73. -/
def e73_1463 : Entry := ⟨((-660,720,495),(-855,-660,-180),(180,-495,960)),0,0,60⟩
/-- Rotation entry 1464 in the panel certificates modulo 73. -/
def e73_1464 : Entry := ⟨((530,470,-835),(-355,-790,-670),(-890,595,-230)),1,0,15⟩
/-- Rotation entry 1465 in the panel certificates modulo 73. -/
def e73_1465 : Entry := ⟨((910,595,130),(70,130,-1085),(605,-910,-70)),1,0,61⟩
/-- Rotation entry 1466 in the panel certificates modulo 73. -/
def e73_1466 : Entry := ⟨((-230,355,1010),(35,-1030,370),(-1070,-110,-205)),2,0,61⟩
/-- Rotation entry 1467 in the panel certificates modulo 73. -/
def e73_1467 : Entry := ⟨((365,1030,-70),(-730,205,-790),(-730,310,755)),3,0,17⟩
/-- Rotation entry 1468 in the panel certificates modulo 73. -/
def e73_1468 : Entry := ⟨((230,355,1010),(-35,-1030,370),(1070,-110,-205)),3,0,56⟩
/-- Rotation entry 1469 in the panel certificates modulo 73. -/
def e73_1469 : Entry := ⟨((-670,685,530),(-190,-770,755),(845,370,590)),3,0,61⟩
/-- Rotation entry 1470 in the panel certificates modulo 73. -/
def e73_1470 : Entry := ⟨((275,250,1030),(-470,-925,350),(-950,530,125)),4,0,61⟩
/-- Rotation entry 1471 in the panel certificates modulo 73. -/
def e73_1471 : Entry := ⟨((657,660,576),(876,-495,-432),(0,-720,825)),0,2,17⟩
/-- Rotation entry 1472 in the panel certificates modulo 73. -/
def e73_1472 : Entry := ⟨((-657,660,576),(-876,-495,-432),(0,-720,825)),0,3,17⟩
/-- Rotation entry 1473 in the panel certificates modulo 73. -/
def e73_1473 : Entry := ⟨((877,590,286),(650,-845,-250),(-86,-370,1027)),3,2,14⟩
/-- Rotation entry 1474 in the panel certificates modulo 73. -/
def e73_1474 : Entry := ⟨((-818,275,674),(-499,-950,-218),(-530,470,-835)),4,3,14⟩
/-- Rotation entry 1475 in the panel certificates modulo 73. -/
def e73_1475 : Entry := ⟨((120,1080,135),(1080,-135,120),(-135,-120,1080)),0,0,68⟩
/-- Rotation entry 1476 in the panel certificates modulo 73. -/
def e73_1476 : Entry := ⟨((-730,146,803),(-365,-1022,-146),(-730,365,-730)),1,5,0⟩
/-- Rotation entry 1477 in the panel certificates modulo 73. -/
def e73_1477 : Entry := ⟨((-360,945,420),(945,120,540),(420,540,-855)),0,0,26⟩
/-- Rotation entry 1478 in the panel certificates modulo 73. -/
def e73_1478 : Entry := ⟨((-360,420,945),(945,540,120),(420,-855,540)),0,0,32⟩
/-- Rotation entry 1479 in the panel certificates modulo 73. -/
def e73_1479 : Entry := ⟨((-180,660,855),(-960,-495,180),(-495,720,-660)),0,0,49⟩
/-- Rotation entry 1480 in the panel certificates modulo 73. -/
def e73_1480 : Entry := ⟨((595,470,790),(890,-530,-355),(230,835,-670)),3,0,34⟩
/-- Rotation entry 1481 in the panel certificates modulo 73. -/
def e73_1481 : Entry := ⟨((-230,1010,355),(35,370,-1030),(-1070,-205,-110)),3,0,55⟩
/-- Rotation entry 1482 in the panel certificates modulo 73. -/
def e73_1482 : Entry := ⟨((-130,70,1085),(595,-910,130),(-910,-605,-70)),3,0,64⟩
/-- Rotation entry 1483 in the panel certificates modulo 73. -/
def e73_1483 : Entry := ⟨((-670,190,845),(530,-755,590),(-685,-770,-370)),3,0,69⟩
/-- Rotation entry 1484 in the panel certificates modulo 73. -/
def e73_1484 : Entry := ⟨((-1030,355,-110),(35,-230,-1070),(-370,-1010,205)),4,0,34⟩
/-- Rotation entry 1485 in the panel certificates modulo 73. -/
def e73_1485 : Entry := ⟨((275,1030,250),(-470,350,-925),(-950,125,530)),4,0,55⟩
/-- Rotation entry 1486 in the panel certificates modulo 73. -/
def e73_1486 : Entry := ⟨((355,230,1010),(110,-1070,205),(-1030,-35,370)),4,0,64⟩
/-- Rotation entry 1487 in the panel certificates modulo 73. -/
def e73_1487 : Entry := ⟨((190,845,-670),(755,-590,-530),(770,370,685)),4,0,69⟩
/-- Rotation entry 1488 in the panel certificates modulo 73. -/
def e73_1488 : Entry := ⟨((-1095,0,0),(0,81,-1092),(0,1092,81)),0,5,17⟩
/-- Rotation entry 1489 in the panel certificates modulo 73. -/
def e73_1489 : Entry := ⟨((180,-15,1080),(1065,-180,-180),(-180,-1080,15)),0,0,13⟩
/-- Rotation entry 1490 in the panel certificates modulo 73. -/
def e73_1490 : Entry := ⟨((540,-420,855),(945,360,-420),(-120,945,540)),0,0,34⟩
/-- Rotation entry 1491 in the panel certificates modulo 73. -/
def e73_1491 : Entry := ⟨((-180,495,-960),(855,660,180),(-660,720,495)),0,0,60⟩
/-- Rotation entry 1492 in the panel certificates modulo 73. -/
def e73_1492 : Entry := ⟨((-530,470,-835),(355,-790,-670),(890,595,-230)),4,0,14⟩
/-- Rotation entry 1493 in the panel certificates modulo 73. -/
def e73_1493 : Entry := ⟨((-910,595,130),(-70,130,-1085),(-605,-910,-70)),4,0,56⟩
/-- Rotation entry 1494 in the panel certificates modulo 73. -/
def e73_1494 : Entry := ⟨((-783,120,756),(-180,-1080,-15),(744,-135,792)),0,2,14⟩
/-- Rotation entry 1495 in the panel certificates modulo 73. -/
def e73_1495 : Entry := ⟨((818,275,674),(499,-950,-218),(530,470,-835)),1,2,15⟩
/-- Rotation entry 1496 in the panel certificates modulo 73. -/
def e73_1496 : Entry := ⟨((-547,-70,946),(-770,-605,-490),(-554,910,-253)),2,3,14⟩
/-- Rotation entry 1497 in the panel certificates modulo 73. -/
def e73_1497 : Entry := ⟨((-360,420,-945),(-945,-540,120),(-420,855,540)),0,0,30⟩
/-- Rotation entry 1498 in the panel certificates modulo 73. -/
def e73_1498 : Entry := ⟨((-530,755,-590),(-670,190,845),(685,770,370)),3,0,69⟩
/-- Rotation entry 1499 in the panel certificates modulo 73. -/
def e73_1499 : Entry := ⟨((936,540,-177),(135,120,1080),(-552,945,-36)),0,2,72⟩
/-- Rotation entry 1500 in the panel certificates modulo 73. -/
def e73_1500 : Entry := ⟨((-855,420,-540),(-540,-945,120),(420,-360,-945)),0,0,21⟩
/-- Rotation entry 1501 in the panel certificates modulo 73. -/
def e73_1501 : Entry := ⟨((-890,230,-595),(355,-670,-790),(530,835,-470)),4,0,15⟩
/-- Rotation entry 1502 in the panel certificates modulo 73. -/
def e73_1502 : Entry := ⟨((-180,1080,15),(180,15,1080),(1065,180,-180)),0,0,15⟩
/-- Rotation entry 1503 in the panel certificates modulo 73. -/
def e73_1503 : Entry := ⟨((-495,-180,960),(-180,-1041,-288),(960,-288,441)),0,5,46⟩
/-- Rotation entry 1504 in the panel certificates modulo 73. -/
def e73_1504 : Entry := ⟨((-730,803,146),(-365,-146,-1022),(-730,-730,365)),1,6,0⟩
/-- Rotation entry 1505 in the panel certificates modulo 73. -/
def e73_1505 : Entry := ⟨((-365,-70,1030),(730,-790,205),(730,755,310)),3,0,18⟩
/-- Rotation entry 1506 in the panel certificates modulo 73. -/
def e73_1506 : Entry := ⟨((205,1070,-110),(1010,-230,-355),(370,35,1030)),3,0,46⟩
/-- Rotation entry 1507 in the panel certificates modulo 73. -/
def e73_1507 : Entry := ⟨((-770,755,190),(-370,-590,845),(-685,-530,-670)),3,0,49⟩
/-- Rotation entry 1508 in the panel certificates modulo 73. -/
def e73_1508 : Entry := ⟨((130,-595,910),(1085,130,-70),(-70,910,605)),3,0,51⟩
/-- Rotation entry 1509 in the panel certificates modulo 73. -/
def e73_1509 : Entry := ⟨((350,-470,925),(-1030,-275,250),(-125,950,530)),4,0,46⟩
/-- Rotation entry 1510 in the panel certificates modulo 73. -/
def e73_1510 : Entry := ⟨((355,1010,230),(110,205,-1070),(-1030,370,-35)),4,0,49⟩
/-- Rotation entry 1511 in the panel certificates modulo 73. -/
def e73_1511 : Entry := ⟨((350,925,-470),(-1030,250,-275),(-125,530,950)),4,0,51⟩
/-- Rotation entry 1512 in the panel certificates modulo 73. -/
def e73_1512 : Entry := ⟨((0,1071,228),(1095,0,0),(0,228,-1071)),0,5,18⟩
/-- Rotation entry 1513 in the panel certificates modulo 73. -/
def e73_1513 : Entry := ⟨((-15,792,756),(1080,135,-120),(-180,744,-783)),0,5,69⟩
/-- Rotation entry 1514 in the panel certificates modulo 73. -/
def e73_1514 : Entry := ⟨((0,228,1071),(1095,0,0),(0,-1071,228)),0,6,17⟩
/-- Rotation entry 1515 in the panel certificates modulo 73. -/
def e73_1515 : Entry := ⟨((-1095,0,0),(0,-1092,81),(0,81,1092)),0,6,18⟩
/-- Rotation entry 1516 in the panel certificates modulo 73. -/
def e73_1516 : Entry := ⟨((-945,552,-36),(540,936,177),(-120,-135,1080)),0,6,70⟩
/-- Rotation entry 1517 in the panel certificates modulo 73. -/
def e73_1517 : Entry := ⟨((770,370,685),(755,-590,-530),(190,845,-670)),4,0,69⟩
/-- Rotation entry 1518 in the panel certificates modulo 73. -/
def e73_1518 : Entry := ⟨((-876,0,657),(-657,0,-876),(0,-1095,0)),0,2,0⟩
/-- Rotation entry 1519 in the panel certificates modulo 73. -/
def e73_1519 : Entry := ⟨((-70,910,605),(-130,595,-910),(1085,130,-70)),3,0,51⟩
/-- Rotation entry 1520 in the panel certificates modulo 73. -/
def e73_1520 : Entry := ⟨((1022,146,-365),(-365,730,-730),(146,803,730)),2,1,0⟩
/-- Rotation entry 1521 in the panel certificates modulo 73. -/
def e73_1521 : Entry := ⟨((803,-146,-730),(-146,1022,-365),(730,365,730)),3,1,0⟩
/-- Rotation entry 1522 in the panel certificates modulo 73. -/
def e73_1522 : Entry := ⟨((1022,-365,146),(365,730,-730),(146,730,803)),3,2,0⟩
/-- Rotation entry 1523 in the panel certificates modulo 73. -/
def e73_1523 : Entry := ⟨((-825,-720,0),(0,0,1095),(720,-825,0)),0,0,1⟩
/-- Rotation entry 1524 in the panel certificates modulo 73. -/
def e73_1524 : Entry := ⟨((1065,-180,-180),(180,1080,-15),(180,-15,1080)),0,0,13⟩
/-- Rotation entry 1525 in the panel certificates modulo 73. -/
def e73_1525 : Entry := ⟨((945,-540,120),(360,420,-945),(-420,-855,-540)),0,0,23⟩
/-- Rotation entry 1526 in the panel certificates modulo 73. -/
def e73_1526 : Entry := ⟨((-360,-945,420),(-945,120,-540),(-420,540,855)),0,0,33⟩
/-- Rotation entry 1527 in the panel certificates modulo 73. -/
def e73_1527 : Entry := ⟨((540,-420,855),(945,360,-420),(120,-945,-540)),0,0,34⟩
/-- Rotation entry 1528 in the panel certificates modulo 73. -/
def e73_1528 : Entry := ⟨((-355,-790,670),(-890,595,230),(-530,-470,-835)),2,0,16⟩
/-- Rotation entry 1529 in the panel certificates modulo 73. -/
def e73_1529 : Entry := ⟨((110,-355,1030),(1070,230,-35),(205,-1010,-370)),2,0,21⟩
/-- Rotation entry 1530 in the panel certificates modulo 73. -/
def e73_1530 : Entry := ⟨((-275,-470,950),(-1030,350,-125),(-250,-925,-530)),2,0,32⟩
/-- Rotation entry 1531 in the panel certificates modulo 73. -/
def e73_1531 : Entry := ⟨((355,-890,530),(790,595,470),(-670,230,835)),2,0,41⟩
/-- Rotation entry 1532 in the panel certificates modulo 73. -/
def e73_1532 : Entry := ⟨((-70,-790,-755),(-1030,-205,310),(365,-730,730)),2,0,42⟩
/-- Rotation entry 1533 in the panel certificates modulo 73. -/
def e73_1533 : Entry := ⟨((925,-470,350),(530,950,-125),(250,-275,-1030)),2,0,45⟩
/-- Rotation entry 1534 in the panel certificates modulo 73. -/
def e73_1534 : Entry := ⟨((130,-1085,-70),(595,130,-910),(-910,-70,-605)),2,0,49⟩
/-- Rotation entry 1535 in the panel certificates modulo 73. -/
def e73_1535 : Entry := ⟨((770,-685,370),(190,670,845),(755,530,-590)),2,0,70⟩
/-- Rotation entry 1536 in the panel certificates modulo 73. -/
def e73_1536 : Entry := ⟨((770,-370,685),(755,590,-530),(-190,845,670)),2,0,72⟩
/-- Rotation entry 1537 in the panel certificates modulo 73. -/
def e73_1537 : Entry := ⟨((0,-1095,0),(-1092,0,-81),(-81,0,1092)),0,2,2⟩
/-- Rotation entry 1538 in the panel certificates modulo 73. -/
def e73_1538 : Entry := ⟨((636,-855,-252),(873,660,-36),(-180,180,-1065)),0,2,12⟩
/-- Rotation entry 1539 in the panel certificates modulo 73. -/
def e73_1539 : Entry := ⟨((744,-135,792),(783,-120,-756),(-180,-1080,-15)),0,2,14⟩
/-- Rotation entry 1540 in the panel certificates modulo 73. -/
def e73_1540 : Entry := ⟨((252,-855,636),(-1065,-180,180),(36,660,873)),0,2,15⟩
/-- Rotation entry 1541 in the panel certificates modulo 73. -/
def e73_1541 : Entry := ⟨((540,-945,120),(432,120,-999),(-849,-540,-432)),0,2,20⟩
/-- Rotation entry 1542 in the panel certificates modulo 73. -/
def e73_1542 : Entry := ⟨((540,-855,420),(-828,-660,-279),(471,-180,-972)),0,2,29⟩
/-- Rotation entry 1543 in the panel certificates modulo 73. -/
def e73_1543 : Entry := ⟨((684,-855,12),(-663,-540,-684),(-540,-420,855)),0,2,35⟩
/-- Rotation entry 1544 in the panel certificates modulo 73. -/
def e73_1544 : Entry := ⟨((495,180,960),(-972,-15,504),(96,-1080,153)),0,2,52⟩
/-- Rotation entry 1545 in the panel certificates modulo 73. -/
def e73_1545 : Entry := ⟨((1041,-180,288),(-180,495,960),(288,960,-441)),0,2,62⟩
/-- Rotation entry 1546 in the panel certificates modulo 73. -/
def e73_1546 : Entry := ⟨((180,-855,-660),(-471,540,-828),(972,420,-279)),0,2,64⟩
/-- Rotation entry 1547 in the panel certificates modulo 73. -/
def e73_1547 : Entry := ⟨((744,-180,-783),(-792,15,-756),(135,1080,-120)),0,2,74⟩
/-- Rotation entry 1548 in the panel certificates modulo 73. -/
def e73_1548 : Entry := ⟨((803,-730,-146),(-146,-365,1022),(730,730,365)),2,2,0⟩
/-- Rotation entry 1549 in the panel certificates modulo 73. -/
def e73_1549 : Entry := ⟨((540,-945,120),(855,420,-540),(420,360,945)),0,0,20⟩
/-- Rotation entry 1550 in the panel certificates modulo 73. -/
def e73_1550 : Entry := ⟨((-540,-945,120),(-855,420,-540),(-420,360,945)),0,0,21⟩
/-- Rotation entry 1551 in the panel certificates modulo 73. -/
def e73_1551 : Entry := ⟨((-945,-540,120),(-360,420,-945),(420,-855,-540)),0,0,30⟩
/-- Rotation entry 1552 in the panel certificates modulo 73. -/
def e73_1552 : Entry := ⟨((-540,-420,855),(-945,360,-420),(-120,-945,-540)),0,0,35⟩
/-- Rotation entry 1553 in the panel certificates modulo 73. -/
def e73_1553 : Entry := ⟨((360,-945,420),(945,120,-540),(420,540,855)),0,0,36⟩
/-- Rotation entry 1554 in the panel certificates modulo 73. -/
def e73_1554 : Entry := ⟨((-180,-960,495),(855,180,660),(-660,495,720)),0,0,58⟩
/-- Rotation entry 1555 in the panel certificates modulo 73. -/
def e73_1555 : Entry := ⟨((-180,-960,-495),(855,180,-660),(660,-495,720)),0,0,61⟩
/-- Rotation entry 1556 in the panel certificates modulo 73. -/
def e73_1556 : Entry := ⟨((180,-660,855),(960,495,180),(-495,720,660)),0,0,66⟩
/-- Rotation entry 1557 in the panel certificates modulo 73. -/
def e73_1557 : Entry := ⟨((-120,-135,1080),(1080,120,135),(135,-1080,-120)),0,0,70⟩
/-- Rotation entry 1558 in the panel certificates modulo 73. -/
def e73_1558 : Entry := ⟨((-790,-730,205),(-70,365,1030),(755,-730,310)),2,0,3⟩
/-- Rotation entry 1559 in the panel certificates modulo 73. -/
def e73_1559 : Entry := ⟨((-770,-770,-115),(-605,490,770),(490,-605,770)),2,0,6⟩
/-- Rotation entry 1560 in the panel certificates modulo 73. -/
def e73_1560 : Entry := ⟨((1030,-110,-355),(35,1070,-230),(370,205,1010)),2,0,31⟩
/-- Rotation entry 1561 in the panel certificates modulo 73. -/
def e73_1561 : Entry := ⟨((950,125,-530),(470,350,925),(275,-1030,250)),2,0,60⟩
/-- Rotation entry 1562 in the panel certificates modulo 73. -/
def e73_1562 : Entry := ⟨((-530,-590,755),(-670,845,190),(685,370,770)),2,0,74⟩
/-- Rotation entry 1563 in the panel certificates modulo 73. -/
def e73_1563 : Entry := ⟨((-657,-660,-576),(0,720,-825),(876,-495,-432)),0,2,17⟩
/-- Rotation entry 1564 in the panel certificates modulo 73. -/
def e73_1564 : Entry := ⟨((365,-1022,146),(-730,-146,803),(730,365,730)),3,6,0⟩
/-- Rotation entry 1565 in the panel certificates modulo 73. -/
def e73_1565 : Entry := ⟨((825,-720,0),(0,0,1095),(-720,-825,0)),0,0,4⟩
/-- Rotation entry 1566 in the panel certificates modulo 73. -/
def e73_1566 : Entry := ⟨((470,-790,595),(835,670,230),(530,-355,-890)),2,0,37⟩
/-- Rotation entry 1567 in the panel certificates modulo 73. -/
def e73_1567 : Entry := ⟨((-755,-770,-190),(-530,685,-670),(-590,370,845)),2,0,50⟩
/-- Rotation entry 1568 in the panel certificates modulo 73. -/
def e73_1568 : Entry := ⟨((-590,-530,755),(-845,670,-190),(370,685,770)),2,0,69⟩
/-- Rotation entry 1569 in the panel certificates modulo 73. -/
def e73_1569 : Entry := ⟨((-660,-873,-36),(-855,636,252),(-180,180,-1065)),0,6,12⟩
/-- Rotation entry 1570 in the panel certificates modulo 73. -/
def e73_1570 : Entry := ⟨((495,-972,96),(960,504,153),(-180,15,1080)),0,6,14⟩
/-- Rotation entry 1571 in the panel certificates modulo 73. -/
def e73_1571 : Entry := ⟨((-495,-972,96),(-960,504,153),(180,15,1080)),0,6,15⟩
/-- Rotation entry 1572 in the panel certificates modulo 73. -/
def e73_1572 : Entry := ⟨((720,-495,660),(-825,-432,576),(0,-876,-657)),0,6,43⟩
/-- Rotation entry 1573 in the panel certificates modulo 73. -/
def e73_1573 : Entry := ⟨((495,-660,-720),(-660,369,-792),(720,792,-231)),0,6,48⟩
/-- Rotation entry 1574 in the panel certificates modulo 73. -/
def e73_1574 : Entry := ⟨((-120,-1080,-135),(945,-36,-552),(-540,177,-936)),0,6,68⟩
/-- Rotation entry 1575 in the panel certificates modulo 73. -/
def e73_1575 : Entry := ⟨((-205,-730,790),(-1010,-146,-397),(370,-803,-646)),2,6,2⟩
/-- Rotation entry 1576 in the panel certificates modulo 73. -/
def e73_1576 : Entry := ⟨((730,-638,509),(365,866,562),(730,205,-790)),2,6,17⟩
/-- Rotation entry 1577 in the panel certificates modulo 73. -/
def e73_1577 : Entry := ⟨((-365,-1022,-146),(-730,146,803),(730,-365,730)),1,5,0⟩
/-- Rotation entry 1578 in the panel certificates modulo 73. -/
def e73_1578 : Entry := ⟨((-730,-730,-365),(-365,-146,1022),(730,-803,146)),2,5,0⟩
/-- Rotation entry 1579 in the panel certificates modulo 73. -/
def e73_1579 : Entry := ⟨((730,-730,-365),(365,-146,1022),(-730,-803,146)),3,5,0⟩
/-- Rotation entry 1580 in the panel certificates modulo 73. -/
def e73_1580 : Entry := ⟨((365,-1022,-146),(730,146,803),(-730,-365,730)),4,5,0⟩
/-- Rotation entry 1581 in the panel certificates modulo 73. -/
def e73_1581 : Entry := ⟨((-730,-730,-365),(-803,730,146),(146,365,-1022)),2,2,0⟩
/-- Rotation entry 1582 in the panel certificates modulo 73. -/
def e73_1582 : Entry := ⟨((730,-730,-365),(803,730,146),(-146,365,-1022)),3,3,0⟩
/-- Rotation entry 1583 in the panel certificates modulo 73. -/
def e73_1583 : Entry := ⟨((-365,-1022,146),(730,-146,803),(-730,365,730)),2,6,0⟩
/-- Rotation entry 1584 in the panel certificates modulo 73. -/
def e73_1584 : Entry := ⟨((180,-960,-495),(-855,180,-660),(-660,-495,720)),0,0,56⟩
/-- Rotation entry 1585 in the panel certificates modulo 73. -/
def e73_1585 : Entry := ⟨((180,-960,495),(-855,180,660),(660,495,720)),0,0,59⟩
/-- Rotation entry 1586 in the panel certificates modulo 73. -/
def e73_1586 : Entry := ⟨((120,-135,1080),(-1080,120,135),(-135,-1080,-120)),0,0,67⟩
/-- Rotation entry 1587 in the panel certificates modulo 73. -/
def e73_1587 : Entry := ⟨((790,-730,205),(70,365,1030),(-755,-730,310)),3,0,2⟩
/-- Rotation entry 1588 in the panel certificates modulo 73. -/
def e73_1588 : Entry := ⟨((-470,-790,595),(-835,670,230),(-530,-355,-890)),3,0,32⟩
/-- Rotation entry 1589 in the panel certificates modulo 73. -/
def e73_1589 : Entry := ⟨((275,-470,950),(1030,350,-125),(250,-925,-530)),3,0,37⟩
/-- Rotation entry 1590 in the panel certificates modulo 73. -/
def e73_1590 : Entry := ⟨((70,-790,-755),(1030,-205,310),(-365,-730,730)),3,0,39⟩
/-- Rotation entry 1591 in the panel certificates modulo 73. -/
def e73_1591 : Entry := ⟨((755,-770,-190),(530,685,-670),(590,370,845)),3,0,43⟩
/-- Rotation entry 1592 in the panel certificates modulo 73. -/
def e73_1592 : Entry := ⟨((-925,-470,350),(-530,950,-125),(-250,-275,-1030)),3,0,48⟩
/-- Rotation entry 1593 in the panel certificates modulo 73. -/
def e73_1593 : Entry := ⟨((590,-530,755),(845,670,-190),(-370,685,770)),3,0,68⟩
/-- Rotation entry 1594 in the panel certificates modulo 73. -/
def e73_1594 : Entry := ⟨((530,-590,755),(670,845,190),(-685,370,770)),3,0,71⟩
/-- Rotation entry 1595 in the panel certificates modulo 73. -/
def e73_1595 : Entry := ⟨((-770,-370,685),(-755,590,-530),(190,845,670)),3,0,73⟩
/-- Rotation entry 1596 in the panel certificates modulo 73. -/
def e73_1596 : Entry := ⟨((660,-873,-36),(855,636,252),(180,180,-1065)),0,6,5⟩
/-- Rotation entry 1597 in the panel certificates modulo 73. -/
def e73_1597 : Entry := ⟨((-495,-660,-720),(660,369,-792),(-720,792,-231)),0,6,45⟩
/-- Rotation entry 1598 in the panel certificates modulo 73. -/
def e73_1598 : Entry := ⟨((-720,-495,660),(825,-432,576),(0,-876,-657)),0,6,50⟩
/-- Rotation entry 1599 in the panel certificates modulo 73. -/
def e73_1599 : Entry := ⟨((120,-1080,-135),(-945,-36,-552),(540,177,-936)),0,6,69⟩
/-- Rotation entry 1600 in the panel certificates modulo 73. -/
def e73_1600 : Entry := ⟨((205,-730,790),(1010,-146,-397),(-370,-803,-646)),3,6,3⟩
/-- Rotation entry 1601 in the panel certificates modulo 73. -/
def e73_1601 : Entry := ⟨((-730,-638,509),(-365,866,562),(-730,205,-790)),3,6,17⟩
/-- Rotation entry 1602 in the panel certificates modulo 73. -/
def e73_1602 : Entry := ⟨((-1022,-365,146),(-365,730,-730),(-146,730,803)),2,3,0⟩
/-- Rotation entry 1603 in the panel certificates modulo 73. -/
def e73_1603 : Entry := ⟨((-1065,-180,-180),(-180,1080,-15),(-180,-15,1080)),0,0,16⟩
/-- Rotation entry 1604 in the panel certificates modulo 73. -/
def e73_1604 : Entry := ⟨((-180,-660,855),(-960,495,180),(495,720,660)),0,0,63⟩
/-- Rotation entry 1605 in the panel certificates modulo 73. -/
def e73_1605 : Entry := ⟨((770,-770,-115),(605,490,770),(-490,-605,770)),3,0,11⟩
/-- Rotation entry 1606 in the panel certificates modulo 73. -/
def e73_1606 : Entry := ⟨((-1030,-110,-355),(-35,1070,-230),(-370,205,1010)),3,0,38⟩
/-- Rotation entry 1607 in the panel certificates modulo 73. -/
def e73_1607 : Entry := ⟨((-950,125,-530),(-470,350,925),(-275,-1030,250)),3,0,57⟩
/-- Rotation entry 1608 in the panel certificates modulo 73. -/
def e73_1608 : Entry := ⟨((0,-1095,0),(1092,0,-81),(81,0,1092)),0,3,3⟩
/-- Rotation entry 1609 in the panel certificates modulo 73. -/
def e73_1609 : Entry := ⟨((-636,-855,-252),(-873,660,-36),(180,180,-1065)),0,3,5⟩
/-- Rotation entry 1610 in the panel certificates modulo 73. -/
def e73_1610 : Entry := ⟨((-252,-855,636),(-1065,180,-180),(-36,660,873)),0,3,14⟩
/-- Rotation entry 1611 in the panel certificates modulo 73. -/
def e73_1611 : Entry := ⟨((-744,-135,792),(-783,-120,-756),(180,-1080,-15)),0,3,15⟩
/-- Rotation entry 1612 in the panel certificates modulo 73. -/
def e73_1612 : Entry := ⟨((657,-660,-576),(0,720,-825),(-876,-495,-432)),0,3,17⟩
/-- Rotation entry 1613 in the panel certificates modulo 73. -/
def e73_1613 : Entry := ⟨((-803,-730,-146),(146,-365,1022),(-730,730,365)),3,3,0⟩
/-- Rotation entry 1614 in the panel certificates modulo 73. -/
def e73_1614 : Entry := ⟨((-803,-146,-730),(146,1022,-365),(-730,365,730)),2,4,0⟩
/-- Rotation entry 1615 in the panel certificates modulo 73. -/
def e73_1615 : Entry := ⟨((-1022,146,-365),(365,730,-730),(-146,803,730)),3,4,0⟩
/-- Rotation entry 1616 in the panel certificates modulo 73. -/
def e73_1616 : Entry := ⟨((355,-790,670),(890,595,230),(530,-470,-835)),3,0,13⟩
/-- Rotation entry 1617 in the panel certificates modulo 73. -/
def e73_1617 : Entry := ⟨((-110,-355,1030),(-1070,230,-35),(-205,-1010,-370)),3,0,20⟩
/-- Rotation entry 1618 in the panel certificates modulo 73. -/
def e73_1618 : Entry := ⟨((-355,-890,530),(-790,595,470),(670,230,835)),3,0,40⟩
/-- Rotation entry 1619 in the panel certificates modulo 73. -/
def e73_1619 : Entry := ⟨((-130,-1085,-70),(-595,130,-910),(910,-70,-605)),3,0,44⟩
/-- Rotation entry 1620 in the panel certificates modulo 73. -/
def e73_1620 : Entry := ⟨((-770,-685,370),(-190,670,845),(-755,530,-590)),3,0,67⟩
/-- Rotation entry 1621 in the panel certificates modulo 73. -/
def e73_1621 : Entry := ⟨((-252,-855,636),(1065,-180,180),(-36,660,873)),0,3,14⟩
/-- Rotation entry 1622 in the panel certificates modulo 73. -/
def e73_1622 : Entry := ⟨((-540,-945,120),(-432,120,-999),(849,-540,-432)),0,3,21⟩
/-- Rotation entry 1623 in the panel certificates modulo 73. -/
def e73_1623 : Entry := ⟨((-540,-855,420),(828,-660,-279),(-471,-180,-972)),0,3,24⟩
/-- Rotation entry 1624 in the panel certificates modulo 73. -/
def e73_1624 : Entry := ⟨((-684,-855,12),(663,-540,-684),(540,-420,855)),0,3,34⟩
/-- Rotation entry 1625 in the panel certificates modulo 73. -/
def e73_1625 : Entry := ⟨((-495,180,960),(972,-15,504),(-96,-1080,153)),0,3,53⟩
/-- Rotation entry 1626 in the panel certificates modulo 73. -/
def e73_1626 : Entry := ⟨((-1041,-180,288),(180,495,960),(-288,960,-441)),0,3,55⟩
/-- Rotation entry 1627 in the panel certificates modulo 73. -/
def e73_1627 : Entry := ⟨((-180,-855,-660),(471,540,-828),(-972,420,-279)),0,3,65⟩
/-- Rotation entry 1628 in the panel certificates modulo 73. -/
def e73_1628 : Entry := ⟨((-744,-180,-783),(792,15,-756),(-135,1080,-120)),0,3,71⟩
/-- Rotation entry 1629 in the panel certificates modulo 73. -/
def e73_1629 : Entry := ⟨((130,1085,70),(-595,130,-910),(910,-70,-605)),3,0,44⟩
/-- Rotation entry 1630 in the panel certificates modulo 73. -/
def e73_1630 : Entry := ⟨((70,605,910),(130,-910,595),(-1085,-70,130)),3,0,47⟩
/-- Rotation entry 1631 in the panel certificates modulo 73. -/
def e73_1631 : Entry := ⟨((-205,-110,1070),(-1010,-355,-230),(-370,1030,35)),3,0,54⟩
/-- Rotation entry 1632 in the panel certificates modulo 73. -/
def e73_1632 : Entry := ⟨((670,530,685),(190,755,-770),(-845,590,370)),3,0,62⟩
/-- Rotation entry 1633 in the panel certificates modulo 73. -/
def e73_1633 : Entry := ⟨((770,190,755),(370,845,-590),(685,-670,-530)),3,0,65⟩
/-- Rotation entry 1634 in the panel certificates modulo 73. -/
def e73_1634 : Entry := ⟨((670,845,190),(-530,590,-755),(685,-370,-770)),3,0,71⟩
/-- Rotation entry 1635 in the panel certificates modulo 73. -/
def e73_1635 : Entry := ⟨((945,-36,552),(-540,177,936),(120,1080,-135)),0,5,72⟩
/-- Rotation entry 1636 in the panel certificates modulo 73. -/
def e73_1636 : Entry := ⟨((15,756,792),(-1080,-120,135),(180,-783,744)),0,6,71⟩
/-- Rotation entry 1637 in the panel certificates modulo 73. -/
def e73_1637 : Entry := ⟨((0,-720,825),(0,-825,-720),(1095,0,0)),0,0,17⟩
/-- Rotation entry 1638 in the panel certificates modulo 73. -/
def e73_1638 : Entry := ⟨((1030,-110,355),(-35,-1070,-230),(370,205,-1010)),1,0,29⟩
/-- Rotation entry 1639 in the panel certificates modulo 73. -/
def e73_1639 : Entry := ⟨((-770,685,370),(-755,-530,-590),(-190,-670,845)),1,0,71⟩
/-- Rotation entry 1640 in the panel certificates modulo 73. -/
def e73_1640 : Entry := ⟨((-595,790,470),(-890,-355,-530),(-230,-670,835)),3,0,29⟩
/-- Rotation entry 1641 in the panel certificates modulo 73. -/
def e73_1641 : Entry := ⟨((890,-595,230),(-355,-790,-670),(-530,-470,835)),1,0,15⟩
/-- Rotation entry 1642 in the panel certificates modulo 73. -/
def e73_1642 : Entry := ⟨((-190,-670,845),(-755,-530,-590),(-770,685,370)),1,0,71⟩
/-- Rotation entry 1643 in the panel certificates modulo 73. -/
def e73_1643 : Entry := ⟨((495,960,-180),(180,-288,-1041),(-960,441,-288)),0,6,54⟩
/-- Rotation entry 1644 in the panel certificates modulo 73. -/
def e73_1644 : Entry := ⟨((730,-365,730),(803,146,-730),(146,1022,365)),1,4,0⟩
/-- Rotation entry 1645 in the panel certificates modulo 73. -/
def e73_1645 : Entry := ⟨((803,146,730),(730,-365,-730),(146,1022,-365)),2,4,0⟩
/-- Rotation entry 1646 in the panel certificates modulo 73. -/
def e73_1646 : Entry := ⟨((180,15,1080),(-180,1080,15),(-1065,-180,180)),0,0,15⟩
/-- Rotation entry 1647 in the panel certificates modulo 73. -/
def e73_1647 : Entry := ⟨((855,-540,420),(540,120,-945),(-420,-945,-360)),0,0,40⟩
/-- Rotation entry 1648 in the panel certificates modulo 73. -/
def e73_1648 : Entry := ⟨((783,756,120),(180,-15,-1080),(-744,792,-135)),0,4,14⟩
/-- Rotation entry 1649 in the panel certificates modulo 73. -/
def e73_1649 : Entry := ⟨((-730,-730,365),(-730,803,146),(365,146,1022)),1,6,0⟩
/-- Rotation entry 1650 in the panel certificates modulo 73. -/
def e73_1650 : Entry := ⟨((-936,-177,540),(-135,1080,120),(552,-36,945)),0,4,70⟩
/-- Rotation entry 1651 in the panel certificates modulo 73. -/
def e73_1651 : Entry := ⟨((-803,146,730),(-730,-365,-730),(-146,1022,-365)),3,1,0⟩
/-- Rotation entry 1652 in the panel certificates modulo 73. -/
def e73_1652 : Entry := ⟨((-730,-365,730),(-803,146,-730),(-146,1022,365)),4,1,0⟩
/-- Rotation entry 1653 in the panel certificates modulo 73. -/
def e73_1653 : Entry := ⟨((530,-835,470),(-355,-670,-790),(-890,-230,595)),1,0,14⟩
/-- Rotation entry 1654 in the panel certificates modulo 73. -/
def e73_1654 : Entry := ⟨((910,130,595),(70,-1085,130),(605,-70,-910)),1,0,55⟩
/-- Rotation entry 1655 in the panel certificates modulo 73. -/
def e73_1655 : Entry := ⟨((657,576,660),(876,-432,-495),(0,825,-720)),0,1,18⟩
/-- Rotation entry 1656 in the panel certificates modulo 73. -/
def e73_1656 : Entry := ⟨((-657,576,660),(-876,-432,-495),(0,825,-720)),0,4,18⟩
/-- Rotation entry 1657 in the panel certificates modulo 73. -/
def e73_1657 : Entry := ⟨((547,946,-70),(770,-490,-605),(554,-253,910)),2,1,14⟩
/-- Rotation entry 1658 in the panel certificates modulo 73. -/
def e73_1658 : Entry := ⟨((-530,-835,470),(-818,674,275),(499,218,950)),4,4,15⟩
/-- Rotation entry 1659 in the panel certificates modulo 73. -/
def e73_1659 : Entry := ⟨((0,-720,825),(0,-825,-720),(-1095,0,0)),0,0,17⟩
/-- Rotation entry 1660 in the panel certificates modulo 73. -/
def e73_1660 : Entry := ⟨((595,790,470),(890,-355,-530),(230,-670,835)),2,0,24⟩
/-- Rotation entry 1661 in the panel certificates modulo 73. -/
def e73_1661 : Entry := ⟨((-130,1085,70),(595,130,-910),(-910,-70,-605)),2,0,49⟩
/-- Rotation entry 1662 in the panel certificates modulo 73. -/
def e73_1662 : Entry := ⟨((-670,530,685),(-190,755,-770),(845,590,370)),2,0,55⟩
/-- Rotation entry 1663 in the panel certificates modulo 73. -/
def e73_1663 : Entry := ⟨((-670,845,190),(530,590,-755),(-685,-370,-770)),2,0,74⟩
/-- Rotation entry 1664 in the panel certificates modulo 73. -/
def e73_1664 : Entry := ⟨((-1030,-110,355),(35,-1070,-230),(-370,205,-1010)),4,0,24⟩
/-- Rotation entry 1665 in the panel certificates modulo 73. -/
def e73_1665 : Entry := ⟨((770,685,370),(755,-530,-590),(190,-670,845)),4,0,74⟩
/-- Rotation entry 1666 in the panel certificates modulo 73. -/
def e73_1666 : Entry := ⟨((-530,-835,470),(355,-670,-790),(890,-230,595)),4,0,15⟩
/-- Rotation entry 1667 in the panel certificates modulo 73. -/
def e73_1667 : Entry := ⟨((-910,130,595),(-70,-1085,130),(-605,-70,-910)),4,0,62⟩
/-- Rotation entry 1668 in the panel certificates modulo 73. -/
def e73_1668 : Entry := ⟨((-783,756,120),(-180,-15,-1080),(744,792,-135)),0,1,15⟩
/-- Rotation entry 1669 in the panel certificates modulo 73. -/
def e73_1669 : Entry := ⟨((530,-835,470),(818,674,275),(-499,218,950)),1,1,14⟩
/-- Rotation entry 1670 in the panel certificates modulo 73. -/
def e73_1670 : Entry := ⟨((-877,286,590),(-650,-250,-845),(86,1027,-370)),3,4,14⟩
/-- Rotation entry 1671 in the panel certificates modulo 73. -/
def e73_1671 : Entry := ⟨((730,-730,365),(730,803,146),(-365,146,1022)),4,6,0⟩
/-- Rotation entry 1672 in the panel certificates modulo 73. -/
def e73_1672 : Entry := ⟨((936,-177,540),(135,1080,120),(-552,-36,945)),0,1,67⟩
/-- Rotation entry 1673 in the panel certificates modulo 73. -/
def e73_1673 : Entry := ⟨((-890,-595,230),(355,-790,-670),(530,-470,835)),4,0,14⟩
/-- Rotation entry 1674 in the panel certificates modulo 73. -/
def e73_1674 : Entry := ⟨((-855,-540,420),(-540,120,-945),(420,-945,-360)),0,0,41⟩
/-- Rotation entry 1675 in the panel certificates modulo 73. -/
def e73_1675 : Entry := ⟨((-180,15,1080),(180,1080,15),(1065,-180,180)),0,0,14⟩
/-- Rotation entry 1676 in the panel certificates modulo 73. -/
def e73_1676 : Entry := ⟨((-495,960,-180),(-180,-288,-1041),(960,441,-288)),0,6,51⟩
/-- Rotation entry 1677 in the panel certificates modulo 73. -/
def e73_1677 : Entry := ⟨((-70,605,910),(-130,-910,595),(1085,-70,130)),2,0,46⟩
/-- Rotation entry 1678 in the panel certificates modulo 73. -/
def e73_1678 : Entry := ⟨((205,-110,1070),(1010,-355,-230),(370,1030,35)),2,0,51⟩
/-- Rotation entry 1679 in the panel certificates modulo 73. -/
def e73_1679 : Entry := ⟨((-770,190,755),(-370,845,-590),(-685,-670,-530)),2,0,64⟩
/-- Rotation entry 1680 in the panel certificates modulo 73. -/
def e73_1680 : Entry := ⟨((-945,-36,552),(540,177,936),(-120,1080,-135)),0,5,73⟩
/-- Rotation entry 1681 in the panel certificates modulo 73. -/
def e73_1681 : Entry := ⟨((-180,744,783),(-15,792,-756),(1080,135,120)),0,6,73⟩
/-- Rotation entry 1682 in the panel certificates modulo 73. -/
def e73_1682 : Entry := ⟨((190,-670,845),(755,-530,-590),(770,685,370)),4,0,74⟩
/-- Rotation entry 1683 in the panel certificates modulo 73. -/
def e73_1683 : Entry := ⟨((1022,146,-365),(365,-730,730),(146,803,730)),2,1,0⟩
/-- Rotation entry 1684 in the panel certificates modulo 73. -/
def e73_1684 : Entry := ⟨((1022,-365,146),(-365,-730,730),(146,730,803)),3,2,0⟩
/-- Rotation entry 1685 in the panel certificates modulo 73. -/
def e73_1685 : Entry := ⟨((-825,0,-720),(0,1095,0),(720,0,-825)),0,0,2⟩
/-- Rotation entry 1686 in the panel certificates modulo 73. -/
def e73_1686 : Entry := ⟨((540,855,-420),(945,-420,360),(120,-540,-945)),0,0,24⟩
/-- Rotation entry 1687 in the panel certificates modulo 73. -/
def e73_1687 : Entry := ⟨((945,120,-540),(360,-945,420),(-420,-540,-855)),0,0,36⟩
/-- Rotation entry 1688 in the panel certificates modulo 73. -/
def e73_1688 : Entry := ⟨((-180,855,-660),(-960,180,495),(495,660,720)),0,0,45⟩
/-- Rotation entry 1689 in the panel certificates modulo 73. -/
def e73_1689 : Entry := ⟨((250,650,-845),(-845,650,250),(-650,-595,-650)),3,0,7⟩
/-- Rotation entry 1690 in the panel certificates modulo 73. -/
def e73_1690 : Entry := ⟨((-355,670,-790),(-890,230,595),(-530,-835,-470)),3,0,16⟩
/-- Rotation entry 1691 in the panel certificates modulo 73. -/
def e73_1691 : Entry := ⟨((-70,-755,-790),(-1030,310,-205),(365,730,-730)),3,0,19⟩
/-- Rotation entry 1692 in the panel certificates modulo 73. -/
def e73_1692 : Entry := ⟨((530,250,-925),(125,1030,350),(950,-275,470)),3,0,25⟩
/-- Rotation entry 1693 in the panel certificates modulo 73. -/
def e73_1693 : Entry := ⟨((-275,950,-470),(-1030,-125,350),(-250,-530,-925)),3,0,26⟩
/-- Rotation entry 1694 in the panel certificates modulo 73. -/
def e73_1694 : Entry := ⟨((110,1030,-355),(1070,-35,230),(205,-370,-1010)),3,0,41⟩
/-- Rotation entry 1695 in the panel certificates modulo 73. -/
def e73_1695 : Entry := ⟨((925,350,-470),(530,-125,950),(250,-1030,-275)),3,0,63⟩
/-- Rotation entry 1696 in the panel certificates modulo 73. -/
def e73_1696 : Entry := ⟨((130,-70,-1085),(595,-910,130),(-910,-605,-70)),3,0,64⟩
/-- Rotation entry 1697 in the panel certificates modulo 73. -/
def e73_1697 : Entry := ⟨((770,685,-370),(755,-530,590),(-190,670,845)),3,0,67⟩
/-- Rotation entry 1698 in the panel certificates modulo 73. -/
def e73_1698 : Entry := ⟨((770,370,-685),(190,845,670),(755,-590,530)),3,0,73⟩
/-- Rotation entry 1699 in the panel certificates modulo 73. -/
def e73_1699 : Entry := ⟨((0,0,-1095),(-1092,-81,0),(-81,1092,0)),0,1,1⟩
/-- Rotation entry 1700 in the panel certificates modulo 73. -/
def e73_1700 : Entry := ⟨((636,-252,-855),(873,-36,660),(-180,-1065,180)),0,1,10⟩
/-- Rotation entry 1701 in the panel certificates modulo 73. -/
def e73_1701 : Entry := ⟨((252,636,-855),(-1065,180,-180),(36,873,660)),0,1,14⟩
/-- Rotation entry 1702 in the panel certificates modulo 73. -/
def e73_1702 : Entry := ⟨((684,12,-855),(-663,-684,-540),(-540,855,-420)),0,1,29⟩
/-- Rotation entry 1703 in the panel certificates modulo 73. -/
def e73_1703 : Entry := ⟨((540,420,-855),(-828,-279,-660),(471,-972,-180)),0,1,35⟩
/-- Rotation entry 1704 in the panel certificates modulo 73. -/
def e73_1704 : Entry := ⟨((540,120,-945),(432,-999,120),(-849,-432,-540)),0,1,40⟩
/-- Rotation entry 1705 in the panel certificates modulo 73. -/
def e73_1705 : Entry := ⟨((495,960,180),(-972,504,-15),(96,153,-1080)),0,1,43⟩
/-- Rotation entry 1706 in the panel certificates modulo 73. -/
def e73_1706 : Entry := ⟨((180,-660,-855),(-471,-828,540),(972,-279,420)),0,1,49⟩
/-- Rotation entry 1707 in the panel certificates modulo 73. -/
def e73_1707 : Entry := ⟨((1041,288,-180),(-180,960,495),(288,-441,960)),0,1,56⟩
/-- Rotation entry 1708 in the panel certificates modulo 73. -/
def e73_1708 : Entry := ⟨((744,-783,-180),(-792,-756,15),(135,-120,1080)),0,1,69⟩
/-- Rotation entry 1709 in the panel certificates modulo 73. -/
def e73_1709 : Entry := ⟨((-540,855,-420),(-945,-420,360),(-120,-540,-945)),0,0,29⟩
/-- Rotation entry 1710 in the panel certificates modulo 73. -/
def e73_1710 : Entry := ⟨((-945,120,-540),(-360,-945,420),(420,-540,-855)),0,0,33⟩
/-- Rotation entry 1711 in the panel certificates modulo 73. -/
def e73_1711 : Entry := ⟨((540,120,-945),(855,-540,420),(420,945,360)),0,0,40⟩
/-- Rotation entry 1712 in the panel certificates modulo 73. -/
def e73_1712 : Entry := ⟨((-540,120,-945),(-855,-540,420),(-420,945,360)),0,0,41⟩
/-- Rotation entry 1713 in the panel certificates modulo 73. -/
def e73_1713 : Entry := ⟨((180,855,-660),(960,180,495),(-495,660,720)),0,0,48⟩
/-- Rotation entry 1714 in the panel certificates modulo 73. -/
def e73_1714 : Entry := ⟨((-790,205,-730),(-70,1030,365),(755,310,-730)),3,0,4⟩
/-- Rotation entry 1715 in the panel certificates modulo 73. -/
def e73_1715 : Entry := ⟨((-770,-115,-770),(-605,770,490),(490,770,-605)),3,0,9⟩
/-- Rotation entry 1716 in the panel certificates modulo 73. -/
def e73_1716 : Entry := ⟨((1030,-355,-110),(35,-230,1070),(370,1010,205)),3,0,28⟩
/-- Rotation entry 1717 in the panel certificates modulo 73. -/
def e73_1717 : Entry := ⟨((950,-530,125),(470,925,350),(275,250,-1030)),3,0,58⟩
/-- Rotation entry 1718 in the panel certificates modulo 73. -/
def e73_1718 : Entry := ⟨((180,1065,-180),(-636,252,855),(-873,36,-660)),0,1,10⟩
/-- Rotation entry 1719 in the panel certificates modulo 73. -/
def e73_1719 : Entry := ⟨((252,636,-855),(1065,-180,180),(36,873,660)),0,1,14⟩
/-- Rotation entry 1720 in the panel certificates modulo 73. -/
def e73_1720 : Entry := ⟨((-657,-576,-660),(0,-825,720),(876,-432,-495)),0,1,18⟩
/-- Rotation entry 1721 in the panel certificates modulo 73. -/
def e73_1721 : Entry := ⟨((365,146,-1022),(-730,803,-146),(730,730,365)),2,5,0⟩
/-- Rotation entry 1722 in the panel certificates modulo 73. -/
def e73_1722 : Entry := ⟨((825,0,-720),(0,1095,0),(-720,0,-825)),0,0,3⟩
/-- Rotation entry 1723 in the panel certificates modulo 73. -/
def e73_1723 : Entry := ⟨((470,595,-790),(835,230,670),(530,-890,-355)),3,0,27⟩
/-- Rotation entry 1724 in the panel certificates modulo 73. -/
def e73_1724 : Entry := ⟨((-755,-190,-770),(-530,-670,685),(-590,845,370)),3,0,53⟩
/-- Rotation entry 1725 in the panel certificates modulo 73. -/
def e73_1725 : Entry := ⟨((-590,755,-530),(-845,-190,670),(370,770,685)),3,0,74⟩
/-- Rotation entry 1726 in the panel certificates modulo 73. -/
def e73_1726 : Entry := ⟨((180,1065,-180),(660,36,873),(855,-252,-636)),0,5,10⟩
/-- Rotation entry 1727 in the panel certificates modulo 73. -/
def e73_1727 : Entry := ⟨((-495,96,-972),(-960,153,504),(180,1080,15)),0,5,14⟩
/-- Rotation entry 1728 in the panel certificates modulo 73. -/
def e73_1728 : Entry := ⟨((495,96,-972),(960,153,504),(-180,1080,15)),0,5,15⟩
/-- Rotation entry 1729 in the panel certificates modulo 73. -/
def e73_1729 : Entry := ⟨((720,660,-495),(-825,576,-432),(0,-657,-876)),0,5,52⟩
/-- Rotation entry 1730 in the panel certificates modulo 73. -/
def e73_1730 : Entry := ⟨((495,-720,-660),(-660,-792,369),(720,-231,792)),0,5,66⟩
/-- Rotation entry 1731 in the panel certificates modulo 73. -/
def e73_1731 : Entry := ⟨((-120,-135,-1080),(945,-552,-36),(-540,-936,177)),0,5,71⟩
/-- Rotation entry 1732 in the panel certificates modulo 73. -/
def e73_1732 : Entry := ⟨((-205,790,-730),(-1010,-397,-146),(370,-646,-803)),3,5,1⟩
/-- Rotation entry 1733 in the panel certificates modulo 73. -/
def e73_1733 : Entry := ⟨((730,509,-638),(365,562,866),(730,-790,205)),3,5,18⟩
/-- Rotation entry 1734 in the panel certificates modulo 73. -/
def e73_1734 : Entry := ⟨((730,-365,-730),(365,1022,-146),(-730,146,-803)),2,6,0⟩
/-- Rotation entry 1735 in the panel certificates modulo 73. -/
def e73_1735 : Entry := ⟨((-730,-365,-730),(-803,146,730),(146,-1022,365)),3,1,0⟩
/-- Rotation entry 1736 in the panel certificates modulo 73. -/
def e73_1736 : Entry := ⟨((-730,-365,-730),(-365,1022,-146),(730,146,-803)),3,6,0⟩
/-- Rotation entry 1737 in the panel certificates modulo 73. -/
def e73_1737 : Entry := ⟨((-365,-146,-1022),(-730,803,146),(730,730,-365)),1,6,0⟩
/-- Rotation entry 1738 in the panel certificates modulo 73. -/
def e73_1738 : Entry := ⟨((365,-146,-1022),(730,803,146),(-730,730,-365)),4,6,0⟩
/-- Rotation entry 1739 in the panel certificates modulo 73. -/
def e73_1739 : Entry := ⟨((-365,146,-1022),(730,803,-146),(-730,730,365)),3,5,0⟩
/-- Rotation entry 1740 in the panel certificates modulo 73. -/
def e73_1740 : Entry := ⟨((790,205,-730),(70,1030,365),(-755,310,-730)),2,0,1⟩
/-- Rotation entry 1741 in the panel certificates modulo 73. -/
def e73_1741 : Entry := ⟨((-250,650,-845),(845,650,250),(650,-595,-650)),2,0,10⟩
/-- Rotation entry 1742 in the panel certificates modulo 73. -/
def e73_1742 : Entry := ⟨((70,-755,-790),(1030,310,-205),(-365,730,-730)),2,0,22⟩
/-- Rotation entry 1743 in the panel certificates modulo 73. -/
def e73_1743 : Entry := ⟨((-470,595,-790),(-835,230,670),(-530,-890,-355)),2,0,26⟩
/-- Rotation entry 1744 in the panel certificates modulo 73. -/
def e73_1744 : Entry := ⟨((275,950,-470),(1030,-125,350),(250,-530,-925)),2,0,27⟩
/-- Rotation entry 1745 in the panel certificates modulo 73. -/
def e73_1745 : Entry := ⟨((-530,250,-925),(-125,1030,350),(-950,-275,470)),2,0,28⟩
/-- Rotation entry 1746 in the panel certificates modulo 73. -/
def e73_1746 : Entry := ⟨((755,-190,-770),(530,-670,685),(590,845,370)),2,0,52⟩
/-- Rotation entry 1747 in the panel certificates modulo 73. -/
def e73_1747 : Entry := ⟨((-925,350,-470),(-530,-125,950),(-250,-1030,-275)),2,0,66⟩
/-- Rotation entry 1748 in the panel certificates modulo 73. -/
def e73_1748 : Entry := ⟨((-770,685,-370),(-755,-530,590),(190,670,845)),2,0,70⟩
/-- Rotation entry 1749 in the panel certificates modulo 73. -/
def e73_1749 : Entry := ⟨((590,755,-530),(845,-190,670),(-370,770,685)),2,0,71⟩
/-- Rotation entry 1750 in the panel certificates modulo 73. -/
def e73_1750 : Entry := ⟨((-180,1065,-180),(-660,36,873),(-855,-252,-636)),0,5,7⟩
/-- Rotation entry 1751 in the panel certificates modulo 73. -/
def e73_1751 : Entry := ⟨((-720,660,-495),(825,576,-432),(0,-657,-876)),0,5,53⟩
/-- Rotation entry 1752 in the panel certificates modulo 73. -/
def e73_1752 : Entry := ⟨((-495,-720,-660),(660,-792,369),(-720,-231,792)),0,5,63⟩
/-- Rotation entry 1753 in the panel certificates modulo 73. -/
def e73_1753 : Entry := ⟨((120,-135,-1080),(-945,-552,-36),(540,-936,177)),0,5,74⟩
/-- Rotation entry 1754 in the panel certificates modulo 73. -/
def e73_1754 : Entry := ⟨((205,790,-730),(1010,-397,-146),(-370,-646,-803)),2,5,4⟩
/-- Rotation entry 1755 in the panel certificates modulo 73. -/
def e73_1755 : Entry := ⟨((-730,509,-638),(-365,562,866),(-730,-790,205)),2,5,18⟩
/-- Rotation entry 1756 in the panel certificates modulo 73. -/
def e73_1756 : Entry := ⟨((-1022,146,-365),(-365,-730,730),(-146,803,730)),3,4,0⟩
/-- Rotation entry 1757 in the panel certificates modulo 73. -/
def e73_1757 : Entry := ⟨((770,-115,-770),(605,770,490),(-490,770,-605)),2,0,8⟩
/-- Rotation entry 1758 in the panel certificates modulo 73. -/
def e73_1758 : Entry := ⟨((-1030,-355,-110),(-35,-230,1070),(-370,1010,205)),2,0,25⟩
/-- Rotation entry 1759 in the panel certificates modulo 73. -/
def e73_1759 : Entry := ⟨((-950,-530,125),(-470,925,350),(-275,250,-1030)),2,0,59⟩
/-- Rotation entry 1760 in the panel certificates modulo 73. -/
def e73_1760 : Entry := ⟨((0,0,-1095),(1092,-81,0),(81,1092,0)),0,4,4⟩
/-- Rotation entry 1761 in the panel certificates modulo 73. -/
def e73_1761 : Entry := ⟨((-180,1065,-180),(636,252,855),(873,36,-660)),0,4,7⟩
/-- Rotation entry 1762 in the panel certificates modulo 73. -/
def e73_1762 : Entry := ⟨((-252,636,-855),(1065,180,-180),(-36,873,660)),0,4,15⟩
/-- Rotation entry 1763 in the panel certificates modulo 73. -/
def e73_1763 : Entry := ⟨((657,-576,-660),(0,-825,720),(-876,-432,-495)),0,4,18⟩
/-- Rotation entry 1764 in the panel certificates modulo 73. -/
def e73_1764 : Entry := ⟨((-1022,-365,146),(365,-730,730),(-146,730,803)),2,3,0⟩
/-- Rotation entry 1765 in the panel certificates modulo 73. -/
def e73_1765 : Entry := ⟨((355,670,-790),(890,230,595),(530,-835,-470)),2,0,13⟩
/-- Rotation entry 1766 in the panel certificates modulo 73. -/
def e73_1766 : Entry := ⟨((-110,1030,-355),(-1070,-35,230),(-205,-370,-1010)),2,0,40⟩
/-- Rotation entry 1767 in the panel certificates modulo 73. -/
def e73_1767 : Entry := ⟨((-130,-70,-1085),(-595,-910,130),(910,-605,-70)),2,0,65⟩
/-- Rotation entry 1768 in the panel certificates modulo 73. -/
def e73_1768 : Entry := ⟨((-770,370,-685),(-190,845,670),(-755,-590,530)),2,0,72⟩
/-- Rotation entry 1769 in the panel certificates modulo 73. -/
def e73_1769 : Entry := ⟨((-636,-252,-855),(-873,-36,660),(180,-1065,180)),0,4,7⟩
/-- Rotation entry 1770 in the panel certificates modulo 73. -/
def e73_1770 : Entry := ⟨((-684,12,-855),(663,-684,-540),(540,855,-420)),0,4,24⟩
/-- Rotation entry 1771 in the panel certificates modulo 73. -/
def e73_1771 : Entry := ⟨((-540,420,-855),(828,-279,-660),(-471,-972,-180)),0,4,34⟩
/-- Rotation entry 1772 in the panel certificates modulo 73. -/
def e73_1772 : Entry := ⟨((-540,120,-945),(-432,-999,120),(849,-432,-540)),0,4,41⟩
/-- Rotation entry 1773 in the panel certificates modulo 73. -/
def e73_1773 : Entry := ⟨((-180,-660,-855),(471,-828,540),(-972,-279,420)),0,4,44⟩
/-- Rotation entry 1774 in the panel certificates modulo 73. -/
def e73_1774 : Entry := ⟨((-495,960,180),(972,504,-15),(-96,153,-1080)),0,4,50⟩
/-- Rotation entry 1775 in the panel certificates modulo 73. -/
def e73_1775 : Entry := ⟨((-1041,288,-180),(180,960,495),(-288,-441,960)),0,4,61⟩
/-- Rotation entry 1776 in the panel certificates modulo 73. -/
def e73_1776 : Entry := ⟨((-744,-783,-180),(792,-756,15),(-135,-120,1080)),0,4,68⟩
/-- Rotation entry 1777 in the panel certificates modulo 73. -/
def e73_1777 : Entry := ⟨((730,-365,-730),(803,146,730),(-146,-1022,365)),2,4,0⟩
/-- Rotation entry 1778 in the panel certificates modulo 73. -/
def e73_1778 : Entry := ⟨((730,-146,803),(-365,-1022,146),(730,-365,-730)),2,6,0⟩
/-- Rotation entry 1779 in the panel certificates modulo 73. -/
def e73_1779 : Entry := ⟨((960,495,-180),(-441,960,288),(-288,180,-1041)),0,3,49⟩
/-- Rotation entry 1780 in the panel certificates modulo 73. -/
def e73_1780 : Entry := ⟨((783,180,-744),(-756,15,-792),(-120,1080,135)),0,3,69⟩
/-- Rotation entry 1781 in the panel certificates modulo 73. -/
def e73_1781 : Entry := ⟨((855,540,-420),(180,471,972),(-660,828,-279)),0,6,41⟩
/-- Rotation entry 1782 in the panel certificates modulo 73. -/
def e73_1782 : Entry := ⟨((730,803,-146),(-365,146,-1022),(730,-730,-365)),3,5,0⟩
/-- Rotation entry 1783 in the panel certificates modulo 73. -/
def e73_1783 : Entry := ⟨((960,-180,495),(-441,288,960),(-288,-1041,180)),0,4,64⟩
/-- Rotation entry 1784 in the panel certificates modulo 73. -/
def e73_1784 : Entry := ⟨((783,-744,180),(-756,-792,15),(-120,135,1080)),0,4,74⟩
/-- Rotation entry 1785 in the panel certificates modulo 73. -/
def e73_1785 : Entry := ⟨((855,-420,540),(180,972,471),(-660,-279,828)),0,5,21⟩
/-- Rotation entry 1786 in the panel certificates modulo 73. -/
def e73_1786 : Entry := ⟨((-730,-146,803),(365,-1022,146),(-730,-365,-730)),3,6,0⟩
/-- Rotation entry 1787 in the panel certificates modulo 73. -/
def e73_1787 : Entry := ⟨((-960,495,-180),(441,960,288),(288,180,-1041)),0,2,44⟩
/-- Rotation entry 1788 in the panel certificates modulo 73. -/
def e73_1788 : Entry := ⟨((135,-1080,-120),(744,180,-783),(-792,-15,-756)),0,2,70⟩
/-- Rotation entry 1789 in the panel certificates modulo 73. -/
def e73_1789 : Entry := ⟨((-855,540,-420),(-180,471,972),(660,828,-279)),0,6,40⟩
/-- Rotation entry 1790 in the panel certificates modulo 73. -/
def e73_1790 : Entry := ⟨((-730,803,-146),(365,146,-1022),(-730,-730,-365)),2,5,0⟩
/-- Rotation entry 1791 in the panel certificates modulo 73. -/
def e73_1791 : Entry := ⟨((-960,-180,495),(441,288,960),(288,-1041,180)),0,1,65⟩
/-- Rotation entry 1792 in the panel certificates modulo 73. -/
def e73_1792 : Entry := ⟨((135,-120,-1080),(744,-783,180),(-792,-756,-15)),0,1,73⟩
/-- Rotation entry 1793 in the panel certificates modulo 73. -/
def e73_1793 : Entry := ⟨((-855,-420,540),(-180,972,471),(660,-279,828)),0,5,20⟩
/-- Rotation entry 1794 in the panel certificates modulo 73. -/
def e73_1794 : Entry := ⟨((540,120,945),(-855,540,420),(420,945,-360)),0,0,22⟩
/-- Rotation entry 1795 in the panel certificates modulo 73. -/
def e73_1795 : Entry := ⟨((540,420,855),(-120,-945,540),(-945,360,420)),0,0,25⟩
/-- Rotation entry 1796 in the panel certificates modulo 73. -/
def e73_1796 : Entry := ⟨((360,945,420),(-945,120,540),(-420,540,-855)),0,0,27⟩
/-- Rotation entry 1797 in the panel certificates modulo 73. -/
def e73_1797 : Entry := ⟨((1030,310,205),(365,-730,-730),(70,-755,790)),1,0,40⟩
/-- Rotation entry 1798 in the panel certificates modulo 73. -/
def e73_1798 : Entry := ⟨((-355,530,890),(-670,-835,230),(790,-470,595)),1,0,42⟩
/-- Rotation entry 1799 in the panel certificates modulo 73. -/
def e73_1799 : Entry := ⟨((845,-370,590),(670,685,-530),(-190,770,755)),1,0,59⟩
/-- Rotation entry 1800 in the panel certificates modulo 73. -/
def e73_1800 : Entry := ⟨((-370,590,845),(-770,-755,190),(-685,530,-670)),1,0,63⟩
/-- Rotation entry 1801 in the panel certificates modulo 73. -/
def e73_1801 : Entry := ⟨((205,370,1010),(110,-1030,355),(1070,35,-230)),2,0,40⟩
/-- Rotation entry 1802 in the panel certificates modulo 73. -/
def e73_1802 : Entry := ⟨((275,-250,1030),(-950,-530,125),(-470,925,350)),2,0,59⟩
/-- Rotation entry 1803 in the panel certificates modulo 73. -/
def e73_1803 : Entry := ⟨((-355,1010,-230),(-1030,-370,-35),(-110,205,1070)),2,0,63⟩
/-- Rotation entry 1804 in the panel certificates modulo 73. -/
def e73_1804 : Entry := ⟨((849,540,-432),(-432,-120,-999),(540,-945,-120)),0,3,42⟩
/-- Rotation entry 1805 in the panel certificates modulo 73. -/
def e73_1805 : Entry := ⟨((960,504,-153),(-180,15,-1080),(495,-972,-96)),0,5,13⟩
/-- Rotation entry 1806 in the panel certificates modulo 73. -/
def e73_1806 : Entry := ⟨((945,-360,420),(-360,231,1008),(420,1008,-81)),0,5,35⟩
/-- Rotation entry 1807 in the panel certificates modulo 73. -/
def e73_1807 : Entry := ⟨((-720,495,660),(0,-876,657),(825,432,576)),0,5,54⟩
/-- Rotation entry 1808 in the panel certificates modulo 73. -/
def e73_1808 : Entry := ⟨((15,792,756),(-1080,135,-120),(180,744,-783)),0,5,68⟩
/-- Rotation entry 1809 in the panel certificates modulo 73. -/
def e73_1809 : Entry := ⟨((-205,1070,-110),(-370,35,1030),(-1010,-230,-355)),2,0,47⟩
/-- Rotation entry 1810 in the panel certificates modulo 73. -/
def e73_1810 : Entry := ⟨((792,660,369),(231,-720,792),(720,-495,-660)),0,3,54⟩
/-- Rotation entry 1811 in the panel certificates modulo 73. -/
def e73_1811 : Entry := ⟨((370,685,-770),(845,-670,-190),(590,530,755)),1,0,73⟩
/-- Rotation entry 1812 in the panel certificates modulo 73. -/
def e73_1812 : Entry := ⟨((-972,15,504),(495,-180,960),(96,1080,153)),0,2,47⟩
/-- Rotation entry 1813 in the panel certificates modulo 73. -/
def e73_1813 : Entry := ⟨((540,471,828),(420,-972,279),(855,180,-660)),0,5,61⟩
/-- Rotation entry 1814 in the panel certificates modulo 73. -/
def e73_1814 : Entry := ⟨((-370,685,-770),(-845,-670,-190),(-590,530,755)),4,0,72⟩
/-- Rotation entry 1815 in the panel certificates modulo 73. -/
def e73_1815 : Entry := ⟨((972,15,504),(-495,-180,960),(-96,1080,153)),0,3,46⟩
/-- Rotation entry 1816 in the panel certificates modulo 73. -/
def e73_1816 : Entry := ⟨((-540,471,828),(-420,-972,279),(-855,180,-660)),0,5,56⟩
/-- Rotation entry 1817 in the panel certificates modulo 73. -/
def e73_1817 : Entry := ⟨((205,1070,-110),(370,35,1030),(1010,-230,-355)),3,0,46⟩
/-- Rotation entry 1818 in the panel certificates modulo 73. -/
def e73_1818 : Entry := ⟨((-230,1010,355),(-35,-370,1030),(-1070,-205,-110)),3,0,55⟩
/-- Rotation entry 1819 in the panel certificates modulo 73. -/
def e73_1819 : Entry := ⟨((-792,660,369),(-231,-720,792),(-720,-495,-660)),0,2,51⟩
/-- Rotation entry 1820 in the panel certificates modulo 73. -/
def e73_1820 : Entry := ⟨((-180,783,744),(-15,-756,792),(1080,120,135)),0,5,70⟩
/-- Rotation entry 1821 in the panel certificates modulo 73. -/
def e73_1821 : Entry := ⟨((-540,120,945),(855,540,420),(-420,945,-360)),0,0,19⟩
/-- Rotation entry 1822 in the panel certificates modulo 73. -/
def e73_1822 : Entry := ⟨((-540,420,855),(120,-945,540),(945,360,420)),0,0,28⟩
/-- Rotation entry 1823 in the panel certificates modulo 73. -/
def e73_1823 : Entry := ⟨((-205,370,1010),(-110,-1030,355),(-1070,35,-230)),3,0,41⟩
/-- Rotation entry 1824 in the panel certificates modulo 73. -/
def e73_1824 : Entry := ⟨((-275,-250,1030),(950,-530,125),(470,925,350)),3,0,58⟩
/-- Rotation entry 1825 in the panel certificates modulo 73. -/
def e73_1825 : Entry := ⟨((355,1010,-230),(1030,-370,-35),(110,205,1070)),3,0,66⟩
/-- Rotation entry 1826 in the panel certificates modulo 73. -/
def e73_1826 : Entry := ⟨((355,530,890),(670,-835,230),(-790,-470,595)),4,0,39⟩
/-- Rotation entry 1827 in the panel certificates modulo 73. -/
def e73_1827 : Entry := ⟨((-1030,310,205),(-365,-730,-730),(-70,-755,790)),4,0,41⟩
/-- Rotation entry 1828 in the panel certificates modulo 73. -/
def e73_1828 : Entry := ⟨((-845,-370,590),(-670,685,-530),(190,770,755)),4,0,58⟩
/-- Rotation entry 1829 in the panel certificates modulo 73. -/
def e73_1829 : Entry := ⟨((370,590,845),(770,-755,190),(685,530,-670)),4,0,66⟩
/-- Rotation entry 1830 in the panel certificates modulo 73. -/
def e73_1830 : Entry := ⟨((-849,540,-432),(432,-120,-999),(-540,-945,-120)),0,2,39⟩
/-- Rotation entry 1831 in the panel certificates modulo 73. -/
def e73_1831 : Entry := ⟨((-960,504,-153),(180,15,-1080),(-495,-972,-96)),0,5,16⟩
/-- Rotation entry 1832 in the panel certificates modulo 73. -/
def e73_1832 : Entry := ⟨((-945,-360,420),(360,231,1008),(-420,1008,-81)),0,5,34⟩
/-- Rotation entry 1833 in the panel certificates modulo 73. -/
def e73_1833 : Entry := ⟨((720,495,660),(0,-876,657),(-825,432,576)),0,5,51⟩
/-- Rotation entry 1834 in the panel certificates modulo 73. -/
def e73_1834 : Entry := ⟨((-365,-730,730),(-1022,146,-365),(146,-803,-730)),3,4,0⟩
/-- Rotation entry 1835 in the panel certificates modulo 73. -/
def e73_1835 : Entry := ⟨((595,-230,890),(-470,835,530),(790,670,-355)),2,0,11⟩
/-- Rotation entry 1836 in the panel certificates modulo 73. -/
def e73_1836 : Entry := ⟨((1010,-370,205),(-230,-35,1070),(355,1030,110)),2,0,36⟩
/-- Rotation entry 1837 in the panel certificates modulo 73. -/
def e73_1837 : Entry := ⟨((110,-1030,355),(205,370,1010),(-1070,-35,230)),2,0,40⟩
/-- Rotation entry 1838 in the panel certificates modulo 73. -/
def e73_1838 : Entry := ⟨((825,0,720),(432,876,-495),(576,-657,-660)),0,1,2⟩
/-- Rotation entry 1839 in the panel certificates modulo 73. -/
def e73_1839 : Entry := ⟨((228,-1071,0),(0,0,-1095),(1071,228,0)),0,1,4⟩
/-- Rotation entry 1840 in the panel certificates modulo 73. -/
def e73_1840 : Entry := ⟨((1080,15,-180),(153,504,960),(96,-972,495)),0,1,12⟩
/-- Rotation entry 1841 in the panel certificates modulo 73. -/
def e73_1841 : Entry := ⟨((1065,-180,180),(252,636,-855),(-36,-873,-660)),0,1,14⟩
/-- Rotation entry 1842 in the panel certificates modulo 73. -/
def e73_1842 : Entry := ⟨((783,-756,-120),(744,792,-135),(180,15,1080)),0,1,15⟩
/-- Rotation entry 1843 in the panel certificates modulo 73. -/
def e73_1843 : Entry := ⟨((-657,-576,660),(0,825,720),(876,-432,495)),0,1,17⟩
/-- Rotation entry 1844 in the panel certificates modulo 73. -/
def e73_1844 : Entry := ⟨((-663,-684,-540),(684,12,-855),(540,-855,420)),0,1,29⟩
/-- Rotation entry 1845 in the panel certificates modulo 73. -/
def e73_1845 : Entry := ⟨((120,-540,945),(-432,849,540),(999,432,120)),0,1,38⟩
/-- Rotation entry 1846 in the panel certificates modulo 73. -/
def e73_1846 : Entry := ⟨((231,-792,-720),(-792,369,-660),(720,660,-495)),0,1,52⟩
/-- Rotation entry 1847 in the panel certificates modulo 73. -/
def e73_1847 : Entry := ⟨((-495,-660,720),(-432,-576,-825),(876,-657,0)),0,1,64⟩
/-- Rotation entry 1848 in the panel certificates modulo 73. -/
def e73_1848 : Entry := ⟨((180,-660,855),(471,828,540),(972,-279,-420)),0,1,66⟩
/-- Rotation entry 1849 in the panel certificates modulo 73. -/
def e73_1849 : Entry := ⟨((936,-177,-540),(135,1080,-120),(552,36,945)),0,1,74⟩
/-- Rotation entry 1850 in the panel certificates modulo 73. -/
def e73_1850 : Entry := ⟨((660,-495,-720),(-792,-720,-231),(369,-660,792)),0,2,58⟩
/-- Rotation entry 1851 in the panel certificates modulo 73. -/
def e73_1851 : Entry := ⟨((530,-685,670),(-590,370,845),(-755,-770,-190)),2,0,50⟩
/-- Rotation entry 1852 in the panel certificates modulo 73. -/
def e73_1852 : Entry := ⟨((845,-190,670),(590,755,-530),(370,-770,-685)),2,0,71⟩
/-- Rotation entry 1853 in the panel certificates modulo 73. -/
def e73_1853 : Entry := ⟨((972,-495,96),(504,960,-153),(15,-180,-1080)),0,2,7⟩
/-- Rotation entry 1854 in the panel certificates modulo 73. -/
def e73_1854 : Entry := ⟨((-15,-1080,180),(-756,-120,-783),(792,-135,-744)),0,2,11⟩
/-- Rotation entry 1855 in the panel certificates modulo 73. -/
def e73_1855 : Entry := ⟨((-252,-855,-636),(-36,660,-873),(1065,-180,-180)),0,2,13⟩
/-- Rotation entry 1856 in the panel certificates modulo 73. -/
def e73_1856 : Entry := ⟨((972,-420,-279),(-471,-540,-828),(-180,-855,660)),0,2,48⟩
/-- Rotation entry 1857 in the panel certificates modulo 73. -/
def e73_1857 : Entry := ⟨((657,0,876),(660,720,-495),(576,-825,-432)),0,2,55⟩
/-- Rotation entry 1858 in the panel certificates modulo 73. -/
def e73_1858 : Entry := ⟨((360,-1008,-231),(-420,81,-1008),(-945,-420,360)),0,6,29⟩
/-- Rotation entry 1859 in the panel certificates modulo 73. -/
def e73_1859 : Entry := ⟨((-120,-540,945),(135,936,552),(1080,-177,36)),0,6,31⟩
/-- Rotation entry 1860 in the panel certificates modulo 73. -/
def e73_1860 : Entry := ⟨((180,-495,960),(1080,96,-153),(15,-972,-504)),0,6,60⟩
/-- Rotation entry 1861 in the panel certificates modulo 73. -/
def e73_1861 : Entry := ⟨((120,-1080,-135),(-945,-36,-552),(-540,-177,936)),0,6,69⟩
/-- Rotation entry 1862 in the panel certificates modulo 73. -/
def e73_1862 : Entry := ⟨((22,-1085,146),(-1030,-70,-365),(-371,130,1022)),2,2,4⟩
/-- Rotation entry 1863 in the panel certificates modulo 73. -/
def e73_1863 : Entry := ⟨((-838,-685,166),(-250,530,925),(659,-670,562)),2,2,27⟩
/-- Rotation entry 1864 in the panel certificates modulo 73. -/
def e73_1864 : Entry := ⟨((-22,-490,979),(-685,770,370),(854,605,322)),2,2,68⟩
/-- Rotation entry 1865 in the panel certificates modulo 73. -/
def e73_1865 : Entry := ⟨((770,-370,685),(301,1030,218),(718,-35,-826)),2,2,72⟩
/-- Rotation entry 1866 in the panel certificates modulo 73. -/
def e73_1866 : Entry := ⟨((-530,-685,670),(590,370,845),(755,-770,-190)),3,0,43⟩
/-- Rotation entry 1867 in the panel certificates modulo 73. -/
def e73_1867 : Entry := ⟨((-845,-190,670),(-590,755,-530),(-370,-770,-685)),3,0,74⟩
/-- Rotation entry 1868 in the panel certificates modulo 73. -/
def e73_1868 : Entry := ⟨((15,-1080,180),(756,-120,-783),(-792,-135,-744)),0,3,6⟩
/-- Rotation entry 1869 in the panel certificates modulo 73. -/
def e73_1869 : Entry := ⟨((-972,-495,96),(-504,960,-153),(-15,-180,-1080)),0,3,10⟩
/-- Rotation entry 1870 in the panel certificates modulo 73. -/
def e73_1870 : Entry := ⟨((252,-855,-636),(36,660,-873),(-1065,-180,-180)),0,3,16⟩
/-- Rotation entry 1871 in the panel certificates modulo 73. -/
def e73_1871 : Entry := ⟨((-972,-420,-279),(471,-540,-828),(180,-855,660)),0,3,45⟩
/-- Rotation entry 1872 in the panel certificates modulo 73. -/
def e73_1872 : Entry := ⟨((-660,-495,-720),(792,-720,-231),(-369,-660,792)),0,3,59⟩
/-- Rotation entry 1873 in the panel certificates modulo 73. -/
def e73_1873 : Entry := ⟨((-657,0,876),(-660,720,-495),(-576,-825,-432)),0,3,62⟩
/-- Rotation entry 1874 in the panel certificates modulo 73. -/
def e73_1874 : Entry := ⟨((-360,-1008,-231),(420,81,-1008),(945,-420,360)),0,6,24⟩
/-- Rotation entry 1875 in the panel certificates modulo 73. -/
def e73_1875 : Entry := ⟨((120,-540,945),(-135,936,552),(-1080,-177,36)),0,6,38⟩
/-- Rotation entry 1876 in the panel certificates modulo 73. -/
def e73_1876 : Entry := ⟨((-180,-495,960),(-1080,96,-153),(-15,-972,-504)),0,6,57⟩
/-- Rotation entry 1877 in the panel certificates modulo 73. -/
def e73_1877 : Entry := ⟨((-120,-1080,-135),(945,-36,-552),(540,-177,936)),0,6,68⟩
/-- Rotation entry 1878 in the panel certificates modulo 73. -/
def e73_1878 : Entry := ⟨((-22,-1085,146),(1030,-70,-365),(371,130,1022)),3,3,1⟩
/-- Rotation entry 1879 in the panel certificates modulo 73. -/
def e73_1879 : Entry := ⟨((838,-685,166),(250,530,925),(-659,-670,562)),3,3,26⟩
/-- Rotation entry 1880 in the panel certificates modulo 73. -/
def e73_1880 : Entry := ⟨((22,-490,979),(685,770,370),(-854,605,322)),3,3,69⟩
/-- Rotation entry 1881 in the panel certificates modulo 73. -/
def e73_1881 : Entry := ⟨((-770,-370,685),(-301,1030,218),(-718,-35,-826)),3,3,73⟩
/-- Rotation entry 1882 in the panel certificates modulo 73. -/
def e73_1882 : Entry := ⟨((365,-730,730),(1022,146,-365),(-146,-803,-730)),2,1,0⟩
/-- Rotation entry 1883 in the panel certificates modulo 73. -/
def e73_1883 : Entry := ⟨((-595,-230,890),(470,835,530),(-790,670,-355)),3,0,6⟩
/-- Rotation entry 1884 in the panel certificates modulo 73. -/
def e73_1884 : Entry := ⟨((-1010,-370,205),(230,-35,1070),(-355,1030,110)),3,0,33⟩
/-- Rotation entry 1885 in the panel certificates modulo 73. -/
def e73_1885 : Entry := ⟨((-110,-1030,355),(-205,370,1010),(1070,-35,230)),3,0,41⟩
/-- Rotation entry 1886 in the panel certificates modulo 73. -/
def e73_1886 : Entry := ⟨((540,-855,-420),(471,-180,972),(-828,-660,279)),0,3,31⟩
/-- Rotation entry 1887 in the panel certificates modulo 73. -/
def e73_1887 : Entry := ⟨((-228,-1071,0),(0,0,-1095),(-1071,228,0)),0,4,1⟩
/-- Rotation entry 1888 in the panel certificates modulo 73. -/
def e73_1888 : Entry := ⟨((657,-576,660),(0,825,720),(-876,-432,495)),0,4,17⟩
/-- Rotation entry 1889 in the panel certificates modulo 73. -/
def e73_1889 : Entry := ⟨((663,-684,-540),(-684,12,-855),(-540,-855,420)),0,4,24⟩
/-- Rotation entry 1890 in the panel certificates modulo 73. -/
def e73_1890 : Entry := ⟨((-180,-660,855),(-471,828,540),(-972,-279,-420)),0,4,63⟩
/-- Rotation entry 1891 in the panel certificates modulo 73. -/
def e73_1891 : Entry := ⟨((360,420,945),(-945,540,120),(-420,-855,540)),0,0,37⟩
/-- Rotation entry 1892 in the panel certificates modulo 73. -/
def e73_1892 : Entry := ⟨((540,855,420),(-120,540,-945),(-945,420,360)),0,0,38⟩
/-- Rotation entry 1893 in the panel certificates modulo 73. -/
def e73_1893 : Entry := ⟨((540,945,120),(-855,420,540),(420,-360,945)),0,0,39⟩
/-- Rotation entry 1894 in the panel certificates modulo 73. -/
def e73_1894 : Entry := ⟨((-355,890,530),(-670,230,-835),(790,595,-470)),1,0,19⟩
/-- Rotation entry 1895 in the panel certificates modulo 73. -/
def e73_1895 : Entry := ⟨((1030,205,310),(365,-730,-730),(70,790,-755)),1,0,20⟩
/-- Rotation entry 1896 in the panel certificates modulo 73. -/
def e73_1896 : Entry := ⟨((-370,845,590),(-770,190,-755),(-685,-670,530)),1,0,45⟩
/-- Rotation entry 1897 in the panel certificates modulo 73. -/
def e73_1897 : Entry := ⟨((845,590,-370),(670,-530,685),(-190,755,770)),1,0,57⟩
/-- Rotation entry 1898 in the panel certificates modulo 73. -/
def e73_1898 : Entry := ⟨((205,1010,370),(110,355,-1030),(1070,-230,35)),3,0,20⟩
/-- Rotation entry 1899 in the panel certificates modulo 73. -/
def e73_1899 : Entry := ⟨((-355,-230,1010),(-1030,-35,-370),(-110,1070,205)),3,0,45⟩
/-- Rotation entry 1900 in the panel certificates modulo 73. -/
def e73_1900 : Entry := ⟨((275,1030,-250),(-950,125,-530),(-470,350,925)),3,0,57⟩
/-- Rotation entry 1901 in the panel certificates modulo 73. -/
def e73_1901 : Entry := ⟨((849,-432,540),(-432,-999,-120),(540,-120,-945)),0,4,19⟩
/-- Rotation entry 1902 in the panel certificates modulo 73. -/
def e73_1902 : Entry := ⟨((120,1080,-135),(-540,177,936),(945,-36,552)),0,5,72⟩
/-- Rotation entry 1903 in the panel certificates modulo 73. -/
def e73_1903 : Entry := ⟨((960,-153,504),(-180,-1080,15),(495,-96,-972)),0,6,13⟩
/-- Rotation entry 1904 in the panel certificates modulo 73. -/
def e73_1904 : Entry := ⟨((945,420,-360),(-360,1008,231),(420,-81,1008)),0,6,29⟩
/-- Rotation entry 1905 in the panel certificates modulo 73. -/
def e73_1905 : Entry := ⟨((792,369,660),(231,792,-720),(-720,660,495)),0,4,47⟩
/-- Rotation entry 1906 in the panel certificates modulo 73. -/
def e73_1906 : Entry := ⟨((180,744,783),(15,792,-756),(-1080,135,120)),0,6,72⟩
/-- Rotation entry 1907 in the panel certificates modulo 73. -/
def e73_1907 : Entry := ⟨((370,-770,685),(845,-190,-670),(590,755,530)),1,0,70⟩
/-- Rotation entry 1908 in the panel certificates modulo 73. -/
def e73_1908 : Entry := ⟨((-972,504,15),(495,960,-180),(96,153,1080)),0,1,54⟩
/-- Rotation entry 1909 in the panel certificates modulo 73. -/
def e73_1909 : Entry := ⟨((540,828,471),(420,279,-972),(855,-660,180)),0,6,55⟩
/-- Rotation entry 1910 in the panel certificates modulo 73. -/
def e73_1910 : Entry := ⟨((818,674,275),(499,-218,-950),(530,-835,470)),1,1,14⟩
/-- Rotation entry 1911 in the panel certificates modulo 73. -/
def e73_1911 : Entry := ⟨((-370,-770,685),(-845,-190,-670),(-590,755,530)),4,0,67⟩
/-- Rotation entry 1912 in the panel certificates modulo 73. -/
def e73_1912 : Entry := ⟨((972,504,15),(-495,960,-180),(-96,153,1080)),0,4,51⟩
/-- Rotation entry 1913 in the panel certificates modulo 73. -/
def e73_1913 : Entry := ⟨((-540,828,471),(-420,279,-972),(-855,-660,180)),0,6,62⟩
/-- Rotation entry 1914 in the panel certificates modulo 73. -/
def e73_1914 : Entry := ⟨((-818,674,275),(-499,-218,-950),(-530,-835,470)),4,4,15⟩
/-- Rotation entry 1915 in the panel certificates modulo 73. -/
def e73_1915 : Entry := ⟨((-230,355,1010),(-35,1030,-370),(-1070,-110,-205)),2,0,61⟩
/-- Rotation entry 1916 in the panel certificates modulo 73. -/
def e73_1916 : Entry := ⟨((-792,369,660),(-231,792,-720),(720,660,495)),0,1,46⟩
/-- Rotation entry 1917 in the panel certificates modulo 73. -/
def e73_1917 : Entry := ⟨((-540,855,420),(120,540,-945),(945,420,360)),0,0,31⟩
/-- Rotation entry 1918 in the panel certificates modulo 73. -/
def e73_1918 : Entry := ⟨((-540,945,120),(855,420,540),(-420,-360,945)),0,0,42⟩
/-- Rotation entry 1919 in the panel certificates modulo 73. -/
def e73_1919 : Entry := ⟨((-205,1010,370),(-110,355,-1030),(-1070,-230,35)),2,0,21⟩
/-- Rotation entry 1920 in the panel certificates modulo 73. -/
def e73_1920 : Entry := ⟨((355,-230,1010),(1030,-35,-370),(110,1070,205)),2,0,48⟩
/-- Rotation entry 1921 in the panel certificates modulo 73. -/
def e73_1921 : Entry := ⟨((-275,1030,-250),(950,125,-530),(470,350,925)),2,0,60⟩
/-- Rotation entry 1922 in the panel certificates modulo 73. -/
def e73_1922 : Entry := ⟨((-1030,205,310),(-365,-730,-730),(-70,790,-755)),4,0,21⟩
/-- Rotation entry 1923 in the panel certificates modulo 73. -/
def e73_1923 : Entry := ⟨((355,890,530),(670,230,-835),(-790,595,-470)),4,0,22⟩
/-- Rotation entry 1924 in the panel certificates modulo 73. -/
def e73_1924 : Entry := ⟨((370,845,590),(770,190,-755),(685,-670,530)),4,0,48⟩
/-- Rotation entry 1925 in the panel certificates modulo 73. -/
def e73_1925 : Entry := ⟨((-845,590,-370),(-670,-530,685),(190,755,770)),4,0,60⟩
/-- Rotation entry 1926 in the panel certificates modulo 73. -/
def e73_1926 : Entry := ⟨((-849,-432,540),(432,-999,-120),(-540,-120,-945)),0,1,22⟩
/-- Rotation entry 1927 in the panel certificates modulo 73. -/
def e73_1927 : Entry := ⟨((-120,1080,-135),(540,177,936),(-945,-36,552)),0,5,73⟩
/-- Rotation entry 1928 in the panel certificates modulo 73. -/
def e73_1928 : Entry := ⟨((-960,-153,504),(180,-1080,15),(-495,-96,-972)),0,6,16⟩
/-- Rotation entry 1929 in the panel certificates modulo 73. -/
def e73_1929 : Entry := ⟨((-945,420,-360),(360,1008,231),(-420,-81,1008)),0,6,24⟩
/-- Rotation entry 1930 in the panel certificates modulo 73. -/
def e73_1930 : Entry := ⟨((-365,730,-730),(-1022,-365,146),(146,-730,-803)),2,3,0⟩
/-- Rotation entry 1931 in the panel certificates modulo 73. -/
def e73_1931 : Entry := ⟨((595,890,-230),(-470,530,835),(790,-355,670)),3,0,8⟩
/-- Rotation entry 1932 in the panel certificates modulo 73. -/
def e73_1932 : Entry := ⟨((1010,205,-370),(-230,1070,-35),(355,110,1030)),3,0,23⟩
/-- Rotation entry 1933 in the panel certificates modulo 73. -/
def e73_1933 : Entry := ⟨((-540,-420,-855),(-471,972,-180),(828,279,-660)),0,1,25⟩
/-- Rotation entry 1934 in the panel certificates modulo 73. -/
def e73_1934 : Entry := ⟨((660,-720,-495),(-792,-231,-720),(369,792,-660)),0,1,60⟩
/-- Rotation entry 1935 in the panel certificates modulo 73. -/
def e73_1935 : Entry := ⟨((228,0,-1071),(0,-1095,0),(1071,0,228)),0,2,3⟩
/-- Rotation entry 1936 in the panel certificates modulo 73. -/
def e73_1936 : Entry := ⟨((-657,660,-576),(0,720,825),(876,495,-432)),0,2,18⟩
/-- Rotation entry 1937 in the panel certificates modulo 73. -/
def e73_1937 : Entry := ⟨((-663,-540,-684),(684,-855,12),(540,420,-855)),0,2,35⟩
/-- Rotation entry 1938 in the panel certificates modulo 73. -/
def e73_1938 : Entry := ⟨((180,855,-660),(471,540,828),(972,-420,-279)),0,2,48⟩
/-- Rotation entry 1939 in the panel certificates modulo 73. -/
def e73_1939 : Entry := ⟨((530,670,-685),(-590,845,370),(-755,-190,-770)),3,0,53⟩
/-- Rotation entry 1940 in the panel certificates modulo 73. -/
def e73_1940 : Entry := ⟨((845,670,-190),(590,-530,755),(370,-685,-770)),3,0,68⟩
/-- Rotation entry 1941 in the panel certificates modulo 73. -/
def e73_1941 : Entry := ⟨((-504,153,-960),(15,-1080,-180),(972,96,-495)),0,1,5⟩
/-- Rotation entry 1942 in the panel certificates modulo 73. -/
def e73_1942 : Entry := ⟨((-15,180,-1080),(-756,-783,-120),(792,-744,-135)),0,1,8⟩
/-- Rotation entry 1943 in the panel certificates modulo 73. -/
def e73_1943 : Entry := ⟨((36,873,-660),(-1065,180,180),(252,636,855)),0,1,13⟩
/-- Rotation entry 1944 in the panel certificates modulo 73. -/
def e73_1944 : Entry := ⟨((-792,-231,-720),(660,-720,-495),(369,792,-660)),0,1,60⟩
/-- Rotation entry 1945 in the panel certificates modulo 73. -/
def e73_1945 : Entry := ⟨((657,876,0),(660,-495,720),(576,-432,-825)),0,1,61⟩
/-- Rotation entry 1946 in the panel certificates modulo 73. -/
def e73_1946 : Entry := ⟨((972,-279,-420),(-471,-828,-540),(-180,660,-855)),0,1,66⟩
/-- Rotation entry 1947 in the panel certificates modulo 73. -/
def e73_1947 : Entry := ⟨((-120,945,-540),(135,552,936),(1080,36,-177)),0,5,28⟩
/-- Rotation entry 1948 in the panel certificates modulo 73. -/
def e73_1948 : Entry := ⟨((360,-231,-1008),(-420,-1008,81),(-945,360,-420)),0,5,35⟩
/-- Rotation entry 1949 in the panel certificates modulo 73. -/
def e73_1949 : Entry := ⟨((180,960,-495),(1080,-153,96),(15,-504,-972)),0,5,58⟩
/-- Rotation entry 1950 in the panel certificates modulo 73. -/
def e73_1950 : Entry := ⟨((22,146,-1085),(-1030,-365,-70),(-371,1022,130)),3,1,3⟩
/-- Rotation entry 1951 in the panel certificates modulo 73. -/
def e73_1951 : Entry := ⟨((-838,166,-685),(-250,925,530),(659,562,-670)),3,1,37⟩
/-- Rotation entry 1952 in the panel certificates modulo 73. -/
def e73_1952 : Entry := ⟨((770,685,-370),(301,218,1030),(718,-826,-35)),3,1,67⟩
/-- Rotation entry 1953 in the panel certificates modulo 73. -/
def e73_1953 : Entry := ⟨((-22,979,-490),(-685,370,770),(854,322,605)),3,1,71⟩
/-- Rotation entry 1954 in the panel certificates modulo 73. -/
def e73_1954 : Entry := ⟨((-530,670,-685),(590,845,370),(755,-190,-770)),2,0,52⟩
/-- Rotation entry 1955 in the panel certificates modulo 73. -/
def e73_1955 : Entry := ⟨((-845,670,-190),(-590,-530,755),(-370,-685,-770)),2,0,69⟩
/-- Rotation entry 1956 in the panel certificates modulo 73. -/
def e73_1956 : Entry := ⟨((15,180,-1080),(756,-783,-120),(-792,-744,-135)),0,4,9⟩
/-- Rotation entry 1957 in the panel certificates modulo 73. -/
def e73_1957 : Entry := ⟨((504,153,-960),(-15,-1080,-180),(-972,96,-495)),0,4,12⟩
/-- Rotation entry 1958 in the panel certificates modulo 73. -/
def e73_1958 : Entry := ⟨((-36,873,-660),(1065,180,180),(-252,636,855)),0,4,16⟩
/-- Rotation entry 1959 in the panel certificates modulo 73. -/
def e73_1959 : Entry := ⟨((-657,876,0),(-660,-495,720),(-576,-432,-825)),0,4,56⟩
/-- Rotation entry 1960 in the panel certificates modulo 73. -/
def e73_1960 : Entry := ⟨((792,-231,-720),(-660,-720,-495),(-369,792,-660)),0,4,57⟩
/-- Rotation entry 1961 in the panel certificates modulo 73. -/
def e73_1961 : Entry := ⟨((-972,-279,-420),(471,-828,-540),(180,660,-855)),0,4,63⟩
/-- Rotation entry 1962 in the panel certificates modulo 73. -/
def e73_1962 : Entry := ⟨((120,945,-540),(-135,552,936),(-1080,36,-177)),0,5,25⟩
/-- Rotation entry 1963 in the panel certificates modulo 73. -/
def e73_1963 : Entry := ⟨((-360,-231,-1008),(420,-1008,81),(945,360,-420)),0,5,34⟩
/-- Rotation entry 1964 in the panel certificates modulo 73. -/
def e73_1964 : Entry := ⟨((-180,960,-495),(-1080,-153,96),(-15,-504,-972)),0,5,59⟩
/-- Rotation entry 1965 in the panel certificates modulo 73. -/
def e73_1965 : Entry := ⟨((-22,146,-1085),(1030,-365,-70),(371,1022,130)),2,4,2⟩
/-- Rotation entry 1966 in the panel certificates modulo 73. -/
def e73_1966 : Entry := ⟨((838,166,-685),(250,925,530),(-659,562,-670)),2,4,32⟩
/-- Rotation entry 1967 in the panel certificates modulo 73. -/
def e73_1967 : Entry := ⟨((-770,685,-370),(-301,218,1030),(-718,-826,-35)),2,4,70⟩
/-- Rotation entry 1968 in the panel certificates modulo 73. -/
def e73_1968 : Entry := ⟨((22,979,-490),(685,370,770),(-854,322,605)),2,4,74⟩
/-- Rotation entry 1969 in the panel certificates modulo 73. -/
def e73_1969 : Entry := ⟨((365,730,-730),(1022,-365,146),(-146,-730,-803)),3,2,0⟩
/-- Rotation entry 1970 in the panel certificates modulo 73. -/
def e73_1970 : Entry := ⟨((-595,890,-230),(470,530,835),(-790,-355,670)),2,0,9⟩
/-- Rotation entry 1971 in the panel certificates modulo 73. -/
def e73_1971 : Entry := ⟨((-1010,205,-370),(230,1070,-35),(-355,110,1030)),2,0,30⟩
/-- Rotation entry 1972 in the panel certificates modulo 73. -/
def e73_1972 : Entry := ⟨((-228,0,-1071),(0,-1095,0),(-1071,0,228)),0,3,2⟩
/-- Rotation entry 1973 in the panel certificates modulo 73. -/
def e73_1973 : Entry := ⟨((-825,720,0),(-432,-495,876),(-576,-660,-657)),0,3,4⟩
/-- Rotation entry 1974 in the panel certificates modulo 73. -/
def e73_1974 : Entry := ⟨((-1080,-180,15),(-153,960,504),(-96,495,-972)),0,3,7⟩
/-- Rotation entry 1975 in the panel certificates modulo 73. -/
def e73_1975 : Entry := ⟨((-1065,180,-180),(-252,-855,636),(36,-660,-873)),0,3,14⟩
/-- Rotation entry 1976 in the panel certificates modulo 73. -/
def e73_1976 : Entry := ⟨((-783,-120,-756),(-744,-135,792),(-180,1080,15)),0,3,15⟩
/-- Rotation entry 1977 in the panel certificates modulo 73. -/
def e73_1977 : Entry := ⟨((657,660,-576),(0,720,825),(-876,495,-432)),0,3,18⟩
/-- Rotation entry 1978 in the panel certificates modulo 73. -/
def e73_1978 : Entry := ⟨((-120,945,-540),(432,540,849),(-999,120,432)),0,3,28⟩
/-- Rotation entry 1979 in the panel certificates modulo 73. -/
def e73_1979 : Entry := ⟨((663,-540,-684),(-684,-855,12),(-540,420,-855)),0,3,34⟩
/-- Rotation entry 1980 in the panel certificates modulo 73. -/
def e73_1980 : Entry := ⟨((495,720,-660),(432,-825,-576),(-876,0,-657)),0,3,44⟩
/-- Rotation entry 1981 in the panel certificates modulo 73. -/
def e73_1981 : Entry := ⟨((-180,855,-660),(-471,540,828),(-972,-420,-279)),0,3,45⟩
/-- Rotation entry 1982 in the panel certificates modulo 73. -/
def e73_1982 : Entry := ⟨((-936,-540,-177),(-135,-120,1080),(-552,945,36)),0,3,68⟩
/-- Rotation entry 1983 in the panel certificates modulo 73. -/
def e73_1983 : Entry := ⟨((-660,-720,-495),(792,-231,-720),(-369,792,-660)),0,4,57⟩
/-- Rotation entry 1984 in the panel certificates modulo 73. -/
def e73_1984 : Entry := ⟨((1095,0,0),(0,0,-1095),(0,-1095,0)),0,0,0⟩
/-- Rotation entry 1985 in the panel certificates modulo 73. -/
def e73_1985 : Entry := ⟨((730,730,-365),(365,-730,-730),(730,-365,730)),1,0,0⟩
/-- Rotation entry 1986 in the panel certificates modulo 73. -/
def e73_1986 : Entry := ⟨((365,-730,730),(-730,365,730),(730,730,365)),2,0,0⟩
/-- Rotation entry 1987 in the panel certificates modulo 73. -/
def e73_1987 : Entry := ⟨((876,-657,0),(0,0,1095),(-657,-876,0)),0,1,0⟩
/-- Rotation entry 1988 in the panel certificates modulo 73. -/
def e73_1988 : Entry := ⟨((657,0,876),(0,1095,0),(876,0,-657)),0,2,0⟩
/-- Rotation entry 1989 in the panel certificates modulo 73. -/
def e73_1989 : Entry := ⟨((876,0,657),(-657,0,876),(0,-1095,0)),0,3,0⟩
/-- Rotation entry 1990 in the panel certificates modulo 73. -/
def e73_1990 : Entry := ⟨((657,-876,0),(-876,-657,0),(0,0,1095)),0,4,0⟩
/-- Rotation entry 1991 in the panel certificates modulo 73. -/
def e73_1991 : Entry := ⟨((0,-657,-876),(0,876,-657),(1095,0,0)),0,5,0⟩
/-- Rotation entry 1992 in the panel certificates modulo 73. -/
def e73_1992 : Entry := ⟨((730,-730,365),(-365,146,1022),(730,803,146)),4,6,0⟩
/-- Rotation entry 1993 in the panel certificates modulo 73. -/
def e73_1993 : Entry := ⟨((825,0,720),(-720,0,825),(0,1095,0)),0,0,2⟩
/-- Rotation entry 1994 in the panel certificates modulo 73. -/
def e73_1994 : Entry := ⟨((720,0,825),(0,-1095,0),(825,0,-720)),0,0,3⟩
/-- Rotation entry 1995 in the panel certificates modulo 73. -/
def e73_1995 : Entry := ⟨((720,825,0),(-825,720,0),(0,0,1095)),0,0,4⟩
/-- Rotation entry 1996 in the panel certificates modulo 73. -/
def e73_1996 : Entry := ⟨((15,-1080,-180),(180,180,-1065),(1080,-15,180)),0,0,5⟩
/-- Rotation entry 1997 in the panel certificates modulo 73. -/
def e73_1997 : Entry := ⟨((1080,-15,-180),(180,180,1065),(-15,1080,-180)),0,0,6⟩
/-- Rotation entry 1998 in the panel certificates modulo 73. -/
def e73_1998 : Entry := ⟨((180,1065,-180),(15,180,1080),(1080,-180,15)),0,0,10⟩
/-- Rotation entry 1999 in the panel certificates modulo 73. -/
def e73_1999 : Entry := ⟨((-15,-1080,180),(-180,180,1065),(1080,15,180)),0,0,11⟩
/-- Rotation entry 2000 in the panel certificates modulo 73. -/
def e73_2000 : Entry := ⟨((1080,15,-180),(180,-180,1065),(15,1080,180)),0,0,12⟩
/-- Rotation entry 2001 in the panel certificates modulo 73. -/
def e73_2001 : Entry := ⟨((1065,-180,-180),(-180,-1080,15),(-180,15,-1080)),0,0,13⟩
/-- Rotation entry 2002 in the panel certificates modulo 73. -/
def e73_2002 : Entry := ⟨((180,15,1080),(180,-1080,-15),(1065,180,-180)),0,0,15⟩
/-- Rotation entry 2003 in the panel certificates modulo 73. -/
def e73_2003 : Entry := ⟨((1095,0,0),(0,825,720),(0,720,-825)),0,0,17⟩
/-- Rotation entry 2004 in the panel certificates modulo 73. -/
def e73_2004 : Entry := ⟨((1095,0,0),(0,-825,720),(0,720,825)),0,0,18⟩
/-- Rotation entry 2005 in the panel certificates modulo 73. -/
def e73_2005 : Entry := ⟨((855,540,420),(-420,945,-360),(540,-120,-945)),0,0,19⟩
/-- Rotation entry 2006 in the panel certificates modulo 73. -/
def e73_2006 : Entry := ⟨((420,360,945),(-540,945,-120),(855,420,-540)),0,0,20⟩
/-- Rotation entry 2007 in the panel certificates modulo 73. -/
def e73_2007 : Entry := ⟨((540,945,-120),(420,-360,-945),(855,-420,540)),0,0,21⟩
/-- Rotation entry 2008 in the panel certificates modulo 73. -/
def e73_2008 : Entry := ⟨((945,-540,120),(-420,-855,-540),(360,420,-945)),0,0,23⟩
/-- Rotation entry 2009 in the panel certificates modulo 73. -/
def e73_2009 : Entry := ⟨((945,-420,360),(-120,540,945),(-540,-855,420)),0,0,24⟩
/-- Rotation entry 2010 in the panel certificates modulo 73. -/
def e73_2010 : Entry := ⟨((945,-360,-420),(-540,-420,-855),(120,945,-540)),0,0,25⟩
/-- Rotation entry 2011 in the panel certificates modulo 73. -/
def e73_2011 : Entry := ⟨((420,540,-855),(-945,-120,-540),(360,-945,-420)),0,0,26⟩
/-- Rotation entry 2012 in the panel certificates modulo 73. -/
def e73_2012 : Entry := ⟨((360,945,420),(-420,540,-855),(945,-120,-540)),0,0,27⟩
/-- Rotation entry 2013 in the panel certificates modulo 73. -/
def e73_2013 : Entry := ⟨((540,-420,-855),(-120,945,-540),(945,360,420)),0,0,28⟩
/-- Rotation entry 2014 in the panel certificates modulo 73. -/
def e73_2014 : Entry := ⟨((420,-855,-540),(360,-420,945),(945,540,-120)),0,0,30⟩
/-- Rotation entry 2015 in the panel certificates modulo 73. -/
def e73_2015 : Entry := ⟨((945,-120,540),(-420,540,855),(-360,-945,420)),0,0,33⟩
/-- Rotation entry 2016 in the panel certificates modulo 73. -/
def e73_2016 : Entry := ⟨((540,-420,855),(120,-945,-540),(945,360,-420)),0,0,34⟩
/-- Rotation entry 2017 in the panel certificates modulo 73. -/
def e73_2017 : Entry := ⟨((540,420,-855),(-945,360,-420),(-120,-945,-540)),0,0,35⟩
/-- Rotation entry 2018 in the panel certificates modulo 73. -/
def e73_2018 : Entry := ⟨((945,-540,-120),(-360,-420,-945),(420,855,-540)),0,0,37⟩
/-- Rotation entry 2019 in the panel certificates modulo 73. -/
def e73_2019 : Entry := ⟨((945,-420,-360),(-540,-855,-420),(-120,540,-945)),0,0,38⟩
/-- Rotation entry 2020 in the panel certificates modulo 73. -/
def e73_2020 : Entry := ⟨((855,-540,420),(-420,-945,-360),(-540,-120,945)),0,0,40⟩
/-- Rotation entry 2021 in the panel certificates modulo 73. -/
def e73_2021 : Entry := ⟨((420,-945,-360),(540,-120,945),(855,540,-420)),0,0,41⟩
/-- Rotation entry 2022 in the panel certificates modulo 73. -/
def e73_2022 : Entry := ⟨((660,-180,-855),(-495,-960,-180),(720,-495,660)),0,0,43⟩
/-- Rotation entry 2023 in the panel certificates modulo 73. -/
def e73_2023 : Entry := ⟨((660,-855,180),(-495,-180,960),(-720,-660,-495)),0,0,46⟩
/-- Rotation entry 2024 in the panel certificates modulo 73. -/
def e73_2024 : Entry := ⟨((495,-180,960),(660,855,-180),(720,-660,-495)),0,0,47⟩
/-- Rotation entry 2025 in the panel certificates modulo 73. -/
def e73_2025 : Entry := ⟨((495,-660,-720),(-180,-855,660),(960,180,495)),0,0,48⟩
/-- Rotation entry 2026 in the panel certificates modulo 73. -/
def e73_2026 : Entry := ⟨((960,495,-180),(-180,660,855),(495,-720,660)),0,0,49⟩
/-- Rotation entry 2027 in the panel certificates modulo 73. -/
def e73_2027 : Entry := ⟨((495,-960,-180),(-660,-180,-855),(-720,-495,660)),0,0,50⟩
/-- Rotation entry 2028 in the panel certificates modulo 73. -/
def e73_2028 : Entry := ⟨((495,-960,180),(720,495,660),(660,180,-855)),0,0,51⟩
/-- Rotation entry 2029 in the panel certificates modulo 73. -/
def e73_2029 : Entry := ⟨((495,180,960),(-720,-660,495),(660,-855,-180)),0,0,52⟩
/-- Rotation entry 2030 in the panel certificates modulo 73. -/
def e73_2030 : Entry := ⟨((720,-495,-660),(-495,-960,180),(660,-180,855)),0,0,54⟩
/-- Rotation entry 2031 in the panel certificates modulo 73. -/
def e73_2031 : Entry := ⟨((660,495,-720),(-180,960,495),(855,-180,660)),0,0,56⟩
/-- Rotation entry 2032 in the panel certificates modulo 73. -/
def e73_2032 : Entry := ⟨((855,-660,-180),(-660,-720,-495),(-180,-495,960)),0,0,57⟩
/-- Rotation entry 2033 in the panel certificates modulo 73. -/
def e73_2033 : Entry := ⟨((855,180,660),(180,960,-495),(660,-495,-720)),0,0,58⟩
/-- Rotation entry 2034 in the panel certificates modulo 73. -/
def e73_2034 : Entry := ⟨((855,180,-660),(180,960,495),(-660,495,-720)),0,0,61⟩
/-- Rotation entry 2035 in the panel certificates modulo 73. -/
def e73_2035 : Entry := ⟨((660,-720,495),(180,-495,-960),(855,660,-180)),0,0,62⟩
/-- Rotation entry 2036 in the panel certificates modulo 73. -/
def e73_2036 : Entry := ⟨((495,720,660),(180,660,-855),(960,-495,-180)),0,0,63⟩
/-- Rotation entry 2037 in the panel certificates modulo 73. -/
def e73_2037 : Entry := ⟨((960,-180,495),(-495,-660,720),(180,-855,-660)),0,0,64⟩
/-- Rotation entry 2038 in the panel certificates modulo 73. -/
def e73_2038 : Entry := ⟨((495,-720,-660),(-960,-495,-180),(180,-660,855)),0,0,66⟩
/-- Rotation entry 2039 in the panel certificates modulo 73. -/
def e73_2039 : Entry := ⟨((120,-135,1080),(135,1080,120),(1080,-120,-135)),0,0,67⟩
/-- Rotation entry 2040 in the panel certificates modulo 73. -/
def e73_2040 : Entry := ⟨((1080,120,135),(-120,-135,1080),(135,-1080,-120)),0,0,70⟩
/-- Rotation entry 2041 in the panel certificates modulo 73. -/
def e73_2041 : Entry := ⟨((135,-1080,120),(-120,-135,-1080),(1080,120,-135)),0,0,71⟩
/-- Rotation entry 2042 in the panel certificates modulo 73. -/
def e73_2042 : Entry := ⟨((-135,-120,-1080),(120,1080,-135),(1080,-135,-120)),0,0,72⟩
/-- Rotation entry 2043 in the panel certificates modulo 73. -/
def e73_2043 : Entry := ⟨((135,-120,-1080),(120,-1080,135),(1080,135,120)),0,0,73⟩
/-- Rotation entry 2044 in the panel certificates modulo 73. -/
def e73_2044 : Entry := ⟨((205,-790,730),(310,755,730),(1030,-70,-365)),3,0,1⟩
/-- Rotation entry 2045 in the panel certificates modulo 73. -/
def e73_2045 : Entry := ⟨((845,-650,-250),(250,650,-845),(-650,-595,-650)),3,0,7⟩
/-- Rotation entry 2046 in the panel certificates modulo 73. -/
def e73_2046 : Entry := ⟨((595,890,-230),(-790,355,-670),(470,-530,-835)),3,0,8⟩
/-- Rotation entry 2047 in the panel certificates modulo 73. -/
def e73_2047 : Entry := ⟨((770,115,770),(-490,-770,605),(605,-770,-490)),3,0,9⟩
/-- Rotation entry 2048 in the panel certificates modulo 73. -/
def e73_2048 : Entry := ⟨((595,650,-650),(-650,845,250),(650,250,845)),3,0,14⟩
/-- Rotation entry 2049 in the panel certificates modulo 73. -/
def e73_2049 : Entry := ⟨((925,530,250),(-470,950,-275),(-350,125,1030)),3,0,22⟩
/-- Rotation entry 2050 in the panel certificates modulo 73. -/
def e73_2050 : Entry := ⟨((595,-790,-470),(-890,-355,-530),(-230,-670,835)),3,0,29⟩
/-- Rotation entry 2051 in the panel certificates modulo 73. -/
def e73_2051 : Entry := ⟨((530,355,890),(-470,-790,595),(835,-670,-230)),3,0,32⟩
/-- Rotation entry 2052 in the panel certificates modulo 73. -/
def e73_2052 : Entry := ⟨((790,755,70),(205,-310,1030),(730,-730,-365)),3,0,36⟩
/-- Rotation entry 2053 in the panel certificates modulo 73. -/
def e73_2053 : Entry := ⟨((925,-250,-530),(-350,-1030,-125),(-470,275,-950)),3,0,42⟩
/-- Rotation entry 2054 in the panel certificates modulo 73. -/
def e73_2054 : Entry := ⟨((595,-130,910),(-910,70,605),(-130,-1085,-70)),3,0,44⟩
/-- Rotation entry 2055 in the panel certificates modulo 73. -/
def e73_2055 : Entry := ⟨((590,-845,-370),(530,670,-685),(755,190,770)),3,0,53⟩
/-- Rotation entry 2056 in the panel certificates modulo 73. -/
def e73_2056 : Entry := ⟨((1070,205,110),(-230,1010,355),(35,370,-1030)),3,0,55⟩
/-- Rotation entry 2057 in the panel certificates modulo 73. -/
def e73_2057 : Entry := ⟨((605,70,-910),(-910,130,-595),(-70,-1085,-130)),3,0,60⟩
/-- Rotation entry 2058 in the panel certificates modulo 73. -/
def e73_2058 : Entry := ⟨((770,190,755),(-685,670,530),(-370,-845,590)),3,0,65⟩
/-- Rotation entry 2059 in the panel certificates modulo 73. -/
def e73_2059 : Entry := ⟨((685,770,370),(-530,755,-590),(670,-190,-845)),3,0,69⟩
/-- Rotation entry 2060 in the panel certificates modulo 73. -/
def e73_2060 : Entry := ⟨((590,-755,530),(-845,-190,670),(-370,-770,-685)),3,0,74⟩
/-- Rotation entry 2061 in the panel certificates modulo 73. -/
def e73_2061 : Entry := ⟨((495,96,972),(180,-1080,15),(960,153,-504)),0,6,16⟩
/-- Rotation entry 2062 in the panel certificates modulo 73. -/
def e73_2062 : Entry := ⟨((-135,-936,-552),(-120,-540,945),(1080,-177,36)),0,6,31⟩
/-- Rotation entry 2063 in the panel certificates modulo 73. -/
def e73_2063 : Entry := ⟨((495,660,720),(-720,792,-231),(660,369,-792)),0,6,45⟩
/-- Rotation entry 2064 in the panel certificates modulo 73. -/
def e73_2064 : Entry := ⟨((945,-36,-552),(-540,177,-936),(-120,-1080,-135)),0,6,68⟩
/-- Rotation entry 2065 in the panel certificates modulo 73. -/
def e73_2065 : Entry := ⟨((365,-1022,146),(-1030,-371,-22),(70,-130,-1085)),3,6,59⟩
/-- Rotation entry 2066 in the panel certificates modulo 73. -/
def e73_2066 : Entry := ⟨((0,-1095,0),(-1095,0,0),(0,0,-1095)),0,0,0⟩
/-- Rotation entry 2067 in the panel certificates modulo 73. -/
def e73_2067 : Entry := ⟨((730,730,-365),(-365,730,730),(730,-365,730)),1,0,0⟩
/-- Rotation entry 2068 in the panel certificates modulo 73. -/
def e73_2068 : Entry := ⟨((1065,-180,180),(-180,-1080,-15),(180,-15,-1080)),0,0,14⟩
/-- Rotation entry 2069 in the panel certificates modulo 73. -/
def e73_2069 : Entry := ⟨((180,15,-1080),(-1065,-180,-180),(180,-1080,15)),0,0,16⟩
/-- Rotation entry 2070 in the panel certificates modulo 73. -/
def e73_2070 : Entry := ⟨((420,-360,-945),(-855,420,-540),(540,945,-120)),0,0,21⟩
/-- Rotation entry 2071 in the panel certificates modulo 73. -/
def e73_2071 : Entry := ⟨((945,-360,-420),(-120,-945,540),(540,420,855)),0,0,25⟩
/-- Rotation entry 2072 in the panel certificates modulo 73. -/
def e73_2072 : Entry := ⟨((420,360,-945),(-540,945,120),(-855,-420,-540)),0,0,42⟩
/-- Rotation entry 2073 in the panel certificates modulo 73. -/
def e73_2073 : Entry := ⟨((495,-180,960),(-660,-855,180),(720,-660,-495)),0,0,47⟩
/-- Rotation entry 2074 in the panel certificates modulo 73. -/
def e73_2074 : Entry := ⟨((720,660,-495),(-660,855,180),(-495,-180,-960)),0,0,52⟩
/-- Rotation entry 2075 in the panel certificates modulo 73. -/
def e73_2075 : Entry := ⟨((720,-660,495),(660,855,180),(495,-180,-960)),0,0,53⟩
/-- Rotation entry 2076 in the panel certificates modulo 73. -/
def e73_2076 : Entry := ⟨((-180,-495,-960),(-855,660,-180),(660,720,-495)),0,0,55⟩
/-- Rotation entry 2077 in the panel certificates modulo 73. -/
def e73_2077 : Entry := ⟨((-180,-855,-660),(-495,660,-720),(960,180,-495)),0,0,65⟩
/-- Rotation entry 2078 in the panel certificates modulo 73. -/
def e73_2078 : Entry := ⟨((1080,-120,-135),(120,-135,1080),(-135,-1080,-120)),0,0,67⟩
/-- Rotation entry 2079 in the panel certificates modulo 73. -/
def e73_2079 : Entry := ⟨((-135,120,-1080),(-120,1080,135),(1080,135,-120)),0,0,69⟩
/-- Rotation entry 2080 in the panel certificates modulo 73. -/
def e73_2080 : Entry := ⟨((135,-120,-1080),(-1080,-135,-120),(-120,1080,-135)),0,0,73⟩
/-- Rotation entry 2081 in the panel certificates modulo 73. -/
def e73_2081 : Entry := ⟨((835,-530,470),(-230,-890,-595),(670,355,-790)),2,0,7⟩
/-- Rotation entry 2082 in the panel certificates modulo 73. -/
def e73_2082 : Entry := ⟨((790,670,-355),(-470,835,530),(595,-230,890)),2,0,11⟩
/-- Rotation entry 2083 in the panel certificates modulo 73. -/
def e73_2083 : Entry := ⟨((670,835,230),(-790,470,595),(-355,530,-890)),2,0,20⟩
/-- Rotation entry 2084 in the panel certificates modulo 73. -/
def e73_2084 : Entry := ⟨((1030,310,-205),(365,-730,730),(-70,755,790)),2,0,22⟩
/-- Rotation entry 2085 in the panel certificates modulo 73. -/
def e73_2085 : Entry := ⟨((730,-365,-730),(-755,70,-790),(310,1030,-205)),2,0,29⟩
/-- Rotation entry 2086 in the panel certificates modulo 73. -/
def e73_2086 : Entry := ⟨((1030,-110,-355),(-370,-205,-1010),(-35,-1070,230)),2,0,31⟩
/-- Rotation entry 2087 in the panel certificates modulo 73. -/
def e73_2087 : Entry := ⟨((-250,-925,-530),(-275,-470,950),(1030,-350,125)),2,0,32⟩
/-- Rotation entry 2088 in the panel certificates modulo 73. -/
def e73_2088 : Entry := ⟨((350,-1030,-125),(925,250,530),(470,275,-950)),2,0,39⟩
/-- Rotation entry 2089 in the panel certificates modulo 73. -/
def e73_2089 : Entry := ⟨((590,-370,-845),(-755,-770,-190),(530,-685,670)),2,0,50⟩
/-- Rotation entry 2090 in the panel certificates modulo 73. -/
def e73_2090 : Entry := ⟨((950,530,-125),(275,-250,1030),(-470,925,350)),2,0,59⟩
/-- Rotation entry 2091 in the panel certificates modulo 73. -/
def e73_2091 : Entry := ⟨((470,350,925),(275,-1030,250),(950,125,-530)),2,0,60⟩
/-- Rotation entry 2092 in the panel certificates modulo 73. -/
def e73_2092 : Entry := ⟨((685,370,770),(-670,845,190),(530,590,-755)),2,0,74⟩
/-- Rotation entry 2093 in the panel certificates modulo 73. -/
def e73_2093 : Entry := ⟨((490,605,-770),(-770,770,115),(-605,-490,-770)),3,0,11⟩
/-- Rotation entry 2094 in the panel certificates modulo 73. -/
def e73_2094 : Entry := ⟨((770,-605,-490),(-115,-770,770),(770,490,605)),3,0,15⟩
/-- Rotation entry 2095 in the panel certificates modulo 73. -/
def e73_2095 : Entry := ⟨((1070,-230,35),(-205,-1010,-370),(-110,-355,1030)),3,0,20⟩
/-- Rotation entry 2096 in the panel certificates modulo 73. -/
def e73_2096 : Entry := ⟨((365,730,-730),(-1030,205,-310),(70,-790,-755)),3,0,39⟩
/-- Rotation entry 2097 in the panel certificates modulo 73. -/
def e73_2097 : Entry := ⟨((110,-1070,-205),(-1030,-35,-370),(355,230,-1010)),3,0,45⟩
/-- Rotation entry 2098 in the panel certificates modulo 73. -/
def e73_2098 : Entry := ⟨((70,-130,-1085),(-910,595,-130),(605,910,-70)),3,0,59⟩
/-- Rotation entry 2099 in the panel certificates modulo 73. -/
def e73_2099 : Entry := ⟨((495,432,-876),(-660,-576,-657),(-720,825,0)),0,6,1⟩
/-- Rotation entry 2100 in the panel certificates modulo 73. -/
def e73_2100 : Entry := ⟨((855,252,-636),(-660,36,-873),(-180,1065,180)),0,6,8⟩
/-- Rotation entry 2101 in the panel certificates modulo 73. -/
def e73_2101 : Entry := ⟨((-180,-15,-1080),(-495,-972,96),(960,-504,-153)),0,6,15⟩
/-- Rotation entry 2102 in the panel certificates modulo 73. -/
def e73_2102 : Entry := ⟨((495,720,-660),(720,231,792),(660,-792,-369)),0,6,44⟩
/-- Rotation entry 2103 in the panel certificates modulo 73. -/
def e73_2103 : Entry := ⟨((470,530,835),(275,818,-674),(950,-499,-218)),2,6,9⟩
/-- Rotation entry 2104 in the panel certificates modulo 73. -/
def e73_2104 : Entry := ⟨((590,877,-286),(-845,650,250),(-370,-86,-1027)),3,6,7⟩
/-- Rotation entry 2105 in the panel certificates modulo 73. -/
def e73_2105 : Entry := ⟨((0,657,-876),(-1095,0,0),(0,-876,-657)),0,6,0⟩
/-- Rotation entry 2106 in the panel certificates modulo 73. -/
def e73_2106 : Entry := ⟨((146,-730,-803),(-1022,-365,146),(365,-730,730)),2,3,0⟩
/-- Rotation entry 2107 in the panel certificates modulo 73. -/
def e73_2107 : Entry := ⟨((825,720,0),(720,-825,0),(0,0,-1095)),0,0,1⟩
/-- Rotation entry 2108 in the panel certificates modulo 73. -/
def e73_2108 : Entry := ⟨((720,0,-825),(0,-1095,0),(-825,0,-720)),0,0,2⟩
/-- Rotation entry 2109 in the panel certificates modulo 73. -/
def e73_2109 : Entry := ⟨((0,0,-1095),(-720,-825,0),(825,-720,0)),0,0,4⟩
/-- Rotation entry 2110 in the panel certificates modulo 73. -/
def e73_2110 : Entry := ⟨((1080,-15,180),(-15,1080,180),(180,180,-1065)),0,0,5⟩
/-- Rotation entry 2111 in the panel certificates modulo 73. -/
def e73_2111 : Entry := ⟨((-15,180,-1080),(-180,1065,180),(-1080,-180,-15)),0,0,8⟩
/-- Rotation entry 2112 in the panel certificates modulo 73. -/
def e73_2112 : Entry := ⟨((15,180,-1080),(-1080,180,15),(180,1065,180)),0,0,9⟩
/-- Rotation entry 2113 in the panel certificates modulo 73. -/
def e73_2113 : Entry := ⟨((855,-540,-420),(540,120,945),(420,945,-360)),0,0,22⟩
/-- Rotation entry 2114 in the panel certificates modulo 73. -/
def e73_2114 : Entry := ⟨((360,945,-420),(-945,120,-540),(420,-540,-855)),0,0,33⟩
/-- Rotation entry 2115 in the panel certificates modulo 73. -/
def e73_2115 : Entry := ⟨((-420,-540,-855),(360,-945,420),(945,120,-540)),0,0,36⟩
/-- Rotation entry 2116 in the panel certificates modulo 73. -/
def e73_2116 : Entry := ⟨((855,-420,-540),(420,-360,945),(540,945,120)),0,0,39⟩
/-- Rotation entry 2117 in the panel certificates modulo 73. -/
def e73_2117 : Entry := ⟨((540,120,-945),(-420,-945,-360),(-855,540,-420)),0,0,40⟩
/-- Rotation entry 2118 in the panel certificates modulo 73. -/
def e73_2118 : Entry := ⟨((960,-180,-495),(495,660,720),(180,-855,660)),0,0,45⟩
/-- Rotation entry 2119 in the panel certificates modulo 73. -/
def e73_2119 : Entry := ⟨((-660,-180,-855),(-495,960,180),(720,495,-660)),0,0,50⟩
/-- Rotation entry 2120 in the panel certificates modulo 73. -/
def e73_2120 : Entry := ⟨((-660,-495,-720),(-180,960,-495),(855,-180,-660)),0,0,59⟩
/-- Rotation entry 2121 in the panel certificates modulo 73. -/
def e73_2121 : Entry := ⟨((960,-495,-180),(-180,-660,855),(-495,-720,-660)),0,0,63⟩
/-- Rotation entry 2122 in the panel certificates modulo 73. -/
def e73_2122 : Entry := ⟨((180,-855,-660),(-960,180,-495),(-495,-660,720)),0,0,64⟩
/-- Rotation entry 2123 in the panel certificates modulo 73. -/
def e73_2123 : Entry := ⟨((1080,120,-135),(-135,1080,-120),(-120,-135,-1080)),0,0,71⟩
/-- Rotation entry 2124 in the panel certificates modulo 73. -/
def e73_2124 : Entry := ⟨((845,-650,-250),(650,595,650),(-250,-650,845)),3,0,7⟩
/-- Rotation entry 2125 in the panel certificates modulo 73. -/
def e73_2125 : Entry := ⟨((530,925,-250),(950,-470,275),(125,-350,-1030)),3,0,31⟩
/-- Rotation entry 2126 in the panel certificates modulo 73. -/
def e73_2126 : Entry := ⟨((890,-530,-355),(-230,-835,670),(-595,-470,-790)),3,0,34⟩
/-- Rotation entry 2127 in the panel certificates modulo 73. -/
def e73_2127 : Entry := ⟨((910,-70,-605),(595,-130,910),(130,1085,70)),3,0,44⟩
/-- Rotation entry 2128 in the panel certificates modulo 73. -/
def e73_2128 : Entry := ⟨((1085,70,-130),(70,605,910),(-130,910,-595)),3,0,47⟩
/-- Rotation entry 2129 in the panel certificates modulo 73. -/
def e73_2129 : Entry := ⟨((845,-590,-370),(670,530,685),(190,755,-770)),3,0,62⟩
/-- Rotation entry 2130 in the panel certificates modulo 73. -/
def e73_2130 : Entry := ⟨((-370,-770,-685),(590,-755,530),(845,190,-670)),3,0,74⟩
/-- Rotation entry 2131 in the panel certificates modulo 73. -/
def e73_2131 : Entry := ⟨((890,-230,595),(-530,-835,470),(355,-670,-790)),4,0,15⟩
/-- Rotation entry 2132 in the panel certificates modulo 73. -/
def e73_2132 : Entry := ⟨((-230,-835,-670),(-595,-470,790),(890,-530,355)),4,0,28⟩
/-- Rotation entry 2133 in the panel certificates modulo 73. -/
def e73_2133 : Entry := ⟨((890,355,-530),(-595,790,-470),(230,670,835)),4,0,31⟩
/-- Rotation entry 2134 in the panel certificates modulo 73. -/
def e73_2134 : Entry := ⟨((205,-1030,-310),(-730,-365,730),(790,-70,755)),4,0,32⟩
/-- Rotation entry 2135 in the panel certificates modulo 73. -/
def e73_2135 : Entry := ⟨((1030,-355,110),(-370,-1010,205),(35,-230,-1070)),4,0,34⟩
/-- Rotation entry 2136 in the panel certificates modulo 73. -/
def e73_2136 : Entry := ⟨((530,-125,-950),(-925,-350,-470),(-250,1030,-275)),4,0,44⟩
/-- Rotation entry 2137 in the panel certificates modulo 73. -/
def e73_2137 : Entry := ⟨((-190,-755,-770),(-845,590,-370),(670,530,-685)),4,0,60⟩
/-- Rotation entry 2138 in the panel certificates modulo 73. -/
def e73_2138 : Entry := ⟨((910,-130,-595),(605,70,910),(70,1085,-130)),4,0,62⟩
/-- Rotation entry 2139 in the panel certificates modulo 73. -/
def e73_2139 : Entry := ⟨((-350,-595,-850),(-850,-350,595),(595,-850,350)),4,0,68⟩
/-- Rotation entry 2140 in the panel certificates modulo 73. -/
def e73_2140 : Entry := ⟨((-190,670,-845),(770,685,370),(755,-530,-590)),4,0,74⟩
/-- Rotation entry 2141 in the panel certificates modulo 73. -/
def e73_2141 : Entry := ⟨((-96,495,-972),(-1080,-180,15),(153,-960,-504)),0,3,7⟩
/-- Rotation entry 2142 in the panel certificates modulo 73. -/
def e73_2142 : Entry := ⟨((180,-180,-1065),(636,-855,252),(873,660,36)),0,3,11⟩
/-- Rotation entry 2143 in the panel certificates modulo 73. -/
def e73_2143 : Entry := ⟨((999,-120,-432),(120,-945,540),(-432,-540,-849)),0,3,28⟩
/-- Rotation entry 2144 in the panel certificates modulo 73. -/
def e73_2144 : Entry := ⟨((660,855,-180),(828,-540,471),(279,-420,-972)),0,3,47⟩
/-- Rotation entry 2145 in the panel certificates modulo 73. -/
def e73_2145 : Entry := ⟨((936,540,177),(-552,945,36),(-135,-120,1080)),0,3,68⟩
/-- Rotation entry 2146 in the panel certificates modulo 73. -/
def e73_2146 : Entry := ⟨((218,835,-674),(-499,-530,-818),(950,-470,-275)),4,3,29⟩
/-- Rotation entry 2147 in the panel certificates modulo 73. -/
def e73_2147 : Entry := ⟨((365,730,-730),(730,-730,-365),(730,365,730)),3,0,0⟩
/-- Rotation entry 2148 in the panel certificates modulo 73. -/
def e73_2148 : Entry := ⟨((876,-657,0),(0,0,1095),(657,876,0)),0,1,0⟩
/-- Rotation entry 2149 in the panel certificates modulo 73. -/
def e73_2149 : Entry := ⟨((0,1095,0),(-876,0,657),(657,0,876)),0,2,0⟩
/-- Rotation entry 2150 in the panel certificates modulo 73. -/
def e73_2150 : Entry := ⟨((0,0,-1095),(-657,876,0),(876,657,0)),0,4,0⟩
/-- Rotation entry 2151 in the panel certificates modulo 73. -/
def e73_2151 : Entry := ⟨((1095,0,0),(0,-876,-657),(0,657,-876)),0,6,0⟩
/-- Rotation entry 2152 in the panel certificates modulo 73. -/
def e73_2152 : Entry := ⟨((730,-146,-803),(-730,365,-730),(365,1022,146)),1,5,0⟩
/-- Rotation entry 2153 in the panel certificates modulo 73. -/
def e73_2153 : Entry := ⟨((730,730,365),(-730,803,-146),(365,146,-1022)),2,5,0⟩
/-- Rotation entry 2154 in the panel certificates modulo 73. -/
def e73_2154 : Entry := ⟨((730,365,-730),(-730,-146,-803),(-365,1022,146)),4,5,0⟩
/-- Rotation entry 2155 in the panel certificates modulo 73. -/
def e73_2155 : Entry := ⟨((803,730,146),(146,-365,1022),(-730,730,365)),3,3,0⟩
/-- Rotation entry 2156 in the panel certificates modulo 73. -/
def e73_2156 : Entry := ⟨((365,730,730),(-146,-730,803),(1022,-365,-146)),4,3,0⟩
/-- Rotation entry 2157 in the panel certificates modulo 73. -/
def e73_2157 : Entry := ⟨((540,855,-420),(-945,420,-360),(120,-540,-945)),0,0,24⟩
/-- Rotation entry 2158 in the panel certificates modulo 73. -/
def e73_2158 : Entry := ⟨((120,540,-945),(540,-855,-420),(945,420,360)),0,0,31⟩
/-- Rotation entry 2159 in the panel certificates modulo 73. -/
def e73_2159 : Entry := ⟨((945,360,-420),(120,-945,-540),(540,-420,855)),0,0,34⟩
/-- Rotation entry 2160 in the panel certificates modulo 73. -/
def e73_2160 : Entry := ⟨((660,855,-180),(495,-180,960),(-720,660,495)),0,0,47⟩
/-- Rotation entry 2161 in the panel certificates modulo 73. -/
def e73_2161 : Entry := ⟨((-495,720,-660),(180,-660,-855),(960,495,-180)),0,0,49⟩
/-- Rotation entry 2162 in the panel certificates modulo 73. -/
def e73_2162 : Entry := ⟨((660,180,-855),(-720,-495,-660),(-495,960,-180)),0,0,51⟩
/-- Rotation entry 2163 in the panel certificates modulo 73. -/
def e73_2163 : Entry := ⟨((-180,960,-495),(-660,-495,-720),(855,-180,-660)),0,0,59⟩
/-- Rotation entry 2164 in the panel certificates modulo 73. -/
def e73_2164 : Entry := ⟨((-180,495,-960),(-855,-660,-180),(-660,720,495)),0,0,60⟩
/-- Rotation entry 2165 in the panel certificates modulo 73. -/
def e73_2165 : Entry := ⟨((855,660,-180),(660,-720,495),(-180,495,960)),0,0,62⟩
/-- Rotation entry 2166 in the panel certificates modulo 73. -/
def e73_2166 : Entry := ⟨((-495,660,-720),(-180,-855,-660),(960,180,-495)),0,0,65⟩
/-- Rotation entry 2167 in the panel certificates modulo 73. -/
def e73_2167 : Entry := ⟨((1080,120,135),(135,-1080,-120),(-120,-135,1080)),0,0,70⟩
/-- Rotation entry 2168 in the panel certificates modulo 73. -/
def e73_2168 : Entry := ⟨((135,1080,-120),(-120,135,1080),(-1080,120,-135)),0,0,74⟩
/-- Rotation entry 2169 in the panel certificates modulo 73. -/
def e73_2169 : Entry := ⟨((275,470,-950),(-250,-925,-530),(-1030,350,-125)),2,0,32⟩
/-- Rotation entry 2170 in the panel certificates modulo 73. -/
def e73_2170 : Entry := ⟨((355,1030,110),(-230,-35,1070),(-1010,370,-205)),2,0,36⟩
/-- Rotation entry 2171 in the panel certificates modulo 73. -/
def e73_2171 : Entry := ⟨((70,-605,-910),(130,910,-595),(1085,-70,130)),2,0,46⟩
/-- Rotation entry 2172 in the panel certificates modulo 73. -/
def e73_2172 : Entry := ⟨((1030,-275,-250),(-125,-950,530),(-350,-470,-925)),2,0,53⟩
/-- Rotation entry 2173 in the panel certificates modulo 73. -/
def e73_2173 : Entry := ⟨((370,-770,-685),(-590,-755,530),(845,-190,670)),2,0,71⟩
/-- Rotation entry 2174 in the panel certificates modulo 73. -/
def e73_2174 : Entry := ⟨((504,960,153),(15,-180,1080),(-972,495,96)),0,3,8⟩
/-- Rotation entry 2175 in the panel certificates modulo 73. -/
def e73_2175 : Entry := ⟨((-180,1080,15),(783,120,756),(744,135,-792)),0,3,15⟩
/-- Rotation entry 2176 in the panel certificates modulo 73. -/
def e73_2176 : Entry := ⟨((495,720,-660),(-876,0,-657),(432,-825,-576)),0,3,44⟩
/-- Rotation entry 2177 in the panel certificates modulo 73. -/
def e73_2177 : Entry := ⟨((369,-660,-792),(660,-495,720),(792,720,-231)),0,3,61⟩
/-- Rotation entry 2178 in the panel certificates modulo 73. -/
def e73_2178 : Entry := ⟨((350,1030,-125),(-470,275,950),(-925,250,-530)),4,0,20⟩
/-- Rotation entry 2179 in the panel certificates modulo 73. -/
def e73_2179 : Entry := ⟨((890,-530,355),(-595,-470,790),(-230,-835,-670)),4,0,28⟩
/-- Rotation entry 2180 in the panel certificates modulo 73. -/
def e73_2180 : Entry := ⟨((530,925,250),(-950,470,275),(-125,350,-1030)),4,0,29⟩
/-- Rotation entry 2181 in the panel certificates modulo 73. -/
def e73_2181 : Entry := ⟨((-350,470,-925),(-125,950,530),(1030,275,-250)),4,0,46⟩
/-- Rotation entry 2182 in the panel certificates modulo 73. -/
def e73_2182 : Entry := ⟨((770,685,370),(-755,530,590),(-190,670,-845)),4,0,74⟩
/-- Rotation entry 2183 in the panel certificates modulo 73. -/
def e73_2183 : Entry := ⟨((-420,855,-540),(279,660,828),(972,180,-471)),0,3,32⟩
/-- Rotation entry 2184 in the panel certificates modulo 73. -/
def e73_2184 : Entry := ⟨((803,-730,-146),(-730,-730,-365),(146,365,-1022)),2,2,0⟩
/-- Rotation entry 2185 in the panel certificates modulo 73. -/
def e73_2185 : Entry := ⟨((803,730,-146),(-146,365,1022),(-730,730,-365)),4,2,0⟩
/-- Rotation entry 2186 in the panel certificates modulo 73. -/
def e73_2186 : Entry := ⟨((146,730,-803),(365,730,730),(-1022,365,146)),4,3,0⟩
/-- Rotation entry 2187 in the panel certificates modulo 73. -/
def e73_2187 : Entry := ⟨((180,495,-960),(-660,-720,-495),(-855,660,180)),0,0,57⟩
/-- Rotation entry 2188 in the panel certificates modulo 73. -/
def e73_2188 : Entry := ⟨((-595,650,-650),(650,845,250),(650,-250,-845)),2,0,15⟩
/-- Rotation entry 2189 in the panel certificates modulo 73. -/
def e73_2189 : Entry := ⟨((650,595,650),(845,-650,-250),(250,650,-845)),3,0,7⟩
/-- Rotation entry 2190 in the panel certificates modulo 73. -/
def e73_2190 : Entry := ⟨((115,770,-770),(-770,-490,-605),(-770,605,490)),3,0,15⟩
/-- Rotation entry 2191 in the panel certificates modulo 73. -/
def e73_2191 : Entry := ⟨((370,1010,205),(-35,230,-1070),(1030,-355,-110)),3,0,28⟩
/-- Rotation entry 2192 in the panel certificates modulo 73. -/
def e73_2192 : Entry := ⟨((470,790,-595),(530,355,890),(-835,670,230)),3,0,32⟩
/-- Rotation entry 2193 in the panel certificates modulo 73. -/
def e73_2193 : Entry := ⟨((845,670,-190),(590,-530,755),(-370,685,770)),3,0,68⟩
/-- Rotation entry 2194 in the panel certificates modulo 73. -/
def e73_2194 : Entry := ⟨((828,540,-471),(279,420,972),(-660,855,-180)),0,2,46⟩
/-- Rotation entry 2195 in the panel certificates modulo 73. -/
def e73_2195 : Entry := ⟨((660,855,180),(279,-420,972),(828,-540,-471)),0,2,53⟩
/-- Rotation entry 2196 in the panel certificates modulo 73. -/
def e73_2196 : Entry := ⟨((-369,660,-792),(792,720,231),(660,-495,-720)),0,2,58⟩
/-- Rotation entry 2197 in the panel certificates modulo 73. -/
def e73_2197 : Entry := ⟨((-252,1065,36),(-855,-180,-660),(636,180,-873)),0,3,58⟩
/-- Rotation entry 2198 in the panel certificates modulo 73. -/
def e73_2198 : Entry := ⟨((0,0,-1095),(-720,825,0),(-825,-720,0)),0,0,1⟩
/-- Rotation entry 2199 in the panel certificates modulo 73. -/
def e73_2199 : Entry := ⟨((845,-650,250),(-250,-650,-845),(650,595,-650)),4,0,8⟩
/-- Rotation entry 2200 in the panel certificates modulo 73. -/
def e73_2200 : Entry := ⟨((595,350,-850),(350,850,595),(-850,595,-350)),4,0,71⟩
/-- Rotation entry 2201 in the panel certificates modulo 73. -/
def e73_2201 : Entry := ⟨((720,495,-660),(231,720,792),(792,-660,369)),0,3,50⟩
/-- Rotation entry 2202 in the panel certificates modulo 73. -/
def e73_2202 : Entry := ⟨((730,803,-146),(-730,730,365),(-365,146,-1022)),3,5,0⟩
/-- Rotation entry 2203 in the panel certificates modulo 73. -/
def e73_2203 : Entry := ⟨((-180,1080,15),(-1065,-180,180),(-180,-15,-1080)),0,0,15⟩
/-- Rotation entry 2204 in the panel certificates modulo 73. -/
def e73_2204 : Entry := ⟨((660,495,-720),(-180,960,495),(-855,180,-660)),0,0,56⟩
/-- Rotation entry 2205 in the panel certificates modulo 73. -/
def e73_2205 : Entry := ⟨((120,1080,-135),(-135,-120,-1080),(1080,-135,-120)),0,0,72⟩
/-- Rotation entry 2206 in the panel certificates modulo 73. -/
def e73_2206 : Entry := ⟨((-490,770,-605),(-770,115,770),(605,770,490)),2,0,8⟩
/-- Rotation entry 2207 in the panel certificates modulo 73. -/
def e73_2207 : Entry := ⟨((925,-350,470),(-250,-1030,-275),(530,125,-950)),2,0,66⟩
/-- Rotation entry 2208 in the panel certificates modulo 73. -/
def e73_2208 : Entry := ⟨((-470,530,-835),(-790,355,670),(595,890,230)),4,0,7⟩
/-- Rotation entry 2209 in the panel certificates modulo 73. -/
def e73_2209 : Entry := ⟨((250,530,-925),(-275,950,470),(-1030,-125,-350)),4,0,36⟩
/-- Rotation entry 2210 in the panel certificates modulo 73. -/
def e73_2210 : Entry := ⟨((-70,910,-605),(-1085,-130,-70),(-130,595,910)),4,0,50⟩
/-- Rotation entry 2211 in the panel certificates modulo 73. -/
def e73_2211 : Entry := ⟨((370,590,845),(-770,755,-190),(685,530,-670)),4,0,66⟩
/-- Rotation entry 2212 in the panel certificates modulo 73. -/
def e73_2212 : Entry := ⟨((850,350,-595),(595,-850,350),(-350,-595,-850)),4,0,68⟩
/-- Rotation entry 2213 in the panel certificates modulo 73. -/
def e73_2213 : Entry := ⟨((495,180,-960),(96,-1080,-153),(-972,-15,-504)),0,3,46⟩
/-- Rotation entry 2214 in the panel certificates modulo 73. -/
def e73_2214 : Entry := ⟨((96,1080,-153),(972,-15,504),(495,-180,-960)),0,3,53⟩
/-- Rotation entry 2215 in the panel certificates modulo 73. -/
def e73_2215 : Entry := ⟨((792,15,-756),(135,-1080,120),(744,180,783)),0,3,71⟩
/-- Rotation entry 2216 in the panel certificates modulo 73. -/
def e73_2216 : Entry := ⟨((925,-470,350),(274,925,518),(518,350,-899)),2,3,45⟩
/-- Rotation entry 2217 in the panel certificates modulo 73. -/
def e73_2217 : Entry := ⟨((-130,70,-1085),(-371,-1030,-22),(1022,-365,-146)),4,3,45⟩
/-- Rotation entry 2218 in the panel certificates modulo 73. -/
def e73_2218 : Entry := ⟨((365,1022,-146),(-730,365,730),(730,-146,803)),2,6,0⟩
/-- Rotation entry 2219 in the panel certificates modulo 73. -/
def e73_2219 : Entry := ⟨((730,146,-803),(365,-1022,146),(-730,-365,-730)),3,6,0⟩
/-- Rotation entry 2220 in the panel certificates modulo 73. -/
def e73_2220 : Entry := ⟨((-1095,0,0),(0,-1095,0),(0,0,1095)),0,0,0⟩
/-- Rotation entry 2221 in the panel certificates modulo 73. -/
def e73_2221 : Entry := ⟨((0,0,-1095),(1095,0,0),(0,1095,0)),0,0,0⟩
/-- Rotation entry 2222 in the panel certificates modulo 73. -/
def e73_2222 : Entry := ⟨((365,-730,-730),(730,730,-365),(-730,365,-730)),1,0,0⟩
/-- Rotation entry 2223 in the panel certificates modulo 73. -/
def e73_2223 : Entry := ⟨((-730,365,730),(365,-730,730),(-730,-730,-365)),2,0,0⟩
/-- Rotation entry 2224 in the panel certificates modulo 73. -/
def e73_2224 : Entry := ⟨((-730,730,-365),(-730,-365,730),(-365,-730,-730)),4,0,0⟩
/-- Rotation entry 2225 in the panel certificates modulo 73. -/
def e73_2225 : Entry := ⟨((-876,0,657),(0,1095,0),(-657,0,-876)),0,2,0⟩
/-- Rotation entry 2226 in the panel certificates modulo 73. -/
def e73_2226 : Entry := ⟨((-657,876,0),(0,0,-1095),(-876,-657,0)),0,4,0⟩
/-- Rotation entry 2227 in the panel certificates modulo 73. -/
def e73_2227 : Entry := ⟨((-1095,0,0),(0,657,-876),(0,876,657)),0,6,0⟩
/-- Rotation entry 2228 in the panel certificates modulo 73. -/
def e73_2228 : Entry := ⟨((-146,365,-1022),(730,-730,-365),(-803,-730,-146)),3,3,0⟩
/-- Rotation entry 2229 in the panel certificates modulo 73. -/
def e73_2229 : Entry := ⟨((-720,0,825),(825,0,720),(0,-1095,0)),0,0,2⟩
/-- Rotation entry 2230 in the panel certificates modulo 73. -/
def e73_2230 : Entry := ⟨((0,-1095,0),(720,0,825),(-825,0,720)),0,0,3⟩
/-- Rotation entry 2231 in the panel certificates modulo 73. -/
def e73_2231 : Entry := ⟨((-825,720,0),(720,825,0),(0,0,-1095)),0,0,4⟩
/-- Rotation entry 2232 in the panel certificates modulo 73. -/
def e73_2232 : Entry := ⟨((180,180,-1065),(15,-1080,-180),(-1080,15,-180)),0,0,5⟩
/-- Rotation entry 2233 in the panel certificates modulo 73. -/
def e73_2233 : Entry := ⟨((-1080,15,180),(180,180,1065),(-15,1080,-180)),0,0,6⟩
/-- Rotation entry 2234 in the panel certificates modulo 73. -/
def e73_2234 : Entry := ⟨((-1080,-180,15),(-180,1065,-180),(15,-180,-1080)),0,0,7⟩
/-- Rotation entry 2235 in the panel certificates modulo 73. -/
def e73_2235 : Entry := ⟨((-1080,180,15),(15,180,-1080),(-180,-1065,-180)),0,0,9⟩
/-- Rotation entry 2236 in the panel certificates modulo 73. -/
def e73_2236 : Entry := ⟨((-180,-1065,180),(1080,-180,15),(-15,-180,-1080)),0,0,10⟩
/-- Rotation entry 2237 in the panel certificates modulo 73. -/
def e73_2237 : Entry := ⟨((-180,-1080,15),(1065,-180,-180),(180,-15,1080)),0,0,13⟩
/-- Rotation entry 2238 in the panel certificates modulo 73. -/
def e73_2238 : Entry := ⟨((-1065,180,-180),(180,-15,-1080),(180,1080,15)),0,0,14⟩
/-- Rotation entry 2239 in the panel certificates modulo 73. -/
def e73_2239 : Entry := ⟨((-1065,-180,180),(-180,1080,15),(180,15,1080)),0,0,15⟩
/-- Rotation entry 2240 in the panel certificates modulo 73. -/
def e73_2240 : Entry := ⟨((-1065,-180,-180),(180,15,-1080),(-180,1080,-15)),0,0,16⟩
/-- Rotation entry 2241 in the panel certificates modulo 73. -/
def e73_2241 : Entry := ⟨((-1095,0,0),(0,720,-825),(0,-825,-720)),0,0,17⟩
/-- Rotation entry 2242 in the panel certificates modulo 73. -/
def e73_2242 : Entry := ⟨((-1095,0,0),(0,720,825),(0,825,-720)),0,0,18⟩
/-- Rotation entry 2243 in the panel certificates modulo 73. -/
def e73_2243 : Entry := ⟨((-420,945,-360),(540,-120,-945),(-855,-540,-420)),0,0,19⟩
/-- Rotation entry 2244 in the panel certificates modulo 73. -/
def e73_2244 : Entry := ⟨((-855,-420,540),(-540,945,-120),(-420,-360,-945)),0,0,20⟩
/-- Rotation entry 2245 in the panel certificates modulo 73. -/
def e73_2245 : Entry := ⟨((-855,420,-540),(420,-360,-945),(-540,-945,120)),0,0,21⟩
/-- Rotation entry 2246 in the panel certificates modulo 73. -/
def e73_2246 : Entry := ⟨((-420,-855,-540),(945,-540,120),(-360,-420,945)),0,0,23⟩
/-- Rotation entry 2247 in the panel certificates modulo 73. -/
def e73_2247 : Entry := ⟨((-945,420,-360),(540,855,-420),(-120,540,945)),0,0,24⟩
/-- Rotation entry 2248 in the panel certificates modulo 73. -/
def e73_2248 : Entry := ⟨((-120,-945,540),(945,-360,-420),(-540,-420,-855)),0,0,25⟩
/-- Rotation entry 2249 in the panel certificates modulo 73. -/
def e73_2249 : Entry := ⟨((-945,-120,-540),(420,540,-855),(-360,945,420)),0,0,26⟩
/-- Rotation entry 2250 in the panel certificates modulo 73. -/
def e73_2250 : Entry := ⟨((-945,120,540),(-420,540,-855),(-360,-945,-420)),0,0,27⟩
/-- Rotation entry 2251 in the panel certificates modulo 73. -/
def e73_2251 : Entry := ⟨((-945,-360,-420),(120,-945,540),(540,-420,-855)),0,0,28⟩
/-- Rotation entry 2252 in the panel certificates modulo 73. -/
def e73_2252 : Entry := ⟨((-945,-420,360),(120,540,945),(-540,855,-420)),0,0,29⟩
/-- Rotation entry 2253 in the panel certificates modulo 73. -/
def e73_2253 : Entry := ⟨((-360,420,-945),(420,-855,-540),(-945,-540,120)),0,0,30⟩
/-- Rotation entry 2254 in the panel certificates modulo 73. -/
def e73_2254 : Entry := ⟨((-945,-420,-360),(-120,-540,945),(-540,855,420)),0,0,31⟩
/-- Rotation entry 2255 in the panel certificates modulo 73. -/
def e73_2255 : Entry := ⟨((-945,-540,-120),(420,-855,540),(360,-420,-945)),0,0,32⟩
/-- Rotation entry 2256 in the panel certificates modulo 73. -/
def e73_2256 : Entry := ⟨((-945,120,-540),(360,945,-420),(-420,540,855)),0,0,33⟩
/-- Rotation entry 2257 in the panel certificates modulo 73. -/
def e73_2257 : Entry := ⟨((120,-945,-540),(945,360,-420),(-540,420,-855)),0,0,34⟩
/-- Rotation entry 2258 in the panel certificates modulo 73. -/
def e73_2258 : Entry := ⟨((-945,360,-420),(540,420,-855),(120,945,540)),0,0,35⟩
/-- Rotation entry 2259 in the panel certificates modulo 73. -/
def e73_2259 : Entry := ⟨((-360,-420,-945),(945,-540,-120),(-420,-855,540)),0,0,37⟩
/-- Rotation entry 2260 in the panel certificates modulo 73. -/
def e73_2260 : Entry := ⟨((-540,-855,-420),(945,-420,-360),(120,-540,945)),0,0,38⟩
/-- Rotation entry 2261 in the panel certificates modulo 73. -/
def e73_2261 : Entry := ⟨((-420,-945,-360),(855,-540,420),(540,120,-945)),0,0,40⟩
/-- Rotation entry 2262 in the panel certificates modulo 73. -/
def e73_2262 : Entry := ⟨((-855,-540,420),(-420,945,360),(-540,120,-945)),0,0,41⟩
/-- Rotation entry 2263 in the panel certificates modulo 73. -/
def e73_2263 : Entry := ⟨((-420,-360,945),(-540,945,120),(-855,-420,-540)),0,0,42⟩
/-- Rotation entry 2264 in the panel certificates modulo 73. -/
def e73_2264 : Entry := ⟨((-495,-960,-180),(660,-180,-855),(-720,495,-660)),0,0,43⟩
/-- Rotation entry 2265 in the panel certificates modulo 73. -/
def e73_2265 : Entry := ⟨((-495,-720,660),(180,660,855),(-960,495,-180)),0,0,44⟩
/-- Rotation entry 2266 in the panel certificates modulo 73. -/
def e73_2266 : Entry := ⟨((-960,180,495),(180,-855,660),(-495,-660,-720)),0,0,45⟩
/-- Rotation entry 2267 in the panel certificates modulo 73. -/
def e73_2267 : Entry := ⟨((-660,855,-180),(-495,-180,960),(-720,-660,-495)),0,0,46⟩
/-- Rotation entry 2268 in the panel certificates modulo 73. -/
def e73_2268 : Entry := ⟨((-660,-855,180),(495,-180,960),(-720,660,495)),0,0,47⟩
/-- Rotation entry 2269 in the panel certificates modulo 73. -/
def e73_2269 : Entry := ⟨((495,-660,-720),(-180,-855,660),(-960,-180,-495)),0,0,48⟩
/-- Rotation entry 2270 in the panel certificates modulo 73. -/
def e73_2270 : Entry := ⟨((180,-660,-855),(-495,720,-660),(-960,-495,180)),0,0,49⟩
/-- Rotation entry 2271 in the panel certificates modulo 73. -/
def e73_2271 : Entry := ⟨((-720,-495,-660),(660,180,-855),(495,-960,180)),0,0,51⟩
/-- Rotation entry 2272 in the panel certificates modulo 73. -/
def e73_2272 : Entry := ⟨((-720,-660,495),(495,180,960),(-660,855,180)),0,0,52⟩
/-- Rotation entry 2273 in the panel certificates modulo 73. -/
def e73_2273 : Entry := ⟨((-495,180,960),(-720,660,-495),(-660,-855,-180)),0,0,53⟩
/-- Rotation entry 2274 in the panel certificates modulo 73. -/
def e73_2274 : Entry := ⟨((-495,-960,180),(720,-495,-660),(-660,180,-855)),0,0,54⟩
/-- Rotation entry 2275 in the panel certificates modulo 73. -/
def e73_2275 : Entry := ⟨((-855,660,-180),(-180,-495,-960),(-660,-720,495)),0,0,55⟩
/-- Rotation entry 2276 in the panel certificates modulo 73. -/
def e73_2276 : Entry := ⟨((-660,-720,-495),(855,-660,-180),(180,495,-960)),0,0,57⟩
/-- Rotation entry 2277 in the panel certificates modulo 73. -/
def e73_2277 : Entry := ⟨((-855,-180,-660),(-660,495,720),(180,960,-495)),0,0,58⟩
/-- Rotation entry 2278 in the panel certificates modulo 73. -/
def e73_2278 : Entry := ⟨((-855,-660,-180),(-180,495,-960),(660,-720,-495)),0,0,60⟩
/-- Rotation entry 2279 in the panel certificates modulo 73. -/
def e73_2279 : Entry := ⟨((-855,-180,660),(660,-495,720),(180,960,495)),0,0,61⟩
/-- Rotation entry 2280 in the panel certificates modulo 73. -/
def e73_2280 : Entry := ⟨((180,-495,-960),(660,-720,495),(-855,-660,180)),0,0,62⟩
/-- Rotation entry 2281 in the panel certificates modulo 73. -/
def e73_2281 : Entry := ⟨((-495,-660,720),(960,-180,495),(-180,855,660)),0,0,64⟩
/-- Rotation entry 2282 in the panel certificates modulo 73. -/
def e73_2282 : Entry := ⟨((-495,660,-720),(-180,-855,-660),(-960,-180,495)),0,0,65⟩
/-- Rotation entry 2283 in the panel certificates modulo 73. -/
def e73_2283 : Entry := ⟨((495,-720,-660),(180,-660,855),(-960,-495,-180)),0,0,66⟩
/-- Rotation entry 2284 in the panel certificates modulo 73. -/
def e73_2284 : Entry := ⟨((-1080,135,-120),(-135,-120,1080),(120,1080,135)),0,0,68⟩
/-- Rotation entry 2285 in the panel certificates modulo 73. -/
def e73_2285 : Entry := ⟨((135,-1080,-120),(1080,120,135),(120,135,-1080)),0,0,70⟩
/-- Rotation entry 2286 in the panel certificates modulo 73. -/
def e73_2286 : Entry := ⟨((-120,-135,-1080),(135,-1080,120),(-1080,-120,135)),0,0,71⟩
/-- Rotation entry 2287 in the panel certificates modulo 73. -/
def e73_2287 : Entry := ⟨((-135,-120,-1080),(120,1080,-135),(-1080,135,120)),0,0,72⟩
/-- Rotation entry 2288 in the panel certificates modulo 73. -/
def e73_2288 : Entry := ⟨((120,-1080,135),(135,-120,-1080),(-1080,-135,-120)),0,0,73⟩
/-- Rotation entry 2289 in the panel certificates modulo 73. -/
def e73_2289 : Entry := ⟨((-135,-1080,120),(-120,135,1080),(-1080,120,-135)),0,0,74⟩
/-- Rotation entry 2290 in the panel certificates modulo 73. -/
def e73_2290 : Entry := ⟨((-845,-250,-650),(250,845,-650),(-650,650,595)),3,0,12⟩
/-- Rotation entry 2291 in the panel certificates modulo 73. -/
def e73_2291 : Entry := ⟨((-365,-730,730),(-70,790,755),(-1030,205,-310)),3,0,39⟩
/-- Rotation entry 2292 in the panel certificates modulo 73. -/
def e73_2292 : Entry := ⟨((-35,-1030,370),(-230,-355,-1010),(-1070,110,205)),3,0,56⟩
/-- Rotation entry 2293 in the panel certificates modulo 73. -/
def e73_2293 : Entry := ⟨((250,-1030,-275),(530,-125,950),(-925,-350,470)),3,0,63⟩
/-- Rotation entry 2294 in the panel certificates modulo 73. -/
def e73_2294 : Entry := ⟨((-755,530,-590),(190,-670,-845),(-770,-685,370)),3,0,67⟩
/-- Rotation entry 2295 in the panel certificates modulo 73. -/
def e73_2295 : Entry := ⟨((-530,755,-590),(685,770,370),(-670,190,845)),3,0,69⟩
/-- Rotation entry 2296 in the panel certificates modulo 73. -/
def e73_2296 : Entry := ⟨((96,-972,-495),(1080,15,180),(-153,-504,960)),0,1,11⟩
/-- Rotation entry 2297 in the panel certificates modulo 73. -/
def e73_2297 : Entry := ⟨((-855,540,420),(180,-471,972),(-660,-828,-279)),0,5,22⟩
/-- Rotation entry 2298 in the panel certificates modulo 73. -/
def e73_2298 : Entry := ⟨((-657,0,876),(876,0,657),(0,1095,0)),0,3,0⟩
/-- Rotation entry 2299 in the panel certificates modulo 73. -/
def e73_2299 : Entry := ⟨((-146,-803,730),(1022,146,365),(-365,730,730)),1,1,0⟩
/-- Rotation entry 2300 in the panel certificates modulo 73. -/
def e73_2300 : Entry := ⟨((-365,-1022,-146),(730,-365,730),(730,-146,-803)),1,5,0⟩
/-- Rotation entry 2301 in the panel certificates modulo 73. -/
def e73_2301 : Entry := ⟨((146,-1022,365),(730,365,730),(-803,146,730)),3,1,0⟩
/-- Rotation entry 2302 in the panel certificates modulo 73. -/
def e73_2302 : Entry := ⟨((-730,730,365),(730,803,-146),(365,-146,1022)),3,5,0⟩
/-- Rotation entry 2303 in the panel certificates modulo 73. -/
def e73_2303 : Entry := ⟨((540,-855,-420),(120,540,-945),(-945,-420,-360)),0,0,31⟩
/-- Rotation entry 2304 in the panel certificates modulo 73. -/
def e73_2304 : Entry := ⟨((-180,-855,660),(495,-660,-720),(-960,-180,-495)),0,0,48⟩
/-- Rotation entry 2305 in the panel certificates modulo 73. -/
def e73_2305 : Entry := ⟨((-770,-770,115),(490,-605,-770),(-605,490,-770)),1,0,5⟩
/-- Rotation entry 2306 in the panel certificates modulo 73. -/
def e73_2306 : Entry := ⟨((-1070,-35,-230),(205,370,-1010),(-110,1030,355)),1,0,22⟩
/-- Rotation entry 2307 in the panel certificates modulo 73. -/
def e73_2307 : Entry := ⟨((-770,-755,190),(685,-530,670),(370,-590,-845)),1,0,63⟩
/-- Rotation entry 2308 in the panel certificates modulo 73. -/
def e73_2308 : Entry := ⟨((-530,-590,-755),(670,-845,190),(685,370,-770)),1,0,67⟩
/-- Rotation entry 2309 in the panel certificates modulo 73. -/
def e73_2309 : Entry := ⟨((-850,350,-595),(595,850,-350),(350,-595,-850)),1,0,69⟩
/-- Rotation entry 2310 in the panel certificates modulo 73. -/
def e73_2310 : Entry := ⟨((-595,-350,-850),(-850,595,350),(-350,-850,595)),3,0,70⟩
/-- Rotation entry 2311 in the panel certificates modulo 73. -/
def e73_2311 : Entry := ⟨((96,-972,495),(-153,-504,-960),(-1080,-15,180)),0,1,12⟩
/-- Rotation entry 2312 in the panel certificates modulo 73. -/
def e73_2312 : Entry := ⟨((-540,-945,-120),(177,36,-1080),(-936,552,-135)),0,1,39⟩
/-- Rotation entry 2313 in the panel certificates modulo 73. -/
def e73_2313 : Entry := ⟨((-1041,-288,180),(-288,441,-960),(-180,960,495)),0,1,56⟩
/-- Rotation entry 2314 in the panel certificates modulo 73. -/
def e73_2314 : Entry := ⟨((-1080,15,-180),(-135,-792,744),(-120,756,783)),0,5,5⟩
/-- Rotation entry 2315 in the panel certificates modulo 73. -/
def e73_2315 : Entry := ⟨((-180,180,1065),(-15,-1080,180),(-1080,-15,-180)),0,0,11⟩
/-- Rotation entry 2316 in the panel certificates modulo 73. -/
def e73_2316 : Entry := ⟨((-540,-120,-945),(-420,-945,360),(-855,540,420)),0,0,22⟩
/-- Rotation entry 2317 in the panel certificates modulo 73. -/
def e73_2317 : Entry := ⟨((-855,420,540),(420,-360,945),(540,945,120)),0,0,39⟩
/-- Rotation entry 2318 in the panel certificates modulo 73. -/
def e73_2318 : Entry := ⟨((-755,70,790),(310,1030,205),(730,-365,730)),1,0,31⟩
/-- Rotation entry 2319 in the panel certificates modulo 73. -/
def e73_2319 : Entry := ⟨((-530,-925,250),(-125,350,1030),(950,-470,275)),3,0,31⟩
/-- Rotation entry 2320 in the panel certificates modulo 73. -/
def e73_2320 : Entry := ⟨((-576,432,-825),(660,-495,-720),(-657,-876,0)),0,1,58⟩
/-- Rotation entry 2321 in the panel certificates modulo 73. -/
def e73_2321 : Entry := ⟨((-783,-744,-180),(-120,-135,1080),(756,-792,-15)),0,1,70⟩
/-- Rotation entry 2322 in the panel certificates modulo 73. -/
def e73_2322 : Entry := ⟨((15,-504,-972),(-180,-960,495),(-1080,153,-96)),0,5,58⟩
/-- Rotation entry 2323 in the panel certificates modulo 73. -/
def e73_2323 : Entry := ⟨((0,-1095,0),(720,0,-825),(825,0,720)),0,0,2⟩
/-- Rotation entry 2324 in the panel certificates modulo 73. -/
def e73_2324 : Entry := ⟨((-660,-180,-855),(495,-960,-180),(720,495,-660)),0,0,50⟩
/-- Rotation entry 2325 in the panel certificates modulo 73. -/
def e73_2325 : Entry := ⟨((-1080,-135,-120),(135,-120,-1080),(120,-1080,135)),0,0,73⟩
/-- Rotation entry 2326 in the panel certificates modulo 73. -/
def e73_2326 : Entry := ⟨((-790,-755,-70),(730,-730,-365),(-205,310,-1030)),3,0,36⟩
/-- Rotation entry 2327 in the panel certificates modulo 73. -/
def e73_2327 : Entry := ⟨((-1080,15,-180),(-120,756,783),(-135,-792,744)),0,5,5⟩
/-- Rotation entry 2328 in the panel certificates modulo 73. -/
def e73_2328 : Entry := ⟨((-803,730,-146),(-146,-365,-1022),(-730,-730,365)),1,3,0⟩
/-- Rotation entry 2329 in the panel certificates modulo 73. -/
def e73_2329 : Entry := ⟨((-803,146,-730),(730,365,-730),(-146,1022,365)),4,1,0⟩
/-- Rotation entry 2330 in the panel certificates modulo 73. -/
def e73_2330 : Entry := ⟨((-146,-730,803),(365,730,730),(-1022,365,146)),4,3,0⟩
/-- Rotation entry 2331 in the panel certificates modulo 73. -/
def e73_2331 : Entry := ⟨((-730,-146,-803),(730,365,-730),(365,-1022,-146)),4,5,0⟩
/-- Rotation entry 2332 in the panel certificates modulo 73. -/
def e73_2332 : Entry := ⟨((-180,-855,-660),(-495,660,-720),(-960,-180,495)),0,0,65⟩
/-- Rotation entry 2333 in the panel certificates modulo 73. -/
def e73_2333 : Entry := ⟨((70,-1030,-365),(-790,205,-730),(-755,-310,730)),3,0,4⟩
/-- Rotation entry 2334 in the panel certificates modulo 73. -/
def e73_2334 : Entry := ⟨((-365,-730,730),(1030,-310,205),(70,755,790)),3,0,19⟩
/-- Rotation entry 2335 in the panel certificates modulo 73. -/
def e73_2335 : Entry := ⟨((-135,-552,-936),(1080,36,-177),(-120,945,-540)),0,5,28⟩
/-- Rotation entry 2336 in the panel certificates modulo 73. -/
def e73_2336 : Entry := ⟨((70,-946,547),(605,490,770),(-910,253,554)),3,5,11⟩
/-- Rotation entry 2337 in the panel certificates modulo 73. -/
def e73_2337 : Entry := ⟨((730,-730,-365),(365,730,-730),(-730,-365,-730)),3,0,0⟩
/-- Rotation entry 2338 in the panel certificates modulo 73. -/
def e73_2338 : Entry := ⟨((-365,-730,-730),(146,-803,730),(1022,-146,-365)),4,4,0⟩
/-- Rotation entry 2339 in the panel certificates modulo 73. -/
def e73_2339 : Entry := ⟨((-660,720,495),(180,-495,960),(-855,-660,-180)),0,0,60⟩
/-- Rotation entry 2340 in the panel certificates modulo 73. -/
def e73_2340 : Entry := ⟨((-35,230,-1070),(370,1010,205),(-1030,355,110)),3,0,28⟩
/-- Rotation entry 2341 in the panel certificates modulo 73. -/
def e73_2341 : Entry := ⟨((-755,-190,-770),(-590,845,370),(-530,-670,685)),3,0,53⟩
/-- Rotation entry 2342 in the panel certificates modulo 73. -/
def e73_2342 : Entry := ⟨((15,-1080,-180),(972,96,-495),(-504,153,-960)),0,1,5⟩
/-- Rotation entry 2343 in the panel certificates modulo 73. -/
def e73_2343 : Entry := ⟨((-744,783,180),(135,-120,1080),(-792,-756,15)),0,1,69⟩
/-- Rotation entry 2344 in the panel certificates modulo 73. -/
def e73_2344 : Entry := ⟨((-670,190,845),(835,-142,694),(-230,-1069,58)),3,5,69⟩
/-- Rotation entry 2345 in the panel certificates modulo 73. -/
def e73_2345 : Entry := ⟨((146,-1022,365),(730,365,730),(803,-146,-730)),3,1,0⟩
/-- Rotation entry 2346 in the panel certificates modulo 73. -/
def e73_2346 : Entry := ⟨((365,-1022,-146),(-730,-146,-803),(-730,-365,730)),4,5,0⟩
/-- Rotation entry 2347 in the panel certificates modulo 73. -/
def e73_2347 : Entry := ⟨((-1080,-180,-15),(-180,1065,180),(-15,180,-1080)),0,0,8⟩
/-- Rotation entry 2348 in the panel certificates modulo 73. -/
def e73_2348 : Entry := ⟨((-180,-1080,-15),(1065,-180,180),(-180,15,1080)),0,0,14⟩
/-- Rotation entry 2349 in the panel certificates modulo 73. -/
def e73_2349 : Entry := ⟨((420,-855,540),(-360,420,945),(-945,-540,-120)),0,0,32⟩
/-- Rotation entry 2350 in the panel certificates modulo 73. -/
def e73_2350 : Entry := ⟨((-205,-1070,110),(370,35,1030),(-1010,230,355)),3,0,46⟩
/-- Rotation entry 2351 in the panel certificates modulo 73. -/
def e73_2351 : Entry := ⟨((-845,-670,190),(-370,685,770),(-590,530,-755)),3,0,68⟩
/-- Rotation entry 2352 in the panel certificates modulo 73. -/
def e73_2352 : Entry := ⟨((530,-755,590),(-670,190,845),(-685,-770,-370)),3,0,69⟩
/-- Rotation entry 2353 in the panel certificates modulo 73. -/
def e73_2353 : Entry := ⟨((-730,-365,730),(-730,730,-365),(365,730,730)),4,0,0⟩
/-- Rotation entry 2354 in the panel certificates modulo 73. -/
def e73_2354 : Entry := ⟨((0,0,1095),(876,-657,0),(-657,-876,0)),0,1,0⟩
/-- Rotation entry 2355 in the panel certificates modulo 73. -/
def e73_2355 : Entry := ⟨((365,-146,1022),(-730,730,365),(-730,-803,146)),3,5,0⟩
/-- Rotation entry 2356 in the panel certificates modulo 73. -/
def e73_2356 : Entry := ⟨((-720,-825,0),(0,0,-1095),(-825,720,0)),0,0,4⟩
/-- Rotation entry 2357 in the panel certificates modulo 73. -/
def e73_2357 : Entry := ⟨((360,-420,945),(420,-855,-540),(-945,-540,120)),0,0,30⟩
/-- Rotation entry 2358 in the panel certificates modulo 73. -/
def e73_2358 : Entry := ⟨((120,-945,-540),(540,-420,855),(-945,-360,420)),0,0,34⟩
/-- Rotation entry 2359 in the panel certificates modulo 73. -/
def e73_2359 : Entry := ⟨((360,-945,420),(-420,-540,-855),(-945,-120,540)),0,0,36⟩
/-- Rotation entry 2360 in the panel certificates modulo 73. -/
def e73_2360 : Entry := ⟨((-180,-660,855),(960,-495,-180),(495,720,660)),0,0,63⟩
/-- Rotation entry 2361 in the panel certificates modulo 73. -/
def e73_2361 : Entry := ⟨((-960,-495,-180),(495,-720,-660),(-180,660,-855)),0,0,66⟩
/-- Rotation entry 2362 in the panel certificates modulo 73. -/
def e73_2362 : Entry := ⟨((-1030,70,365),(-205,790,-730),(-310,-755,-730)),3,0,1⟩
/-- Rotation entry 2363 in the panel certificates modulo 73. -/
def e73_2363 : Entry := ⟨((-1030,250,275),(-125,530,-950),(-350,-925,-470)),3,0,50⟩
/-- Rotation entry 2364 in the panel certificates modulo 73. -/
def e73_2364 : Entry := ⟨((-670,-845,-190),(685,-370,-770),(530,-590,755)),3,0,71⟩
/-- Rotation entry 2365 in the panel certificates modulo 73. -/
def e73_2365 : Entry := ⟨((-350,-595,850),(850,350,595),(595,-850,-350)),3,0,72⟩
/-- Rotation entry 2366 in the panel certificates modulo 73. -/
def e73_2366 : Entry := ⟨((-180,-960,495),(1080,-153,96),(15,-504,-972)),0,5,58⟩
/-- Rotation entry 2367 in the panel certificates modulo 73. -/
def e73_2367 : Entry := ⟨((-845,422,-554),(-590,29,922),(-370,-1010,-205)),3,5,28⟩
/-- Rotation entry 2368 in the panel certificates modulo 73. -/
def e73_2368 : Entry := ⟨((-365,730,730),(730,730,-365),(-730,365,-730)),1,0,0⟩
/-- Rotation entry 2369 in the panel certificates modulo 73. -/
def e73_2369 : Entry := ⟨((-730,-365,-730),(-365,-730,730),(-730,730,365)),3,0,0⟩
/-- Rotation entry 2370 in the panel certificates modulo 73. -/
def e73_2370 : Entry := ⟨((-730,-365,730),(-365,-730,-730),(730,-730,365)),4,0,0⟩
/-- Rotation entry 2371 in the panel certificates modulo 73. -/
def e73_2371 : Entry := ⟨((-730,365,-730),(730,-146,-803),(-365,-1022,-146)),1,5,0⟩
/-- Rotation entry 2372 in the panel certificates modulo 73. -/
def e73_2372 : Entry := ⟨((-876,-657,0),(657,-876,0),(0,0,-1095)),0,4,0⟩
/-- Rotation entry 2373 in the panel certificates modulo 73. -/
def e73_2373 : Entry := ⟨((-825,0,720),(-720,0,-825),(0,1095,0)),0,0,3⟩
/-- Rotation entry 2374 in the panel certificates modulo 73. -/
def e73_2374 : Entry := ⟨((15,180,1080),(180,1065,-180),(-1080,180,-15)),0,0,10⟩
/-- Rotation entry 2375 in the panel certificates modulo 73. -/
def e73_2375 : Entry := ⟨((180,-180,1065),(1080,15,-180),(-15,-1080,-180)),0,0,12⟩
/-- Rotation entry 2376 in the panel certificates modulo 73. -/
def e73_2376 : Entry := ⟨((-420,-945,360),(-540,-120,-945),(855,-540,-420)),0,0,22⟩
/-- Rotation entry 2377 in the panel certificates modulo 73. -/
def e73_2377 : Entry := ⟨((120,-945,540),(-945,-360,-420),(-540,420,855)),0,0,28⟩
/-- Rotation entry 2378 in the panel certificates modulo 73. -/
def e73_2378 : Entry := ⟨((420,-360,945),(855,-420,-540),(-540,-945,-120)),0,0,39⟩
/-- Rotation entry 2379 in the panel certificates modulo 73. -/
def e73_2379 : Entry := ⟨((-420,-945,-360),(540,120,-945),(855,-540,420)),0,0,40⟩
/-- Rotation entry 2380 in the panel certificates modulo 73. -/
def e73_2380 : Entry := ⟨((-495,-180,960),(-660,855,-180),(720,660,495)),0,0,46⟩
/-- Rotation entry 2381 in the panel certificates modulo 73. -/
def e73_2381 : Entry := ⟨((-180,-855,660),(495,-660,-720),(960,180,495)),0,0,48⟩
/-- Rotation entry 2382 in the panel certificates modulo 73. -/
def e73_2382 : Entry := ⟨((-495,960,180),(-660,-180,-855),(-720,-495,660)),0,0,50⟩
/-- Rotation entry 2383 in the panel certificates modulo 73. -/
def e73_2383 : Entry := ⟨((-660,495,720),(-855,-180,-660),(-180,-960,495)),0,0,58⟩
/-- Rotation entry 2384 in the panel certificates modulo 73. -/
def e73_2384 : Entry := ⟨((-660,-495,-720),(-180,960,-495),(-855,180,660)),0,0,59⟩
/-- Rotation entry 2385 in the panel certificates modulo 73. -/
def e73_2385 : Entry := ⟨((120,-135,1080),(1080,-120,-135),(135,1080,120)),0,0,67⟩
/-- Rotation entry 2386 in the panel certificates modulo 73. -/
def e73_2386 : Entry := ⟨((-120,-1080,-135),(-1080,135,-120),(-135,-120,1080)),0,0,68⟩
/-- Rotation entry 2387 in the panel certificates modulo 73. -/
def e73_2387 : Entry := ⟨((-1080,-135,120),(120,-1080,-135),(-135,120,-1080)),0,0,69⟩
/-- Rotation entry 2388 in the panel certificates modulo 73. -/
def e73_2388 : Entry := ⟨((-120,-135,1080),(1080,120,135),(-135,1080,120)),0,0,70⟩
/-- Rotation entry 2389 in the panel certificates modulo 73. -/
def e73_2389 : Entry := ⟨((-790,-205,-730),(70,1030,-365),(-755,310,730)),1,0,1⟩
/-- Rotation entry 2390 in the panel certificates modulo 73. -/
def e73_2390 : Entry := ⟨((605,-490,770),(-490,605,770),(-770,-770,115)),1,0,5⟩
/-- Rotation entry 2391 in the panel certificates modulo 73. -/
def e73_2391 : Entry := ⟨((-250,-1030,275),(530,125,950),(925,-350,-470)),1,0,49⟩
/-- Rotation entry 2392 in the panel certificates modulo 73. -/
def e73_2392 : Entry := ⟨((-950,-125,-530),(-275,1030,250),(-470,-350,925)),1,0,62⟩
/-- Rotation entry 2393 in the panel certificates modulo 73. -/
def e73_2393 : Entry := ⟨((-755,-530,-590),(770,-685,-370),(-190,-670,845)),1,0,71⟩
/-- Rotation entry 2394 in the panel certificates modulo 73. -/
def e73_2394 : Entry := ⟨((-855,-540,-420),(660,-828,-279),(-180,-471,972)),0,5,19⟩
/-- Rotation entry 2395 in the panel certificates modulo 73. -/
def e73_2395 : Entry := ⟨((-1065,-252,-36),(-180,855,-660),(-180,636,873)),0,5,45⟩
/-- Rotation entry 2396 in the panel certificates modulo 73. -/
def e73_2396 : Entry := ⟨((-855,180,-660),(540,-471,-828),(-420,-972,279)),0,5,56⟩
/-- Rotation entry 2397 in the panel certificates modulo 73. -/
def e73_2397 : Entry := ⟨((0,0,1095),(876,-657,0),(657,876,0)),0,1,0⟩
/-- Rotation entry 2398 in the panel certificates modulo 73. -/
def e73_2398 : Entry := ⟨((0,876,-657),(0,-657,-876),(-1095,0,0)),0,5,0⟩
/-- Rotation entry 2399 in the panel certificates modulo 73. -/
def e73_2399 : Entry := ⟨((-146,730,803),(365,-730,730),(1022,365,-146)),2,3,0⟩
/-- Rotation entry 2400 in the panel certificates modulo 73. -/
def e73_2400 : Entry := ⟨((146,1022,-365),(-803,-146,-730),(-730,365,730)),2,4,0⟩
/-- Rotation entry 2401 in the panel certificates modulo 73. -/
def e73_2401 : Entry := ⟨((-180,1065,-180),(-1080,-180,15),(-15,180,1080)),0,0,7⟩
/-- Rotation entry 2402 in the panel certificates modulo 73. -/
def e73_2402 : Entry := ⟨((-180,1065,180),(-15,180,-1080),(1080,180,15)),0,0,8⟩
/-- Rotation entry 2403 in the panel certificates modulo 73. -/
def e73_2403 : Entry := ⟨((1080,-180,15),(-180,-1065,180),(15,180,1080)),0,0,10⟩
/-- Rotation entry 2404 in the panel certificates modulo 73. -/
def e73_2404 : Entry := ⟨((1065,180,180),(180,15,-1080),(-180,1080,-15)),0,0,16⟩
/-- Rotation entry 2405 in the panel certificates modulo 73. -/
def e73_2405 : Entry := ⟨((0,720,-825),(-1095,0,0),(0,825,720)),0,0,17⟩
/-- Rotation entry 2406 in the panel certificates modulo 73. -/
def e73_2406 : Entry := ⟨((-540,945,-120),(-855,-420,540),(420,360,945)),0,0,20⟩
/-- Rotation entry 2407 in the panel certificates modulo 73. -/
def e73_2407 : Entry := ⟨((420,855,540),(945,-540,120),(-360,-420,945)),0,0,23⟩
/-- Rotation entry 2408 in the panel certificates modulo 73. -/
def e73_2408 : Entry := ⟨((-360,945,420),(-420,-540,855),(945,120,540)),0,0,26⟩
/-- Rotation entry 2409 in the panel certificates modulo 73. -/
def e73_2409 : Entry := ⟨((-420,540,-855),(-945,120,540),(360,945,420)),0,0,27⟩
/-- Rotation entry 2410 in the panel certificates modulo 73. -/
def e73_2410 : Entry := ⟨((120,540,945),(-945,-420,360),(540,-855,420)),0,0,29⟩
/-- Rotation entry 2411 in the panel certificates modulo 73. -/
def e73_2411 : Entry := ⟨((-360,420,945),(420,-855,540),(945,540,120)),0,0,32⟩
/-- Rotation entry 2412 in the panel certificates modulo 73. -/
def e73_2412 : Entry := ⟨((420,855,-540),(945,-540,-120),(360,420,945)),0,0,37⟩
/-- Rotation entry 2413 in the panel certificates modulo 73. -/
def e73_2413 : Entry := ⟨((-420,945,360),(-855,-540,420),(540,-120,945)),0,0,41⟩
/-- Rotation entry 2414 in the panel certificates modulo 73. -/
def e73_2414 : Entry := ⟨((-540,945,120),(-420,-360,945),(855,420,540)),0,0,42⟩
/-- Rotation entry 2415 in the panel certificates modulo 73. -/
def e73_2415 : Entry := ⟨((495,960,180),(660,-180,-855),(-720,495,-660)),0,0,43⟩
/-- Rotation entry 2416 in the panel certificates modulo 73. -/
def e73_2416 : Entry := ⟨((180,660,855),(-495,-720,660),(960,-495,180)),0,0,44⟩
/-- Rotation entry 2417 in the panel certificates modulo 73. -/
def e73_2417 : Entry := ⟨((495,660,720),(960,-180,-495),(-180,855,-660)),0,0,45⟩
/-- Rotation entry 2418 in the panel certificates modulo 73. -/
def e73_2418 : Entry := ⟨((720,495,660),(495,-960,180),(-660,-180,855)),0,0,51⟩
/-- Rotation entry 2419 in the panel certificates modulo 73. -/
def e73_2419 : Entry := ⟨((660,855,180),(720,-660,495),(-495,180,960)),0,0,53⟩
/-- Rotation entry 2420 in the panel certificates modulo 73. -/
def e73_2420 : Entry := ⟨((135,1080,120),(120,-135,1080),(-1080,120,135)),0,0,67⟩
/-- Rotation entry 2421 in the panel certificates modulo 73. -/
def e73_2421 : Entry := ⟨((-120,1080,135),(-135,120,-1080),(-1080,-135,120)),0,0,69⟩
/-- Rotation entry 2422 in the panel certificates modulo 73. -/
def e73_2422 : Entry := ⟨((120,1080,-135),(-135,-120,-1080),(-1080,135,120)),0,0,72⟩
/-- Rotation entry 2423 in the panel certificates modulo 73. -/
def e73_2423 : Entry := ⟨((755,310,730),(-790,205,730),(-70,1030,-365)),4,0,4⟩
/-- Rotation entry 2424 in the panel certificates modulo 73. -/
def e73_2424 : Entry := ⟨((595,650,650),(-650,-250,845),(-650,845,-250)),4,0,13⟩
/-- Rotation entry 2425 in the panel certificates modulo 73. -/
def e73_2425 : Entry := ⟨((355,890,530),(790,-595,470),(670,230,-835)),4,0,22⟩
/-- Rotation entry 2426 in the panel certificates modulo 73. -/
def e73_2426 : Entry := ⟨((530,355,-890),(-470,-790,-595),(-835,670,-230)),4,0,30⟩
/-- Rotation entry 2427 in the panel certificates modulo 73. -/
def e73_2427 : Entry := ⟨((125,1030,-350),(-530,-250,-925),(950,-275,-470)),4,0,35⟩
/-- Rotation entry 2428 in the panel certificates modulo 73. -/
def e73_2428 : Entry := ⟨((-275,950,470),(250,530,-925),(1030,125,350)),4,0,36⟩
/-- Rotation entry 2429 in the panel certificates modulo 73. -/
def e73_2429 : Entry := ⟨((755,70,790),(-730,-365,730),(-310,1030,205)),4,0,38⟩
/-- Rotation entry 2430 in the panel certificates modulo 73. -/
def e73_2430 : Entry := ⟨((-470,950,275),(-350,125,-1030),(925,530,-250)),4,0,40⟩
/-- Rotation entry 2431 in the panel certificates modulo 73. -/
def e73_2431 : Entry := ⟨((-125,950,530),(-1030,-275,250),(-350,470,-925)),4,0,46⟩
/-- Rotation entry 2432 in the panel certificates modulo 73. -/
def e73_2432 : Entry := ⟨((-590,845,-370),(-530,-670,-685),(755,190,-770)),4,0,47⟩
/-- Rotation entry 2433 in the panel certificates modulo 73. -/
def e73_2433 : Entry := ⟨((470,-350,925),(950,-125,-530),(275,1030,250)),4,0,55⟩
/-- Rotation entry 2434 in the panel certificates modulo 73. -/
def e73_2434 : Entry := ⟨((-670,685,-530),(-845,-370,590),(190,770,755)),4,0,58⟩
/-- Rotation entry 2435 in the panel certificates modulo 73. -/
def e73_2435 : Entry := ⟨((190,755,770),(-670,-530,685),(-845,590,-370)),4,0,60⟩
/-- Rotation entry 2436 in the panel certificates modulo 73. -/
def e73_2436 : Entry := ⟨((275,250,1030),(-470,-925,350),(950,-530,-125)),4,0,61⟩
/-- Rotation entry 2437 in the panel certificates modulo 73. -/
def e73_2437 : Entry := ⟨((910,-70,605),(-130,-1085,70),(595,-130,-910)),4,0,63⟩
/-- Rotation entry 2438 in the panel certificates modulo 73. -/
def e73_2438 : Entry := ⟨((355,230,1010),(110,-1070,205),(1030,35,-370)),4,0,64⟩
/-- Rotation entry 2439 in the panel certificates modulo 73. -/
def e73_2439 : Entry := ⟨((350,850,595),(-850,595,-350),(-595,-350,850)),4,0,71⟩
/-- Rotation entry 2440 in the panel certificates modulo 73. -/
def e73_2440 : Entry := ⟨((685,770,-370),(670,-190,845),(530,-755,-590)),4,0,73⟩
/-- Rotation entry 2441 in the panel certificates modulo 73. -/
def e73_2441 : Entry := ⟨((15,1080,-180),(-972,96,495),(504,153,960)),0,4,11⟩
/-- Rotation entry 2442 in the panel certificates modulo 73. -/
def e73_2442 : Entry := ⟨((849,-432,540),(-540,120,945),(432,999,120)),0,4,19⟩
/-- Rotation entry 2443 in the panel certificates modulo 73. -/
def e73_2443 : Entry := ⟨((-495,660,720),(432,-576,825),(876,657,0)),0,4,48⟩
/-- Rotation entry 2444 in the panel certificates modulo 73. -/
def e73_2444 : Entry := ⟨((828,471,-540),(-660,180,-855),(279,-972,-420)),0,4,54⟩
/-- Rotation entry 2445 in the panel certificates modulo 73. -/
def e73_2445 : Entry := ⟨((-657,876,0),(-660,-495,720),(576,432,825)),0,4,56⟩
/-- Rotation entry 2446 in the panel certificates modulo 73. -/
def e73_2446 : Entry := ⟨((-194,317,-1030),(790,-670,-355),(733,806,110)),4,4,5⟩
/-- Rotation entry 2447 in the panel certificates modulo 73. -/
def e73_2447 : Entry := ⟨((730,730,365),(730,-365,-730),(-365,730,-730)),2,0,0⟩
/-- Rotation entry 2448 in the panel certificates modulo 73. -/
def e73_2448 : Entry := ⟨((-120,135,1080),(-135,-1080,120),(1080,-120,135)),0,0,74⟩
/-- Rotation entry 2449 in the panel certificates modulo 73. -/
def e73_2449 : Entry := ⟨((-230,890,-595),(-835,-530,-470),(-670,355,790)),4,0,9⟩
/-- Rotation entry 2450 in the panel certificates modulo 73. -/
def e73_2450 : Entry := ⟨((755,790,70),(-730,730,-365),(310,-205,-1030)),4,0,25⟩
/-- Rotation entry 2451 in the panel certificates modulo 73. -/
def e73_2451 : Entry := ⟨((-835,670,-230),(530,355,-890),(470,790,595)),4,0,30⟩
/-- Rotation entry 2452 in the panel certificates modulo 73. -/
def e73_2452 : Entry := ⟨((-595,910,130),(-910,-605,70),(130,-70,1085)),4,0,45⟩
/-- Rotation entry 2453 in the panel certificates modulo 73. -/
def e73_2453 : Entry := ⟨((35,370,1030),(230,-1010,355),(1070,205,-110)),4,0,57⟩
/-- Rotation entry 2454 in the panel certificates modulo 73. -/
def e73_2454 : Entry := ⟨((370,590,845),(-770,755,-190),(-685,-530,670)),4,0,66⟩
/-- Rotation entry 2455 in the panel certificates modulo 73. -/
def e73_2455 : Entry := ⟨((-153,504,960),(-96,-972,495),(-1080,15,-180)),0,4,5⟩
/-- Rotation entry 2456 in the panel certificates modulo 73. -/
def e73_2456 : Entry := ⟨((-432,576,825),(-876,-657,0),(-495,660,-720)),0,4,65⟩
/-- Rotation entry 2457 in the panel certificates modulo 73. -/
def e73_2457 : Entry := ⟨((1080,135,120),(36,552,-945),(-177,936,540)),0,4,73⟩
/-- Rotation entry 2458 in the panel certificates modulo 73. -/
def e73_2458 : Entry := ⟨((749,718,-350),(118,-574,-925),(-790,595,-470)),4,4,22⟩
/-- Rotation entry 2459 in the panel certificates modulo 73. -/
def e73_2459 : Entry := ⟨((-29,422,1010),(-922,-554,205),(-590,845,-370)),4,4,47⟩
/-- Rotation entry 2460 in the panel certificates modulo 73. -/
def e73_2460 : Entry := ⟨((850,350,-595),(77,-986,-470),(686,-323,790)),4,4,68⟩
/-- Rotation entry 2461 in the panel certificates modulo 73. -/
def e73_2461 : Entry := ⟨((-120,945,-540),(540,-420,-855),(-945,-360,-420)),0,0,28⟩
/-- Rotation entry 2462 in the panel certificates modulo 73. -/
def e73_2462 : Entry := ⟨((-355,790,670),(530,-470,835),(-890,-595,230)),4,0,14⟩
/-- Rotation entry 2463 in the panel certificates modulo 73. -/
def e73_2463 : Entry := ⟨((792,744,-135),(-15,-180,-1080),(-756,783,-120)),0,4,10⟩
/-- Rotation entry 2464 in the panel certificates modulo 73. -/
def e73_2464 : Entry := ⟨((972,279,420),(-180,-660,855),(-471,828,540)),0,4,63⟩
/-- Rotation entry 2465 in the panel certificates modulo 73. -/
def e73_2465 : Entry := ⟨((960,495,180),(153,96,-1080),(-504,972,15)),0,4,66⟩
/-- Rotation entry 2466 in the panel certificates modulo 73. -/
def e73_2466 : Entry := ⟨((1042,194,275),(310,-205,-1030),(-131,1058,-250)),4,4,25⟩
/-- Rotation entry 2467 in the panel certificates modulo 73. -/
def e73_2467 : Entry := ⟨((-790,730,205),(-755,-730,-310),(70,365,-1030)),4,0,3⟩
/-- Rotation entry 2468 in the panel certificates modulo 73. -/
def e73_2468 : Entry := ⟨((755,790,70),(-310,205,1030),(730,-730,365)),4,0,25⟩
/-- Rotation entry 2469 in the panel certificates modulo 73. -/
def e73_2469 : Entry := ⟨((1030,125,350),(250,530,-925),(-275,950,470)),4,0,36⟩
/-- Rotation entry 2470 in the panel certificates modulo 73. -/
def e73_2470 : Entry := ⟨((370,35,-1030),(-1010,230,-355),(205,1070,110)),4,0,52⟩
/-- Rotation entry 2471 in the panel certificates modulo 73. -/
def e73_2471 : Entry := ⟨((783,756,120),(-180,15,1080),(744,-792,135)),0,4,14⟩
/-- Rotation entry 2472 in the panel certificates modulo 73. -/
def e73_2472 : Entry := ⟨((-849,432,-540),(-540,120,945),(432,999,120)),0,4,19⟩
/-- Rotation entry 2473 in the panel certificates modulo 73. -/
def e73_2473 : Entry := ⟨((275,250,1030),(-946,-422,355),(-478,979,-110)),4,4,61⟩
/-- Rotation entry 2474 in the panel certificates modulo 73. -/
def e73_2474 : Entry := ⟨((163,866,650),(190,-670,845),(1066,-13,-250)),4,4,74⟩
/-- Rotation entry 2475 in the panel certificates modulo 73. -/
def e73_2475 : Entry := ⟨((-180,1065,180),(-1080,-180,-15),(15,-180,1080)),0,0,8⟩
/-- Rotation entry 2476 in the panel certificates modulo 73. -/
def e73_2476 : Entry := ⟨((0,825,720),(1095,0,0),(0,-720,825)),0,0,17⟩
/-- Rotation entry 2477 in the panel certificates modulo 73. -/
def e73_2477 : Entry := ⟨((0,720,825),(-1095,0,0),(0,-825,720)),0,0,18⟩
/-- Rotation entry 2478 in the panel certificates modulo 73. -/
def e73_2478 : Entry := ⟨((-120,540,945),(945,-420,360),(540,855,-420)),0,0,24⟩
/-- Rotation entry 2479 in the panel certificates modulo 73. -/
def e73_2479 : Entry := ⟨((180,960,495),(855,180,-660),(660,-495,720)),0,0,61⟩
/-- Rotation entry 2480 in the panel certificates modulo 73. -/
def e73_2480 : Entry := ⟨((470,835,-530),(595,230,890),(-790,670,355)),4,0,5⟩
/-- Rotation entry 2481 in the panel certificates modulo 73. -/
def e73_2481 : Entry := ⟨((135,744,-792),(-120,-783,-756),(1080,-180,15)),0,6,10⟩
/-- Rotation entry 2482 in the panel certificates modulo 73. -/
def e73_2482 : Entry := ⟨((120,756,-783),(135,-792,-744),(-1080,-15,-180)),0,6,11⟩
/-- Rotation entry 2483 in the panel certificates modulo 73. -/
def e73_2483 : Entry := ⟨((-120,945,540),(1080,36,177),(-135,-552,936)),0,6,34⟩
/-- Rotation entry 2484 in the panel certificates modulo 73. -/
def e73_2484 : Entry := ⟨((-495,660,720),(-720,-792,231),(-660,369,-792)),0,6,48⟩
/-- Rotation entry 2485 in the panel certificates modulo 73. -/
def e73_2485 : Entry := ⟨((15,504,-972),(180,-960,-495),(1080,153,96)),0,6,56⟩
/-- Rotation entry 2486 in the panel certificates modulo 73. -/
def e73_2486 : Entry := ⟨((-180,636,-873),(1065,252,-36),(-180,855,660)),0,6,64⟩
/-- Rotation entry 2487 in the panel certificates modulo 73. -/
def e73_2487 : Entry := ⟨((-180,660,-855),(1065,-36,-252),(180,873,636)),0,6,66⟩
/-- Rotation entry 2488 in the panel certificates modulo 73. -/
def e73_2488 : Entry := ⟨((540,936,177),(120,135,-1080),(945,-552,36)),0,6,70⟩
/-- Rotation entry 2489 in the panel certificates modulo 73. -/
def e73_2489 : Entry := ⟨((15,756,792),(180,-783,744),(-1080,-120,135)),0,6,71⟩
/-- Rotation entry 2490 in the panel certificates modulo 73. -/
def e73_2490 : Entry := ⟨((530,685,670),(250,-838,659),(-925,166,562)),4,6,54⟩
/-- Rotation entry 2491 in the panel certificates modulo 73. -/
def e73_2491 : Entry := ⟨((650,826,307),(-595,130,910),(650,-707,526)),4,6,63⟩
/-- Rotation entry 2492 in the panel certificates modulo 73. -/
def e73_2492 : Entry := ⟨((540,120,945),(855,-540,-420),(-420,-945,360)),0,0,22⟩
/-- Rotation entry 2493 in the panel certificates modulo 73. -/
def e73_2493 : Entry := ⟨((-180,960,495),(660,495,-720),(-855,180,-660)),0,0,56⟩
/-- Rotation entry 2494 in the panel certificates modulo 73. -/
def e73_2494 : Entry := ⟨((-135,1080,-120),(1080,120,-135),(120,135,1080)),0,0,71⟩
/-- Rotation entry 2495 in the panel certificates modulo 73. -/
def e73_2495 : Entry := ⟨((-670,790,355),(-230,-595,890),(835,470,530)),4,0,6⟩
/-- Rotation entry 2496 in the panel certificates modulo 73. -/
def e73_2496 : Entry := ⟨((-670,355,790),(230,-890,595),(-835,-530,-470)),4,0,9⟩
/-- Rotation entry 2497 in the panel certificates modulo 73. -/
def e73_2497 : Entry := ⟨((670,-190,845),(685,770,-370),(-530,755,590)),4,0,73⟩
/-- Rotation entry 2498 in the panel certificates modulo 73. -/
def e73_2498 : Entry := ⟨((1080,36,177),(135,552,-936),(-120,945,540)),0,6,34⟩
/-- Rotation entry 2499 in the panel certificates modulo 73. -/
def e73_2499 : Entry := ⟨((-1065,252,-36),(-180,-636,873),(180,855,660)),0,6,65⟩
/-- Rotation entry 2500 in the panel certificates modulo 73. -/
def e73_2500 : Entry := ⟨((-495,-180,960),(660,-855,180),(720,660,495)),0,0,46⟩
/-- Rotation entry 2501 in the panel certificates modulo 73. -/
def e73_2501 : Entry := ⟨((70,-130,1085),(-605,-910,-70),(-910,595,130)),4,0,56⟩
/-- Rotation entry 2502 in the panel certificates modulo 73. -/
def e73_2502 : Entry := ⟨((790,509,-562),(730,-730,365),(205,638,866)),4,6,25⟩
/-- Rotation entry 2503 in the panel certificates modulo 73. -/
def e73_2503 : Entry := ⟨((-730,730,-365),(-146,365,1022),(803,730,-146)),4,2,0⟩
/-- Rotation entry 2504 in the panel certificates modulo 73. -/
def e73_2504 : Entry := ⟨((-15,1080,180),(1080,-15,180),(-180,-180,1065)),0,0,5⟩
/-- Rotation entry 2505 in the panel certificates modulo 73. -/
def e73_2505 : Entry := ⟨((-945,360,420),(-420,-1008,-81),(-360,231,-1008)),0,6,25⟩
/-- Rotation entry 2506 in the panel certificates modulo 73. -/
def e73_2506 : Entry := ⟨((180,180,1065),(-1080,15,180),(15,-1080,180)),0,0,6⟩
/-- Rotation entry 2507 in the panel certificates modulo 73. -/
def e73_2507 : Entry := ⟨((-650,845,-250),(-650,-250,845),(595,650,650)),4,0,13⟩
/-- Rotation entry 2508 in the panel certificates modulo 73. -/
def e73_2508 : Entry := ⟨((-180,-180,1065),(660,-873,-36),(855,636,252)),0,6,5⟩
/-- Rotation entry 2509 in the panel certificates modulo 73. -/
def e73_2509 : Entry := ⟨((230,835,670),(-1010,-58,419),(-355,706,-758)),4,6,28⟩
/-- Rotation entry 2510 in the panel certificates modulo 73. -/
def e73_2510 : Entry := ⟨((350,931,-458),(-125,-442,-994),(-1030,370,-35)),4,6,49⟩
/-- Rotation entry 2511 in the panel certificates modulo 73. -/
def e73_2511 : Entry := ⟨((890,541,-338),(530,-950,-125),(-355,-62,-1034)),4,6,65⟩
/-- Rotation entry 2512 in the panel certificates modulo 73. -/
def e73_2512 : Entry := ⟨((-230,266,1037),(595,-850,350),(-890,-637,-34)),4,6,68⟩
/-- Rotation entry 2513 in the panel certificates modulo 73. -/
def e73_2513 : Entry := ⟨((-420,540,855),(945,-120,540),(360,945,-420)),0,0,33⟩
/-- Rotation entry 2514 in the panel certificates modulo 73. -/
def e73_2514 : Entry := ⟨((-720,495,660),(-660,180,-855),(-495,-960,180)),0,0,54⟩
/-- Rotation entry 2515 in the panel certificates modulo 73. -/
def e73_2515 : Entry := ⟨((490,605,770),(770,-770,115),(-605,-490,770)),4,0,12⟩
/-- Rotation entry 2516 in the panel certificates modulo 73. -/
def e73_2516 : Entry := ⟨((660,36,873),(-855,252,636),(180,1065,-180)),0,5,10⟩
/-- Rotation entry 2517 in the panel certificates modulo 73. -/
def e73_2517 : Entry := ⟨((120,945,-540),(-1080,36,-177),(-135,552,936)),0,5,25⟩
/-- Rotation entry 2518 in the panel certificates modulo 73. -/
def e73_2518 : Entry := ⟨((945,360,-420),(-360,-231,-1008),(-420,1008,-81)),0,5,34⟩
/-- Rotation entry 2519 in the panel certificates modulo 73. -/
def e73_2519 : Entry := ⟨((180,855,-660),(-180,-636,-873),(-1065,252,36)),0,5,48⟩
/-- Rotation entry 2520 in the panel certificates modulo 73. -/
def e73_2520 : Entry := ⟨((720,792,231),(660,-369,-792),(-495,660,-720)),0,5,65⟩
/-- Rotation entry 2521 in the panel certificates modulo 73. -/
def e73_2521 : Entry := ⟨((-495,720,660),(720,-231,792),(660,792,-369)),0,5,66⟩
/-- Rotation entry 2522 in the panel certificates modulo 73. -/
def e73_2522 : Entry := ⟨((15,792,756),(-180,-744,783),(-1080,135,-120)),0,5,68⟩
/-- Rotation entry 2523 in the panel certificates modulo 73. -/
def e73_2523 : Entry := ⟨((-720,231,792),(-660,-792,-369),(-495,720,-660)),0,6,49⟩
/-- Rotation entry 2524 in the panel certificates modulo 73. -/
def e73_2524 : Entry := ⟨((755,154,778),(190,-1078,29),(770,115,-770)),4,6,10⟩
/-- Rotation entry 2525 in the panel certificates modulo 73. -/
def e73_2525 : Entry := ⟨((0,1095,0),(657,0,876),(-876,0,657)),0,2,0⟩
/-- Rotation entry 2526 in the panel certificates modulo 73. -/
def e73_2526 : Entry := ⟨((0,657,876),(0,876,-657),(1095,0,0)),0,5,0⟩
/-- Rotation entry 2527 in the panel certificates modulo 73. -/
def e73_2527 : Entry := ⟨((180,180,1065),(1080,-15,-180),(15,-1080,180)),0,0,6⟩
/-- Rotation entry 2528 in the panel certificates modulo 73. -/
def e73_2528 : Entry := ⟨((-420,945,-360),(855,540,420),(-540,120,945)),0,0,19⟩
/-- Rotation entry 2529 in the panel certificates modulo 73. -/
def e73_2529 : Entry := ⟨((-660,855,180),(720,660,-495),(495,180,960)),0,0,52⟩
/-- Rotation entry 2530 in the panel certificates modulo 73. -/
def e73_2530 : Entry := ⟨((-180,960,495),(660,495,-720),(855,-180,660)),0,0,56⟩
/-- Rotation entry 2531 in the panel certificates modulo 73. -/
def e73_2531 : Entry := ⟨((205,790,730),(1030,70,-365),(310,-755,730)),1,0,4⟩
/-- Rotation entry 2532 in the panel certificates modulo 73. -/
def e73_2532 : Entry := ⟨((-595,890,230),(-790,-355,-670),(470,530,-835)),1,0,10⟩
/-- Rotation entry 2533 in the panel certificates modulo 73. -/
def e73_2533 : Entry := ⟨((790,670,355),(595,-230,-890),(-470,835,-530)),1,0,12⟩
/-- Rotation entry 2534 in the panel certificates modulo 73. -/
def e73_2534 : Entry := ⟨((-115,770,770),(770,605,-490),(770,-490,605)),1,0,13⟩
/-- Rotation entry 2535 in the panel certificates modulo 73. -/
def e73_2535 : Entry := ⟨((-230,835,670),(-890,-530,355),(595,-470,790)),1,0,25⟩
/-- Rotation entry 2536 in the panel certificates modulo 73. -/
def e73_2536 : Entry := ⟨((230,35,1070),(1010,-370,-205),(-355,-1030,110)),1,0,26⟩
/-- Rotation entry 2537 in the panel certificates modulo 73. -/
def e73_2537 : Entry := ⟨((-755,70,790),(-310,-1030,-205),(730,-365,730)),1,0,31⟩
/-- Rotation entry 2538 in the panel certificates modulo 73. -/
def e73_2538 : Entry := ⟨((-125,1030,-350),(-950,-275,-470),(-530,250,925)),1,0,34⟩
/-- Rotation entry 2539 in the panel certificates modulo 73. -/
def e73_2539 : Entry := ⟨((-365,730,730),(70,-755,790),(1030,310,205)),1,0,40⟩
/-- Rotation entry 2540 in the panel certificates modulo 73. -/
def e73_2540 : Entry := ⟨((530,125,950),(-250,-1030,275),(-925,350,470)),1,0,49⟩
/-- Rotation entry 2541 in the panel certificates modulo 73. -/
def e73_2541 : Entry := ⟨((-130,1085,-70),(-595,-130,-910),(-910,-70,605)),1,0,66⟩
/-- Rotation entry 2542 in the panel certificates modulo 73. -/
def e73_2542 : Entry := ⟨((590,530,755),(-370,-685,770),(845,-670,-190)),1,0,73⟩
/-- Rotation entry 2543 in the panel certificates modulo 73. -/
def e73_2543 : Entry := ⟨((-275,950,-470),(-250,-530,-925),(1030,125,-350)),3,0,26⟩
/-- Rotation entry 2544 in the panel certificates modulo 73. -/
def e73_2544 : Entry := ⟨((-125,350,1030),(-530,-925,250),(-950,470,-275)),3,0,31⟩
/-- Rotation entry 2545 in the panel certificates modulo 73. -/
def e73_2545 : Entry := ⟨((205,-310,1030),(790,755,70),(-730,730,365)),3,0,36⟩
/-- Rotation entry 2546 in the panel certificates modulo 73. -/
def e73_2546 : Entry := ⟨((-530,950,-125),(925,470,-350),(250,275,1030)),3,0,48⟩
/-- Rotation entry 2547 in the panel certificates modulo 73. -/
def e73_2547 : Entry := ⟨((770,190,755),(-370,-845,590),(-685,670,530)),3,0,65⟩
/-- Rotation entry 2548 in the panel certificates modulo 73. -/
def e73_2548 : Entry := ⟨((-825,720,0),(576,660,-657),(432,495,876)),0,2,4⟩
/-- Rotation entry 2549 in the panel certificates modulo 73. -/
def e73_2549 : Entry := ⟨((-636,855,252),(-180,180,-1065),(-873,-660,36)),0,2,12⟩
/-- Rotation entry 2550 in the panel certificates modulo 73. -/
def e73_2550 : Entry := ⟨((252,855,636),(36,-660,873),(1065,-180,-180)),0,2,13⟩
/-- Rotation entry 2551 in the panel certificates modulo 73. -/
def e73_2551 : Entry := ⟨((-432,540,849),(999,120,432),(-120,-945,540)),0,2,25⟩
/-- Rotation entry 2552 in the panel certificates modulo 73. -/
def e73_2552 : Entry := ⟨((-420,855,540),(-279,-660,828),(-972,-180,-471)),0,2,30⟩
/-- Rotation entry 2553 in the panel certificates modulo 73. -/
def e73_2553 : Entry := ⟨((999,-120,432),(-432,-540,849),(-120,945,540)),0,2,34⟩
/-- Rotation entry 2554 in the panel certificates modulo 73. -/
def e73_2554 : Entry := ⟨((540,855,420),(471,180,-972),(828,-660,279)),0,2,38⟩
/-- Rotation entry 2555 in the panel certificates modulo 73. -/
def e73_2555 : Entry := ⟨((420,945,360),(-81,420,-1008),(-1008,360,231)),0,2,40⟩
/-- Rotation entry 2556 in the panel certificates modulo 73. -/
def e73_2556 : Entry := ⟨((180,855,-660),(972,-420,-279),(471,540,828)),0,2,48⟩
/-- Rotation entry 2557 in the panel certificates modulo 73. -/
def e73_2557 : Entry := ⟨((-876,0,657),(495,-720,660),(432,825,576)),0,2,49⟩
/-- Rotation entry 2558 in the panel certificates modulo 73. -/
def e73_2558 : Entry := ⟨((-153,1080,96),(960,180,-495),(-504,15,-972)),0,2,65⟩
/-- Rotation entry 2559 in the panel certificates modulo 73. -/
def e73_2559 : Entry := ⟨((-288,180,1041),(441,-960,288),(-960,-495,-180)),0,2,66⟩
/-- Rotation entry 2560 in the panel certificates modulo 73. -/
def e73_2560 : Entry := ⟨((-120,1080,-135),(756,-15,-792),(783,180,744)),0,2,73⟩
/-- Rotation entry 2561 in the panel certificates modulo 73. -/
def e73_2561 : Entry := ⟨((307,910,526),(-650,595,-650),(826,130,-707)),1,2,9⟩
/-- Rotation entry 2562 in the panel certificates modulo 73. -/
def e73_2562 : Entry := ⟨((562,925,166),(659,-250,-838),(670,-530,685)),1,2,57⟩
/-- Rotation entry 2563 in the panel certificates modulo 73. -/
def e73_2563 : Entry := ⟨((-586,925,2),(-398,-250,-989),(-835,-530,470)),3,2,10⟩
/-- Rotation entry 2564 in the panel certificates modulo 73. -/
def e73_2564 : Entry := ⟨((275,1030,-250),(946,-355,-422),(478,110,979)),3,2,57⟩
/-- Rotation entry 2565 in the panel certificates modulo 73. -/
def e73_2565 : Entry := ⟨((96,495,-972),(-1080,180,-15),(153,960,504)),0,2,10⟩
/-- Rotation entry 2566 in the panel certificates modulo 73. -/
def e73_2566 : Entry := ⟨((945,420,360),(228,-945,504),(-504,360,903)),0,2,31⟩
/-- Rotation entry 2567 in the panel certificates modulo 73. -/
def e73_2567 : Entry := ⟨((-120,945,540),(999,-120,432),(432,540,-849)),0,2,34⟩
/-- Rotation entry 2568 in the panel certificates modulo 73. -/
def e73_2568 : Entry := ⟨((-972,-15,504),(-495,-180,-960),(-96,1080,-153)),0,2,52⟩
/-- Rotation entry 2569 in the panel certificates modulo 73. -/
def e73_2569 : Entry := ⟨((-873,-180,636),(660,-180,855),(-36,1065,252)),0,2,54⟩
/-- Rotation entry 2570 in the panel certificates modulo 73. -/
def e73_2570 : Entry := ⟨((-432,825,-576),(-495,-720,-660),(876,0,-657)),0,2,63⟩
/-- Rotation entry 2571 in the panel certificates modulo 73. -/
def e73_2571 : Entry := ⟨((730,-365,-730),(730,730,365),(365,-730,730)),2,0,0⟩
/-- Rotation entry 2572 in the panel certificates modulo 73. -/
def e73_2572 : Entry := ⟨((-365,-730,730),(-730,-365,-730),(730,-730,-365)),3,0,0⟩
/-- Rotation entry 2573 in the panel certificates modulo 73. -/
def e73_2573 : Entry := ⟨((-365,-730,-730),(-730,-365,730),(-730,730,-365)),4,0,0⟩
/-- Rotation entry 2574 in the panel certificates modulo 73. -/
def e73_2574 : Entry := ⟨((0,-876,-657),(1095,0,0),(0,-657,876)),0,6,0⟩
/-- Rotation entry 2575 in the panel certificates modulo 73. -/
def e73_2575 : Entry := ⟨((720,-825,0),(825,720,0),(0,0,1095)),0,0,1⟩
/-- Rotation entry 2576 in the panel certificates modulo 73. -/
def e73_2576 : Entry := ⟨((180,-15,-1080),(-1065,180,-180),(-180,-1080,-15)),0,0,14⟩
/-- Rotation entry 2577 in the panel certificates modulo 73. -/
def e73_2577 : Entry := ⟨((180,15,-1080),(1065,180,180),(180,-1080,15)),0,0,16⟩
/-- Rotation entry 2578 in the panel certificates modulo 73. -/
def e73_2578 : Entry := ⟨((0,-825,720),(1095,0,0),(0,-720,-825)),0,0,18⟩
/-- Rotation entry 2579 in the panel certificates modulo 73. -/
def e73_2579 : Entry := ⟨((420,-360,-945),(540,945,-120),(-855,420,-540)),0,0,21⟩
/-- Rotation entry 2580 in the panel certificates modulo 73. -/
def e73_2580 : Entry := ⟨((-420,-540,855),(-360,945,420),(-945,-120,-540)),0,0,26⟩
/-- Rotation entry 2581 in the panel certificates modulo 73. -/
def e73_2581 : Entry := ⟨((-420,-540,-855),(-945,-120,540),(-360,945,-420)),0,0,36⟩
/-- Rotation entry 2582 in the panel certificates modulo 73. -/
def e73_2582 : Entry := ⟨((945,-540,-120),(420,855,-540),(-360,-420,-945)),0,0,37⟩
/-- Rotation entry 2583 in the panel certificates modulo 73. -/
def e73_2583 : Entry := ⟨((-540,-855,-420),(-120,540,-945),(-945,420,360)),0,0,38⟩
/-- Rotation entry 2584 in the panel certificates modulo 73. -/
def e73_2584 : Entry := ⟨((420,-360,945),(-855,420,540),(-540,-945,-120)),0,0,39⟩
/-- Rotation entry 2585 in the panel certificates modulo 73. -/
def e73_2585 : Entry := ⟨((-660,-720,-495),(180,495,-960),(855,-660,-180)),0,0,57⟩
/-- Rotation entry 2586 in the panel certificates modulo 73. -/
def e73_2586 : Entry := ⟨((660,-495,720),(-855,-180,660),(-180,-960,-495)),0,0,61⟩
/-- Rotation entry 2587 in the panel certificates modulo 73. -/
def e73_2587 : Entry := ⟨((-835,-470,-530),(230,595,-890),(-670,790,355)),4,0,6⟩
/-- Rotation entry 2588 in the panel certificates modulo 73. -/
def e73_2588 : Entry := ⟨((770,-770,115),(490,605,770),(605,490,-770)),4,0,12⟩
/-- Rotation entry 2589 in the panel certificates modulo 73. -/
def e73_2589 : Entry := ⟨((205,-370,1010),(-1070,35,230),(-110,-1030,-355)),4,0,19⟩
/-- Rotation entry 2590 in the panel certificates modulo 73. -/
def e73_2590 : Entry := ⟨((275,-470,-950),(250,-925,530),(-1030,-350,-125)),4,0,23⟩
/-- Rotation entry 2591 in the panel certificates modulo 73. -/
def e73_2591 : Entry := ⟨((35,-1070,-230),(-370,205,-1010),(1030,110,-355)),4,0,24⟩
/-- Rotation entry 2592 in the panel certificates modulo 73. -/
def e73_2592 : Entry := ⟨((-835,-230,670),(530,-890,355),(-470,-595,-790)),4,0,33⟩
/-- Rotation entry 2593 in the panel certificates modulo 73. -/
def e73_2593 : Entry := ⟨((-530,-250,-925),(125,1030,-350),(-950,275,470)),4,0,35⟩
/-- Rotation entry 2594 in the panel certificates modulo 73. -/
def e73_2594 : Entry := ⟨((370,-1030,35),(-205,-110,-1070),(-1010,-355,230)),4,0,43⟩
/-- Rotation entry 2595 in the panel certificates modulo 73. -/
def e73_2595 : Entry := ⟨((-910,-605,70),(-595,910,130),(-130,70,-1085)),4,0,45⟩
/-- Rotation entry 2596 in the panel certificates modulo 73. -/
def e73_2596 : Entry := ⟨((-605,-910,-70),(70,-130,1085),(910,-595,-130)),4,0,56⟩
/-- Rotation entry 2597 in the panel certificates modulo 73. -/
def e73_2597 : Entry := ⟨((-845,-190,-670),(-590,755,530),(370,770,-685)),4,0,67⟩
/-- Rotation entry 2598 in the panel certificates modulo 73. -/
def e73_2598 : Entry := ⟨((755,-590,-530),(-190,-845,670),(-770,-370,-685)),4,0,69⟩
/-- Rotation entry 2599 in the panel certificates modulo 73. -/
def e73_2599 : Entry := ⟨((177,-1080,36),(540,120,945),(-936,-135,552)),0,2,22⟩
/-- Rotation entry 2600 in the panel certificates modulo 73. -/
def e73_2600 : Entry := ⟨((-873,-180,636),(660,-180,855),(36,-1065,-252)),0,2,54⟩
/-- Rotation entry 2601 in the panel certificates modulo 73. -/
def e73_2601 : Entry := ⟨((552,-36,-945),(-936,-177,-540),(135,-1080,120)),0,4,71⟩
/-- Rotation entry 2602 in the panel certificates modulo 73. -/
def e73_2602 : Entry := ⟨((118,-574,-925),(749,718,-350),(790,-595,470)),4,4,22⟩
/-- Rotation entry 2603 in the panel certificates modulo 73. -/
def e73_2603 : Entry := ⟨((15,-180,-1080),(1080,180,-15),(-180,1065,-180)),0,0,7⟩
/-- Rotation entry 2604 in the panel certificates modulo 73. -/
def e73_2604 : Entry := ⟨((-790,595,-470),(-670,-230,835),(-355,-890,-530)),4,0,22⟩
/-- Rotation entry 2605 in the panel certificates modulo 73. -/
def e73_2605 : Entry := ⟨((-790,-470,595),(355,530,890),(-670,835,-230)),4,0,39⟩
/-- Rotation entry 2606 in the panel certificates modulo 73. -/
def e73_2606 : Entry := ⟨((-1085,-70,-130),(-130,910,595),(70,605,-910)),4,0,53⟩
/-- Rotation entry 2607 in the panel certificates modulo 73. -/
def e73_2607 : Entry := ⟨((-605,-910,-70),(910,-595,-130),(70,-130,1085)),4,0,56⟩
/-- Rotation entry 2608 in the panel certificates modulo 73. -/
def e73_2608 : Entry := ⟨((110,-1070,205),(355,230,1010),(-1030,-35,370)),4,0,64⟩
/-- Rotation entry 2609 in the panel certificates modulo 73. -/
def e73_2609 : Entry := ⟨((-576,-660,657),(432,495,876),(-825,720,0)),0,2,4⟩
/-- Rotation entry 2610 in the panel certificates modulo 73. -/
def e73_2610 : Entry := ⟨((420,-945,360),(1008,360,-231),(-81,-420,-1008)),0,2,19⟩
/-- Rotation entry 2611 in the panel certificates modulo 73. -/
def e73_2611 : Entry := ⟨((-783,180,-744),(120,1080,135),(-756,-15,792)),0,2,68⟩
/-- Rotation entry 2612 in the panel certificates modulo 73. -/
def e73_2612 : Entry := ⟨((177,-540,936),(-1080,-120,135),(36,-945,-552)),0,2,71⟩
/-- Rotation entry 2613 in the panel certificates modulo 73. -/
def e73_2613 : Entry := ⟨((0,0,-1095),(1092,-81,0),(-81,-1092,0)),0,4,4⟩
/-- Rotation entry 2614 in the panel certificates modulo 73. -/
def e73_2614 : Entry := ⟨((-15,-1080,-180),(504,153,-960),(-972,96,-495)),0,4,12⟩
/-- Rotation entry 2615 in the panel certificates modulo 73. -/
def e73_2615 : Entry := ⟨((792,-756,15),(135,120,-1080),(-744,-783,-180)),0,4,68⟩
/-- Rotation entry 2616 in the panel certificates modulo 73. -/
def e73_2616 : Entry := ⟨((-936,-177,-540),(-552,36,945),(-135,1080,-120)),0,4,71⟩
/-- Rotation entry 2617 in the panel certificates modulo 73. -/
def e73_2617 : Entry := ⟨((98,-914,595),(211,602,890),(1070,-35,-230)),4,4,19⟩
/-- Rotation entry 2618 in the panel certificates modulo 73. -/
def e73_2618 : Entry := ⟨((365,-730,730),(-146,730,803),(-1022,-365,146)),2,3,0⟩
/-- Rotation entry 2619 in the panel certificates modulo 73. -/
def e73_2619 : Entry := ⟨((-803,-146,-730),(146,1022,-365),(730,-365,-730)),2,4,0⟩
/-- Rotation entry 2620 in the panel certificates modulo 73. -/
def e73_2620 : Entry := ⟨((-670,-790,355),(-835,470,-530),(-230,595,890)),2,0,12⟩
/-- Rotation entry 2621 in the panel certificates modulo 73. -/
def e73_2621 : Entry := ⟨((-350,-125,-1030),(470,950,-275),(925,-530,-250)),2,0,19⟩
/-- Rotation entry 2622 in the panel certificates modulo 73. -/
def e73_2622 : Entry := ⟨((365,-730,730),(1030,310,-205),(70,-755,-790)),2,0,22⟩
/-- Rotation entry 2623 in the panel certificates modulo 73. -/
def e73_2623 : Entry := ⟨((-205,-1030,310),(730,-365,-730),(790,70,755)),2,0,23⟩
/-- Rotation entry 2624 in the panel certificates modulo 73. -/
def e73_2624 : Entry := ⟨((230,-670,835),(890,-355,-530),(-595,-790,-470)),2,0,24⟩
/-- Rotation entry 2625 in the panel certificates modulo 73. -/
def e73_2625 : Entry := ⟨((-530,250,-925),(950,275,-470),(125,-1030,-350)),2,0,28⟩
/-- Rotation entry 2626 in the panel certificates modulo 73. -/
def e73_2626 : Entry := ⟨((205,310,-1030),(-790,755,70),(-730,-730,-365)),2,0,33⟩
/-- Rotation entry 2627 in the panel certificates modulo 73. -/
def e73_2627 : Entry := ⟨((-125,-950,530),(1030,-275,-250),(350,470,925)),2,0,53⟩
/-- Rotation entry 2628 in the panel certificates modulo 73. -/
def e73_2628 : Entry := ⟨((-1085,130,-70),(70,910,605),(-130,-595,910)),2,0,54⟩
/-- Rotation entry 2629 in the panel certificates modulo 73. -/
def e73_2629 : Entry := ⟨((350,-850,595),(850,595,350),(-595,350,850)),2,0,67⟩
/-- Rotation entry 2630 in the panel certificates modulo 73. -/
def e73_2630 : Entry := ⟨((-530,-755,590),(-685,770,370),(-670,-190,-845)),2,0,68⟩
/-- Rotation entry 2631 in the panel certificates modulo 73. -/
def e73_2631 : Entry := ⟨((-530,-685,-670),(755,-770,190),(590,370,-845)),4,0,54⟩
/-- Rotation entry 2632 in the panel certificates modulo 73. -/
def e73_2632 : Entry := ⟨((-663,-540,-684),(540,420,-855),(684,-855,12)),0,2,35⟩
/-- Rotation entry 2633 in the panel certificates modulo 73. -/
def e73_2633 : Entry := ⟨((-369,-660,-792),(-792,720,-231),(660,495,-720)),0,2,56⟩
/-- Rotation entry 2634 in the panel certificates modulo 73. -/
def e73_2634 : Entry := ⟨((-552,-945,-36),(-936,540,177),(-135,120,-1080)),0,2,69⟩
/-- Rotation entry 2635 in the panel certificates modulo 73. -/
def e73_2635 : Entry := ⟨((420,-855,-540),(-360,420,-945),(945,540,-120)),0,0,30⟩
/-- Rotation entry 2636 in the panel certificates modulo 73. -/
def e73_2636 : Entry := ⟨((-945,-120,540),(-420,-540,-855),(360,-945,420)),0,0,36⟩
/-- Rotation entry 2637 in the panel certificates modulo 73. -/
def e73_2637 : Entry := ⟨((-495,-720,660),(-960,495,-180),(180,660,855)),0,0,44⟩
/-- Rotation entry 2638 in the panel certificates modulo 73. -/
def e73_2638 : Entry := ⟨((-135,-120,1080),(-1080,135,-120),(-120,-1080,-135)),0,0,68⟩
/-- Rotation entry 2639 in the panel certificates modulo 73. -/
def e73_2639 : Entry := ⟨((490,-605,770),(770,770,115),(605,-490,-770)),2,0,6⟩
/-- Rotation entry 2640 in the panel certificates modulo 73. -/
def e73_2640 : Entry := ⟨((230,-835,670),(-595,470,790),(890,530,355)),2,0,35⟩
/-- Rotation entry 2641 in the panel certificates modulo 73. -/
def e73_2641 : Entry := ⟨((-530,-950,125),(-250,275,1030),(925,-470,350)),2,0,45⟩
/-- Rotation entry 2642 in the panel certificates modulo 73. -/
def e73_2642 : Entry := ⟨((-910,-595,130),(-605,910,-70),(-70,-130,-1085)),2,0,58⟩
/-- Rotation entry 2643 in the panel certificates modulo 73. -/
def e73_2643 : Entry := ⟨((-360,-945,420),(-1008,420,81),(231,360,1008)),0,2,33⟩
/-- Rotation entry 2644 in the panel certificates modulo 73. -/
def e73_2644 : Entry := ⟨((-471,-540,-828),(-972,420,279),(180,855,-660)),0,2,48⟩
/-- Rotation entry 2645 in the panel certificates modulo 73. -/
def e73_2645 : Entry := ⟨((552,-945,36),(936,540,-177),(-135,-120,-1080)),0,2,72⟩
/-- Rotation entry 2646 in the panel certificates modulo 73. -/
def e73_2646 : Entry := ⟨((-845,-370,590),(-670,685,-530),(-190,-770,-755)),4,0,58⟩
/-- Rotation entry 2647 in the panel certificates modulo 73. -/
def e73_2647 : Entry := ⟨((-552,135,-936),(945,120,-540),(36,-1080,-177)),0,2,36⟩
/-- Rotation entry 2648 in the panel certificates modulo 73. -/
def e73_2648 : Entry := ⟨((-279,-828,660),(420,540,855),(972,-471,-180)),0,4,36⟩
/-- Rotation entry 2649 in the panel certificates modulo 73. -/
def e73_2649 : Entry := ⟨((-876,-657,0),(-432,576,-825),(-495,660,720)),0,4,48⟩
/-- Rotation entry 2650 in the panel certificates modulo 73. -/
def e73_2650 : Entry := ⟨((-350,-850,-595),(-34,637,-890),(-1037,266,230)),4,4,71⟩
/-- Rotation entry 2651 in the panel certificates modulo 73. -/
def e73_2651 : Entry := ⟨((-115,-770,-770),(-770,605,-490),(-770,-490,605)),4,0,16⟩
/-- Rotation entry 2652 in the panel certificates modulo 73. -/
def e73_2652 : Entry := ⟨((-470,-790,-595),(530,355,-890),(835,-670,230)),4,0,30⟩
/-- Rotation entry 2653 in the panel certificates modulo 73. -/
def e73_2653 : Entry := ⟨((-470,-925,350),(275,250,1030),(-950,530,125)),4,0,61⟩
/-- Rotation entry 2654 in the panel certificates modulo 73. -/
def e73_2654 : Entry := ⟨((-130,-1085,70),(910,-70,605),(-595,130,910)),4,0,63⟩
/-- Rotation entry 2655 in the panel certificates modulo 73. -/
def e73_2655 : Entry := ⟨((-540,120,945),(-849,432,-540),(-432,-999,-120)),0,4,19⟩
/-- Rotation entry 2656 in the panel certificates modulo 73. -/
def e73_2656 : Entry := ⟨((-279,-828,660),(972,-471,-180),(420,540,855)),0,4,36⟩
/-- Rotation entry 2657 in the panel certificates modulo 73. -/
def e73_2657 : Entry := ⟨((177,-936,540),(1080,135,-120),(-36,-552,-945)),0,4,69⟩
/-- Rotation entry 2658 in the panel certificates modulo 73. -/
def e73_2658 : Entry := ⟨((-936,-177,-540),(552,-36,-945),(-135,1080,-120)),0,4,71⟩
/-- Rotation entry 2659 in the panel certificates modulo 73. -/
def e73_2659 : Entry := ⟨((211,-898,590),(950,-125,-530),(-502,-614,-755)),4,4,55⟩
/-- Rotation entry 2660 in the panel certificates modulo 73. -/
def e73_2660 : Entry := ⟨((-1092,81,0),(81,1092,0),(0,0,1095)),0,4,4⟩
/-- Rotation entry 2661 in the panel certificates modulo 73. -/
def e73_2661 : Entry := ⟨((-275,-1030,-250),(-470,350,-925),(-950,125,530)),4,0,55⟩
/-- Rotation entry 2662 in the panel certificates modulo 73. -/
def e73_2662 : Entry := ⟨((-792,756,-15),(135,120,-1080),(-744,-783,-180)),0,4,68⟩
/-- Rotation entry 2663 in the panel certificates modulo 73. -/
def e73_2663 : Entry := ⟨((0,-1095,0),(-876,0,-657),(-657,0,876)),0,3,0⟩
/-- Rotation entry 2664 in the panel certificates modulo 73. -/
def e73_2664 : Entry := ⟨((-15,-1080,180),(-1080,-15,-180),(180,-180,-1065)),0,0,11⟩
/-- Rotation entry 2665 in the panel certificates modulo 73. -/
def e73_2665 : Entry := ⟨((-1080,-15,180),(-15,-1080,-180),(180,-180,1065)),0,0,12⟩
/-- Rotation entry 2666 in the panel certificates modulo 73. -/
def e73_2666 : Entry := ⟨((660,-720,495),(855,660,-180),(180,-495,-960)),0,0,62⟩
/-- Rotation entry 2667 in the panel certificates modulo 73. -/
def e73_2667 : Entry := ⟨((180,-660,855),(495,-720,-660),(960,495,180)),0,0,66⟩
/-- Rotation entry 2668 in the panel certificates modulo 73. -/
def e73_2668 : Entry := ⟨((120,-1080,-135),(-1080,-135,120),(135,-120,1080)),0,0,69⟩
/-- Rotation entry 2669 in the panel certificates modulo 73. -/
def e73_2669 : Entry := ⟨((-120,135,1080),(135,1080,-120),(1080,-120,135)),0,0,74⟩
/-- Rotation entry 2670 in the panel certificates modulo 73. -/
def e73_2670 : Entry := ⟨((-490,770,605),(-770,115,-770),(-605,-770,490)),1,0,7⟩
/-- Rotation entry 2671 in the panel certificates modulo 73. -/
def e73_2671 : Entry := ⟨((835,-530,-470),(670,355,790),(-230,-890,595)),1,0,8⟩
/-- Rotation entry 2672 in the panel certificates modulo 73. -/
def e73_2672 : Entry := ⟨((730,-755,310),(730,790,205),(-365,70,1030)),1,0,17⟩
/-- Rotation entry 2673 in the panel certificates modulo 73. -/
def e73_2673 : Entry := ⟨((-925,-250,530),(470,275,950),(350,-1030,125)),1,0,21⟩
/-- Rotation entry 2674 in the panel certificates modulo 73. -/
def e73_2674 : Entry := ⟨((310,205,1030),(730,730,-365),(755,-790,-70)),1,0,28⟩
/-- Rotation entry 2675 in the panel certificates modulo 73. -/
def e73_2675 : Entry := ⟨((-205,-1030,-310),(790,70,-755),(730,-365,730)),1,0,37⟩
/-- Rotation entry 2676 in the panel certificates modulo 73. -/
def e73_2676 : Entry := ⟨((530,125,950),(250,1030,-275),(-925,350,470)),1,0,49⟩
/-- Rotation entry 2677 in the panel certificates modulo 73. -/
def e73_2677 : Entry := ⟨((845,-370,590),(-190,770,755),(-670,-685,530)),1,0,59⟩
/-- Rotation entry 2678 in the panel certificates modulo 73. -/
def e73_2678 : Entry := ⟨((-670,-355,790),(-835,530,-470),(230,890,595)),2,0,7⟩
/-- Rotation entry 2679 in the panel certificates modulo 73. -/
def e73_2679 : Entry := ⟨((-770,115,770),(-490,770,-605),(-605,-770,-490)),2,0,8⟩
/-- Rotation entry 2680 in the panel certificates modulo 73. -/
def e73_2680 : Entry := ⟨((530,470,835),(890,-595,-230),(-355,-790,670)),2,0,16⟩
/-- Rotation entry 2681 in the panel certificates modulo 73. -/
def e73_2681 : Entry := ⟨((-730,-205,790),(-730,-310,-755),(-365,1030,-70)),2,0,17⟩
/-- Rotation entry 2682 in the panel certificates modulo 73. -/
def e73_2682 : Entry := ⟨((-470,-950,275),(925,-530,-250),(-350,-125,-1030)),2,0,19⟩
/-- Rotation entry 2683 in the panel certificates modulo 73. -/
def e73_2683 : Entry := ⟨((110,-355,1030),(1070,230,-35),(-205,1010,370)),2,0,21⟩
/-- Rotation entry 2684 in the panel certificates modulo 73. -/
def e73_2684 : Entry := ⟨((-730,365,730),(310,1030,-205),(755,-70,790)),2,0,29⟩
/-- Rotation entry 2685 in the panel certificates modulo 73. -/
def e73_2685 : Entry := ⟨((925,-470,350),(530,950,-125),(-250,275,1030)),2,0,45⟩
/-- Rotation entry 2686 in the panel certificates modulo 73. -/
def e73_2686 : Entry := ⟨((275,-250,1030),(950,530,-125),(470,-925,-350)),2,0,59⟩
/-- Rotation entry 2687 in the panel certificates modulo 73. -/
def e73_2687 : Entry := ⟨((-180,-15,1080),(-960,504,-153),(495,972,96)),0,5,16⟩
/-- Rotation entry 2688 in the panel certificates modulo 73. -/
def e73_2688 : Entry := ⟨((-1080,177,36),(-120,-540,-945),(-135,-936,552)),0,5,29⟩
/-- Rotation entry 2689 in the panel certificates modulo 73. -/
def e73_2689 : Entry := ⟨((-945,-420,-360),(-360,1008,-231),(-420,81,1008)),0,5,31⟩
/-- Rotation entry 2690 in the panel certificates modulo 73. -/
def e73_2690 : Entry := ⟨((945,-360,420),(360,-231,-1008),(-420,-1008,81)),0,5,35⟩
/-- Rotation entry 2691 in the panel certificates modulo 73. -/
def e73_2691 : Entry := ⟨((-120,-432,999),(540,849,432),(945,-540,-120)),0,5,37⟩
/-- Rotation entry 2692 in the panel certificates modulo 73. -/
def e73_2692 : Entry := ⟨((180,-660,-855),(1065,-36,252),(-180,-873,636)),0,5,49⟩
/-- Rotation entry 2693 in the panel certificates modulo 73. -/
def e73_2693 : Entry := ⟨((180,495,960),(-1080,96,153),(-15,-972,504)),0,5,55⟩
/-- Rotation entry 2694 in the panel certificates modulo 73. -/
def e73_2694 : Entry := ⟨((855,-180,660),(540,-471,-828),(-420,-972,279)),0,5,56⟩
/-- Rotation entry 2695 in the panel certificates modulo 73. -/
def e73_2695 : Entry := ⟨((-855,-180,660),(540,471,828),(420,-972,279)),0,5,61⟩
/-- Rotation entry 2696 in the panel certificates modulo 73. -/
def e73_2696 : Entry := ⟨((-120,-1080,135),(540,-177,-936),(945,-36,552)),0,5,72⟩
/-- Rotation entry 2697 in the panel certificates modulo 73. -/
def e73_2697 : Entry := ⟨((530,-250,925),(685,838,-166),(-670,659,562)),2,5,28⟩
/-- Rotation entry 2698 in the panel certificates modulo 73. -/
def e73_2698 : Entry := ⟨((180,-855,660),(-960,180,495),(495,660,720)),0,0,45⟩
/-- Rotation entry 2699 in the panel certificates modulo 73. -/
def e73_2699 : Entry := ⟨((-1030,35,370),(110,1070,205),(355,-230,1010)),2,0,48⟩
/-- Rotation entry 2700 in the panel certificates modulo 73. -/
def e73_2700 : Entry := ⟨((-845,-590,-370),(-190,755,-770),(670,-530,-685)),2,0,55⟩
/-- Rotation entry 2701 in the panel certificates modulo 73. -/
def e73_2701 : Entry := ⟨((-685,-370,-770),(530,590,-755),(670,-845,-190)),2,0,74⟩
/-- Rotation entry 2702 in the panel certificates modulo 73. -/
def e73_2702 : Entry := ⟨((-1065,-180,-180),(252,-636,-855),(36,-873,660)),0,4,16⟩
/-- Rotation entry 2703 in the panel certificates modulo 73. -/
def e73_2703 : Entry := ⟨((-471,-972,180),(-828,279,-660),(540,-420,-855)),0,4,28⟩
/-- Rotation entry 2704 in the panel certificates modulo 73. -/
def e73_2704 : Entry := ⟨((657,-876,0),(576,432,825),(660,495,-720)),0,4,56⟩
/-- Rotation entry 2705 in the panel certificates modulo 73. -/
def e73_2705 : Entry := ⟨((-205,-310,1030),(730,730,365),(-790,755,70)),2,0,33⟩
/-- Rotation entry 2706 in the panel certificates modulo 73. -/
def e73_2706 : Entry := ⟨((730,-365,730),(-803,-146,730),(-146,-1022,-365)),1,4,0⟩
/-- Rotation entry 2707 in the panel certificates modulo 73. -/
def e73_2707 : Entry := ⟨((730,-803,146),(-365,-146,1022),(-730,-730,-365)),2,5,0⟩
/-- Rotation entry 2708 in the panel certificates modulo 73. -/
def e73_2708 : Entry := ⟨((-250,-1030,-275),(925,-350,470),(-530,-125,950)),2,0,66⟩
/-- Rotation entry 2709 in the panel certificates modulo 73. -/
def e73_2709 : Entry := ⟨((-595,350,850),(850,595,350),(350,-850,595)),2,0,67⟩
/-- Rotation entry 2710 in the panel certificates modulo 73. -/
def e73_2710 : Entry := ⟨((-660,-495,720),(-657,876,0),(-576,-432,-825)),0,4,56⟩
/-- Rotation entry 2711 in the panel certificates modulo 73. -/
def e73_2711 : Entry := ⟨((-790,-470,-595),(355,530,-890),(670,-835,-230)),3,0,21⟩
/-- Rotation entry 2712 in the panel certificates modulo 73. -/
def e73_2712 : Entry := ⟨((35,-230,1070),(-1030,355,110),(-370,-1010,-205)),3,0,28⟩
/-- Rotation entry 2713 in the panel certificates modulo 73. -/
def e73_2713 : Entry := ⟨((310,-205,1030),(730,-730,-365),(-755,-790,70)),3,0,35⟩
/-- Rotation entry 2714 in the panel certificates modulo 73. -/
def e73_2714 : Entry := ⟨((-1070,-205,-110),(35,370,-1030),(230,-1010,-355)),3,0,55⟩
/-- Rotation entry 2715 in the panel certificates modulo 73. -/
def e73_2715 : Entry := ⟨((250,-530,925),(275,950,470),(-1030,125,350)),1,0,33⟩
/-- Rotation entry 2716 in the panel certificates modulo 73. -/
def e73_2716 : Entry := ⟨((-1030,275,-250),(350,470,-925),(-125,-950,-530)),1,0,47⟩
/-- Rotation entry 2717 in the panel certificates modulo 73. -/
def e73_2717 : Entry := ⟨((670,-845,190),(530,590,755),(-685,-370,770)),1,0,67⟩
/-- Rotation entry 2718 in the panel certificates modulo 73. -/
def e73_2718 : Entry := ⟨((-850,-595,350),(595,-350,850),(-350,850,595)),1,0,74⟩
/-- Rotation entry 2719 in the panel certificates modulo 73. -/
def e73_2719 : Entry := ⟨((-1030,-35,-370),(110,-1070,-205),(-355,-230,1010)),3,0,45⟩
/-- Rotation entry 2720 in the panel certificates modulo 73. -/
def e73_2720 : Entry := ⟨((190,-670,-845),(-755,530,-590),(-770,-685,370)),3,0,67⟩
/-- Rotation entry 2721 in the panel certificates modulo 73. -/
def e73_2721 : Entry := ⟨((-350,-595,850),(595,-850,-350),(850,350,595)),3,0,72⟩
/-- Rotation entry 2722 in the panel certificates modulo 73. -/
def e73_2722 : Entry := ⟨((590,-755,530),(-370,-770,-685),(-845,-190,670)),3,0,74⟩
/-- Rotation entry 2723 in the panel certificates modulo 73. -/
def e73_2723 : Entry := ⟨((-903,504,360),(504,228,945),(-360,-945,420)),0,4,33⟩
/-- Rotation entry 2724 in the panel certificates modulo 73. -/
def e73_2724 : Entry := ⟨((-504,-903,360),(228,-504,-945),(-945,360,-420)),0,4,35⟩
/-- Rotation entry 2725 in the panel certificates modulo 73. -/
def e73_2725 : Entry := ⟨((441,-288,960),(960,-180,-495),(-288,-1041,-180)),0,4,45⟩
/-- Rotation entry 2726 in the panel certificates modulo 73. -/
def e73_2726 : Entry := ⟨((-231,-792,720),(-720,660,495),(792,369,660)),0,4,47⟩
/-- Rotation entry 2727 in the panel certificates modulo 73. -/
def e73_2727 : Entry := ⟨((792,-231,720),(369,-792,-660),(-660,-720,495)),0,4,55⟩
/-- Rotation entry 2728 in the panel certificates modulo 73. -/
def e73_2728 : Entry := ⟨((-180,-960,-495),(288,441,-960),(-1041,288,-180)),0,4,61⟩
/-- Rotation entry 2729 in the panel certificates modulo 73. -/
def e73_2729 : Entry := ⟨((-730,-730,365),(-146,-365,-1022),(-803,730,-146)),1,3,0⟩
/-- Rotation entry 2730 in the panel certificates modulo 73. -/
def e73_2730 : Entry := ⟨((-650,-650,595),(-845,250,-650),(-250,845,650)),1,0,6⟩
/-- Rotation entry 2731 in the panel certificates modulo 73. -/
def e73_2731 : Entry := ⟨((-228,504,945),(-945,360,-420),(-504,-903,360)),0,4,35⟩
/-- Rotation entry 2732 in the panel certificates modulo 73. -/
def e73_2732 : Entry := ⟨((-744,-783,180),(-792,756,15),(-135,-120,-1080)),0,4,72⟩
/-- Rotation entry 2733 in the panel certificates modulo 73. -/
def e73_2733 : Entry := ⟨((70,-1085,130),(1091,62,-70),(-62,-134,-1085)),1,4,55⟩
/-- Rotation entry 2734 in the panel certificates modulo 73. -/
def e73_2734 : Entry := ⟨((-1022,146,-365),(365,730,-730),(146,-803,-730)),3,4,0⟩
/-- Rotation entry 2735 in the panel certificates modulo 73. -/
def e73_2735 : Entry := ⟨((-35,-230,-1070),(-370,1010,-205),(-1030,-355,110)),1,0,35⟩
/-- Rotation entry 2736 in the panel certificates modulo 73. -/
def e73_2736 : Entry := ⟨((-180,-960,-495),(-1041,288,-180),(288,441,-960)),0,4,61⟩
/-- Rotation entry 2737 in the panel certificates modulo 73. -/
def e73_2737 : Entry := ⟨((-365,-730,730),(146,-803,-730),(-1022,146,-365)),3,4,0⟩
/-- Rotation entry 2738 in the panel certificates modulo 73. -/
def e73_2738 : Entry := ⟨((420,-855,540),(-945,-540,-120),(-360,420,945)),0,0,32⟩
/-- Rotation entry 2739 in the panel certificates modulo 73. -/
def e73_2739 : Entry := ⟨((-540,-420,855),(-120,-945,-540),(945,-360,420)),0,0,35⟩
/-- Rotation entry 2740 in the panel certificates modulo 73. -/
def e73_2740 : Entry := ⟨((180,-495,960),(-660,720,495),(855,660,180)),0,0,60⟩
/-- Rotation entry 2741 in the panel certificates modulo 73. -/
def e73_2741 : Entry := ⟨((355,-790,670),(530,-470,-835),(890,595,230)),3,0,13⟩
/-- Rotation entry 2742 in the panel certificates modulo 73. -/
def e73_2742 : Entry := ⟨((650,250,845),(650,-845,-250),(-595,-650,650)),3,0,14⟩
/-- Rotation entry 2743 in the panel certificates modulo 73. -/
def e73_2743 : Entry := ⟨((730,-205,790),(-365,-1030,70),(730,-310,-755)),3,0,17⟩
/-- Rotation entry 2744 in the panel certificates modulo 73. -/
def e73_2744 : Entry := ⟨((950,-275,470),(-125,-1030,-350),(-530,-250,925)),3,0,25⟩
/-- Rotation entry 2745 in the panel certificates modulo 73. -/
def e73_2745 : Entry := ⟨((-355,1030,110),(-230,35,-1070),(1010,370,-205)),3,0,33⟩
/-- Rotation entry 2746 in the panel certificates modulo 73. -/
def e73_2746 : Entry := ⟨((-230,1010,355),(1070,205,110),(-35,-370,1030)),3,0,55⟩
/-- Rotation entry 2747 in the panel certificates modulo 73. -/
def e73_2747 : Entry := ⟨((-130,70,1085),(595,-910,130),(910,605,70)),3,0,64⟩
/-- Rotation entry 2748 in the panel certificates modulo 73. -/
def e73_2748 : Entry := ⟨((190,845,670),(-770,-370,685),(-755,590,-530)),3,0,73⟩
/-- Rotation entry 2749 in the panel certificates modulo 73. -/
def e73_2749 : Entry := ⟨((-432,495,876),(-825,-720,0),(-576,660,-657)),0,3,1⟩
/-- Rotation entry 2750 in the panel certificates modulo 73. -/
def e73_2750 : Entry := ⟨((1071,0,-228),(0,-1095,0),(228,0,1071)),0,3,2⟩
/-- Rotation entry 2751 in the panel certificates modulo 73. -/
def e73_2751 : Entry := ⟨((-828,660,279),(-540,-855,420),(471,180,972)),0,3,24⟩
/-- Rotation entry 2752 in the panel certificates modulo 73. -/
def e73_2752 : Entry := ⟨((-231,360,1008),(-360,945,-420),(-1008,-420,-81)),0,3,36⟩
/-- Rotation entry 2753 in the panel certificates modulo 73. -/
def e73_2753 : Entry := ⟨((504,360,903),(-228,-945,504),(945,-420,-360)),0,3,38⟩
/-- Rotation entry 2754 in the panel certificates modulo 73. -/
def e73_2754 : Entry := ⟨((-441,960,288),(-960,-495,180),(-288,180,-1041)),0,3,49⟩
/-- Rotation entry 2755 in the panel certificates modulo 73. -/
def e73_2755 : Entry := ⟨((660,720,495),(576,-825,432),(-657,0,876)),0,3,57⟩
/-- Rotation entry 2756 in the panel certificates modulo 73. -/
def e73_2756 : Entry := ⟨((228,1071,0),(1071,-228,0),(0,0,1095)),0,4,1⟩
/-- Rotation entry 2757 in the panel certificates modulo 73. -/
def e73_2757 : Entry := ⟨((540,855,420),(684,-12,-855),(-663,684,-540)),0,4,38⟩
/-- Rotation entry 2758 in the panel certificates modulo 73. -/
def e73_2758 : Entry := ⟨((960,495,-180),(504,-972,15),(153,96,1080)),0,4,49⟩
/-- Rotation entry 2759 in the panel certificates modulo 73. -/
def e73_2759 : Entry := ⟨((369,-792,660),(-792,231,720),(660,720,495)),0,4,57⟩
/-- Rotation entry 2760 in the panel certificates modulo 73. -/
def e73_2760 : Entry := ⟨((-495,-432,876),(-660,-576,-657),(-720,825,0)),0,6,1⟩
/-- Rotation entry 2761 in the panel certificates modulo 73. -/
def e73_2761 : Entry := ⟨((495,876,432),(-660,657,-576),(720,0,-825)),0,6,2⟩
/-- Rotation entry 2762 in the panel certificates modulo 73. -/
def e73_2762 : Entry := ⟨((360,1008,231),(420,81,-1008),(-945,420,-360)),0,6,24⟩
/-- Rotation entry 2763 in the panel certificates modulo 73. -/
def e73_2763 : Entry := ⟨((-540,-663,684),(-855,684,-12),(420,540,855)),0,6,36⟩
/-- Rotation entry 2764 in the panel certificates modulo 73. -/
def e73_2764 : Entry := ⟨((-135,936,552),(-1080,-177,36),(-120,540,-945)),0,6,38⟩
/-- Rotation entry 2765 in the panel certificates modulo 73. -/
def e73_2765 : Entry := ⟨((-180,-495,960),(-15,-972,-504),(1080,-96,153)),0,6,57⟩
/-- Rotation entry 2766 in the panel certificates modulo 73. -/
def e73_2766 : Entry := ⟨((1078,146,-125),(-179,1022,-350),(70,365,1030)),3,4,2⟩
/-- Rotation entry 2767 in the panel certificates modulo 73. -/
def e73_2767 : Entry := ⟨((1037,334,110),(166,-163,-1070),(-310,1030,-205)),3,4,24⟩
/-- Rotation entry 2768 in the panel certificates modulo 73. -/
def e73_2768 : Entry := ⟨((-365,1022,-146),(-730,-365,-730),(730,146,-803)),3,6,0⟩
/-- Rotation entry 2769 in the panel certificates modulo 73. -/
def e73_2769 : Entry := ⟨((-720,825,0),(0,0,-1095),(825,720,0)),0,0,1⟩
/-- Rotation entry 2770 in the panel certificates modulo 73. -/
def e73_2770 : Entry := ⟨((-120,-540,945),(-945,-420,-360),(540,-855,-420)),0,0,31⟩
/-- Rotation entry 2771 in the panel certificates modulo 73. -/
def e73_2771 : Entry := ⟨((-180,660,855),(960,495,-180),(-495,720,-660)),0,0,49⟩
/-- Rotation entry 2772 in the panel certificates modulo 73. -/
def e73_2772 : Entry := ⟨((180,495,960),(660,720,-495),(855,-660,180)),0,0,55⟩
/-- Rotation entry 2773 in the panel certificates modulo 73. -/
def e73_2773 : Entry := ⟨((365,1030,-70),(730,-205,790),(-730,310,755)),3,0,17⟩
/-- Rotation entry 2774 in the panel certificates modulo 73. -/
def e73_2774 : Entry := ⟨((-310,1030,-205),(-730,-365,-730),(-755,-70,790)),3,0,24⟩
/-- Rotation entry 2775 in the panel certificates modulo 73. -/
def e73_2775 : Entry := ⟨((910,-130,595),(70,1085,130),(-605,-70,910)),3,0,60⟩
/-- Rotation entry 2776 in the panel certificates modulo 73. -/
def e73_2776 : Entry := ⟨((783,-120,756),(744,-135,-792),(-180,-1080,15)),0,3,13⟩
/-- Rotation entry 2777 in the panel certificates modulo 73. -/
def e73_2777 : Entry := ⟨((-540,-120,945),(177,-1080,-36),(936,135,552)),0,3,40⟩
/-- Rotation entry 2778 in the panel certificates modulo 73. -/
def e73_2778 : Entry := ⟨((660,495,720),(369,660,-792),(792,-720,-231)),0,3,59⟩
/-- Rotation entry 2779 in the panel certificates modulo 73. -/
def e73_2779 : Entry := ⟨((-135,120,1080),(-552,-945,36),(-936,540,-177)),0,3,73⟩
/-- Rotation entry 2780 in the panel certificates modulo 73. -/
def e73_2780 : Entry := ⟨((-576,-657,660),(-825,0,-720),(-432,876,495)),0,4,2⟩
/-- Rotation entry 2781 in the panel certificates modulo 73. -/
def e73_2781 : Entry := ⟨((180,-15,1080),(-783,-756,120),(-744,792,135)),0,4,13⟩
/-- Rotation entry 2782 in the panel certificates modulo 73. -/
def e73_2782 : Entry := ⟨((660,720,495),(-369,792,-660),(-792,231,720)),0,4,57⟩
/-- Rotation entry 2783 in the panel certificates modulo 73. -/
def e73_2783 : Entry := ⟨((180,1080,-15),(495,-96,-972),(960,-153,504)),0,6,13⟩
/-- Rotation entry 2784 in the panel certificates modulo 73. -/
def e73_2784 : Entry := ⟨((855,-540,420),(660,828,-279),(-180,471,972)),0,6,40⟩
/-- Rotation entry 2785 in the panel certificates modulo 73. -/
def e73_2785 : Entry := ⟨((420,972,279),(855,-180,-660),(-540,471,-828)),0,6,59⟩
/-- Rotation entry 2786 in the panel certificates modulo 73. -/
def e73_2786 : Entry := ⟨((-790,595,470),(-749,-718,-350),(118,-574,925)),3,4,40⟩
/-- Rotation entry 2787 in the panel certificates modulo 73. -/
def e73_2787 : Entry := ⟨((-540,-855,420),(-828,660,279),(471,180,972)),0,3,24⟩
/-- Rotation entry 2788 in the panel certificates modulo 73. -/
def e73_2788 : Entry := ⟨((36,1080,177),(552,135,-936),(-945,120,-540)),0,3,33⟩
/-- Rotation entry 2789 in the panel certificates modulo 73. -/
def e73_2789 : Entry := ⟨((231,720,792),(720,495,-660),(-792,660,-369)),0,3,50⟩
/-- Rotation entry 2790 in the panel certificates modulo 73. -/
def e73_2790 : Entry := ⟨((180,855,660),(-972,420,-279),(-471,-540,828)),0,3,65⟩
/-- Rotation entry 2791 in the panel certificates modulo 73. -/
def e73_2791 : Entry := ⟨((-495,960,180),(-96,153,-1080),(972,504,-15)),0,4,50⟩
/-- Rotation entry 2792 in the panel certificates modulo 73. -/
def e73_2792 : Entry := ⟨((495,-660,720),(432,-576,-825),(876,657,0)),0,4,65⟩
/-- Rotation entry 2793 in the panel certificates modulo 73. -/
def e73_2793 : Entry := ⟨((540,-663,684),(420,-540,-855),(855,684,-12)),0,6,33⟩
/-- Rotation entry 2794 in the panel certificates modulo 73. -/
def e73_2794 : Entry := ⟨((-855,180,660),(420,972,279),(540,-471,828)),0,6,59⟩
/-- Rotation entry 2795 in the panel certificates modulo 73. -/
def e73_2795 : Entry := ⟨((180,855,660),(180,636,-873),(1065,-252,36)),0,6,65⟩
/-- Rotation entry 2796 in the panel certificates modulo 73. -/
def e73_2796 : Entry := ⟨((-540,936,177),(-120,135,-1080),(945,552,-36)),0,6,67⟩
/-- Rotation entry 2797 in the panel certificates modulo 73. -/
def e73_2797 : Entry := ⟨((1010,370,-205),(146,-803,-730),(397,-646,790)),3,4,33⟩
/-- Rotation entry 2798 in the panel certificates modulo 73. -/
def e73_2798 : Entry := ⟨((605,910,-70),(-602,461,790),(686,-398,755)),3,4,59⟩
/-- Rotation entry 2799 in the panel certificates modulo 73. -/
def e73_2799 : Entry := ⟨((-730,803,146),(-730,-730,365),(365,146,1022)),1,6,0⟩
/-- Rotation entry 2800 in the panel certificates modulo 73. -/
def e73_2800 : Entry := ⟨((1080,180,-15),(15,-180,-1080),(180,-1065,180)),0,0,7⟩
/-- Rotation entry 2801 in the panel certificates modulo 73. -/
def e73_2801 : Entry := ⟨((70,-365,1030),(-755,730,310),(-790,-730,-205)),1,0,2⟩
/-- Rotation entry 2802 in the panel certificates modulo 73. -/
def e73_2802 : Entry := ⟨((650,-595,650),(845,650,-250),(-250,650,845)),1,0,9⟩
/-- Rotation entry 2803 in the panel certificates modulo 73. -/
def e73_2803 : Entry := ⟨((470,275,950),(-925,-250,530),(-350,1030,-125)),1,0,21⟩
/-- Rotation entry 2804 in the panel certificates modulo 73. -/
def e73_2804 : Entry := ⟨((595,-470,790),(230,-835,-670),(-890,-530,355)),1,0,25⟩
/-- Rotation entry 2805 in the panel certificates modulo 73. -/
def e73_2805 : Entry := ⟨((250,-530,925),(1030,-125,-350),(-275,-950,-470)),1,0,33⟩
/-- Rotation entry 2806 in the panel certificates modulo 73. -/
def e73_2806 : Entry := ⟨((-230,670,835),(595,790,-470),(-890,355,-530)),1,0,38⟩
/-- Rotation entry 2807 in the panel certificates modulo 73. -/
def e73_2807 : Entry := ⟨((1085,-130,-70),(70,910,-605),(130,595,910)),1,0,43⟩
/-- Rotation entry 2808 in the panel certificates modulo 73. -/
def e73_2808 : Entry := ⟨((350,-925,470),(-125,-530,-950),(-1030,-250,275)),1,0,54⟩
/-- Rotation entry 2809 in the panel certificates modulo 73. -/
def e73_2809 : Entry := ⟨((-190,755,770),(-670,530,-685),(845,590,-370)),1,0,57⟩
/-- Rotation entry 2810 in the panel certificates modulo 73. -/
def e73_2810 : Entry := ⟨((845,-370,590),(-670,-685,530),(-190,770,755)),1,0,59⟩
/-- Rotation entry 2811 in the panel certificates modulo 73. -/
def e73_2811 : Entry := ⟨((1070,-205,110),(35,-370,-1030),(-230,-1010,355)),1,0,60⟩
/-- Rotation entry 2812 in the panel certificates modulo 73. -/
def e73_2812 : Entry := ⟨((670,-845,190),(-530,-590,-755),(-685,-370,770)),1,0,67⟩
/-- Rotation entry 2813 in the panel certificates modulo 73. -/
def e73_2813 : Entry := ⟨((850,-350,595),(595,850,-350),(350,-595,-850)),1,0,69⟩
/-- Rotation entry 2814 in the panel certificates modulo 73. -/
def e73_2814 : Entry := ⟨((755,530,590),(190,670,-845),(770,-685,-370)),1,0,71⟩
/-- Rotation entry 2815 in the panel certificates modulo 73. -/
def e73_2815 : Entry := ⟨((1065,-180,180),(36,-660,-873),(-252,-855,636)),0,3,14⟩
/-- Rotation entry 2816 in the panel certificates modulo 73. -/
def e73_2816 : Entry := ⟨((-849,-540,432),(540,-945,-120),(432,120,999)),0,3,42⟩
/-- Rotation entry 2817 in the panel certificates modulo 73. -/
def e73_2817 : Entry := ⟨((-504,-15,972),(-960,180,-495),(-153,-1080,-96)),0,3,64⟩
/-- Rotation entry 2818 in the panel certificates modulo 73. -/
def e73_2818 : Entry := ⟨((756,15,792),(783,-180,-744),(120,1080,-135)),0,3,72⟩
/-- Rotation entry 2819 in the panel certificates modulo 73. -/
def e73_2819 : Entry := ⟨((120,540,945),(-540,855,-420),(945,420,-360)),0,0,29⟩
/-- Rotation entry 2820 in the panel certificates modulo 73. -/
def e73_2820 : Entry := ⟨((-355,-530,890),(-790,-470,-595),(-670,835,230)),3,0,21⟩
/-- Rotation entry 2821 in the panel certificates modulo 73. -/
def e73_2821 : Entry := ⟨((-250,925,530),(-1030,-350,125),(275,-470,950)),3,0,37⟩
/-- Rotation entry 2822 in the panel certificates modulo 73. -/
def e73_2822 : Entry := ⟨((-657,0,876),(-576,825,-432),(-660,-720,-495)),0,3,57⟩
/-- Rotation entry 2823 in the panel certificates modulo 73. -/
def e73_2823 : Entry := ⟨((660,495,720),(-657,876,0),(-576,-432,825)),0,4,59⟩
/-- Rotation entry 2824 in the panel certificates modulo 73. -/
def e73_2824 : Entry := ⟨((-36,-660,873),(252,-855,-636),(1065,180,180)),0,3,16⟩
/-- Rotation entry 2825 in the panel certificates modulo 73. -/
def e73_2825 : Entry := ⟨((540,945,-120),(-849,540,432),(432,-120,999)),0,3,21⟩
/-- Rotation entry 2826 in the panel certificates modulo 73. -/
def e73_2826 : Entry := ⟨((-1022,-146,365),(-365,730,-730),(146,803,730)),2,1,0⟩
/-- Rotation entry 2827 in the panel certificates modulo 73. -/
def e73_2827 : Entry := ⟨((730,-146,803),(730,-365,-730),(-365,-1022,146)),2,6,0⟩
/-- Rotation entry 2828 in the panel certificates modulo 73. -/
def e73_2828 : Entry := ⟨((790,-755,70),(730,730,-365),(205,310,1030)),1,0,27⟩
/-- Rotation entry 2829 in the panel certificates modulo 73. -/
def e73_2829 : Entry := ⟨((130,910,595),(-70,605,-910),(1085,-70,-130)),1,0,52⟩
/-- Rotation entry 2830 in the panel certificates modulo 73. -/
def e73_2830 : Entry := ⟨((845,-670,-190),(-590,-530,-755),(-370,-685,770)),1,0,73⟩
/-- Rotation entry 2831 in the panel certificates modulo 73. -/
def e73_2831 : Entry := ⟨((-96,972,495),(1080,15,180),(-153,-504,960)),0,1,11⟩
/-- Rotation entry 2832 in the panel certificates modulo 73. -/
def e73_2832 : Entry := ⟨((-180,-15,1080),(744,792,135),(-783,756,-120)),0,1,16⟩
/-- Rotation entry 2833 in the panel certificates modulo 73. -/
def e73_2833 : Entry := ⟨((-540,-945,120),(936,-552,-135),(177,36,1080)),0,1,21⟩
/-- Rotation entry 2834 in the panel certificates modulo 73. -/
def e73_2834 : Entry := ⟨((432,-849,540),(120,-540,-945),(999,432,-120)),0,1,24⟩
/-- Rotation entry 2835 in the panel certificates modulo 73. -/
def e73_2835 : Entry := ⟨((-945,540,120),(552,936,135),(36,-177,1080)),0,1,37⟩
/-- Rotation entry 2836 in the panel certificates modulo 73. -/
def e73_2836 : Entry := ⟨((-279,-972,420),(-828,471,540),(660,180,855)),0,1,50⟩
/-- Rotation entry 2837 in the panel certificates modulo 73. -/
def e73_2837 : Entry := ⟨((876,-657,0),(495,660,-720),(432,576,825)),0,1,64⟩
/-- Rotation entry 2838 in the panel certificates modulo 73. -/
def e73_2838 : Entry := ⟨((-960,-180,495),(288,-1041,180),(441,288,960)),0,1,65⟩
/-- Rotation entry 2839 in the panel certificates modulo 73. -/
def e73_2839 : Entry := ⟨((360,-903,504),(-945,-504,-228),(420,-360,-945)),0,6,21⟩
/-- Rotation entry 2840 in the panel certificates modulo 73. -/
def e73_2840 : Entry := ⟨((-420,-855,540),(540,-684,-663),(-855,-12,-684)),0,6,37⟩
/-- Rotation entry 2841 in the panel certificates modulo 73. -/
def e73_2841 : Entry := ⟨((825,-432,576),(720,495,-660),(0,-876,-657)),0,6,50⟩
/-- Rotation entry 2842 in the panel certificates modulo 73. -/
def e73_2842 : Entry := ⟨((670,790,355),(685,-758,394),(-530,19,958)),1,6,11⟩
/-- Rotation entry 2843 in the panel certificates modulo 73. -/
def e73_2843 : Entry := ⟨((-835,-586,398),(530,-925,-250),(470,2,989)),1,6,24⟩
/-- Rotation entry 2844 in the panel certificates modulo 73. -/
def e73_2844 : Entry := ⟨((-355,62,1034),(530,950,125),(-890,541,-338)),1,6,64⟩
/-- Rotation entry 2845 in the panel certificates modulo 73. -/
def e73_2845 : Entry := ⟨((205,790,730),(-310,755,-730),(-1030,-70,365)),1,0,4⟩
/-- Rotation entry 2846 in the panel certificates modulo 73. -/
def e73_2846 : Entry := ⟨((670,355,790),(835,-530,-470),(230,890,-595)),1,0,8⟩
/-- Rotation entry 2847 in the panel certificates modulo 73. -/
def e73_2847 : Entry := ⟨((650,-250,845),(-595,650,650),(650,845,-250)),1,0,16⟩
/-- Rotation entry 2848 in the panel certificates modulo 73. -/
def e73_2848 : Entry := ⟨((-355,890,530),(790,595,-470),(670,-230,835)),1,0,19⟩
/-- Rotation entry 2849 in the panel certificates modulo 73. -/
def e73_2849 : Entry := ⟨((36,-177,1080),(-552,-936,-135),(945,-540,-120)),0,1,37⟩
/-- Rotation entry 2850 in the panel certificates modulo 73. -/
def e73_2850 : Entry := ⟨((792,-369,660),(720,660,-495),(-231,792,720)),0,1,52⟩
/-- Rotation entry 2851 in the panel certificates modulo 73. -/
def e73_2851 : Entry := ⟨((1080,-135,-120),(-177,-936,-540),(36,-552,945)),0,1,72⟩
/-- Rotation entry 2852 in the panel certificates modulo 73. -/
def e73_2852 : Entry := ⟨((495,180,960),(960,-288,-441),(-180,-1041,288)),0,6,52⟩
/-- Rotation entry 2853 in the panel certificates modulo 73. -/
def e73_2853 : Entry := ⟨((-1065,-252,36),(180,-855,-660),(180,-636,873)),0,6,64⟩
/-- Rotation entry 2854 in the panel certificates modulo 73. -/
def e73_2854 : Entry := ⟨((70,946,547),(-605,490,-770),(-910,-253,554)),1,6,5⟩
/-- Rotation entry 2855 in the panel certificates modulo 73. -/
def e73_2855 : Entry := ⟨((-670,-190,845),(-230,1069,58),(835,142,694)),1,6,72⟩
/-- Rotation entry 2856 in the panel certificates modulo 73. -/
def e73_2856 : Entry := ⟨((540,-120,945),(420,-945,-360),(-855,-540,420)),0,0,41⟩
/-- Rotation entry 2857 in the panel certificates modulo 73. -/
def e73_2857 : Entry := ⟨((470,275,950),(-925,-250,530),(350,-1030,125)),1,0,21⟩
/-- Rotation entry 2858 in the panel certificates modulo 73. -/
def e73_2858 : Entry := ⟨((-790,-355,670),(-595,890,-230),(470,530,835)),2,0,9⟩
/-- Rotation entry 2859 in the panel certificates modulo 73. -/
def e73_2859 : Entry := ⟨((890,-595,-230),(355,790,-670),(530,470,835)),2,0,16⟩
/-- Rotation entry 2860 in the panel certificates modulo 73. -/
def e73_2860 : Entry := ⟨((925,-530,-250),(-470,-950,275),(350,125,1030)),2,0,19⟩
/-- Rotation entry 2861 in the panel certificates modulo 73. -/
def e73_2861 : Entry := ⟨((-275,-950,470),(1030,-125,350),(-250,530,925)),2,0,27⟩
/-- Rotation entry 2862 in the panel certificates modulo 73. -/
def e73_2862 : Entry := ⟨((835,670,230),(530,-355,-890),(470,-790,595)),2,0,37⟩
/-- Rotation entry 2863 in the panel certificates modulo 73. -/
def e73_2863 : Entry := ⟨((-350,925,470),(1030,250,275),(-125,-530,950)),2,0,43⟩
/-- Rotation entry 2864 in the panel certificates modulo 73. -/
def e73_2864 : Entry := ⟨((910,70,605),(-130,1085,70),(-595,-130,910)),2,0,49⟩
/-- Rotation entry 2865 in the panel certificates modulo 73. -/
def e73_2865 : Entry := ⟨((670,685,530),(-190,770,-755),(-845,370,590)),2,0,56⟩
/-- Rotation entry 2866 in the panel certificates modulo 73. -/
def e73_2866 : Entry := ⟨((275,-250,1030),(470,-925,-350),(950,530,-125)),2,0,59⟩
/-- Rotation entry 2867 in the panel certificates modulo 73. -/
def e73_2867 : Entry := ⟨((370,-845,590),(685,670,530),(770,-190,-755)),2,0,64⟩
/-- Rotation entry 2868 in the panel certificates modulo 73. -/
def e73_2868 : Entry := ⟨((130,70,1085),(595,910,-130),(910,-605,-70)),2,0,65⟩
/-- Rotation entry 2869 in the panel certificates modulo 73. -/
def e73_2869 : Entry := ⟨((0,0,1095),(-1071,-228,0),(228,-1071,0)),0,1,4⟩
/-- Rotation entry 2870 in the panel certificates modulo 73. -/
def e73_2870 : Entry := ⟨((180,-960,-495),(1041,288,-180),(288,-441,960)),0,1,56⟩
/-- Rotation entry 2871 in the panel certificates modulo 73. -/
def e73_2871 : Entry := ⟨((288,-1041,180),(960,180,-495),(-441,-288,-960)),0,1,65⟩
/-- Rotation entry 2872 in the panel certificates modulo 73. -/
def e73_2872 : Entry := ⟨((1080,-135,-120),(180,744,783),(-15,-792,756)),0,6,72⟩
/-- Rotation entry 2873 in the panel certificates modulo 73. -/
def e73_2873 : Entry := ⟨((-730,365,730),(365,1022,-146),(-730,146,-803)),2,6,0⟩
/-- Rotation entry 2874 in the panel certificates modulo 73. -/
def e73_2874 : Entry := ⟨((755,398,686),(-790,461,602),(-70,-910,605)),1,6,43⟩
/-- Rotation entry 2875 in the panel certificates modulo 73. -/
def e73_2875 : Entry := ⟨((-146,-803,730),(1022,146,365),(365,-730,-730)),1,1,0⟩
/-- Rotation entry 2876 in the panel certificates modulo 73. -/
def e73_2876 : Entry := ⟨((730,-365,730),(-365,-1022,-146),(-730,146,803)),1,5,0⟩
/-- Rotation entry 2877 in the panel certificates modulo 73. -/
def e73_2877 : Entry := ⟨((-945,540,120),(-540,-849,-432),(-120,-432,999)),0,5,37⟩
/-- Rotation entry 2878 in the panel certificates modulo 73. -/
def e73_2878 : Entry := ⟨((825,-576,432),(0,-657,-876),(720,660,-495)),0,5,52⟩
/-- Rotation entry 2879 in the panel certificates modulo 73. -/
def e73_2879 : Entry := ⟨((-540,177,936),(-945,36,-552),(120,1080,-135)),0,5,72⟩
/-- Rotation entry 2880 in the panel certificates modulo 73. -/
def e73_2880 : Entry := ⟨((205,-110,1070),(1010,-355,-230),(-370,-1030,-35)),2,0,51⟩
/-- Rotation entry 2881 in the panel certificates modulo 73. -/
def e73_2881 : Entry := ⟨((0,657,876),(825,-576,432),(-720,-660,495)),0,5,52⟩
/-- Rotation entry 2882 in the panel certificates modulo 73. -/
def e73_2882 : Entry := ⟨((-35,-1070,230),(-1030,110,355),(-370,-205,-1010)),2,0,31⟩
/-- Rotation entry 2883 in the panel certificates modulo 73. -/
def e73_2883 : Entry := ⟨((-275,-470,950),(-250,-925,-530),(-1030,350,-125)),2,0,32⟩
/-- Rotation entry 2884 in the panel certificates modulo 73. -/
def e73_2884 : Entry := ⟨((230,-835,670),(-890,-530,-355),(595,-470,-790)),2,0,35⟩
/-- Rotation entry 2885 in the panel certificates modulo 73. -/
def e73_2885 : Entry := ⟨((755,-790,70),(310,205,-1030),(-730,-730,-365)),2,0,34⟩
/-- Rotation entry 2886 in the panel certificates modulo 73. -/
def e73_2886 : Entry := ⟨((-530,355,890),(835,670,230),(-470,790,-595)),2,0,37⟩
/-- Rotation entry 2887 in the panel certificates modulo 73. -/
def e73_2887 : Entry := ⟨((540,-849,-432),(945,540,120),(120,-432,999)),0,5,32⟩
/-- Rotation entry 2888 in the panel certificates modulo 73. -/
def e73_2888 : Entry := ⟨((0,876,-657),(0,657,876),(-1095,0,0)),0,5,0⟩
/-- Rotation entry 2889 in the panel certificates modulo 73. -/
def e73_2889 : Entry := ⟨((180,960,-495),(855,180,660),(-660,495,720)),0,0,58⟩
/-- Rotation entry 2890 in the panel certificates modulo 73. -/
def e73_2890 : Entry := ⟨((790,730,-205),(-755,730,-310),(-70,365,1030)),2,0,3⟩
/-- Rotation entry 2891 in the panel certificates modulo 73. -/
def e73_2891 : Entry := ⟨((1070,110,205),(-35,1030,-370),(230,-355,-1010)),2,0,61⟩
/-- Rotation entry 2892 in the panel certificates modulo 73. -/
def e73_2892 : Entry := ⟨((1027,250,-286),(370,-845,590),(-86,-650,-877)),2,3,64⟩
/-- Rotation entry 2893 in the panel certificates modulo 73. -/
def e73_2893 : Entry := ⟨((-876,0,-657),(0,-1095,0),(657,0,-876)),0,3,0⟩
/-- Rotation entry 2894 in the panel certificates modulo 73. -/
def e73_2894 : Entry := ⟨((-803,146,-730),(-146,1022,365),(730,365,-730)),4,1,0⟩
/-- Rotation entry 2895 in the panel certificates modulo 73. -/
def e73_2895 : Entry := ⟨((-720,660,-495),(-495,180,960),(660,855,180)),0,0,53⟩
/-- Rotation entry 2896 in the panel certificates modulo 73. -/
def e73_2896 : Entry := ⟨((180,660,-855),(495,720,660),(-960,495,180)),0,0,63⟩
/-- Rotation entry 2897 in the panel certificates modulo 73. -/
def e73_2897 : Entry := ⟨((-960,180,-495),(180,-855,-660),(495,660,-720)),0,0,64⟩
/-- Rotation entry 2898 in the panel certificates modulo 73. -/
def e73_2898 : Entry := ⟨((-205,730,-790),(-1030,-365,-70),(-310,730,755)),3,0,3⟩
/-- Rotation entry 2899 in the panel certificates modulo 73. -/
def e73_2899 : Entry := ⟨((1070,-230,35),(-205,-1010,-370),(110,355,-1030)),3,0,20⟩
/-- Rotation entry 2900 in the panel certificates modulo 73. -/
def e73_2900 : Entry := ⟨((-370,-35,-1030),(1010,-230,-355),(205,1070,-110)),3,0,46⟩
/-- Rotation entry 2901 in the panel certificates modulo 73. -/
def e73_2901 : Entry := ⟨((-110,-205,-1070),(-355,-1010,230),(1030,-370,-35)),3,0,66⟩
/-- Rotation entry 2902 in the panel certificates modulo 73. -/
def e73_2902 : Entry := ⟨((855,540,-420),(-12,684,855),(684,-663,540)),0,1,41⟩
/-- Rotation entry 2903 in the panel certificates modulo 73. -/
def e73_2903 : Entry := ⟨((-495,-660,-720),(876,-657,0),(432,576,-825)),0,1,45⟩
/-- Rotation entry 2904 in the panel certificates modulo 73. -/
def e73_2904 : Entry := ⟨((-646,397,-790),(-370,-1010,-205),(803,-146,-730)),3,1,28⟩
/-- Rotation entry 2905 in the panel certificates modulo 73. -/
def e73_2905 : Entry := ⟨((595,-790,-470),(-718,-749,350),(-574,118,-925)),3,1,29⟩
/-- Rotation entry 2906 in the panel certificates modulo 73. -/
def e73_2906 : Entry := ⟨((190,770,-755),(845,370,590),(-670,685,530)),3,0,61⟩
/-- Rotation entry 2907 in the panel certificates modulo 73. -/
def e73_2907 : Entry := ⟨((130,-70,-1085),(-910,-605,-70),(595,-910,130)),3,0,64⟩
/-- Rotation entry 2908 in the panel certificates modulo 73. -/
def e73_2908 : Entry := ⟨((972,-495,96),(-15,180,1080),(504,960,-153)),0,2,7⟩
/-- Rotation entry 2909 in the panel certificates modulo 73. -/
def e73_2909 : Entry := ⟨((-540,855,-420),(828,660,279),(471,-180,-972)),0,2,29⟩
/-- Rotation entry 2910 in the panel certificates modulo 73. -/
def e73_2910 : Entry := ⟨((-365,730,-730),(-1022,-146,365),(-146,-803,-730)),2,1,0⟩
/-- Rotation entry 2911 in the panel certificates modulo 73. -/
def e73_2911 : Entry := ⟨((-720,0,-825),(-825,0,720),(0,-1095,0)),0,0,3⟩
/-- Rotation entry 2912 in the panel certificates modulo 73. -/
def e73_2912 : Entry := ⟨((-540,855,-420),(120,540,945),(-945,-420,360)),0,0,29⟩
/-- Rotation entry 2913 in the panel certificates modulo 73. -/
def e73_2913 : Entry := ⟨((1085,130,-70),(130,-595,910),(-70,910,605)),3,0,51⟩
/-- Rotation entry 2914 in the panel certificates modulo 73. -/
def e73_2914 : Entry := ⟨((-595,-350,-850),(-850,595,350),(350,850,-595)),3,0,70⟩
/-- Rotation entry 2915 in the panel certificates modulo 73. -/
def e73_2915 : Entry := ⟨((-205,-1010,-370),(1070,-230,35),(110,355,-1030)),3,0,20⟩
/-- Rotation entry 2916 in the panel certificates modulo 73. -/
def e73_2916 : Entry := ⟨((-890,-355,-530),(595,-790,-470),(230,670,-835)),3,0,29⟩
/-- Rotation entry 2917 in the panel certificates modulo 73. -/
def e73_2917 : Entry := ⟨((792,-369,-660),(720,660,495),(231,-792,720)),0,1,46⟩
/-- Rotation entry 2918 in the panel certificates modulo 73. -/
def e73_2918 : Entry := ⟨((-177,-936,-540),(1080,-135,-120),(-36,552,-945)),0,1,72⟩
/-- Rotation entry 2919 in the panel certificates modulo 73. -/
def e73_2919 : Entry := ⟨((-365,730,-730),(-146,-803,-730),(-1022,-146,365)),2,1,0⟩
/-- Rotation entry 2920 in the panel certificates modulo 73. -/
def e73_2920 : Entry := ⟨((-605,-490,-770),(-490,-605,770),(-770,770,115)),3,0,11⟩
/-- Rotation entry 2921 in the panel certificates modulo 73. -/
def e73_2921 : Entry := ⟨((-730,790,-205),(-730,-755,-310),(365,70,-1030)),3,0,18⟩
/-- Rotation entry 2922 in the panel certificates modulo 73. -/
def e73_2922 : Entry := ⟨((730,-730,-365),(310,-205,1030),(755,790,-70)),3,0,35⟩
/-- Rotation entry 2923 in the panel certificates modulo 73. -/
def e73_2923 : Entry := ⟨((595,-850,-350),(-350,-595,850),(-850,-350,-595)),3,0,72⟩
/-- Rotation entry 2924 in the panel certificates modulo 73. -/
def e73_2924 : Entry := ⟨((-15,-1080,-180),(-1080,-15,180),(-180,180,-1065)),0,0,12⟩
/-- Rotation entry 2925 in the panel certificates modulo 73. -/
def e73_2925 : Entry := ⟨((-120,-945,-540),(-540,-420,855),(-945,360,-420)),0,0,35⟩
/-- Rotation entry 2926 in the panel certificates modulo 73. -/
def e73_2926 : Entry := ⟨((365,730,-730),(70,755,790),(-1030,310,-205)),3,0,19⟩
/-- Rotation entry 2927 in the panel certificates modulo 73. -/
def e73_2927 : Entry := ⟨((355,530,-890),(-790,-470,-595),(-670,835,230)),3,0,21⟩
/-- Rotation entry 2928 in the panel certificates modulo 73. -/
def e73_2928 : Entry := ⟨((231,720,-792),(720,495,660),(792,-660,-369)),0,2,51⟩
/-- Rotation entry 2929 in the panel certificates modulo 73. -/
def e73_2929 : Entry := ⟨((286,-877,-590),(-250,-650,845),(1027,86,370)),3,1,7⟩
/-- Rotation entry 2930 in the panel certificates modulo 73. -/
def e73_2930 : Entry := ⟨((146,1022,-365),(803,146,730),(-730,365,730)),2,4,0⟩
/-- Rotation entry 2931 in the panel certificates modulo 73. -/
def e73_2931 : Entry := ⟨((-730,-146,-803),(365,-1022,-146),(730,365,-730)),4,5,0⟩
/-- Rotation entry 2932 in the panel certificates modulo 73. -/
def e73_2932 : Entry := ⟨((-180,-1080,15),(-180,15,-1080),(-1065,180,180)),0,0,13⟩
/-- Rotation entry 2933 in the panel certificates modulo 73. -/
def e73_2933 : Entry := ⟨((-540,945,-120),(420,360,945),(-855,-420,540)),0,0,20⟩
/-- Rotation entry 2934 in the panel certificates modulo 73. -/
def e73_2934 : Entry := ⟨((-540,-420,-855),(945,-360,-420),(-120,-945,540)),0,0,25⟩
/-- Rotation entry 2935 in the panel certificates modulo 73. -/
def e73_2935 : Entry := ⟨((-420,540,-855),(360,945,420),(-945,120,540)),0,0,27⟩
/-- Rotation entry 2936 in the panel certificates modulo 73. -/
def e73_2936 : Entry := ⟨((-365,-1030,70),(730,-205,790),(-730,310,755)),3,0,17⟩
/-- Rotation entry 2937 in the panel certificates modulo 73. -/
def e73_2937 : Entry := ⟨((-890,530,355),(595,470,790),(-230,-835,670)),3,0,34⟩
/-- Rotation entry 2938 in the panel certificates modulo 73. -/
def e73_2938 : Entry := ⟨((-685,-530,-670),(770,-755,-190),(-370,-590,845)),3,0,49⟩
/-- Rotation entry 2939 in the panel certificates modulo 73. -/
def e73_2939 : Entry := ⟨((-845,590,370),(670,530,685),(190,755,-770)),3,0,62⟩
/-- Rotation entry 2940 in the panel certificates modulo 73. -/
def e73_2940 : Entry := ⟨((-355,-1010,230),(-110,-205,-1070),(-1030,370,35)),3,0,66⟩
/-- Rotation entry 2941 in the panel certificates modulo 73. -/
def e73_2941 : Entry := ⟨((-825,0,720),(432,876,495),(-576,657,-660)),0,1,3⟩
/-- Rotation entry 2942 in the panel certificates modulo 73. -/
def e73_2942 : Entry := ⟨((-756,-783,120),(792,-744,135),(15,-180,-1080)),0,1,7⟩
/-- Rotation entry 2943 in the panel certificates modulo 73. -/
def e73_2943 : Entry := ⟨((-180,-1065,180),(-636,252,855),(-873,36,-660)),0,1,10⟩
/-- Rotation entry 2944 in the panel certificates modulo 73. -/
def e73_2944 : Entry := ⟨((-783,756,-120),(744,792,135),(-180,-15,1080)),0,1,16⟩
/-- Rotation entry 2945 in the panel certificates modulo 73. -/
def e73_2945 : Entry := ⟨((-660,-855,-180),(873,-636,-180),(-36,252,-1065)),0,1,53⟩
/-- Rotation entry 2946 in the panel certificates modulo 73. -/
def e73_2946 : Entry := ⟨((-960,495,180),(153,-96,1080),(-504,-972,-15)),0,1,63⟩
/-- Rotation entry 2947 in the panel certificates modulo 73. -/
def e73_2947 : Entry := ⟨((-792,-756,-15),(-135,120,1080),(-744,783,-180)),0,1,73⟩
/-- Rotation entry 2948 in the panel certificates modulo 73. -/
def e73_2948 : Entry := ⟨((-495,-432,-876),(720,-825,0),(660,576,-657)),0,5,1⟩
/-- Rotation entry 2949 in the panel certificates modulo 73. -/
def e73_2949 : Entry := ⟨((-1080,180,15),(120,783,-756),(135,744,792)),0,5,9⟩
/-- Rotation entry 2950 in the panel certificates modulo 73. -/
def e73_2950 : Entry := ⟨((-180,-495,-960),(15,972,-504),(-1080,96,153)),0,5,55⟩
/-- Rotation entry 2951 in the panel certificates modulo 73. -/
def e73_2951 : Entry := ⟨((-660,-369,-792),(720,-792,-231),(-495,-660,720)),0,5,64⟩
/-- Rotation entry 2952 in the panel certificates modulo 73. -/
def e73_2952 : Entry := ⟨((125,-350,-1030),(146,-1022,365),(-1078,-179,-70)),3,1,31⟩
/-- Rotation entry 2953 in the panel certificates modulo 73. -/
def e73_2953 : Entry := ⟨((-730,365,-730),(146,1022,365),(-803,-146,730)),1,4,0⟩
/-- Rotation entry 2954 in the panel certificates modulo 73. -/
def e73_2954 : Entry := ⟨((-670,230,-835),(790,595,-470),(355,-890,-530)),1,0,19⟩
/-- Rotation entry 2955 in the panel certificates modulo 73. -/
def e73_2955 : Entry := ⟨((-310,-205,-1030),(730,730,-365),(755,-790,-70)),1,0,28⟩
/-- Rotation entry 2956 in the panel certificates modulo 73. -/
def e73_2956 : Entry := ⟨((-355,110,-1030),(230,1070,35),(-1010,205,370)),1,0,32⟩
/-- Rotation entry 2957 in the panel certificates modulo 73. -/
def e73_2957 : Entry := ⟨((-530,-890,355),(470,-595,-790),(-835,230,-670)),1,0,36⟩
/-- Rotation entry 2958 in the panel certificates modulo 73. -/
def e73_2958 : Entry := ⟨((-590,-845,370),(755,-190,770),(-530,670,685)),1,0,46⟩
/-- Rotation entry 2959 in the panel certificates modulo 73. -/
def e73_2959 : Entry := ⟨((-370,-1030,35),(205,-110,-1070),(-1010,355,-230)),1,0,50⟩
/-- Rotation entry 2960 in the panel certificates modulo 73. -/
def e73_2960 : Entry := ⟨((-1010,-230,355),(-205,1070,110),(-370,35,-1030)),1,0,53⟩
/-- Rotation entry 2961 in the panel certificates modulo 73. -/
def e73_2961 : Entry := ⟨((-910,-595,-130),(-70,-130,1085),(605,-910,-70)),1,0,61⟩
/-- Rotation entry 2962 in the panel certificates modulo 73. -/
def e73_2962 : Entry := ⟨((70,-1030,-365),(790,-205,730),(-755,-310,730)),3,0,4⟩
/-- Rotation entry 2963 in the panel certificates modulo 73. -/
def e73_2963 : Entry := ⟨((-470,-790,595),(530,355,890),(-835,670,230)),3,0,32⟩
/-- Rotation entry 2964 in the panel certificates modulo 73. -/
def e73_2964 : Entry := ⟨((-1071,-228,0),(0,0,1095),(228,-1071,0)),0,1,4⟩
/-- Rotation entry 2965 in the panel certificates modulo 73. -/
def e73_2965 : Entry := ⟨((-684,663,540),(12,-684,855),(-855,-540,-420)),0,1,19⟩
/-- Rotation entry 2966 in the panel certificates modulo 73. -/
def e73_2966 : Entry := ⟨((-660,495,-720),(-576,432,825),(-657,-876,0)),0,1,61⟩
/-- Rotation entry 2967 in the panel certificates modulo 73. -/
def e73_2967 : Entry := ⟨((-177,-936,540),(1080,-135,120),(36,-552,-945)),0,1,68⟩
/-- Rotation entry 2968 in the panel certificates modulo 73. -/
def e73_2968 : Entry := ⟨((-756,-120,783),(15,1080,180),(-792,135,-744)),0,3,12⟩
/-- Rotation entry 2969 in the panel certificates modulo 73. -/
def e73_2969 : Entry := ⟨((-855,420,540),(12,-855,684),(-684,-540,-663)),0,3,39⟩
/-- Rotation entry 2970 in the panel certificates modulo 73. -/
def e73_2970 : Entry := ⟨((730,365,-730),(-803,146,-730),(146,-1022,-365)),4,1,0⟩
/-- Rotation entry 2971 in the panel certificates modulo 73. -/
def e73_2971 : Entry := ⟨((-540,945,120),(420,360,-945),(855,420,540)),0,0,42⟩
/-- Rotation entry 2972 in the panel certificates modulo 73. -/
def e73_2972 : Entry := ⟨((-180,960,-495),(-660,-495,-720),(-855,180,660)),0,0,59⟩
/-- Rotation entry 2973 in the panel certificates modulo 73. -/
def e73_2973 : Entry := ⟨((-250,845,650),(-650,-650,595),(845,-250,650)),1,0,6⟩
/-- Rotation entry 2974 in the panel certificates modulo 73. -/
def e73_2974 : Entry := ⟨((-595,650,650),(650,-250,845),(-650,-845,250)),1,0,16⟩
/-- Rotation entry 2975 in the panel certificates modulo 73. -/
def e73_2975 : Entry := ⟨((730,205,790),(365,-1030,-70),(-730,-310,755)),1,0,18⟩
/-- Rotation entry 2976 in the panel certificates modulo 73. -/
def e73_2976 : Entry := ⟨((730,730,-365),(-310,-205,-1030),(-755,790,70)),1,0,28⟩
/-- Rotation entry 2977 in the panel certificates modulo 73. -/
def e73_2977 : Entry := ⟨((275,950,470),(250,-530,925),(1030,-125,-350)),1,0,33⟩
/-- Rotation entry 2978 in the panel certificates modulo 73. -/
def e73_2978 : Entry := ⟨((-925,530,-250),(-350,-125,1030),(470,950,275)),1,0,41⟩
/-- Rotation entry 2979 in the panel certificates modulo 73. -/
def e73_2979 : Entry := ⟨((470,835,530),(790,-670,355),(-595,-230,890)),3,0,6⟩
/-- Rotation entry 2980 in the panel certificates modulo 73. -/
def e73_2980 : Entry := ⟨((-890,230,595),(-530,-835,-470),(355,-670,790)),3,0,16⟩
/-- Rotation entry 2981 in the panel certificates modulo 73. -/
def e73_2981 : Entry := ⟨((925,530,250),(470,-950,275),(-350,125,1030)),3,0,22⟩
/-- Rotation entry 2982 in the panel certificates modulo 73. -/
def e73_2982 : Entry := ⟨((-1030,355,110),(35,-230,1070),(370,1010,205)),3,0,28⟩
/-- Rotation entry 2983 in the panel certificates modulo 73. -/
def e73_2983 : Entry := ⟨((-205,370,1010),(-1070,35,-230),(-110,-1030,355)),3,0,41⟩
/-- Rotation entry 2984 in the panel certificates modulo 73. -/
def e73_2984 : Entry := ⟨((-250,1030,275),(925,350,-470),(530,-125,950)),3,0,63⟩
/-- Rotation entry 2985 in the panel certificates modulo 73. -/
def e73_2985 : Entry := ⟨((-205,730,790),(310,-730,755),(-1030,-365,70)),4,0,2⟩
/-- Rotation entry 2986 in the panel certificates modulo 73. -/
def e73_2986 : Entry := ⟨((115,770,770),(-770,-490,605),(770,-605,490)),4,0,16⟩
/-- Rotation entry 2987 in the panel certificates modulo 73. -/
def e73_2987 : Entry := ⟨((-730,730,-365),(755,790,70),(-310,205,1030)),4,0,25⟩
/-- Rotation entry 2988 in the panel certificates modulo 73. -/
def e73_2988 : Entry := ⟨((790,755,-70),(205,-310,-1030),(-730,730,-365)),4,0,26⟩
/-- Rotation entry 2989 in the panel certificates modulo 73. -/
def e73_2989 : Entry := ⟨((-595,-470,790),(890,-530,355),(230,835,670)),4,0,28⟩
/-- Rotation entry 2990 in the panel certificates modulo 73. -/
def e73_2990 : Entry := ⟨((-530,890,-355),(-470,-595,-790),(-835,-230,670)),4,0,33⟩
/-- Rotation entry 2991 in the panel certificates modulo 73. -/
def e73_2991 : Entry := ⟨((-1030,370,-35),(-355,-1010,-230),(-110,-205,1070)),4,0,49⟩
/-- Rotation entry 2992 in the panel certificates modulo 73. -/
def e73_2992 : Entry := ⟨((0,1095,0),(81,0,-1092),(-1092,0,-81)),0,2,2⟩
/-- Rotation entry 2993 in the panel certificates modulo 73. -/
def e73_2993 : Entry := ⟨((177,1080,36),(936,-135,-552),(540,-120,945)),0,2,41⟩
/-- Rotation entry 2994 in the panel certificates modulo 73. -/
def e73_2994 : Entry := ⟨((-180,855,660),(-471,540,-828),(972,420,-279)),0,2,64⟩
/-- Rotation entry 2995 in the panel certificates modulo 73. -/
def e73_2995 : Entry := ⟨((120,1080,135),(783,-180,744),(756,15,-792)),0,2,68⟩
/-- Rotation entry 2996 in the panel certificates modulo 73. -/
def e73_2996 : Entry := ⟨((-855,540,420),(180,-471,972),(660,828,279)),0,5,22⟩
/-- Rotation entry 2997 in the panel certificates modulo 73. -/
def e73_2997 : Entry := ⟨((540,663,684),(855,-684,-12),(420,540,-855)),0,5,26⟩
/-- Rotation entry 2998 in the panel certificates modulo 73. -/
def e73_2998 : Entry := ⟨((-945,-120,540),(-540,432,-849),(120,999,432)),0,5,36⟩
/-- Rotation entry 2999 in the panel certificates modulo 73. -/
def e73_2999 : Entry := ⟨((-855,660,180),(-420,-279,-972),(540,828,-471)),0,5,57⟩
/-- Rotation entry 3000 in the panel certificates modulo 73. -/
def e73_3000 : Entry := ⟨((495,720,660),(720,231,-792),(-660,792,-369)),0,5,63⟩
/-- Rotation entry 3001 in the panel certificates modulo 73. -/
def e73_3001 : Entry := ⟨((854,685,22),(605,-770,490),(-322,370,979)),4,2,10⟩
/-- Rotation entry 3002 in the panel certificates modulo 73. -/
def e73_3002 : Entry := ⟨((180,-1080,-15),(180,15,1080),(-1065,-180,180)),0,0,15⟩
/-- Rotation entry 3003 in the panel certificates modulo 73. -/
def e73_3003 : Entry := ⟨((-490,-770,-605),(770,115,-770),(605,-770,490)),4,0,10⟩
/-- Rotation entry 3004 in the panel certificates modulo 73. -/
def e73_3004 : Entry := ⟨((-365,-730,-730),(-70,790,-755),(1030,-205,-310)),4,0,21⟩
/-- Rotation entry 3005 in the panel certificates modulo 73. -/
def e73_3005 : Entry := ⟨((790,-595,470),(355,890,530),(-670,-230,835)),4,0,22⟩
/-- Rotation entry 3006 in the panel certificates modulo 73. -/
def e73_3006 : Entry := ⟨((275,-470,-950),(-1030,-350,-125),(250,-925,530)),4,0,23⟩
/-- Rotation entry 3007 in the panel certificates modulo 73. -/
def e73_3007 : Entry := ⟨((-1010,-370,-205),(-355,1030,-110),(230,-35,-1070)),4,0,27⟩
/-- Rotation entry 3008 in the panel certificates modulo 73. -/
def e73_3008 : Entry := ⟨((125,-350,1030),(-950,470,275),(-530,-925,-250)),4,0,29⟩
/-- Rotation entry 3009 in the panel certificates modulo 73. -/
def e73_3009 : Entry := ⟨((-470,-595,-790),(-530,890,-355),(835,230,-670)),4,0,33⟩
/-- Rotation entry 3010 in the panel certificates modulo 73. -/
def e73_3010 : Entry := ⟨((470,-950,-275),(-350,125,-1030),(925,530,-250)),4,0,40⟩
/-- Rotation entry 3011 in the panel certificates modulo 73. -/
def e73_3011 : Entry := ⟨((-1085,-130,-70),(-70,910,-605),(130,-595,-910)),4,0,50⟩
/-- Rotation entry 3012 in the panel certificates modulo 73. -/
def e73_3012 : Entry := ⟨((370,-685,770),(-590,530,755),(-845,-670,-190)),4,0,72⟩
/-- Rotation entry 3013 in the panel certificates modulo 73. -/
def e73_3013 : Entry := ⟨((-504,-960,153),(-15,180,1080),(-972,495,-96)),0,2,7⟩
/-- Rotation entry 3014 in the panel certificates modulo 73. -/
def e73_3014 : Entry := ⟨((153,-960,504),(-96,495,972),(-1080,-180,-15)),0,2,8⟩
/-- Rotation entry 3015 in the panel certificates modulo 73. -/
def e73_3015 : Entry := ⟨((441,-960,288),(-288,180,1041),(960,495,180)),0,2,66⟩
/-- Rotation entry 3016 in the panel certificates modulo 73. -/
def e73_3016 : Entry := ⟨((945,-420,360),(504,360,-903),(-228,-945,-504)),0,2,24⟩
/-- Rotation entry 3017 in the panel certificates modulo 73. -/
def e73_3017 : Entry := ⟨((-540,-945,-120),(-849,540,-432),(432,-120,-999)),0,2,39⟩
/-- Rotation entry 3018 in the panel certificates modulo 73. -/
def e73_3018 : Entry := ⟨((-828,-471,-540),(-279,972,-420),(660,-180,-855)),0,4,43⟩
/-- Rotation entry 3019 in the panel certificates modulo 73. -/
def e73_3019 : Entry := ⟨((828,-540,-471),(-279,420,-972),(-660,-855,-180)),0,2,53⟩
/-- Rotation entry 3020 in the panel certificates modulo 73. -/
def e73_3020 : Entry := ⟨((-146,-803,-730),(-365,730,-730),(1022,146,-365)),2,1,0⟩
/-- Rotation entry 3021 in the panel certificates modulo 73. -/
def e73_3021 : Entry := ⟨((-310,-730,-755),(1030,-365,-70),(-205,-730,790)),2,0,2⟩
/-- Rotation entry 3022 in the panel certificates modulo 73. -/
def e73_3022 : Entry := ⟨((-275,-950,470),(1030,-125,350),(250,-530,-925)),2,0,27⟩
/-- Rotation entry 3023 in the panel certificates modulo 73. -/
def e73_3023 : Entry := ⟨((-230,-1070,35),(1010,-205,370),(355,-110,-1030)),2,0,30⟩
/-- Rotation entry 3024 in the panel certificates modulo 73. -/
def e73_3024 : Entry := ⟨((-890,-530,-355),(230,-835,670),(-595,470,790)),2,0,35⟩
/-- Rotation entry 3025 in the panel certificates modulo 73. -/
def e73_3025 : Entry := ⟨((-1030,-205,310),(70,790,755),(-365,730,-730)),2,0,42⟩
/-- Rotation entry 3026 in the panel certificates modulo 73. -/
def e73_3026 : Entry := ⟨((-770,-755,-190),(-685,530,670),(370,-590,845)),2,0,44⟩
/-- Rotation entry 3027 in the panel certificates modulo 73. -/
def e73_3027 : Entry := ⟨((275,-1030,250),(470,350,925),(-950,-125,530)),2,0,60⟩
/-- Rotation entry 3028 in the panel certificates modulo 73. -/
def e73_3028 : Entry := ⟨((35,-1030,370),(-230,355,1010),(-1070,-110,-205)),2,0,61⟩
/-- Rotation entry 3029 in the panel certificates modulo 73. -/
def e73_3029 : Entry := ⟨((-370,205,-1010),(-35,1070,230),(-1030,-110,355)),4,0,24⟩
/-- Rotation entry 3030 in the panel certificates modulo 73. -/
def e73_3030 : Entry := ⟨((-205,-1010,370),(110,355,1030),(1070,-230,-35)),4,0,42⟩
/-- Rotation entry 3031 in the panel certificates modulo 73. -/
def e73_3031 : Entry := ⟨((370,-1030,35),(-1010,-355,230),(-205,-110,-1070)),4,0,43⟩
/-- Rotation entry 3032 in the panel certificates modulo 73. -/
def e73_3032 : Entry := ⟨((-925,-350,-470),(-530,125,950),(250,-1030,275)),4,0,44⟩
/-- Rotation entry 3033 in the panel certificates modulo 73. -/
def e73_3033 : Entry := ⟨((-350,-925,470),(-125,530,950),(-1030,250,-275)),4,0,51⟩
/-- Rotation entry 3034 in the panel certificates modulo 73. -/
def e73_3034 : Entry := ⟨((230,-1010,355),(35,370,1030),(-1070,-205,110)),4,0,57⟩
/-- Rotation entry 3035 in the panel certificates modulo 73. -/
def e73_3035 : Entry := ⟨((-1092,0,-81),(0,1095,0),(-81,0,1092)),0,2,2⟩
/-- Rotation entry 3036 in the panel certificates modulo 73. -/
def e73_3036 : Entry := ⟨((-180,180,-1065),(873,660,-36),(-636,855,252)),0,2,12⟩
/-- Rotation entry 3037 in the panel certificates modulo 73. -/
def e73_3037 : Entry := ⟨((-663,540,-684),(-540,420,855),(-684,-855,-12)),0,2,28⟩
/-- Rotation entry 3038 in the panel certificates modulo 73. -/
def e73_3038 : Entry := ⟨((288,-960,-441),(1041,180,288),(-180,-495,960)),0,2,57⟩
/-- Rotation entry 3039 in the panel certificates modulo 73. -/
def e73_3039 : Entry := ⟨((-495,-720,-660),(-432,825,-576),(-876,0,657)),0,2,63⟩
/-- Rotation entry 3040 in the panel certificates modulo 73. -/
def e73_3040 : Entry := ⟨((-471,540,-828),(-180,855,660),(-972,-420,279)),0,2,64⟩
/-- Rotation entry 3041 in the panel certificates modulo 73. -/
def e73_3041 : Entry := ⟨((-1080,120,135),(-36,-945,552),(-177,-540,-936)),0,2,67⟩
/-- Rotation entry 3042 in the panel certificates modulo 73. -/
def e73_3042 : Entry := ⟨((-1080,-120,135),(-36,945,552),(177,-540,936)),0,2,71⟩
/-- Rotation entry 3043 in the panel certificates modulo 73. -/
def e73_3043 : Entry := ⟨((-432,-495,876),(825,-720,0),(-576,-660,-657)),0,3,4⟩
/-- Rotation entry 3044 in the panel certificates modulo 73. -/
def e73_3044 : Entry := ⟨((180,180,-1065),(-873,660,-36),(-636,-855,-252)),0,3,5⟩
/-- Rotation entry 3045 in the panel certificates modulo 73. -/
def e73_3045 : Entry := ⟨((-540,-855,420),(-828,660,279),(-471,-180,-972)),0,3,24⟩
/-- Rotation entry 3046 in the panel certificates modulo 73. -/
def e73_3046 : Entry := ⟨((-873,-180,-636),(-36,1065,-252),(-660,180,855)),0,3,43⟩
/-- Rotation entry 3047 in the panel certificates modulo 73. -/
def e73_3047 : Entry := ⟨((-36,-1065,-252),(873,-180,636),(-660,-180,855)),0,3,51⟩
/-- Rotation entry 3048 in the panel certificates modulo 73. -/
def e73_3048 : Entry := ⟨((365,-730,-730),(1022,365,146),(146,-730,803)),1,2,0⟩
/-- Rotation entry 3049 in the panel certificates modulo 73. -/
def e73_3049 : Entry := ⟨((-730,-730,-365),(803,-730,-146),(-146,-365,1022)),2,2,0⟩
/-- Rotation entry 3050 in the panel certificates modulo 73. -/
def e73_3050 : Entry := ⟨((-146,-730,-803),(-1022,365,-146),(-365,-730,730)),3,2,0⟩
/-- Rotation entry 3051 in the panel certificates modulo 73. -/
def e73_3051 : Entry := ⟨((-790,-730,205),(-755,730,-310),(-70,365,1030)),2,0,3⟩
/-- Rotation entry 3052 in the panel certificates modulo 73. -/
def e73_3052 : Entry := ⟨((-250,-925,-530),(275,470,-950),(1030,-350,125)),2,0,32⟩
/-- Rotation entry 3053 in the panel certificates modulo 73. -/
def e73_3053 : Entry := ⟨((605,-70,910),(-70,1085,130),(-910,-130,595)),2,0,57⟩
/-- Rotation entry 3054 in the panel certificates modulo 73. -/
def e73_3054 : Entry := ⟨((-576,-657,-660),(825,0,-720),(432,-876,495)),0,4,3⟩
/-- Rotation entry 3055 in the panel certificates modulo 73. -/
def e73_3055 : Entry := ⟨((-432,-849,-540),(-999,432,120),(-120,-540,945)),0,4,31⟩
/-- Rotation entry 3056 in the panel certificates modulo 73. -/
def e73_3056 : Entry := ⟨((-36,-177,1080),(-552,936,135),(945,540,120)),0,4,32⟩
/-- Rotation entry 3057 in the panel certificates modulo 73. -/
def e73_3057 : Entry := ⟨((-471,-972,-180),(-540,420,-855),(828,-279,-660)),0,4,34⟩
/-- Rotation entry 3058 in the panel certificates modulo 73. -/
def e73_3058 : Entry := ⟨((231,-1008,360),(360,420,945),(1008,81,-420)),0,4,37⟩
/-- Rotation entry 3059 in the panel certificates modulo 73. -/
def e73_3059 : Entry := ⟨((504,-972,15),(960,495,-180),(-153,-96,-1080)),0,4,49⟩
/-- Rotation entry 3060 in the panel certificates modulo 73. -/
def e73_3060 : Entry := ⟨((495,-960,180),(972,504,15),(-96,153,1080)),0,4,51⟩
/-- Rotation entry 3061 in the panel certificates modulo 73. -/
def e73_3061 : Entry := ⟨((135,120,1080),(744,783,-180),(792,-756,-15)),0,4,72⟩
/-- Rotation entry 3062 in the panel certificates modulo 73. -/
def e73_3062 : Entry := ⟨((180,-1065,180),(-855,-252,-636),(660,-36,-873)),0,5,7⟩
/-- Rotation entry 3063 in the panel certificates modulo 73. -/
def e73_3063 : Entry := ⟨((0,-81,1092),(0,1092,81),(-1095,0,0)),0,5,17⟩
/-- Rotation entry 3064 in the panel certificates modulo 73. -/
def e73_3064 : Entry := ⟨((-540,-828,471),(-855,660,180),(-420,-279,-972)),0,5,57⟩
/-- Rotation entry 3065 in the panel certificates modulo 73. -/
def e73_3065 : Entry := ⟨((81,-1008,420),(1008,231,360),(420,-360,-945)),0,4,21⟩
/-- Rotation entry 3066 in the panel certificates modulo 73. -/
def e73_3066 : Entry := ⟨((-125,-350,1030),(950,470,275),(-530,925,250)),1,0,24⟩
/-- Rotation entry 3067 in the panel certificates modulo 73. -/
def e73_3067 : Entry := ⟨((130,-1085,70),(-595,-130,-910),(-910,-70,605)),1,0,66⟩
/-- Rotation entry 3068 in the panel certificates modulo 73. -/
def e73_3068 : Entry := ⟨((230,-670,835),(595,790,470),(-890,355,530)),2,0,24⟩
/-- Rotation entry 3069 in the panel certificates modulo 73. -/
def e73_3069 : Entry := ⟨((-1085,70,-130),(-70,605,910),(-130,-910,595)),2,0,46⟩
/-- Rotation entry 3070 in the panel certificates modulo 73. -/
def e73_3070 : Entry := ⟨((-230,-1010,-355),(1070,-205,-110),(35,-370,1030)),2,0,62⟩
/-- Rotation entry 3071 in the panel certificates modulo 73. -/
def e73_3071 : Entry := ⟨((-530,-835,-470),(-355,670,-790),(-890,230,595)),3,0,16⟩
/-- Rotation entry 3072 in the panel certificates modulo 73. -/
def e73_3072 : Entry := ⟨((470,-950,275),(925,530,250),(350,-125,-1030)),3,0,22⟩
/-- Rotation entry 3073 in the panel certificates modulo 73. -/
def e73_3073 : Entry := ⟨((-355,-1010,230),(1030,-370,-35),(110,205,1070)),3,0,66⟩
/-- Rotation entry 3074 in the panel certificates modulo 73. -/
def e73_3074 : Entry := ⟨((-36,-660,873),(252,-855,-636),(-1065,-180,-180)),0,3,16⟩
/-- Rotation entry 3075 in the panel certificates modulo 73. -/
def e73_3075 : Entry := ⟨((120,-945,540),(999,-120,-432),(432,540,849)),0,3,28⟩
/-- Rotation entry 3076 in the panel certificates modulo 73. -/
def e73_3076 : Entry := ⟨((-36,-1080,-177),(552,135,-936),(-945,120,-540)),0,3,33⟩
/-- Rotation entry 3077 in the panel certificates modulo 73. -/
def e73_3077 : Entry := ⟨((180,-855,660),(-471,540,828),(-972,-420,-279)),0,3,45⟩
/-- Rotation entry 3078 in the panel certificates modulo 73. -/
def e73_3078 : Entry := ⟨((96,-1080,-153),(495,180,-960),(972,15,504)),0,3,46⟩
/-- Rotation entry 3079 in the panel certificates modulo 73. -/
def e73_3079 : Entry := ⟨((-660,-855,180),(828,-540,471),(279,-420,-972)),0,3,47⟩
/-- Rotation entry 3080 in the panel certificates modulo 73. -/
def e73_3080 : Entry := ⟨((-1041,-180,288),(-288,960,-441),(180,495,960)),0,3,55⟩
/-- Rotation entry 3081 in the panel certificates modulo 73. -/
def e73_3081 : Entry := ⟨((-855,-180,-660),(-252,1065,36),(-636,-180,873)),0,3,58⟩
/-- Rotation entry 3082 in the panel certificates modulo 73. -/
def e73_3082 : Entry := ⟨((660,-495,720),(369,-660,-792),(-792,-720,231)),0,3,61⟩
/-- Rotation entry 3083 in the panel certificates modulo 73. -/
def e73_3083 : Entry := ⟨((-228,-1071,0),(0,0,-1095),(1071,-228,0)),0,4,1⟩
/-- Rotation entry 3084 in the panel certificates modulo 73. -/
def e73_3084 : Entry := ⟨((-1080,15,180),(153,-504,960),(-96,-972,-495)),0,4,6⟩
/-- Rotation entry 3085 in the panel certificates modulo 73. -/
def e73_3085 : Entry := ⟨((-855,-660,180),(252,-36,1065),(-636,873,180)),0,4,62⟩
/-- Rotation entry 3086 in the panel certificates modulo 73. -/
def e73_3086 : Entry := ⟨((-180,-660,855),(972,279,420),(471,-828,-540)),0,4,63⟩
/-- Rotation entry 3087 in the panel certificates modulo 73. -/
def e73_3087 : Entry := ⟨((-552,36,945),(-936,-177,-540),(135,-1080,120)),0,4,71⟩
/-- Rotation entry 3088 in the panel certificates modulo 73. -/
def e73_3088 : Entry := ⟨((-979,-250,422),(-110,1030,355),(-478,275,-946)),1,3,22⟩
/-- Rotation entry 3089 in the panel certificates modulo 73. -/
def e73_3089 : Entry := ⟨((418,-974,275),(950,275,-470),(-349,-418,-950)),2,4,28⟩
/-- Rotation entry 3090 in the panel certificates modulo 73. -/
def e73_3090 : Entry := ⟨((350,-850,-595),(-595,350,-850),(-850,-595,350)),1,0,74⟩
/-- Rotation entry 3091 in the panel certificates modulo 73. -/
def e73_3091 : Entry := ⟨((205,-1070,110),(-1010,-230,-355),(-370,35,1030)),2,0,47⟩
/-- Rotation entry 3092 in the panel certificates modulo 73. -/
def e73_3092 : Entry := ⟨((-230,-1010,-355),(-1070,205,110),(35,-370,1030)),2,0,62⟩
/-- Rotation entry 3093 in the panel certificates modulo 73. -/
def e73_3093 : Entry := ⟨((-972,96,495),(15,1080,-180),(-504,-153,-960)),0,4,11⟩
/-- Rotation entry 3094 in the panel certificates modulo 73. -/
def e73_3094 : Entry := ⟨((-756,-792,15),(-783,744,-180),(-120,135,1080)),0,4,74⟩
/-- Rotation entry 3095 in the panel certificates modulo 73. -/
def e73_3095 : Entry := ⟨((146,1022,365),(-730,365,-730),(803,146,-730)),1,4,0⟩
/-- Rotation entry 3096 in the panel certificates modulo 73. -/
def e73_3096 : Entry := ⟨((670,-355,790),(230,-890,-595),(-835,-530,470)),3,0,10⟩
/-- Rotation entry 3097 in the panel certificates modulo 73. -/
def e73_3097 : Entry := ⟨((355,110,1030),(1010,205,-370),(230,-1070,35)),3,0,23⟩
/-- Rotation entry 3098 in the panel certificates modulo 73. -/
def e73_3098 : Entry := ⟨((755,790,-70),(-310,205,-1030),(-730,730,365)),3,0,35⟩
/-- Rotation entry 3099 in the panel certificates modulo 73. -/
def e73_3099 : Entry := ⟨((-441,960,288),(-960,-495,180),(288,-180,1041)),0,3,49⟩
/-- Rotation entry 3100 in the panel certificates modulo 73. -/
def e73_3100 : Entry := ⟨((-15,-180,1080),(756,-783,-120),(-792,-744,-135)),0,4,9⟩
/-- Rotation entry 3101 in the panel certificates modulo 73. -/
def e73_3101 : Entry := ⟨((-504,-153,960),(972,-96,495),(15,1080,180)),0,4,12⟩
/-- Rotation entry 3102 in the panel certificates modulo 73. -/
def e73_3102 : Entry := ⟨((180,-180,1065),(855,-636,-252),(660,873,36)),0,6,12⟩
/-- Rotation entry 3103 in the panel certificates modulo 73. -/
def e73_3103 : Entry := ⟨((-420,-279,972),(-855,660,-180),(540,828,471)),0,6,55⟩
/-- Rotation entry 3104 in the panel certificates modulo 73. -/
def e73_3104 : Entry := ⟨((509,730,638),(-790,730,-205),(562,365,-866)),3,3,2⟩
/-- Rotation entry 3105 in the panel certificates modulo 73. -/
def e73_3105 : Entry := ⟨((419,910,-442),(-910,130,-595),(-442,595,806)),3,3,60⟩
/-- Rotation entry 3106 in the panel certificates modulo 73. -/
def e73_3106 : Entry := ⟨((130,595,910),(-1085,130,70),(70,910,-605)),1,0,43⟩
/-- Rotation entry 3107 in the panel certificates modulo 73. -/
def e73_3107 : Entry := ⟨((792,231,720),(369,792,-660),(660,-720,-495)),0,1,60⟩
/-- Rotation entry 3108 in the panel certificates modulo 73. -/
def e73_3108 : Entry := ⟨((873,-660,36),(636,855,252),(-180,-180,1065)),0,3,5⟩
/-- Rotation entry 3109 in the panel certificates modulo 73. -/
def e73_3109 : Entry := ⟨((180,-495,960),(-288,-960,-441),(1041,-180,-288)),0,3,60⟩
/-- Rotation entry 3110 in the panel certificates modulo 73. -/
def e73_3110 : Entry := ⟨((-180,-180,1065),(660,-873,-36),(-855,-636,-252)),0,6,5⟩
/-- Rotation entry 3111 in the panel certificates modulo 73. -/
def e73_3111 : Entry := ⟨((-420,360,945),(945,504,228),(360,-903,504)),0,6,21⟩
/-- Rotation entry 3112 in the panel certificates modulo 73. -/
def e73_3112 : Entry := ⟨((-180,744,783),(-15,792,-756),(-1080,-135,-120)),0,6,73⟩
/-- Rotation entry 3113 in the panel certificates modulo 73. -/
def e73_3113 : Entry := ⟨((770,-190,755),(685,670,-530),(-370,845,590)),1,0,45⟩
/-- Rotation entry 3114 in the panel certificates modulo 73. -/
def e73_3114 : Entry := ⟨((22,-854,685),(490,-605,-770),(979,322,370)),1,1,5⟩
/-- Rotation entry 3115 in the panel certificates modulo 73. -/
def e73_3115 : Entry := ⟨((946,-422,355),(275,-250,-1030),(478,979,-110)),1,1,56⟩
/-- Rotation entry 3116 in the panel certificates modulo 73. -/
def e73_3116 : Entry := ⟨((35,602,914),(230,890,-595),(1070,-211,98)),1,6,8⟩
/-- Rotation entry 3117 in the panel certificates modulo 73. -/
def e73_3117 : Entry := ⟨((530,-355,890),(835,670,-230),(470,-790,-595)),1,0,23⟩
/-- Rotation entry 3118 in the panel certificates modulo 73. -/
def e73_3118 : Entry := ⟨((275,470,950),(-1030,350,125),(-250,-925,530)),1,0,30⟩
/-- Rotation entry 3119 in the panel certificates modulo 73. -/
def e73_3119 : Entry := ⟨((-70,-130,1085),(-910,-595,-130),(-605,910,70)),1,0,61⟩
/-- Rotation entry 3120 in the panel certificates modulo 73. -/
def e73_3120 : Entry := ⟨((-370,590,845),(-685,530,-670),(-770,-755,190)),1,0,63⟩
/-- Rotation entry 3121 in the panel certificates modulo 73. -/
def e73_3121 : Entry := ⟨((792,-744,135),(-756,-783,120),(-15,180,1080)),0,1,7⟩
/-- Rotation entry 3122 in the panel certificates modulo 73. -/
def e73_3122 : Entry := ⟨((855,540,420),(-684,663,540),(12,-684,855)),0,1,19⟩
/-- Rotation entry 3123 in the panel certificates modulo 73. -/
def e73_3123 : Entry := ⟨((180,-1065,-180),(-660,36,-873),(-855,-252,636)),0,6,8⟩
/-- Rotation entry 3124 in the panel certificates modulo 73. -/
def e73_3124 : Entry := ⟨((205,730,790),(1030,-365,70),(-310,-730,755)),1,0,3⟩
/-- Rotation entry 3125 in the panel certificates modulo 73. -/
def e73_3125 : Entry := ⟨((310,-755,-730),(-1030,-70,-365),(-205,-790,730)),2,0,4⟩
/-- Rotation entry 3126 in the panel certificates modulo 73. -/
def e73_3126 : Entry := ⟨((1010,-205,370),(-355,110,1030),(-230,-1070,35)),2,0,30⟩
/-- Rotation entry 3127 in the panel certificates modulo 73. -/
def e73_3127 : Entry := ⟨((-231,-1008,360),(360,-420,-945),(1008,-81,420)),0,1,32⟩
/-- Rotation entry 3128 in the panel certificates modulo 73. -/
def e73_3128 : Entry := ⟨((-660,-180,855),(-279,-972,-420),(828,-471,540)),0,1,51⟩
/-- Rotation entry 3129 in the panel certificates modulo 73. -/
def e73_3129 : Entry := ⟨((96,153,1080),(495,960,-180),(-972,504,15)),0,1,54⟩
/-- Rotation entry 3130 in the panel certificates modulo 73. -/
def e73_3130 : Entry := ⟨((-576,432,825),(-660,495,-720),(-657,-876,0)),0,1,61⟩
/-- Rotation entry 3131 in the panel certificates modulo 73. -/
def e73_3131 : Entry := ⟨((153,-96,1080),(-960,495,180),(-504,-972,-15)),0,1,63⟩
/-- Rotation entry 3132 in the panel certificates modulo 73. -/
def e73_3132 : Entry := ⟨((1080,180,15),(135,-744,-792),(120,-783,756)),0,5,8⟩
/-- Rotation entry 3133 in the panel certificates modulo 73. -/
def e73_3133 : Entry := ⟨((-855,-684,-12),(540,-663,-684),(420,-540,855)),0,5,27⟩
/-- Rotation entry 3134 in the panel certificates modulo 73. -/
def e73_3134 : Entry := ⟨((-730,-730,365),(-730,803,146),(-365,-146,-1022)),1,6,0⟩
/-- Rotation entry 3135 in the panel certificates modulo 73. -/
def e73_3135 : Entry := ⟨((-530,-950,-125),(-250,275,-1030),(-925,470,350)),1,0,64⟩
/-- Rotation entry 3136 in the panel certificates modulo 73. -/
def e73_3136 : Entry := ⟨((-636,-252,855),(-873,-36,-660),(-180,1065,180)),0,4,8⟩
/-- Rotation entry 3137 in the panel certificates modulo 73. -/
def e73_3137 : Entry := ⟨((-135,-792,744),(-1080,15,-180),(120,-756,-783)),0,5,5⟩
/-- Rotation entry 3138 in the panel certificates modulo 73. -/
def e73_3138 : Entry := ⟨((180,-1065,180),(-855,-252,-636),(-660,36,873)),0,5,7⟩
/-- Rotation entry 3139 in the panel certificates modulo 73. -/
def e73_3139 : Entry := ⟨((-495,-960,-180),(960,-441,-288),(180,-288,1041)),0,5,43⟩
/-- Rotation entry 3140 in the panel certificates modulo 73. -/
def e73_3140 : Entry := ⟨((-670,-790,-355),(806,-733,110),(-317,-194,1030)),1,4,11⟩
/-- Rotation entry 3141 in the panel certificates modulo 73. -/
def e73_3141 : Entry := ⟨((70,-605,910),(755,686,398),(790,-602,-461)),1,5,52⟩
/-- Rotation entry 3142 in the panel certificates modulo 73. -/
def e73_3142 : Entry := ⟨((755,-790,70),(398,461,910),(-686,-602,605)),2,4,34⟩
/-- Rotation entry 3143 in the panel certificates modulo 73. -/
def e73_3143 : Entry := ⟨((-755,190,770),(778,-29,770),(-154,-1078,115)),2,4,52⟩
/-- Rotation entry 3144 in the panel certificates modulo 73. -/
def e73_3144 : Entry := ⟨((355,230,-1010),(1030,35,370),(-110,1070,205)),3,0,45⟩
/-- Rotation entry 3145 in the panel certificates modulo 73. -/
def e73_3145 : Entry := ⟨((-755,530,-590),(190,-670,-845),(770,685,-370)),3,0,67⟩
/-- Rotation entry 3146 in the panel certificates modulo 73. -/
def e73_3146 : Entry := ⟨((-663,540,-684),(-540,420,855),(684,855,12)),0,2,28⟩
/-- Rotation entry 3147 in the panel certificates modulo 73. -/
def e73_3147 : Entry := ⟨((670,-190,-845),(13,-1066,250),(-866,-163,-650)),3,1,69⟩
/-- Rotation entry 3148 in the panel certificates modulo 73. -/
def e73_3148 : Entry := ⟨((-36,252,-1065),(-660,-855,-180),(-873,636,180)),0,1,53⟩
/-- Rotation entry 3149 in the panel certificates modulo 73. -/
def e73_3149 : Entry := ⟨((1095,0,0),(0,-1095,0),(0,0,-1095)),0,0,0⟩
/-- Rotation entry 3150 in the panel certificates modulo 73. -/
def e73_3150 : Entry := ⟨((730,-365,730),(365,-730,-730),(730,730,-365)),1,0,0⟩
/-- Rotation entry 3151 in the panel certificates modulo 73. -/
def e73_3151 : Entry := ⟨((365,730,-730),(-730,730,365),(730,365,730)),3,0,0⟩
/-- Rotation entry 3152 in the panel certificates modulo 73. -/
def e73_3152 : Entry := ⟨((657,876,0),(0,0,1095),(876,-657,0)),0,1,0⟩
/-- Rotation entry 3153 in the panel certificates modulo 73. -/
def e73_3153 : Entry := ⟨((657,0,-876),(-876,0,-657),(0,1095,0)),0,3,0⟩
/-- Rotation entry 3154 in the panel certificates modulo 73. -/
def e73_3154 : Entry := ⟨((730,365,-730),(-365,1022,146),(730,146,803)),4,5,0⟩
/-- Rotation entry 3155 in the panel certificates modulo 73. -/
def e73_3155 : Entry := ⟨((730,-146,803),(-730,365,730),(-365,-1022,146)),2,6,0⟩
/-- Rotation entry 3156 in the panel certificates modulo 73. -/
def e73_3156 : Entry := ⟨((730,365,730),(-730,-146,803),(365,-1022,146)),3,6,0⟩
/-- Rotation entry 3157 in the panel certificates modulo 73. -/
def e73_3157 : Entry := ⟨((365,-146,-1022),(-730,-803,-146),(-730,730,-365)),4,6,0⟩
/-- Rotation entry 3158 in the panel certificates modulo 73. -/
def e73_3158 : Entry := ⟨((825,720,0),(-720,825,0),(0,0,1095)),0,0,1⟩
/-- Rotation entry 3159 in the panel certificates modulo 73. -/
def e73_3159 : Entry := ⟨((0,-1095,0),(-720,0,-825),(825,0,-720)),0,0,3⟩
/-- Rotation entry 3160 in the panel certificates modulo 73. -/
def e73_3160 : Entry := ⟨((1080,180,-15),(-15,180,1080),(180,-1065,180)),0,0,7⟩
/-- Rotation entry 3161 in the panel certificates modulo 73. -/
def e73_3161 : Entry := ⟨((-15,180,-1080),(-180,1065,180),(1080,180,15)),0,0,8⟩
/-- Rotation entry 3162 in the panel certificates modulo 73. -/
def e73_3162 : Entry := ⟨((1080,-180,-15),(180,1065,180),(-15,-180,1080)),0,0,9⟩
/-- Rotation entry 3163 in the panel certificates modulo 73. -/
def e73_3163 : Entry := ⟨((1080,-180,15),(180,1065,-180),(15,180,1080)),0,0,10⟩
/-- Rotation entry 3164 in the panel certificates modulo 73. -/
def e73_3164 : Entry := ⟨((-180,15,-1080),(-180,-1080,15),(1065,-180,-180)),0,0,13⟩
/-- Rotation entry 3165 in the panel certificates modulo 73. -/
def e73_3165 : Entry := ⟨((180,-1080,-15),(-1065,-180,180),(-180,-15,-1080)),0,0,15⟩
/-- Rotation entry 3166 in the panel certificates modulo 73. -/
def e73_3166 : Entry := ⟨((855,420,-540),(-420,-360,-945),(-540,945,-120)),0,0,20⟩
/-- Rotation entry 3167 in the panel certificates modulo 73. -/
def e73_3167 : Entry := ⟨((420,-360,-945),(540,945,-120),(855,-420,540)),0,0,21⟩
/-- Rotation entry 3168 in the panel certificates modulo 73. -/
def e73_3168 : Entry := ⟨((945,-540,120),(420,855,540),(360,420,-945)),0,0,23⟩
/-- Rotation entry 3169 in the panel certificates modulo 73. -/
def e73_3169 : Entry := ⟨((540,-420,-855),(120,-945,540),(-945,-360,-420)),0,0,28⟩
/-- Rotation entry 3170 in the panel certificates modulo 73. -/
def e73_3170 : Entry := ⟨((540,-855,420),(-945,-420,360),(-120,-540,-945)),0,0,29⟩
/-- Rotation entry 3171 in the panel certificates modulo 73. -/
def e73_3171 : Entry := ⟨((420,-855,540),(-945,-540,-120),(360,-420,-945)),0,0,32⟩
/-- Rotation entry 3172 in the panel certificates modulo 73. -/
def e73_3172 : Entry := ⟨((540,-420,855),(-945,-360,420),(120,-945,-540)),0,0,34⟩
/-- Rotation entry 3173 in the panel certificates modulo 73. -/
def e73_3173 : Entry := ⟨((945,120,-540),(420,540,855),(360,-945,420)),0,0,36⟩
/-- Rotation entry 3174 in the panel certificates modulo 73. -/
def e73_3174 : Entry := ⟨((945,-420,-360),(-120,540,-945),(540,855,420)),0,0,38⟩
/-- Rotation entry 3175 in the panel certificates modulo 73. -/
def e73_3175 : Entry := ⟨((855,420,540),(-420,-360,945),(540,-945,-120)),0,0,42⟩
/-- Rotation entry 3176 in the panel certificates modulo 73. -/
def e73_3176 : Entry := ⟨((720,-495,660),(-660,180,855),(-495,-960,-180)),0,0,43⟩
/-- Rotation entry 3177 in the panel certificates modulo 73. -/
def e73_3177 : Entry := ⟨((495,660,720),(180,-855,660),(960,-180,-495)),0,0,45⟩
/-- Rotation entry 3178 in the panel certificates modulo 73. -/
def e73_3178 : Entry := ⟨((495,180,-960),(720,660,495),(660,-855,180)),0,0,46⟩
/-- Rotation entry 3179 in the panel certificates modulo 73. -/
def e73_3179 : Entry := ⟨((660,-855,-180),(-495,-180,-960),(720,660,-495)),0,0,52⟩
/-- Rotation entry 3180 in the panel certificates modulo 73. -/
def e73_3180 : Entry := ⟨((495,-180,-960),(-660,-855,-180),(-720,660,-495)),0,0,53⟩
/-- Rotation entry 3181 in the panel certificates modulo 73. -/
def e73_3181 : Entry := ⟨((495,960,-180),(660,-180,855),(720,-495,-660)),0,0,54⟩
/-- Rotation entry 3182 in the panel certificates modulo 73. -/
def e73_3182 : Entry := ⟨((855,-660,180),(180,495,960),(-660,-720,495)),0,0,55⟩
/-- Rotation entry 3183 in the panel certificates modulo 73. -/
def e73_3183 : Entry := ⟨((855,-180,-660),(-660,-495,-720),(-180,960,-495)),0,0,59⟩
/-- Rotation entry 3184 in the panel certificates modulo 73. -/
def e73_3184 : Entry := ⟨((855,660,180),(180,-495,960),(660,-720,-495)),0,0,60⟩
/-- Rotation entry 3185 in the panel certificates modulo 73. -/
def e73_3185 : Entry := ⟨((660,-720,495),(-180,495,960),(-855,-660,180)),0,0,62⟩
/-- Rotation entry 3186 in the panel certificates modulo 73. -/
def e73_3186 : Entry := ⟨((180,-855,-660),(-495,-660,720),(-960,180,-495)),0,0,64⟩
/-- Rotation entry 3187 in the panel certificates modulo 73. -/
def e73_3187 : Entry := ⟨((1080,-135,120),(-135,-120,1080),(-120,-1080,-135)),0,0,68⟩
/-- Rotation entry 3188 in the panel certificates modulo 73. -/
def e73_3188 : Entry := ⟨((135,-1080,-120),(120,135,-1080),(1080,120,135)),0,0,70⟩
/-- Rotation entry 3189 in the panel certificates modulo 73. -/
def e73_3189 : Entry := ⟨((120,-135,-1080),(-1080,120,-135),(135,1080,-120)),0,0,74⟩
/-- Rotation entry 3190 in the panel certificates modulo 73. -/
def e73_3190 : Entry := ⟨((205,370,-1010),(-1070,-35,-230),(110,-1030,-355)),1,0,22⟩
/-- Rotation entry 3191 in the panel certificates modulo 73. -/
def e73_3191 : Entry := ⟨((-205,-310,-1030),(-790,755,-70),(730,730,-365)),1,0,27⟩
/-- Rotation entry 3192 in the panel certificates modulo 73. -/
def e73_3192 : Entry := ⟨((-205,-1030,-310),(-790,-70,755),(730,-365,730)),1,0,37⟩
/-- Rotation entry 3193 in the panel certificates modulo 73. -/
def e73_3193 : Entry := ⟨((205,-1010,370),(-1070,-230,-35),(110,-355,-1030)),1,0,39⟩
/-- Rotation entry 3194 in the panel certificates modulo 73. -/
def e73_3194 : Entry := ⟨((355,-1010,-230),(-1030,-370,35),(-110,205,-1070)),1,0,44⟩
/-- Rotation entry 3195 in the panel certificates modulo 73. -/
def e73_3195 : Entry := ⟨((355,-230,-1010),(-1030,35,-370),(-110,-1070,205)),1,0,65⟩
/-- Rotation entry 3196 in the panel certificates modulo 73. -/
def e73_3196 : Entry := ⟨((670,-845,190),(-685,-370,770),(-530,-590,-755)),1,0,67⟩
/-- Rotation entry 3197 in the panel certificates modulo 73. -/
def e73_3197 : Entry := ⟨((730,-365,-730),(365,-730,730),(-730,-730,-365)),2,0,0⟩
/-- Rotation entry 3198 in the panel certificates modulo 73. -/
def e73_3198 : Entry := ⟨((-365,-146,-1022),(730,730,-365),(730,-803,-146)),1,6,0⟩
/-- Rotation entry 3199 in the panel certificates modulo 73. -/
def e73_3199 : Entry := ⟨((0,-1095,0),(-720,0,825),(-825,0,-720)),0,0,2⟩
/-- Rotation entry 3200 in the panel certificates modulo 73. -/
def e73_3200 : Entry := ⟨((855,-540,-420),(420,945,-360),(540,120,945)),0,0,22⟩
/-- Rotation entry 3201 in the panel certificates modulo 73. -/
def e73_3201 : Entry := ⟨((855,-420,-540),(540,945,120),(420,-360,945)),0,0,39⟩
/-- Rotation entry 3202 in the panel certificates modulo 73. -/
def e73_3202 : Entry := ⟨((420,-945,-360),(540,-120,945),(-855,-540,420)),0,0,41⟩
/-- Rotation entry 3203 in the panel certificates modulo 73. -/
def e73_3203 : Entry := ⟨((660,495,-720),(855,-180,660),(180,-960,-495)),0,0,56⟩
/-- Rotation entry 3204 in the panel certificates modulo 73. -/
def e73_3204 : Entry := ⟨((-120,-135,-1080),(-1080,-120,135),(-135,1080,-120)),0,0,71⟩
/-- Rotation entry 3205 in the panel certificates modulo 73. -/
def e73_3205 : Entry := ⟨((790,-470,-595),(-355,530,-890),(670,835,230)),2,0,20⟩
/-- Rotation entry 3206 in the panel certificates modulo 73. -/
def e73_3206 : Entry := ⟨((1030,-125,350),(-275,-950,470),(-250,530,925)),2,0,27⟩
/-- Rotation entry 3207 in the panel certificates modulo 73. -/
def e73_3207 : Entry := ⟨((530,-355,-890),(835,670,230),(-470,790,-595)),2,0,37⟩
/-- Rotation entry 3208 in the panel certificates modulo 73. -/
def e73_3208 : Entry := ⟨((925,-470,350),(-250,275,1030),(-530,-950,125)),2,0,45⟩
/-- Rotation entry 3209 in the panel certificates modulo 73. -/
def e73_3209 : Entry := ⟨((1030,370,35),(-355,1010,-230),(110,-205,-1070)),2,0,63⟩
/-- Rotation entry 3210 in the panel certificates modulo 73. -/
def e73_3210 : Entry := ⟨((910,-605,-70),(595,910,-130),(130,70,1085)),2,0,65⟩
/-- Rotation entry 3211 in the panel certificates modulo 73. -/
def e73_3211 : Entry := ⟨((755,590,-530),(-770,370,-685),(190,-845,-670)),2,0,72⟩
/-- Rotation entry 3212 in the panel certificates modulo 73. -/
def e73_3212 : Entry := ⟨((470,595,-790),(-530,890,355),(-835,-230,-670)),3,0,27⟩
/-- Rotation entry 3213 in the panel certificates modulo 73. -/
def e73_3213 : Entry := ⟨((1030,350,-125),(-275,470,-950),(-250,925,530)),3,0,37⟩
/-- Rotation entry 3214 in the panel certificates modulo 73. -/
def e73_3214 : Entry := ⟨((790,-595,-470),(-355,-890,530),(670,230,835)),3,0,40⟩
/-- Rotation entry 3215 in the panel certificates modulo 73. -/
def e73_3215 : Entry := ⟨((1030,35,370),(-355,-230,1010),(110,-1070,-205)),3,0,45⟩
/-- Rotation entry 3216 in the panel certificates modulo 73. -/
def e73_3216 : Entry := ⟨((925,350,-470),(-250,1030,275),(-530,125,-950)),3,0,63⟩
/-- Rotation entry 3217 in the panel certificates modulo 73. -/
def e73_3217 : Entry := ⟨((755,-530,590),(-770,-685,370),(190,-670,-845)),3,0,67⟩
/-- Rotation entry 3218 in the panel certificates modulo 73. -/
def e73_3218 : Entry := ⟨((855,420,-540),(-660,279,-828),(180,-972,-471)),0,5,20⟩
/-- Rotation entry 3219 in the panel certificates modulo 73. -/
def e73_3219 : Entry := ⟨((360,-504,903),(420,945,360),(945,-228,-504)),0,5,40⟩
/-- Rotation entry 3220 in the panel certificates modulo 73. -/
def e73_3220 : Entry := ⟨((660,-369,-792),(-720,-792,-231),(-495,660,-720)),0,5,65⟩
/-- Rotation entry 3221 in the panel certificates modulo 73. -/
def e73_3221 : Entry := ⟨((1080,-120,-135),(-15,756,-792),(-180,-783,-744)),0,5,67⟩
/-- Rotation entry 3222 in the panel certificates modulo 73. -/
def e73_3222 : Entry := ⟨((360,903,-504),(420,360,945),(945,-504,-228)),0,6,20⟩
/-- Rotation entry 3223 in the panel certificates modulo 73. -/
def e73_3223 : Entry := ⟨((855,-540,420),(-660,-828,279),(180,-471,-972)),0,6,40⟩
/-- Rotation entry 3224 in the panel certificates modulo 73. -/
def e73_3224 : Entry := ⟨((660,-792,-369),(-720,-231,-792),(-495,-720,660)),0,6,44⟩
/-- Rotation entry 3225 in the panel certificates modulo 73. -/
def e73_3225 : Entry := ⟨((1080,-135,-120),(-15,-792,756),(-180,-744,-783)),0,6,72⟩
/-- Rotation entry 3226 in the panel certificates modulo 73. -/
def e73_3226 : Entry := ⟨((-730,730,365),(365,730,-730),(-730,-365,-730)),3,0,0⟩
/-- Rotation entry 3227 in the panel certificates modulo 73. -/
def e73_3227 : Entry := ⟨((0,0,1095),(657,876,0),(-876,657,0)),0,1,0⟩
/-- Rotation entry 3228 in the panel certificates modulo 73. -/
def e73_3228 : Entry := ⟨((-1095,0,0),(0,-876,657),(0,657,876)),0,5,0⟩
/-- Rotation entry 3229 in the panel certificates modulo 73. -/
def e73_3229 : Entry := ⟨((-730,-730,365),(146,365,1022),(-803,730,-146)),1,3,0⟩
/-- Rotation entry 3230 in the panel certificates modulo 73. -/
def e73_3230 : Entry := ⟨((-720,825,0),(825,720,0),(0,0,-1095)),0,0,1⟩
/-- Rotation entry 3231 in the panel certificates modulo 73. -/
def e73_3231 : Entry := ⟨((-825,720,0),(-720,-825,0),(0,0,1095)),0,0,4⟩
/-- Rotation entry 3232 in the panel certificates modulo 73. -/
def e73_3232 : Entry := ⟨((-15,180,1080),(1080,180,-15),(-180,1065,-180)),0,0,7⟩
/-- Rotation entry 3233 in the panel certificates modulo 73. -/
def e73_3233 : Entry := ⟨((-180,180,1065),(-15,-1080,180),(1080,15,180)),0,0,11⟩
/-- Rotation entry 3234 in the panel certificates modulo 73. -/
def e73_3234 : Entry := ⟨((-1065,-180,180),(180,-1080,-15),(180,15,1080)),0,0,15⟩
/-- Rotation entry 3235 in the panel certificates modulo 73. -/
def e73_3235 : Entry := ⟨((0,720,825),(1095,0,0),(0,825,-720)),0,0,18⟩
/-- Rotation entry 3236 in the panel certificates modulo 73. -/
def e73_3236 : Entry := ⟨((-945,-420,360),(540,-855,420),(120,540,945)),0,0,29⟩
/-- Rotation entry 3237 in the panel certificates modulo 73. -/
def e73_3237 : Entry := ⟨((-945,-540,120),(360,-420,945),(-420,855,540)),0,0,30⟩
/-- Rotation entry 3238 in the panel certificates modulo 73. -/
def e73_3238 : Entry := ⟨((-945,-540,-120),(420,-855,540),(-360,420,945)),0,0,32⟩
/-- Rotation entry 3239 in the panel certificates modulo 73. -/
def e73_3239 : Entry := ⟨((-945,-360,420),(540,-420,855),(-120,945,540)),0,0,34⟩
/-- Rotation entry 3240 in the panel certificates modulo 73. -/
def e73_3240 : Entry := ⟨((420,540,855),(945,120,-540),(-360,945,-420)),0,0,36⟩
/-- Rotation entry 3241 in the panel certificates modulo 73. -/
def e73_3241 : Entry := ⟨((-540,-120,945),(420,945,360),(-855,540,-420)),0,0,40⟩
/-- Rotation entry 3242 in the panel certificates modulo 73. -/
def e73_3242 : Entry := ⟨((-660,180,855),(720,-495,660),(495,960,180)),0,0,43⟩
/-- Rotation entry 3243 in the panel certificates modulo 73. -/
def e73_3243 : Entry := ⟨((-960,-495,180),(180,-660,-855),(495,-720,660)),0,0,49⟩
/-- Rotation entry 3244 in the panel certificates modulo 73. -/
def e73_3244 : Entry := ⟨((180,495,960),(855,-660,180),(660,720,-495)),0,0,55⟩
/-- Rotation entry 3245 in the panel certificates modulo 73. -/
def e73_3245 : Entry := ⟨((180,-495,960),(855,660,180),(-660,720,495)),0,0,60⟩
/-- Rotation entry 3246 in the panel certificates modulo 73. -/
def e73_3246 : Entry := ⟨((-180,495,960),(660,-720,495),(855,660,-180)),0,0,62⟩
/-- Rotation entry 3247 in the panel certificates modulo 73. -/
def e73_3247 : Entry := ⟨((-960,495,180),(180,660,-855),(-495,-720,-660)),0,0,63⟩
/-- Rotation entry 3248 in the panel certificates modulo 73. -/
def e73_3248 : Entry := ⟨((-135,-120,1080),(1080,-135,120),(120,1080,135)),0,0,68⟩
/-- Rotation entry 3249 in the panel certificates modulo 73. -/
def e73_3249 : Entry := ⟨((135,120,1080),(120,1080,-135),(-1080,135,120)),0,0,72⟩
/-- Rotation entry 3250 in the panel certificates modulo 73. -/
def e73_3250 : Entry := ⟨((-1080,120,-135),(120,-135,-1080),(-135,-1080,120)),0,0,74⟩
/-- Rotation entry 3251 in the panel certificates modulo 73. -/
def e73_3251 : Entry := ⟨((-835,-530,-470),(230,-890,595),(-670,355,790)),4,0,9⟩
/-- Rotation entry 3252 in the panel certificates modulo 73. -/
def e73_3252 : Entry := ⟨((-605,770,-490),(490,770,605),(-770,-115,770)),4,0,10⟩
/-- Rotation entry 3253 in the panel certificates modulo 73. -/
def e73_3253 : Entry := ⟨((-605,-490,770),(490,605,770),(-770,770,-115)),4,0,12⟩
/-- Rotation entry 3254 in the panel certificates modulo 73. -/
def e73_3254 : Entry := ⟨((-595,-470,790),(-230,-835,-670),(-890,530,-355)),4,0,28⟩
/-- Rotation entry 3255 in the panel certificates modulo 73. -/
def e73_3255 : Entry := ⟨((-595,790,-470),(-230,-670,-835),(-890,-355,530)),4,0,31⟩
/-- Rotation entry 3256 in the panel certificates modulo 73. -/
def e73_3256 : Entry := ⟨((-730,-365,730),(755,70,790),(-310,1030,205)),4,0,38⟩
/-- Rotation entry 3257 in the panel certificates modulo 73. -/
def e73_3257 : Entry := ⟨((-925,-350,-470),(250,-1030,275),(-530,125,950)),4,0,44⟩
/-- Rotation entry 3258 in the panel certificates modulo 73. -/
def e73_3258 : Entry := ⟨((-1030,-275,250),(125,-950,-530),(350,-470,925)),4,0,46⟩
/-- Rotation entry 3259 in the panel certificates modulo 73. -/
def e73_3259 : Entry := ⟨((-1085,-130,-70),(130,-595,-910),(70,-910,605)),4,0,50⟩
/-- Rotation entry 3260 in the panel certificates modulo 73. -/
def e73_3260 : Entry := ⟨((-1030,250,-275),(125,-530,-950),(350,925,-470)),4,0,51⟩
/-- Rotation entry 3261 in the panel certificates modulo 73. -/
def e73_3261 : Entry := ⟨((-1085,-70,-130),(130,-910,-595),(70,605,-910)),4,0,53⟩
/-- Rotation entry 3262 in the panel certificates modulo 73. -/
def e73_3262 : Entry := ⟨((-1070,-205,110),(230,-1010,355),(35,370,1030)),4,0,57⟩
/-- Rotation entry 3263 in the panel certificates modulo 73. -/
def e73_3263 : Entry := ⟨((-1070,110,-205),(230,355,-1010),(35,1030,370)),4,0,59⟩
/-- Rotation entry 3264 in the panel certificates modulo 73. -/
def e73_3264 : Entry := ⟨((-925,-470,-350),(250,275,-1030),(-530,950,125)),4,0,65⟩
/-- Rotation entry 3265 in the panel certificates modulo 73. -/
def e73_3265 : Entry := ⟨((-530,590,755),(685,-370,770),(670,845,-190)),4,0,70⟩
/-- Rotation entry 3266 in the panel certificates modulo 73. -/
def e73_3266 : Entry := ⟨((-530,755,590),(685,770,-370),(670,-190,845)),4,0,73⟩
/-- Rotation entry 3267 in the panel certificates modulo 73. -/
def e73_3267 : Entry := ⟨((180,1080,-15),(-783,120,-756),(-744,135,792)),0,3,13⟩
/-- Rotation entry 3268 in the panel certificates modulo 73. -/
def e73_3268 : Entry := ⟨((-849,540,432),(-432,120,-999),(540,945,-120)),0,3,21⟩
/-- Rotation entry 3269 in the panel certificates modulo 73. -/
def e73_3269 : Entry := ⟨((360,945,420),(231,360,-1008),(-1008,420,-81)),0,3,27⟩
/-- Rotation entry 3270 in the panel certificates modulo 73. -/
def e73_3270 : Entry := ⟨((-903,-360,504),(-360,-420,-945),(504,-945,228)),0,3,37⟩
/-- Rotation entry 3271 in the panel certificates modulo 73. -/
def e73_3271 : Entry := ⟨((-504,15,972),(960,180,495),(153,-1080,96)),0,3,48⟩
/-- Rotation entry 3272 in the panel certificates modulo 73. -/
def e73_3272 : Entry := ⟨((-876,0,-657),(-432,-825,576),(-495,720,660)),0,3,66⟩
/-- Rotation entry 3273 in the panel certificates modulo 73. -/
def e73_3273 : Entry := ⟨((-855,540,420),(12,684,-855),(-684,-663,-540)),0,4,22⟩
/-- Rotation entry 3274 in the panel certificates modulo 73. -/
def e73_3274 : Entry := ⟨((-903,504,-360),(-360,-945,-420),(504,228,-945)),0,4,27⟩
/-- Rotation entry 3275 in the panel certificates modulo 73. -/
def e73_3275 : Entry := ⟨((360,420,945),(231,-1008,360),(-1008,-81,420)),0,4,37⟩
/-- Rotation entry 3276 in the panel certificates modulo 73. -/
def e73_3276 : Entry := ⟨((-849,432,540),(-432,-999,120),(540,-120,945)),0,4,41⟩
/-- Rotation entry 3277 in the panel certificates modulo 73. -/
def e73_3277 : Entry := ⟨((-504,972,15),(960,495,180),(153,96,-1080)),0,4,66⟩
/-- Rotation entry 3278 in the panel certificates modulo 73. -/
def e73_3278 : Entry := ⟨((-419,1010,-58),(670,230,-835),(-758,-355,-706)),4,3,22⟩
/-- Rotation entry 3279 in the panel certificates modulo 73. -/
def e73_3279 : Entry := ⟨((-866,-205,638),(-365,-730,-730),(562,-790,509)),4,3,41⟩
/-- Rotation entry 3280 in the panel certificates modulo 73. -/
def e73_3280 : Entry := ⟨((-958,355,394),(-19,790,-758),(-530,-670,-685)),4,3,47⟩
/-- Rotation entry 3281 in the panel certificates modulo 73. -/
def e73_3281 : Entry := ⟨((-866,638,-205),(-365,-730,-730),(562,509,-790)),4,4,21⟩
/-- Rotation entry 3282 in the panel certificates modulo 73. -/
def e73_3282 : Entry := ⟨((-419,-58,1010),(670,-835,230),(-758,-706,-355)),4,4,39⟩
/-- Rotation entry 3283 in the panel certificates modulo 73. -/
def e73_3283 : Entry := ⟨((-590,845,-370),(-922,-554,205),(-29,422,1010)),4,4,47⟩
/-- Rotation entry 3284 in the panel certificates modulo 73. -/
def e73_3284 : Entry := ⟨((-876,0,-657),(657,0,-876),(0,-1095,0)),0,3,0⟩
/-- Rotation entry 3285 in the panel certificates modulo 73. -/
def e73_3285 : Entry := ⟨((-730,803,146),(-365,-146,-1022),(730,730,-365)),1,6,0⟩
/-- Rotation entry 3286 in the panel certificates modulo 73. -/
def e73_3286 : Entry := ⟨((-365,146,1022),(730,-730,365),(-730,-803,-146)),4,6,0⟩
/-- Rotation entry 3287 in the panel certificates modulo 73. -/
def e73_3287 : Entry := ⟨((-730,146,803),(-365,-1022,-146),(730,-365,730)),1,5,0⟩
/-- Rotation entry 3288 in the panel certificates modulo 73. -/
def e73_3288 : Entry := ⟨((-365,1022,146),(730,365,-730),(-730,-146,-803)),4,5,0⟩
/-- Rotation entry 3289 in the panel certificates modulo 73. -/
def e73_3289 : Entry := ⟨((180,1065,180),(1080,-180,-15),(15,180,-1080)),0,0,9⟩
/-- Rotation entry 3290 in the panel certificates modulo 73. -/
def e73_3290 : Entry := ⟨((180,1065,-180),(1080,-180,15),(-15,-180,-1080)),0,0,10⟩
/-- Rotation entry 3291 in the panel certificates modulo 73. -/
def e73_3291 : Entry := ⟨((540,945,-120),(420,-360,-945),(-855,420,-540)),0,0,21⟩
/-- Rotation entry 3292 in the panel certificates modulo 73. -/
def e73_3292 : Entry := ⟨((-420,-855,540),(360,420,945),(-945,540,120)),0,0,37⟩
/-- Rotation entry 3293 in the panel certificates modulo 73. -/
def e73_3293 : Entry := ⟨((-960,495,-180),(-495,-720,660),(-180,-660,-855)),0,0,44⟩
/-- Rotation entry 3294 in the panel certificates modulo 73. -/
def e73_3294 : Entry := ⟨((720,660,495),(495,180,-960),(-660,855,-180)),0,0,46⟩
/-- Rotation entry 3295 in the panel certificates modulo 73. -/
def e73_3295 : Entry := ⟨((-960,-180,-495),(495,-660,-720),(-180,-855,660)),0,0,48⟩
/-- Rotation entry 3296 in the panel certificates modulo 73. -/
def e73_3296 : Entry := ⟨((-660,-720,-495),(-180,-495,960),(-855,660,180)),0,0,57⟩
/-- Rotation entry 3297 in the panel certificates modulo 73. -/
def e73_3297 : Entry := ⟨((-420,360,-945),(81,-1008,-420),(-1008,-231,360)),0,4,39⟩
/-- Rotation entry 3298 in the panel certificates modulo 73. -/
def e73_3298 : Entry := ⟨((-660,180,-855),(828,471,-540),(-279,972,420)),0,4,54⟩
/-- Rotation entry 3299 in the panel certificates modulo 73. -/
def e73_3299 : Entry := ⟨((-1022,146,-365),(146,-803,-730),(-365,-730,730)),3,4,0⟩
/-- Rotation entry 3300 in the panel certificates modulo 73. -/
def e73_3300 : Entry := ⟨((-720,0,-825),(0,-1095,0),(-825,0,720)),0,0,3⟩
/-- Rotation entry 3301 in the panel certificates modulo 73. -/
def e73_3301 : Entry := ⟨((-180,1065,180),(-15,180,-1080),(-1080,-180,-15)),0,0,8⟩
/-- Rotation entry 3302 in the panel certificates modulo 73. -/
def e73_3302 : Entry := ⟨((-180,15,-1080),(-180,-1080,15),(-1065,180,180)),0,0,13⟩
/-- Rotation entry 3303 in the panel certificates modulo 73. -/
def e73_3303 : Entry := ⟨((-540,-420,-855),(-120,-945,540),(-945,360,420)),0,0,25⟩
/-- Rotation entry 3304 in the panel certificates modulo 73. -/
def e73_3304 : Entry := ⟨((-495,180,-960),(720,-660,-495),(-660,-855,180)),0,0,47⟩
/-- Rotation entry 3305 in the panel certificates modulo 73. -/
def e73_3305 : Entry := ⟨((-660,495,720),(180,960,-495),(-855,-180,-660)),0,0,58⟩
/-- Rotation entry 3306 in the panel certificates modulo 73. -/
def e73_3306 : Entry := ⟨((-1080,135,-120),(-120,-1080,-135),(135,120,-1080)),0,0,68⟩
/-- Rotation entry 3307 in the panel certificates modulo 73. -/
def e73_3307 : Entry := ⟨((-70,790,-755),(1030,-205,-310),(365,730,730)),4,0,21⟩
/-- Rotation entry 3308 in the panel certificates modulo 73. -/
def e73_3308 : Entry := ⟨((-275,470,950),(250,-925,530),(1030,350,125)),4,0,23⟩
/-- Rotation entry 3309 in the panel certificates modulo 73. -/
def e73_3309 : Entry := ⟨((-470,350,-925),(-275,-1030,-250),(-950,125,530)),4,0,55⟩
/-- Rotation entry 3310 in the panel certificates modulo 73. -/
def e73_3310 : Entry := ⟨((-275,-250,-1030),(-470,-925,350),(-950,530,125)),4,0,61⟩
/-- Rotation entry 3311 in the panel certificates modulo 73. -/
def e73_3311 : Entry := ⟨((-590,530,755),(845,670,190),(-370,685,-770)),4,0,72⟩
/-- Rotation entry 3312 in the panel certificates modulo 73. -/
def e73_3312 : Entry := ⟨((-660,180,-855),(828,471,-540),(279,-972,-420)),0,4,54⟩
/-- Rotation entry 3313 in the panel certificates modulo 73. -/
def e73_3313 : Entry := ⟨((0,0,-1095),(-876,-657,0),(-657,876,0)),0,4,0⟩
/-- Rotation entry 3314 in the panel certificates modulo 73. -/
def e73_3314 : Entry := ⟨((-1065,180,-180),(-180,15,1080),(180,1080,15)),0,0,14⟩
/-- Rotation entry 3315 in the panel certificates modulo 73. -/
def e73_3315 : Entry := ⟨((120,540,-945),(-945,-420,-360),(-540,855,420)),0,0,31⟩
/-- Rotation entry 3316 in the panel certificates modulo 73. -/
def e73_3316 : Entry := ⟨((-650,845,-250),(595,650,650),(650,250,-845)),4,0,13⟩
/-- Rotation entry 3317 in the panel certificates modulo 73. -/
def e73_3317 : Entry := ⟨((-420,360,945),(-81,1008,-420),(-1008,-231,-360)),0,4,21⟩
/-- Rotation entry 3318 in the panel certificates modulo 73. -/
def e73_3318 : Entry := ⟨((-495,-720,660),(-180,-660,-855),(960,-495,180)),0,0,44⟩
/-- Rotation entry 3319 in the panel certificates modulo 73. -/
def e73_3319 : Entry := ⟨((180,-855,660),(495,660,720),(-960,180,495)),0,0,45⟩
/-- Rotation entry 3320 in the panel certificates modulo 73. -/
def e73_3320 : Entry := ⟨((660,-180,855),(495,960,-180),(-720,495,660)),0,0,54⟩
/-- Rotation entry 3321 in the panel certificates modulo 73. -/
def e73_3321 : Entry := ⟨((-495,-660,720),(180,-855,-660),(960,-180,495)),0,0,64⟩
/-- Rotation entry 3322 in the panel certificates modulo 73. -/
def e73_3322 : Entry := ⟨((-960,-180,495),(-495,660,-720),(-180,-855,-660)),0,0,65⟩
/-- Rotation entry 3323 in the panel certificates modulo 73. -/
def e73_3323 : Entry := ⟨((135,-120,1080),(-120,1080,135),(-1080,-135,120)),0,0,69⟩
/-- Rotation entry 3324 in the panel certificates modulo 73. -/
def e73_3324 : Entry := ⟨((595,650,650),(-650,845,-250),(-650,-250,845)),4,0,13⟩
/-- Rotation entry 3325 in the panel certificates modulo 73. -/
def e73_3325 : Entry := ⟨((-420,-945,360),(81,-420,-1008),(-1008,360,-231)),0,3,22⟩
/-- Rotation entry 3326 in the panel certificates modulo 73. -/
def e73_3326 : Entry := ⟨((-660,-855,180),(828,-540,471),(-279,420,972)),0,3,47⟩
/-- Rotation entry 3327 in the panel certificates modulo 73. -/
def e73_3327 : Entry := ⟨((-1022,-365,146),(146,-730,-803),(-365,730,-730)),2,3,0⟩
/-- Rotation entry 3328 in the panel certificates modulo 73. -/
def e73_3328 : Entry := ⟨((-945,-420,-360),(120,540,-945),(540,-855,-420)),0,0,31⟩
/-- Rotation entry 3329 in the panel certificates modulo 73. -/
def e73_3329 : Entry := ⟨((-1080,-120,135),(-120,-135,-1080),(135,-1080,120)),0,0,71⟩
/-- Rotation entry 3330 in the panel certificates modulo 73. -/
def e73_3330 : Entry := ⟨((-70,-755,790),(1030,-310,-205),(365,730,730)),4,0,41⟩
/-- Rotation entry 3331 in the panel certificates modulo 73. -/
def e73_3331 : Entry := ⟨((-470,-925,350),(-275,-250,-1030),(-950,530,125)),4,0,61⟩
/-- Rotation entry 3332 in the panel certificates modulo 73. -/
def e73_3332 : Entry := ⟨((-590,755,530),(845,190,670),(-370,-770,685)),4,0,67⟩
/-- Rotation entry 3333 in the panel certificates modulo 73. -/
def e73_3333 : Entry := ⟨((-650,-250,845),(595,650,650),(650,-845,250)),4,0,13⟩
/-- Rotation entry 3334 in the panel certificates modulo 73. -/
def e73_3334 : Entry := ⟨((-590,-370,845),(-530,-685,-670),(755,-770,190)),4,0,54⟩
/-- Rotation entry 3335 in the panel certificates modulo 73. -/
def e73_3335 : Entry := ⟨((-420,945,360),(-81,-420,1008),(-1008,-360,-231)),0,3,41⟩
/-- Rotation entry 3336 in the panel certificates modulo 73. -/
def e73_3336 : Entry := ⟨((-730,-365,730),(-730,730,-365),(-365,-730,-730)),4,0,0⟩
/-- Rotation entry 3337 in the panel certificates modulo 73. -/
def e73_3337 : Entry := ⟨((-803,-730,146),(730,-730,365),(-146,365,1022)),4,2,0⟩
/-- Rotation entry 3338 in the panel certificates modulo 73. -/
def e73_3338 : Entry := ⟨((-15,-1080,180),(-180,180,1065),(-1080,-15,-180)),0,0,11⟩
/-- Rotation entry 3339 in the panel certificates modulo 73. -/
def e73_3339 : Entry := ⟨((-180,-660,-855),(-495,-720,660),(-960,495,-180)),0,0,44⟩
/-- Rotation entry 3340 in the panel certificates modulo 73. -/
def e73_3340 : Entry := ⟨((-660,-180,855),(-495,960,-180),(-720,-495,-660)),0,0,51⟩
/-- Rotation entry 3341 in the panel certificates modulo 73. -/
def e73_3341 : Entry := ⟨((-495,-180,-960),(660,-855,-180),(-720,-660,495)),0,0,52⟩
/-- Rotation entry 3342 in the panel certificates modulo 73. -/
def e73_3342 : Entry := ⟨((-660,-855,-180),(495,-180,-960),(720,-660,495)),0,0,53⟩
/-- Rotation entry 3343 in the panel certificates modulo 73. -/
def e73_3343 : Entry := ⟨((-660,-495,-720),(855,-180,-660),(180,-960,495)),0,0,59⟩
/-- Rotation entry 3344 in the panel certificates modulo 73. -/
def e73_3344 : Entry := ⟨((-180,660,-855),(495,-720,-660),(-960,-495,-180)),0,0,66⟩
/-- Rotation entry 3345 in the panel certificates modulo 73. -/
def e73_3345 : Entry := ⟨((-135,-1080,-120),(120,-135,1080),(-1080,120,135)),0,0,67⟩
/-- Rotation entry 3346 in the panel certificates modulo 73. -/
def e73_3346 : Entry := ⟨((-770,115,-770),(490,-770,-605),(-605,-770,490)),1,0,7⟩
/-- Rotation entry 3347 in the panel certificates modulo 73. -/
def e73_3347 : Entry := ⟨((-730,-790,-205),(365,-70,-1030),(-730,755,-310)),1,0,17⟩
/-- Rotation entry 3348 in the panel certificates modulo 73. -/
def e73_3348 : Entry := ⟨((-730,-205,-790),(365,-1030,-70),(-730,-310,755)),1,0,18⟩
/-- Rotation entry 3349 in the panel certificates modulo 73. -/
def e73_3349 : Entry := ⟨((-790,-595,470),(670,-230,835),(-355,890,530)),1,0,19⟩
/-- Rotation entry 3350 in the panel certificates modulo 73. -/
def e73_3350 : Entry := ⟨((-530,355,-890),(470,-790,-595),(-835,-670,230)),1,0,23⟩
/-- Rotation entry 3351 in the panel certificates modulo 73. -/
def e73_3351 : Entry := ⟨((-1070,-230,-35),(205,-1010,370),(-110,355,1030)),1,0,39⟩
/-- Rotation entry 3352 in the panel certificates modulo 73. -/
def e73_3352 : Entry := ⟨((-925,530,-250),(470,950,275),(350,125,-1030)),1,0,41⟩
/-- Rotation entry 3353 in the panel certificates modulo 73. -/
def e73_3353 : Entry := ⟨((-790,470,-595),(670,835,-230),(-355,530,890)),1,0,42⟩
/-- Rotation entry 3354 in the panel certificates modulo 73. -/
def e73_3354 : Entry := ⟨((-910,-130,-595),(-70,1085,-130),(605,-70,-910)),1,0,55⟩
/-- Rotation entry 3355 in the panel certificates modulo 73. -/
def e73_3355 : Entry := ⟨((-590,-755,-530),(845,-190,-670),(370,-770,685)),1,0,70⟩
/-- Rotation entry 3356 in the panel certificates modulo 73. -/
def e73_3356 : Entry := ⟨((-590,-530,-755),(845,-670,-190),(370,685,-770)),1,0,73⟩
/-- Rotation entry 3357 in the panel certificates modulo 73. -/
def e73_3357 : Entry := ⟨((-432,-876,-495),(576,-657,660),(825,0,-720)),0,1,3⟩
/-- Rotation entry 3358 in the panel certificates modulo 73. -/
def e73_3358 : Entry := ⟨((15,-1080,180),(504,-153,-960),(-972,-96,-495)),0,1,6⟩
/-- Rotation entry 3359 in the panel certificates modulo 73. -/
def e73_3359 : Entry := ⟨((-873,36,660),(636,-252,855),(180,1065,180)),0,1,9⟩
/-- Rotation entry 3360 in the panel certificates modulo 73. -/
def e73_3360 : Entry := ⟨((-783,756,-120),(180,15,-1080),(-744,-792,-135)),0,1,16⟩
/-- Rotation entry 3361 in the panel certificates modulo 73. -/
def e73_3361 : Entry := ⟨((-471,-828,540),(-180,660,855),(-972,279,-420)),0,1,49⟩
/-- Rotation entry 3362 in the panel certificates modulo 73. -/
def e73_3362 : Entry := ⟨((-792,-231,720),(369,792,660),(660,-720,495)),0,1,62⟩
/-- Rotation entry 3363 in the panel certificates modulo 73. -/
def e73_3363 : Entry := ⟨((-1080,135,-120),(-36,552,945),(177,936,-540)),0,1,68⟩
/-- Rotation entry 3364 in the panel certificates modulo 73. -/
def e73_3364 : Entry := ⟨((-783,-744,180),(120,135,1080),(-756,792,-15)),0,1,71⟩
/-- Rotation entry 3365 in the panel certificates modulo 73. -/
def e73_3365 : Entry := ⟨((-1071,0,-228),(0,1095,0),(228,0,-1071)),0,2,3⟩
/-- Rotation entry 3366 in the panel certificates modulo 73. -/
def e73_3366 : Entry := ⟨((-432,-495,-876),(576,660,-657),(825,-720,0)),0,2,4⟩
/-- Rotation entry 3367 in the panel certificates modulo 73. -/
def e73_3367 : Entry := ⟨((-873,660,36),(636,855,-252),(180,180,1065)),0,2,6⟩
/-- Rotation entry 3368 in the panel certificates modulo 73. -/
def e73_3368 : Entry := ⟨((15,180,-1080),(504,-960,-153),(-972,-495,-96)),0,2,9⟩
/-- Rotation entry 3369 in the panel certificates modulo 73. -/
def e73_3369 : Entry := ⟨((-783,-120,756),(744,135,792),(-180,1080,-15)),0,2,16⟩
/-- Rotation entry 3370 in the panel certificates modulo 73. -/
def e73_3370 : Entry := ⟨((-792,720,-231),(369,660,792),(660,495,-720)),0,2,56⟩
/-- Rotation entry 3371 in the panel certificates modulo 73. -/
def e73_3371 : Entry := ⟨((-744,180,783),(135,1080,-120),(-792,15,-756)),0,2,74⟩
/-- Rotation entry 3372 in the panel certificates modulo 73. -/
def e73_3372 : Entry := ⟨((-914,-602,-35),(595,-890,-230),(-98,211,-1070)),1,1,10⟩
/-- Rotation entry 3373 in the panel certificates modulo 73. -/
def e73_3373 : Entry := ⟨((-790,-670,-355),(733,-806,-110),(194,317,-1030)),1,1,12⟩
/-- Rotation entry 3374 in the panel certificates modulo 73. -/
def e73_3374 : Entry := ⟨((-946,422,-355),(478,979,-110),(275,-250,-1030)),1,1,56⟩
/-- Rotation entry 3375 in the panel certificates modulo 73. -/
def e73_3375 : Entry := ⟨((-1058,-194,205),(-131,1042,310),(250,-275,1030)),1,1,64⟩
/-- Rotation entry 3376 in the panel certificates modulo 73. -/
def e73_3376 : Entry := ⟨((-790,-355,-670),(733,-110,-806),(194,-1030,317)),1,2,10⟩
/-- Rotation entry 3377 in the panel certificates modulo 73. -/
def e73_3377 : Entry := ⟨((-914,-35,-602),(595,-230,-890),(-98,-1070,211)),1,2,12⟩
/-- Rotation entry 3378 in the panel certificates modulo 73. -/
def e73_3378 : Entry := ⟨((-1058,205,-194),(-131,310,1042),(250,1030,-275)),1,2,49⟩
/-- Rotation entry 3379 in the panel certificates modulo 73. -/
def e73_3379 : Entry := ⟨((-946,-355,422),(478,-110,979),(275,-1030,-250)),1,2,62⟩
/-- Rotation entry 3380 in the panel certificates modulo 73. -/
def e73_3380 : Entry := ⟨((0,-1095,0),(1095,0,0),(0,0,1095)),0,0,0⟩
/-- Rotation entry 3381 in the panel certificates modulo 73. -/
def e73_3381 : Entry := ⟨((0,876,657),(0,-657,876),(1095,0,0)),0,6,0⟩
/-- Rotation entry 3382 in the panel certificates modulo 73. -/
def e73_3382 : Entry := ⟨((-365,730,730),(1022,146,365),(146,803,-730)),1,1,0⟩
/-- Rotation entry 3383 in the panel certificates modulo 73. -/
def e73_3383 : Entry := ⟨((360,420,-945),(-420,-855,-540),(-945,540,-120)),0,0,23⟩
/-- Rotation entry 3384 in the panel certificates modulo 73. -/
def e73_3384 : Entry := ⟨((-120,540,-945),(945,-420,-360),(-540,-855,-420)),0,0,38⟩
/-- Rotation entry 3385 in the panel certificates modulo 73. -/
def e73_3385 : Entry := ⟨((660,720,-495),(180,495,960),(-855,660,-180)),0,0,55⟩
/-- Rotation entry 3386 in the panel certificates modulo 73. -/
def e73_3386 : Entry := ⟨((-845,250,-650),(-650,-650,595),(250,-845,-650)),1,0,6⟩
/-- Rotation entry 3387 in the panel certificates modulo 73. -/
def e73_3387 : Entry := ⟨((-790,-670,-355),(-595,230,890),(-470,835,-530)),1,0,12⟩
/-- Rotation entry 3388 in the panel certificates modulo 73. -/
def e73_3388 : Entry := ⟨((-530,925,250),(125,350,-1030),(950,470,275)),1,0,24⟩
/-- Rotation entry 3389 in the panel certificates modulo 73. -/
def e73_3389 : Entry := ⟨((-790,-70,755),(-205,-1030,-310),(-730,365,-730)),1,0,37⟩
/-- Rotation entry 3390 in the panel certificates modulo 73. -/
def e73_3390 : Entry := ⟨((-925,530,-250),(350,125,-1030),(470,950,275)),1,0,41⟩
/-- Rotation entry 3391 in the panel certificates modulo 73. -/
def e73_3391 : Entry := ⟨((-370,35,-1030),(205,-1070,-110),(-1010,-230,355)),1,0,53⟩
/-- Rotation entry 3392 in the panel certificates modulo 73. -/
def e73_3392 : Entry := ⟨((-470,925,-350),(950,530,125),(-275,250,1030)),1,0,56⟩
/-- Rotation entry 3393 in the panel certificates modulo 73. -/
def e73_3393 : Entry := ⟨((-790,355,670),(470,-530,835),(-595,-890,-230)),4,0,7⟩
/-- Rotation entry 3394 in the panel certificates modulo 73. -/
def e73_3394 : Entry := ⟨((-730,-755,310),(365,70,1030),(-730,790,205)),4,0,17⟩
/-- Rotation entry 3395 in the panel certificates modulo 73. -/
def e73_3395 : Entry := ⟨((-1030,-125,-350),(275,-950,-470),(-250,-530,925)),4,0,36⟩
/-- Rotation entry 3396 in the panel certificates modulo 73. -/
def e73_3396 : Entry := ⟨((-1010,-205,-370),(355,110,-1030),(230,-1070,-35)),4,0,37⟩
/-- Rotation entry 3397 in the panel certificates modulo 73. -/
def e73_3397 : Entry := ⟨((-530,-685,-670),(-590,-370,845),(-755,770,-190)),4,0,54⟩
/-- Rotation entry 3398 in the panel certificates modulo 73. -/
def e73_3398 : Entry := ⟨((70,1085,-130),(-605,-70,-910),(-910,130,595)),4,0,62⟩
/-- Rotation entry 3399 in the panel certificates modulo 73. -/
def e73_3399 : Entry := ⟨((420,945,-360),(-360,504,903),(-945,228,-504)),0,6,22⟩
/-- Rotation entry 3400 in the panel certificates modulo 73. -/
def e73_3400 : Entry := ⟨((-855,684,-12),(-540,-663,684),(-420,-540,-855)),0,6,36⟩
/-- Rotation entry 3401 in the panel certificates modulo 73. -/
def e73_3401 : Entry := ⟨((-855,-540,420),(-180,-471,-972),(-660,828,-279)),0,6,41⟩
/-- Rotation entry 3402 in the panel certificates modulo 73. -/
def e73_3402 : Entry := ⟨((0,657,-876),(720,660,495),(-825,576,432)),0,6,46⟩
/-- Rotation entry 3403 in the panel certificates modulo 73. -/
def e73_3403 : Entry := ⟨((-495,960,-180),(180,288,1041),(-960,-441,288)),0,6,51⟩
/-- Rotation entry 3404 in the panel certificates modulo 73. -/
def e73_3404 : Entry := ⟨((-420,279,-972),(540,-828,-471),(855,660,-180)),0,6,62⟩
/-- Rotation entry 3405 in the panel certificates modulo 73. -/
def e73_3405 : Entry := ⟨((120,135,-1080),(540,936,177),(-945,552,-36)),0,6,70⟩
/-- Rotation entry 3406 in the panel certificates modulo 73. -/
def e73_3406 : Entry := ⟨((-1080,-135,-120),(180,-744,-783),(15,-792,756)),0,6,73⟩
/-- Rotation entry 3407 in the panel certificates modulo 73. -/
def e73_3407 : Entry := ⟨((-1030,-250,275),(-110,979,478),(-355,422,-946)),1,6,54⟩
/-- Rotation entry 3408 in the panel certificates modulo 73. -/
def e73_3408 : Entry := ⟨((-845,-694,-58),(670,-835,230),(-190,142,1069)),4,6,39⟩
/-- Rotation entry 3409 in the panel certificates modulo 73. -/
def e73_3409 : Entry := ⟨((-180,180,-1065),(1080,15,-180),(-15,-1080,-180)),0,0,12⟩
/-- Rotation entry 3410 in the panel certificates modulo 73. -/
def e73_3410 : Entry := ⟨((120,135,-1080),(135,-1080,-120),(-1080,-120,-135)),0,0,70⟩
/-- Rotation entry 3411 in the panel certificates modulo 73. -/
def e73_3411 : Entry := ⟨((-70,1085,-130),(910,130,595),(-605,70,910)),1,0,55⟩
/-- Rotation entry 3412 in the panel certificates modulo 73. -/
def e73_3412 : Entry := ⟨((-855,252,-636),(-180,-1065,-180),(660,36,-873)),0,6,9⟩
/-- Rotation entry 3413 in the panel certificates modulo 73. -/
def e73_3413 : Entry := ⟨((-120,-783,-756),(135,744,-792),(-1080,180,-15)),0,6,10⟩
/-- Rotation entry 3414 in the panel certificates modulo 73. -/
def e73_3414 : Entry := ⟨((0,720,-825),(1095,0,0),(0,-825,-720)),0,0,17⟩
/-- Rotation entry 3415 in the panel certificates modulo 73. -/
def e73_3415 : Entry := ⟨((-495,960,-180),(-660,-180,855),(720,495,660)),0,0,51⟩
/-- Rotation entry 3416 in the panel certificates modulo 73. -/
def e73_3416 : Entry := ⟨((-730,310,-755),(365,1030,70),(-730,205,790)),4,0,18⟩
/-- Rotation entry 3417 in the panel certificates modulo 73. -/
def e73_3417 : Entry := ⟨((-70,790,-755),(1030,-205,-310),(-365,-730,-730)),4,0,21⟩
/-- Rotation entry 3418 in the panel certificates modulo 73. -/
def e73_3418 : Entry := ⟨((-855,420,540),(180,972,-471),(-660,-279,-828)),0,6,39⟩
/-- Rotation entry 3419 in the panel certificates modulo 73. -/
def e73_3419 : Entry := ⟨((-960,441,-288),(-180,288,1041),(495,960,-180)),0,6,54⟩
/-- Rotation entry 3420 in the panel certificates modulo 73. -/
def e73_3420 : Entry := ⟨((-190,1043,-274),(755,-70,-790),(770,326,707)),1,6,31⟩
/-- Rotation entry 3421 in the panel certificates modulo 73. -/
def e73_3421 : Entry := ⟨((-1065,-180,-180),(180,-1080,15),(-180,-15,1080)),0,0,16⟩
/-- Rotation entry 3422 in the panel certificates modulo 73. -/
def e73_3422 : Entry := ⟨((-420,-360,945),(855,420,540),(-540,945,120)),0,0,42⟩
/-- Rotation entry 3423 in the panel certificates modulo 73. -/
def e73_3423 : Entry := ⟨((-470,-350,925),(950,125,530),(-275,1030,250)),1,0,62⟩
/-- Rotation entry 3424 in the panel certificates modulo 73. -/
def e73_3424 : Entry := ⟨((-1030,35,-370),(355,-230,-1010),(110,1070,-205)),1,0,65⟩
/-- Rotation entry 3425 in the panel certificates modulo 73. -/
def e73_3425 : Entry := ⟨((-972,-96,-495),(504,-153,-960),(15,-1080,180)),0,1,6⟩
/-- Rotation entry 3426 in the panel certificates modulo 73. -/
def e73_3426 : Entry := ⟨((96,495,-972),(-153,-960,-504),(-1080,180,-15)),0,2,10⟩
/-- Rotation entry 3427 in the panel certificates modulo 73. -/
def e73_3427 : Entry := ⟨((-1080,15,180),(120,-756,783),(135,792,744)),0,6,6⟩
/-- Rotation entry 3428 in the panel certificates modulo 73. -/
def e73_3428 : Entry := ⟨((-855,636,252),(660,873,36),(-180,180,-1065)),0,6,12⟩
/-- Rotation entry 3429 in the panel certificates modulo 73. -/
def e73_3429 : Entry := ⟨((-365,730,730),(1022,365,146),(146,-730,803)),1,2,0⟩
/-- Rotation entry 3430 in the panel certificates modulo 73. -/
def e73_3430 : Entry := ⟨((660,-495,720),(180,960,495),(-855,-180,660)),0,0,61⟩
/-- Rotation entry 3431 in the panel certificates modulo 73. -/
def e73_3431 : Entry := ⟨((-845,-650,250),(-650,595,-650),(250,-650,-845)),1,0,9⟩
/-- Rotation entry 3432 in the panel certificates modulo 73. -/
def e73_3432 : Entry := ⟨((-790,-355,-670),(-595,890,230),(-470,-530,835)),1,0,10⟩
/-- Rotation entry 3433 in the panel certificates modulo 73. -/
def e73_3433 : Entry := ⟨((-790,755,-70),(-205,-310,-1030),(-730,-730,365)),1,0,27⟩
/-- Rotation entry 3434 in the panel certificates modulo 73. -/
def e73_3434 : Entry := ⟨((-530,250,925),(125,-1030,350),(950,275,470)),1,0,34⟩
/-- Rotation entry 3435 in the panel certificates modulo 73. -/
def e73_3435 : Entry := ⟨((-790,670,355),(470,835,-530),(-595,-230,-890)),4,0,5⟩
/-- Rotation entry 3436 in the panel certificates modulo 73. -/
def e73_3436 : Entry := ⟨((-1030,-350,-125),(275,-470,-950),(-250,925,-530)),4,0,23⟩
/-- Rotation entry 3437 in the panel certificates modulo 73. -/
def e73_3437 : Entry := ⟨((-1010,-370,-205),(355,-1030,110),(230,-35,-1070)),4,0,27⟩
/-- Rotation entry 3438 in the panel certificates modulo 73. -/
def e73_3438 : Entry := ⟨((-370,-1010,205),(-35,230,1070),(-1030,355,-110)),4,0,34⟩
/-- Rotation entry 3439 in the panel certificates modulo 73. -/
def e73_3439 : Entry := ⟨((-530,-670,-685),(-590,845,-370),(-755,-190,770)),4,0,47⟩
/-- Rotation entry 3440 in the panel certificates modulo 73. -/
def e73_3440 : Entry := ⟨((-855,420,-540),(-180,-972,-471),(-660,-279,828)),0,5,21⟩
/-- Rotation entry 3441 in the panel certificates modulo 73. -/
def e73_3441 : Entry := ⟨((-855,-12,684),(-540,684,-663),(-420,-855,-540)),0,5,23⟩
/-- Rotation entry 3442 in the panel certificates modulo 73. -/
def e73_3442 : Entry := ⟨((-360,903,504),(945,504,-228),(420,-360,945)),0,5,39⟩
/-- Rotation entry 3443 in the panel certificates modulo 73. -/
def e73_3443 : Entry := ⟨((-495,-180,960),(180,1041,288),(-960,288,-441)),0,5,46⟩
/-- Rotation entry 3444 in the panel certificates modulo 73. -/
def e73_3444 : Entry := ⟨((0,-876,657),(720,495,660),(-825,432,576)),0,5,51⟩
/-- Rotation entry 3445 in the panel certificates modulo 73. -/
def e73_3445 : Entry := ⟨((-420,-972,279),(540,-471,-828),(855,-180,660)),0,5,56⟩
/-- Rotation entry 3446 in the panel certificates modulo 73. -/
def e73_3446 : Entry := ⟨((-1080,-120,-135),(180,-783,-744),(15,756,-792)),0,5,70⟩
/-- Rotation entry 3447 in the panel certificates modulo 73. -/
def e73_3447 : Entry := ⟨((120,-1080,135),(540,177,936),(-945,-36,552)),0,5,73⟩
/-- Rotation entry 3448 in the panel certificates modulo 73. -/
def e73_3448 : Entry := ⟨((-1030,275,-250),(-110,478,979),(-355,-946,422)),1,5,47⟩
/-- Rotation entry 3449 in the panel certificates modulo 73. -/
def e73_3449 : Entry := ⟨((-845,-58,-694),(670,230,-835),(-190,1069,142)),4,5,22⟩
/-- Rotation entry 3450 in the panel certificates modulo 73. -/
def e73_3450 : Entry := ⟨((-70,-130,1085),(910,595,130),(-605,910,70)),1,0,61⟩
/-- Rotation entry 3451 in the panel certificates modulo 73. -/
def e73_3451 : Entry := ⟨((-855,-636,252),(-180,-180,-1065),(660,-873,36)),0,5,6⟩
/-- Rotation entry 3452 in the panel certificates modulo 73. -/
def e73_3452 : Entry := ⟨((-120,-756,-783),(135,-792,744),(-1080,-15,180)),0,5,12⟩
/-- Rotation entry 3453 in the panel certificates modulo 73. -/
def e73_3453 : Entry := ⟨((250,-925,530),(-275,470,950),(-1030,-350,-125)),4,0,23⟩
/-- Rotation entry 3454 in the panel certificates modulo 73. -/
def e73_3454 : Entry := ⟨((-70,-755,790),(1030,-310,-205),(-365,-730,-730)),4,0,41⟩
/-- Rotation entry 3455 in the panel certificates modulo 73. -/
def e73_3455 : Entry := ⟨((-960,-288,441),(-180,1041,288),(495,-180,960)),0,5,47⟩
/-- Rotation entry 3456 in the panel certificates modulo 73. -/
def e73_3456 : Entry := ⟨((-190,-274,1043),(755,-790,-70),(770,707,326)),1,5,28⟩
/-- Rotation entry 3457 in the panel certificates modulo 73. -/
def e73_3457 : Entry := ⟨((-1030,-370,35),(355,-1010,-230),(110,-205,1070)),1,0,44⟩
/-- Rotation entry 3458 in the panel certificates modulo 73. -/
def e73_3458 : Entry := ⟨((-180,-1065,180),(873,-36,660),(-636,252,855)),0,1,10⟩
/-- Rotation entry 3459 in the panel certificates modulo 73. -/
def e73_3459 : Entry := ⟨((-972,-495,-96),(504,-960,-153),(15,180,-1080)),0,2,9⟩
/-- Rotation entry 3460 in the panel certificates modulo 73. -/
def e73_3460 : Entry := ⟨((-855,252,636),(660,36,873),(-180,-1065,180)),0,5,10⟩
/-- Rotation entry 3461 in the panel certificates modulo 73. -/
def e73_3461 : Entry := ⟨((-730,730,-365),(-730,-365,730),(365,730,730)),4,0,0⟩
/-- Rotation entry 3462 in the panel certificates modulo 73. -/
def e73_3462 : Entry := ⟨((0,1095,0),(876,0,-657),(-657,0,-876)),0,2,0⟩
/-- Rotation entry 3463 in the panel certificates modulo 73. -/
def e73_3463 : Entry := ⟨((15,180,-1080),(1080,-180,-15),(180,1065,180)),0,0,9⟩
/-- Rotation entry 3464 in the panel certificates modulo 73. -/
def e73_3464 : Entry := ⟨((1095,0,0),(0,720,-825),(0,825,720)),0,0,17⟩
/-- Rotation entry 3465 in the panel certificates modulo 73. -/
def e73_3465 : Entry := ⟨((-540,120,945),(420,-945,360),(855,540,420)),0,0,19⟩
/-- Rotation entry 3466 in the panel certificates modulo 73. -/
def e73_3466 : Entry := ⟨((420,945,-360),(855,-540,-420),(-540,-120,-945)),0,0,22⟩
/-- Rotation entry 3467 in the panel certificates modulo 73. -/
def e73_3467 : Entry := ⟨((420,540,-855),(-945,-120,-540),(-360,945,420)),0,0,26⟩
/-- Rotation entry 3468 in the panel certificates modulo 73. -/
def e73_3468 : Entry := ⟨((540,945,120),(855,-420,-540),(-420,360,-945)),0,0,39⟩
/-- Rotation entry 3469 in the panel certificates modulo 73. -/
def e73_3469 : Entry := ⟨((420,945,360),(-540,-120,945),(855,-540,420)),0,0,40⟩
/-- Rotation entry 3470 in the panel certificates modulo 73. -/
def e73_3470 : Entry := ⟨((540,-120,945),(420,-945,-360),(855,540,-420)),0,0,41⟩
/-- Rotation entry 3471 in the panel certificates modulo 73. -/
def e73_3471 : Entry := ⟨((660,180,855),(720,495,-660),(-495,960,180)),0,0,50⟩
/-- Rotation entry 3472 in the panel certificates modulo 73. -/
def e73_3472 : Entry := ⟨((855,-180,660),(660,495,-720),(-180,960,495)),0,0,56⟩
/-- Rotation entry 3473 in the panel certificates modulo 73. -/
def e73_3473 : Entry := ⟨((180,960,-495),(-660,495,720),(855,180,660)),0,0,58⟩
/-- Rotation entry 3474 in the panel certificates modulo 73. -/
def e73_3474 : Entry := ⟨((180,960,495),(660,-495,720),(855,180,-660)),0,0,61⟩
/-- Rotation entry 3475 in the panel certificates modulo 73. -/
def e73_3475 : Entry := ⟨((180,660,-855),(-960,495,180),(495,720,660)),0,0,63⟩
/-- Rotation entry 3476 in the panel certificates modulo 73. -/
def e73_3476 : Entry := ⟨((1080,135,120),(135,-120,-1080),(-120,1080,-135)),0,0,73⟩
/-- Rotation entry 3477 in the panel certificates modulo 73. -/
def e73_3477 : Entry := ⟨((-115,770,-770),(-770,-605,-490),(770,-490,-605)),2,0,14⟩
/-- Rotation entry 3478 in the panel certificates modulo 73. -/
def e73_3478 : Entry := ⟨((-370,1010,205),(-1030,-355,-110),(35,230,-1070)),2,0,25⟩
/-- Rotation entry 3479 in the panel certificates modulo 73. -/
def e73_3479 : Entry := ⟨((-125,1030,350),(-530,250,-925),(-950,-275,470)),2,0,28⟩
/-- Rotation entry 3480 in the panel certificates modulo 73. -/
def e73_3480 : Entry := ⟨((-355,110,1030),(-230,-1070,35),(1010,-205,370)),2,0,30⟩
/-- Rotation entry 3481 in the panel certificates modulo 73. -/
def e73_3481 : Entry := ⟨((950,470,-275),(-125,-350,-1030),(-530,925,-250)),2,0,38⟩
/-- Rotation entry 3482 in the panel certificates modulo 73. -/
def e73_3482 : Entry := ⟨((-685,530,670),(-770,-755,-190),(-370,590,-845)),2,0,44⟩
/-- Rotation entry 3483 in the panel certificates modulo 73. -/
def e73_3483 : Entry := ⟨((110,1070,205),(-1030,35,370),(-355,230,-1010)),2,0,48⟩
/-- Rotation entry 3484 in the panel certificates modulo 73. -/
def e73_3484 : Entry := ⟨((685,670,530),(370,-845,590),(-770,190,755)),2,0,64⟩
/-- Rotation entry 3485 in the panel certificates modulo 73. -/
def e73_3485 : Entry := ⟨((-530,-125,950),(925,-350,470),(250,1030,275)),2,0,66⟩
/-- Rotation entry 3486 in the panel certificates modulo 73. -/
def e73_3486 : Entry := ⟨((590,530,-755),(-370,-685,-770),(-845,670,-190)),2,0,69⟩
/-- Rotation entry 3487 in the panel certificates modulo 73. -/
def e73_3487 : Entry := ⟨((845,-190,670),(590,755,-530),(-370,770,685)),2,0,71⟩
/-- Rotation entry 3488 in the panel certificates modulo 73. -/
def e73_3488 : Entry := ⟨((685,370,770),(-530,-590,755),(670,-845,-190)),2,0,74⟩
/-- Rotation entry 3489 in the panel certificates modulo 73. -/
def e73_3489 : Entry := ⟨((-873,660,-36),(180,180,-1065),(636,855,252)),0,3,5⟩
/-- Rotation entry 3490 in the panel certificates modulo 73. -/
def e73_3490 : Entry := ⟨((-420,855,-540),(-972,-180,471),(279,660,828)),0,3,32⟩
/-- Rotation entry 3491 in the panel certificates modulo 73. -/
def e73_3491 : Entry := ⟨((783,756,-120),(744,-792,-135),(-180,15,-1080)),0,4,13⟩
/-- Rotation entry 3492 in the panel certificates modulo 73. -/
def e73_3492 : Entry := ⟨((945,540,120),(552,-936,-135),(36,177,-1080)),0,4,32⟩
/-- Rotation entry 3493 in the panel certificates modulo 73. -/
def e73_3493 : Entry := ⟨((-120,756,783),(-135,-792,744),(1080,-15,180)),0,5,5⟩
/-- Rotation entry 3494 in the panel certificates modulo 73. -/
def e73_3494 : Entry := ⟨((-495,972,96),(-960,-504,153),(-180,15,-1080)),0,5,13⟩
/-- Rotation entry 3495 in the panel certificates modulo 73. -/
def e73_3495 : Entry := ⟨((945,540,120),(120,-432,999),(-540,849,432)),0,5,32⟩
/-- Rotation entry 3496 in the panel certificates modulo 73. -/
def e73_3496 : Entry := ⟨((-495,660,-720),(-960,-180,495),(180,855,660)),0,0,65⟩
/-- Rotation entry 3497 in the panel certificates modulo 73. -/
def e73_3497 : Entry := ⟨((120,-135,1080),(-135,-1080,-120),(1080,-120,-135)),0,0,67⟩
/-- Rotation entry 3498 in the panel certificates modulo 73. -/
def e73_3498 : Entry := ⟨((-845,250,650),(-650,-650,-595),(-250,845,-650)),2,0,5⟩
/-- Rotation entry 3499 in the panel certificates modulo 73. -/
def e73_3499 : Entry := ⟨((310,1030,-205),(730,-365,-730),(-755,70,-790)),2,0,29⟩
/-- Rotation entry 3500 in the panel certificates modulo 73. -/
def e73_3500 : Entry := ⟨((-360,420,945),(1008,-81,420),(231,1008,-360)),0,1,32⟩
/-- Rotation entry 3501 in the panel certificates modulo 73. -/
def e73_3501 : Entry := ⟨((636,873,-180),(-252,-36,-1065),(855,-660,-180)),0,1,57⟩
/-- Rotation entry 3502 in the panel certificates modulo 73. -/
def e73_3502 : Entry := ⟨((-180,15,1080),(-744,792,-135),(783,756,120)),0,4,14⟩
/-- Rotation entry 3503 in the panel certificates modulo 73. -/
def e73_3503 : Entry := ⟨((180,1080,15),(960,-153,-504),(495,-96,972)),0,5,14⟩
/-- Rotation entry 3504 in the panel certificates modulo 73. -/
def e73_3504 : Entry := ⟨((-530,835,470),(-499,218,-950),(818,674,-275)),2,1,13⟩
/-- Rotation entry 3505 in the panel certificates modulo 73. -/
def e73_3505 : Entry := ⟨((1080,-15,180),(15,-1080,-180),(180,180,-1065)),0,0,5⟩
/-- Rotation entry 3506 in the panel certificates modulo 73. -/
def e73_3506 : Entry := ⟨((120,945,540),(-540,-420,855),(945,-360,420)),0,0,35⟩
/-- Rotation entry 3507 in the panel certificates modulo 73. -/
def e73_3507 : Entry := ⟨((-120,1080,135),(135,-120,1080),(1080,135,-120)),0,0,69⟩
/-- Rotation entry 3508 in the panel certificates modulo 73. -/
def e73_3508 : Entry := ⟨((-355,890,-530),(-790,-595,-470),(-670,230,835)),2,0,41⟩
/-- Rotation entry 3509 in the panel certificates modulo 73. -/
def e73_3509 : Entry := ⟨((670,685,530),(845,-370,-590),(-190,770,-755)),2,0,56⟩
/-- Rotation entry 3510 in the panel certificates modulo 73. -/
def e73_3510 : Entry := ⟨((-70,1085,130),(605,-70,910),(-910,-130,595)),2,0,57⟩
/-- Rotation entry 3511 in the panel certificates modulo 73. -/
def e73_3511 : Entry := ⟨((250,1030,275),(925,-350,470),(-530,-125,950)),2,0,66⟩
/-- Rotation entry 3512 in the panel certificates modulo 73. -/
def e73_3512 : Entry := ⟨((590,755,-530),(845,-190,670),(370,-770,-685)),2,0,71⟩
/-- Rotation entry 3513 in the panel certificates modulo 73. -/
def e73_3513 : Entry := ⟨((495,876,-432),(660,-657,-576),(-720,0,-825)),0,5,3⟩
/-- Rotation entry 3514 in the panel certificates modulo 73. -/
def e73_3514 : Entry := ⟨((660,873,-36),(855,-636,252),(-180,180,1065)),0,5,11⟩
/-- Rotation entry 3515 in the panel certificates modulo 73. -/
def e73_3515 : Entry := ⟨((-660,828,279),(-855,-540,-420),(-180,-471,972)),0,5,19⟩
/-- Rotation entry 3516 in the panel certificates modulo 73. -/
def e73_3516 : Entry := ⟨((855,684,12),(420,-540,855),(-540,663,684)),0,5,27⟩
/-- Rotation entry 3517 in the panel certificates modulo 73. -/
def e73_3517 : Entry := ⟨((-180,1041,288),(-960,-288,441),(-495,180,-960)),0,5,47⟩
/-- Rotation entry 3518 in the panel certificates modulo 73. -/
def e73_3518 : Entry := ⟨((790,730,-205),(-397,146,-1010),(-646,803,370)),2,4,3⟩
/-- Rotation entry 3519 in the panel certificates modulo 73. -/
def e73_3519 : Entry := ⟨((989,398,250),(470,-835,-530),(2,-586,925)),2,4,11⟩
/-- Rotation entry 3520 in the panel certificates modulo 73. -/
def e73_3520 : Entry := ⟨((-29,922,590),(-1010,205,-370),(-422,-554,845)),2,4,30⟩
/-- Rotation entry 3521 in the panel certificates modulo 73. -/
def e73_3521 : Entry := ⟨((931,-458,350),(370,-35,-1030),(442,994,125)),2,4,47⟩
/-- Rotation entry 3522 in the panel certificates modulo 73. -/
def e73_3522 : Entry := ⟨((778,-29,770),(-755,190,770),(154,1078,-115)),2,4,52⟩
/-- Rotation entry 3523 in the panel certificates modulo 73. -/
def e73_3523 : Entry := ⟨((910,595,-130),(442,-806,-595),(-419,442,-910)),2,4,58⟩
/-- Rotation entry 3524 in the panel certificates modulo 73. -/
def e73_3524 : Entry := ⟨((13,1066,-250),(-866,163,650),(-670,-190,-845)),2,4,68⟩
/-- Rotation entry 3525 in the panel certificates modulo 73. -/
def e73_3525 : Entry := ⟨((790,733,194),(355,-110,-1030),(670,-806,317)),2,5,30⟩
/-- Rotation entry 3526 in the panel certificates modulo 73. -/
def e73_3526 : Entry := ⟨((190,670,845),(-770,685,-370),(755,530,-590)),2,0,70⟩
/-- Rotation entry 3527 in the panel certificates modulo 73. -/
def e73_3527 : Entry := ⟨((-135,1080,-120),(-552,36,945),(936,177,540)),0,4,71⟩
/-- Rotation entry 3528 in the panel certificates modulo 73. -/
def e73_3528 : Entry := ⟨((-945,552,36),(-120,-135,-1080),(540,936,-177)),0,5,71⟩
/-- Rotation entry 3529 in the panel certificates modulo 73. -/
def e73_3529 : Entry := ⟨((770,770,115),(490,-605,770),(-605,490,770)),2,0,6⟩
/-- Rotation entry 3530 in the panel certificates modulo 73. -/
def e73_3530 : Entry := ⟨((-1065,180,180),(36,873,-660),(252,636,855)),0,1,13⟩
/-- Rotation entry 3531 in the panel certificates modulo 73. -/
def e73_3531 : Entry := ⟨((999,432,-120),(-432,849,-540),(-120,540,945)),0,1,24⟩
/-- Rotation entry 3532 in the panel certificates modulo 73. -/
def e73_3532 : Entry := ⟨((471,180,972),(-540,-855,420),(828,-660,-279)),0,3,24⟩
/-- Rotation entry 3533 in the panel certificates modulo 73. -/
def e73_3533 : Entry := ⟨((540,855,-420),(-684,12,-855),(-663,684,540)),0,4,24⟩
/-- Rotation entry 3534 in the panel certificates modulo 73. -/
def e73_3534 : Entry := ⟨((-120,540,945),(1080,177,36),(-135,936,-552)),0,5,24⟩
/-- Rotation entry 3535 in the panel certificates modulo 73. -/
def e73_3535 : Entry := ⟨((850,595,350),(-350,850,-595),(-595,350,850)),2,0,67⟩
/-- Rotation entry 3536 in the panel certificates modulo 73. -/
def e73_3536 : Entry := ⟨((-420,1008,-81),(-360,-231,-1008),(945,360,-420)),0,5,34⟩
/-- Rotation entry 3537 in the panel certificates modulo 73. -/
def e73_3537 : Entry := ⟨((850,595,350),(-595,350,850),(-350,850,-595)),2,0,67⟩
/-- Rotation entry 3538 in the panel certificates modulo 73. -/
def e73_3538 : Entry := ⟨((279,420,-972),(660,-855,-180),(828,540,471)),0,3,52⟩
/-- Rotation entry 3539 in the panel certificates modulo 73. -/
def e73_3539 : Entry := ⟨((660,720,495),(369,-792,660),(792,-231,-720)),0,4,57⟩
/-- Rotation entry 3540 in the panel certificates modulo 73. -/
def e73_3540 : Entry := ⟨((365,-730,730),(730,-365,-730),(730,730,365)),2,0,0⟩
/-- Rotation entry 3541 in the panel certificates modulo 73. -/
def e73_3541 : Entry := ⟨((945,-420,360),(120,-540,-945),(540,855,-420)),0,0,24⟩
/-- Rotation entry 3542 in the panel certificates modulo 73. -/
def e73_3542 : Entry := ⟨((70,910,605),(-1085,130,-70),(130,595,-910)),2,0,54⟩
/-- Rotation entry 3543 in the panel certificates modulo 73. -/
def e73_3543 : Entry := ⟨((-35,1030,-370),(1070,110,205),(-230,355,1010)),2,0,61⟩
/-- Rotation entry 3544 in the panel certificates modulo 73. -/
def e73_3544 : Entry := ⟨((1065,-180,-180),(36,873,-660),(252,636,855)),0,1,13⟩
/-- Rotation entry 3545 in the panel certificates modulo 73. -/
def e73_3545 : Entry := ⟨((1008,-81,420),(360,-420,-945),(-231,-1008,360)),0,1,32⟩
/-- Rotation entry 3546 in the panel certificates modulo 73. -/
def e73_3546 : Entry := ⟨((471,828,-540),(972,-279,420),(-180,660,855)),0,1,49⟩
/-- Rotation entry 3547 in the panel certificates modulo 73. -/
def e73_3547 : Entry := ⟨((960,495,-180),(-153,-96,-1080),(-504,972,-15)),0,4,49⟩
/-- Rotation entry 3548 in the panel certificates modulo 73. -/
def e73_3548 : Entry := ⟨((370,205,1010),(-35,-1070,230),(1030,-110,-355)),2,0,31⟩
/-- Rotation entry 3549 in the panel certificates modulo 73. -/
def e73_3549 : Entry := ⟨((135,-120,1080),(-744,783,180),(792,756,-15)),0,1,69⟩
/-- Rotation entry 3550 in the panel certificates modulo 73. -/
def e73_3550 : Entry := ⟨((-855,660,180),(420,279,972),(540,828,-471)),0,5,57⟩
/-- Rotation entry 3551 in the panel certificates modulo 73. -/
def e73_3551 : Entry := ⟨((-15,792,756),(180,-744,783),(-1080,-135,120)),0,5,69⟩
/-- Rotation entry 3552 in the panel certificates modulo 73. -/
def e73_3552 : Entry := ⟨((-845,670,-190),(-694,-835,142),(-58,230,1069)),2,3,69⟩
/-- Rotation entry 3553 in the panel certificates modulo 73. -/
def e73_3553 : Entry := ⟨((1070,35,-230),(-205,-370,-1010),(-110,1030,-355)),2,0,40⟩
/-- Rotation entry 3554 in the panel certificates modulo 73. -/
def e73_3554 : Entry := ⟨((-850,686,-77),(-595,-790,-470),(-350,-323,986)),2,5,24⟩
/-- Rotation entry 3555 in the panel certificates modulo 73. -/
def e73_3555 : Entry := ⟨((803,146,730),(146,1022,-365),(-730,365,730)),2,4,0⟩
/-- Rotation entry 3556 in the panel certificates modulo 73. -/
def e73_3556 : Entry := ⟨((125,350,1030),(950,470,-275),(530,-925,250)),2,0,38⟩
/-- Rotation entry 3557 in the panel certificates modulo 73. -/
def e73_3557 : Entry := ⟨((540,-420,855),(-684,-855,12),(-663,540,684)),0,3,34⟩
/-- Rotation entry 3558 in the panel certificates modulo 73. -/
def e73_3558 : Entry := ⟨((936,135,552),(177,-1080,-36),(540,120,-945)),0,3,40⟩
/-- Rotation entry 3559 in the panel certificates modulo 73. -/
def e73_3559 : Entry := ⟨((-120,540,945),(1080,177,36),(135,-936,552)),0,5,24⟩
/-- Rotation entry 3560 in the panel certificates modulo 73. -/
def e73_3560 : Entry := ⟨((-945,228,504),(-420,-945,-360),(360,-504,903)),0,5,40⟩
/-- Rotation entry 3561 in the panel certificates modulo 73. -/
def e73_3561 : Entry := ⟨((471,972,180),(-540,420,-855),(828,-279,-660)),0,4,34⟩
/-- Rotation entry 3562 in the panel certificates modulo 73. -/
def e73_3562 : Entry := ⟨((684,663,-540),(-855,540,-420),(12,684,855)),0,4,40⟩
/-- Rotation entry 3563 in the panel certificates modulo 73. -/
def e73_3563 : Entry := ⟨((-365,-146,1022),(-730,-730,-365),(730,-803,146)),2,5,0⟩
/-- Rotation entry 3564 in the panel certificates modulo 73. -/
def e73_3564 : Entry := ⟨((360,945,-420),(420,-540,-855),(-945,120,-540)),0,0,33⟩
/-- Rotation entry 3565 in the panel certificates modulo 73. -/
def e73_3565 : Entry := ⟨((670,790,-355),(230,-595,-890),(-835,470,-530)),2,0,12⟩
/-- Rotation entry 3566 in the panel certificates modulo 73. -/
def e73_3566 : Entry := ⟨((530,890,355),(470,-595,790),(835,-230,-670)),2,0,26⟩
/-- Rotation entry 3567 in the panel certificates modulo 73. -/
def e73_3567 : Entry := ⟨((470,350,925),(-950,-125,530),(-275,1030,-250)),2,0,60⟩
/-- Rotation entry 3568 in the panel certificates modulo 73. -/
def e73_3568 : Entry := ⟨((15,180,1080),(-972,-495,96),(-504,960,-153)),0,3,10⟩
/-- Rotation entry 3569 in the panel certificates modulo 73. -/
def e73_3569 : Entry := ⟨((684,-540,663),(-855,-420,540),(12,855,684)),0,3,20⟩
/-- Rotation entry 3570 in the panel certificates modulo 73. -/
def e73_3570 : Entry := ⟨((146,365,1022),(-730,-730,365),(803,-730,146)),1,3,0⟩
/-- Rotation entry 3571 in the panel certificates modulo 73. -/
def e73_3571 : Entry := ⟨((-730,365,-730),(-146,-1022,-365),(-803,-146,730)),1,4,0⟩
/-- Rotation entry 3572 in the panel certificates modulo 73. -/
def e73_3572 : Entry := ⟨((120,1080,-135),(135,120,1080),(1080,-135,-120)),0,0,72⟩
/-- Rotation entry 3573 in the panel certificates modulo 73. -/
def e73_3573 : Entry := ⟨((-595,230,890),(-790,-670,-355),(470,-835,530)),1,0,12⟩
/-- Rotation entry 3574 in the panel certificates modulo 73. -/
def e73_3574 : Entry := ⟨((730,730,-365),(310,205,1030),(-755,790,70)),1,0,28⟩
/-- Rotation entry 3575 in the panel certificates modulo 73. -/
def e73_3575 : Entry := ⟨((250,925,-530),(1030,-350,-125),(-275,-470,-950)),1,0,30⟩
/-- Rotation entry 3576 in the panel certificates modulo 73. -/
def e73_3576 : Entry := ⟨((230,1070,35),(-355,110,-1030),(1010,-205,-370)),1,0,32⟩
/-- Rotation entry 3577 in the panel certificates modulo 73. -/
def e73_3577 : Entry := ⟨((595,790,-470),(230,-670,-835),(-890,355,-530)),1,0,38⟩
/-- Rotation entry 3578 in the panel certificates modulo 73. -/
def e73_3578 : Entry := ⟨((845,590,-370),(-670,530,-685),(-190,755,770)),1,0,57⟩
/-- Rotation entry 3579 in the panel certificates modulo 73. -/
def e73_3579 : Entry := ⟨((-595,350,-850),(350,-850,-595),(850,595,-350)),1,0,74⟩
/-- Rotation entry 3580 in the panel certificates modulo 73. -/
def e73_3580 : Entry := ⟨((228,0,1071),(1071,0,-228),(0,1095,0)),0,3,2⟩
/-- Rotation entry 3581 in the panel certificates modulo 73. -/
def e73_3581 : Entry := ⟨((-15,1080,-180),(756,-120,-783),(-792,-135,-744)),0,3,6⟩
/-- Rotation entry 3582 in the panel certificates modulo 73. -/
def e73_3582 : Entry := ⟨((960,180,495),(504,-15,-972),(-153,1080,-96)),0,3,48⟩
/-- Rotation entry 3583 in the panel certificates modulo 73. -/
def e73_3583 : Entry := ⟨((-660,855,180),(-828,-540,-471),(-279,-420,972)),0,3,52⟩
/-- Rotation entry 3584 in the panel certificates modulo 73. -/
def e73_3584 : Entry := ⟨((-36,945,-552),(177,-540,-936),(1080,120,135)),0,3,70⟩
/-- Rotation entry 3585 in the panel certificates modulo 73. -/
def e73_3585 : Entry := ⟨((-595,470,-790),(-718,350,749),(574,925,118)),1,3,25⟩
/-- Rotation entry 3586 in the panel certificates modulo 73. -/
def e73_3586 : Entry := ⟨((-720,0,825),(0,-1095,0),(825,0,720)),0,0,2⟩
/-- Rotation entry 3587 in the panel certificates modulo 73. -/
def e73_3587 : Entry := ⟨((-504,360,-903),(228,-945,-504),(-945,-420,360)),0,3,29⟩
/-- Rotation entry 3588 in the panel certificates modulo 73. -/
def e73_3588 : Entry := ⟨((370,685,-770),(845,-670,-190),(-590,-530,-755)),1,0,73⟩
/-- Rotation entry 3589 in the panel certificates modulo 73. -/
def e73_3589 : Entry := ⟨((755,770,-190),(530,-685,-670),(-590,370,-845)),1,0,51⟩
/-- Rotation entry 3590 in the panel certificates modulo 73. -/
def e73_3590 : Entry := ⟨((70,790,-755),(365,-730,-730),(-1030,-205,-310)),1,0,20⟩
/-- Rotation entry 3591 in the panel certificates modulo 73. -/
def e73_3591 : Entry := ⟨((125,530,950),(1030,250,-275),(-350,925,-470)),1,0,54⟩
/-- Rotation entry 3592 in the panel certificates modulo 73. -/
def e73_3592 : Entry := ⟨((-890,355,-530),(230,-670,-835),(595,790,-470)),1,0,38⟩
/-- Rotation entry 3593 in the panel certificates modulo 73. -/
def e73_3593 : Entry := ⟨((36,1065,252),(660,180,-855),(873,-180,636)),0,3,51⟩
/-- Rotation entry 3594 in the panel certificates modulo 73. -/
def e73_3594 : Entry := ⟨((-595,470,-790),(718,-350,-749),(574,925,118)),1,3,25⟩
/-- Rotation entry 3595 in the panel certificates modulo 73. -/
def e73_3595 : Entry := ⟨((-1030,-205,-310),(365,-730,-730),(70,790,-755)),1,0,20⟩
/-- Rotation entry 3596 in the panel certificates modulo 73. -/
def e73_3596 : Entry := ⟨((790,670,355),(470,-835,530),(-595,230,890)),1,0,12⟩
/-- Rotation entry 3597 in the panel certificates modulo 73. -/
def e73_3597 : Entry := ⟨((-670,530,-685),(845,590,-370),(190,-755,-770)),1,0,57⟩
/-- Rotation entry 3598 in the panel certificates modulo 73. -/
def e73_3598 : Entry := ⟨((-540,-420,-855),(663,540,-684),(-684,855,12)),0,3,25⟩
/-- Rotation entry 3599 in the panel certificates modulo 73. -/
def e73_3599 : Entry := ⟨((146,730,-803),(-365,-730,-730),(-1022,365,146)),4,3,0⟩
/-- Rotation entry 3600 in the panel certificates modulo 73. -/
def e73_3600 : Entry := ⟨((365,730,730),(146,-803,730),(1022,-146,-365)),4,4,0⟩
/-- Rotation entry 3601 in the panel certificates modulo 73. -/
def e73_3601 : Entry := ⟨((530,950,125),(-250,275,-1030),(-925,470,350)),1,0,64⟩
/-- Rotation entry 3602 in the panel certificates modulo 73. -/
def e73_3602 : Entry := ⟨((-999,120,432),(-432,-540,-849),(120,-945,540)),0,3,28⟩
/-- Rotation entry 3603 in the panel certificates modulo 73. -/
def e73_3603 : Entry := ⟨((-540,-120,945),(-936,-135,-552),(-177,1080,36)),0,3,40⟩
/-- Rotation entry 3604 in the panel certificates modulo 73. -/
def e73_3604 : Entry := ⟨((-432,825,576),(-876,0,-657),(-495,-720,660)),0,3,44⟩
/-- Rotation entry 3605 in the panel certificates modulo 73. -/
def e73_3605 : Entry := ⟨((-1030,-205,-310),(163,-1070,166),(-334,110,1037)),1,3,20⟩
/-- Rotation entry 3606 in the panel certificates modulo 73. -/
def e73_3606 : Entry := ⟨((365,-730,-730),(730,-365,730),(-730,-730,365)),1,0,0⟩
/-- Rotation entry 3607 in the panel certificates modulo 73. -/
def e73_3607 : Entry := ⟨((876,0,-657),(0,1095,0),(657,0,876)),0,2,0⟩
/-- Rotation entry 3608 in the panel certificates modulo 73. -/
def e73_3608 : Entry := ⟨((0,-876,657),(-1095,0,0),(0,-657,-876)),0,5,0⟩
/-- Rotation entry 3609 in the panel certificates modulo 73. -/
def e73_3609 : Entry := ⟨((1080,15,-180),(-180,180,-1065),(15,1080,180)),0,0,12⟩
/-- Rotation entry 3610 in the panel certificates modulo 73. -/
def e73_3610 : Entry := ⟨((-180,15,1080),(-1065,180,-180),(-180,-1080,-15)),0,0,14⟩
/-- Rotation entry 3611 in the panel certificates modulo 73. -/
def e73_3611 : Entry := ⟨((120,-945,540),(540,-420,-855),(945,360,420)),0,0,28⟩
/-- Rotation entry 3612 in the panel certificates modulo 73. -/
def e73_3612 : Entry := ⟨((360,-420,945),(-945,-540,120),(420,-855,-540)),0,0,30⟩
/-- Rotation entry 3613 in the panel certificates modulo 73. -/
def e73_3613 : Entry := ⟨((-180,-495,960),(-660,-720,-495),(855,-660,-180)),0,0,57⟩
/-- Rotation entry 3614 in the panel certificates modulo 73. -/
def e73_3614 : Entry := ⟨((530,835,470),(890,-230,-595),(-355,670,-790)),3,0,16⟩
/-- Rotation entry 3615 in the panel certificates modulo 73. -/
def e73_3615 : Entry := ⟨((-370,205,1010),(-1030,-110,-355),(35,-1070,230)),3,0,38⟩
/-- Rotation entry 3616 in the panel certificates modulo 73. -/
def e73_3616 : Entry := ⟨((70,605,910),(-1085,-70,130),(130,-910,595)),3,0,47⟩
/-- Rotation entry 3617 in the panel certificates modulo 73. -/
def e73_3617 : Entry := ⟨((685,530,670),(370,590,-845),(-770,755,190)),3,0,49⟩
/-- Rotation entry 3618 in the panel certificates modulo 73. -/
def e73_3618 : Entry := ⟨((-35,-370,1030),(1070,205,110),(-230,1010,355)),3,0,55⟩
/-- Rotation entry 3619 in the panel certificates modulo 73. -/
def e73_3619 : Entry := ⟨((-685,670,530),(-770,-190,-755),(-370,-845,590)),3,0,65⟩
/-- Rotation entry 3620 in the panel certificates modulo 73. -/
def e73_3620 : Entry := ⟨((110,205,1070),(-1030,370,35),(-355,-1010,230)),3,0,66⟩
/-- Rotation entry 3621 in the panel certificates modulo 73. -/
def e73_3621 : Entry := ⟨((1065,-180,-180),(36,-660,873),(252,855,636)),0,2,13⟩
/-- Rotation entry 3622 in the panel certificates modulo 73. -/
def e73_3622 : Entry := ⟨((-360,945,420),(1008,420,-81),(231,-360,1008)),0,2,26⟩
/-- Rotation entry 3623 in the panel certificates modulo 73. -/
def e73_3623 : Entry := ⟨((636,-180,873),(-252,-1065,-36),(855,-180,-660)),0,2,59⟩
/-- Rotation entry 3624 in the panel certificates modulo 73. -/
def e73_3624 : Entry := ⟨((471,-540,828),(972,420,-279),(-180,855,660)),0,2,64⟩
/-- Rotation entry 3625 in the panel certificates modulo 73. -/
def e73_3625 : Entry := ⟨((-180,1080,15),(-744,-135,792),(783,120,756)),0,3,15⟩
/-- Rotation entry 3626 in the panel certificates modulo 73. -/
def e73_3626 : Entry := ⟨((945,120,540),(552,-135,-936),(36,-1080,177)),0,3,26⟩
/-- Rotation entry 3627 in the panel certificates modulo 73. -/
def e73_3627 : Entry := ⟨((-420,-540,855),(-972,471,-180),(279,828,660)),0,4,26⟩
/-- Rotation entry 3628 in the panel certificates modulo 73. -/
def e73_3628 : Entry := ⟨((660,495,720),(576,432,-825),(-657,876,0)),0,4,59⟩
/-- Rotation entry 3629 in the panel certificates modulo 73. -/
def e73_3629 : Entry := ⟨((-441,288,960),(-288,-1041,180),(-960,180,-495)),0,4,64⟩
/-- Rotation entry 3630 in the panel certificates modulo 73. -/
def e73_3630 : Entry := ⟨((-495,96,972),(-960,153,-504),(-180,-1080,15)),0,6,13⟩
/-- Rotation entry 3631 in the panel certificates modulo 73. -/
def e73_3631 : Entry := ⟨((180,15,1080),(960,-504,-153),(495,972,-96)),0,6,15⟩
/-- Rotation entry 3632 in the panel certificates modulo 73. -/
def e73_3632 : Entry := ⟨((945,120,540),(120,999,-432),(-540,432,849)),0,6,26⟩
/-- Rotation entry 3633 in the panel certificates modulo 73. -/
def e73_3633 : Entry := ⟨((-855,180,660),(-420,-972,-279),(540,-471,828)),0,6,59⟩
/-- Rotation entry 3634 in the panel certificates modulo 73. -/
def e73_3634 : Entry := ⟨((-845,650,250),(-650,-595,-650),(-250,-650,845)),3,0,7⟩
/-- Rotation entry 3635 in the panel certificates modulo 73. -/
def e73_3635 : Entry := ⟨((684,855,-12),(-663,540,684),(540,-420,855)),0,3,34⟩
/-- Rotation entry 3636 in the panel certificates modulo 73. -/
def e73_3636 : Entry := ⟨((960,-180,495),(-153,-1080,-96),(-504,-15,972)),0,3,64⟩
/-- Rotation entry 3637 in the panel certificates modulo 73. -/
def e73_3637 : Entry := ⟨((-15,756,792),(180,783,-744),(-1080,120,-135)),0,6,74⟩
/-- Rotation entry 3638 in the panel certificates modulo 73. -/
def e73_3638 : Entry := ⟨((-845,-190,670),(-694,142,-835),(-58,1069,230)),3,4,74⟩
/-- Rotation entry 3639 in the panel certificates modulo 73. -/
def e73_3639 : Entry := ⟨((-850,-77,686),(-595,-470,-790),(-350,986,-323)),3,6,34⟩
/-- Rotation entry 3640 in the panel certificates modulo 73. -/
def e73_3640 : Entry := ⟨((770,115,770),(490,770,-605),(-605,770,490)),3,0,9⟩
/-- Rotation entry 3641 in the panel certificates modulo 73. -/
def e73_3641 : Entry := ⟨((135,1080,-120),(-744,180,783),(792,-15,756)),0,2,74⟩
/-- Rotation entry 3642 in the panel certificates modulo 73. -/
def e73_3642 : Entry := ⟨((125,1030,350),(950,-275,470),(530,250,-925)),3,0,25⟩
/-- Rotation entry 3643 in the panel certificates modulo 73. -/
def e73_3643 : Entry := ⟨((530,355,890),(470,790,-595),(835,-670,-230)),3,0,32⟩
/-- Rotation entry 3644 in the panel certificates modulo 73. -/
def e73_3644 : Entry := ⟨((250,275,1030),(925,470,-350),(-530,950,-125)),3,0,48⟩
/-- Rotation entry 3645 in the panel certificates modulo 73. -/
def e73_3645 : Entry := ⟨((950,-125,530),(275,1030,-250),(-470,350,925)),3,0,57⟩
/-- Rotation entry 3646 in the panel certificates modulo 73. -/
def e73_3646 : Entry := ⟨((470,925,350),(-950,530,-125),(-275,-250,1030)),3,0,58⟩
/-- Rotation entry 3647 in the panel certificates modulo 73. -/
def e73_3647 : Entry := ⟨((15,1080,180),(-972,96,-495),(-504,-153,960)),0,4,12⟩
/-- Rotation entry 3648 in the panel certificates modulo 73. -/
def e73_3648 : Entry := ⟨((-540,945,-120),(-936,-552,-135),(-177,36,1080)),0,4,20⟩
/-- Rotation entry 3649 in the panel certificates modulo 73. -/
def e73_3649 : Entry := ⟨((-945,504,228),(-420,-360,-945),(360,903,-504)),0,6,20⟩
/-- Rotation entry 3650 in the panel certificates modulo 73. -/
def e73_3650 : Entry := ⟨((-420,-81,1008),(-360,-1008,-231),(945,-420,360)),0,6,24⟩
/-- Rotation entry 3651 in the panel certificates modulo 73. -/
def e73_3651 : Entry := ⟨((-120,945,540),(1080,36,177),(135,552,-936)),0,6,34⟩
/-- Rotation entry 3652 in the panel certificates modulo 73. -/
def e73_3652 : Entry := ⟨((-744,-135,792),(180,-1080,-15),(-783,-120,-756)),0,3,15⟩
/-- Rotation entry 3653 in the panel certificates modulo 73. -/
def e73_3653 : Entry := ⟨((-530,470,835),(-499,-950,218),(818,-275,674)),3,2,13⟩
/-- Rotation entry 3654 in the panel certificates modulo 73. -/
def e73_3654 : Entry := ⟨((15,-1080,180),(1080,-15,-180),(180,180,1065)),0,0,6⟩
/-- Rotation entry 3655 in the panel certificates modulo 73. -/
def e73_3655 : Entry := ⟨((-115,-770,770),(-770,-490,-605),(770,-605,-490)),3,0,15⟩
/-- Rotation entry 3656 in the panel certificates modulo 73. -/
def e73_3656 : Entry := ⟨((950,-275,470),(125,1030,350),(-530,-250,925)),3,0,25⟩
/-- Rotation entry 3657 in the panel certificates modulo 73. -/
def e73_3657 : Entry := ⟨((-153,960,504),(-96,495,-972),(-1080,-180,15)),0,3,7⟩
/-- Rotation entry 3658 in the panel certificates modulo 73. -/
def e73_3658 : Entry := ⟨((-873,-36,660),(180,-1065,180),(636,252,855)),0,4,7⟩
/-- Rotation entry 3659 in the panel certificates modulo 73. -/
def e73_3659 : Entry := ⟨((-120,783,756),(-135,744,-792),(1080,180,-15)),0,6,7⟩
/-- Rotation entry 3660 in the panel certificates modulo 73. -/
def e73_3660 : Entry := ⟨((-70,130,1085),(605,910,-70),(-910,595,-130)),3,0,59⟩
/-- Rotation entry 3661 in the panel certificates modulo 73. -/
def e73_3661 : Entry := ⟨((670,530,685),(845,-590,-370),(-190,-755,770)),3,0,62⟩
/-- Rotation entry 3662 in the panel certificates modulo 73. -/
def e73_3662 : Entry := ⟨((590,-530,755),(845,670,-190),(370,-685,-770)),3,0,68⟩
/-- Rotation entry 3663 in the panel certificates modulo 73. -/
def e73_3663 : Entry := ⟨((849,540,-432),(-540,945,120),(432,120,999)),0,3,42⟩
/-- Rotation entry 3664 in the panel certificates modulo 73. -/
def e73_3664 : Entry := ⟨((495,-432,876),(660,-576,-657),(-720,-825,0)),0,6,4⟩
/-- Rotation entry 3665 in the panel certificates modulo 73. -/
def e73_3665 : Entry := ⟨((660,-36,873),(855,252,-636),(-180,1065,180)),0,6,8⟩
/-- Rotation entry 3666 in the panel certificates modulo 73. -/
def e73_3666 : Entry := ⟨((855,12,684),(420,855,-540),(-540,684,663)),0,6,37⟩
/-- Rotation entry 3667 in the panel certificates modulo 73. -/
def e73_3667 : Entry := ⟨((-660,279,828),(-855,-420,-540),(-180,972,-471)),0,6,42⟩
/-- Rotation entry 3668 in the panel certificates modulo 73. -/
def e73_3668 : Entry := ⟨((720,-495,660),(-825,-432,576),(0,876,657)),0,6,43⟩
/-- Rotation entry 3669 in the panel certificates modulo 73. -/
def e73_3669 : Entry := ⟨((-180,288,1041),(-960,441,-288),(-495,-960,180)),0,6,54⟩
/-- Rotation entry 3670 in the panel certificates modulo 73. -/
def e73_3670 : Entry := ⟨((15,756,792),(-180,783,-744),(-1080,-120,135)),0,6,71⟩
/-- Rotation entry 3671 in the panel certificates modulo 73. -/
def e73_3671 : Entry := ⟨((790,-205,730),(-397,-1010,146),(-646,370,803)),3,3,4⟩
/-- Rotation entry 3672 in the panel certificates modulo 73. -/
def e73_3672 : Entry := ⟨((989,250,398),(470,-530,-835),(2,925,-586)),3,3,8⟩
/-- Rotation entry 3673 in the panel certificates modulo 73. -/
def e73_3673 : Entry := ⟨((-29,590,922),(-1010,-370,205),(-422,845,-554)),3,3,33⟩
/-- Rotation entry 3674 in the panel certificates modulo 73. -/
def e73_3674 : Entry := ⟨((778,770,-29),(-755,770,190),(154,-115,1078)),3,3,43⟩
/-- Rotation entry 3675 in the panel certificates modulo 73. -/
def e73_3675 : Entry := ⟨((931,350,-458),(370,-1030,-35),(442,125,994)),3,3,54⟩
/-- Rotation entry 3676 in the panel certificates modulo 73. -/
def e73_3676 : Entry := ⟨((910,-130,595),(442,-595,-806),(-419,-910,442)),3,3,60⟩
/-- Rotation entry 3677 in the panel certificates modulo 73. -/
def e73_3677 : Entry := ⟨((13,-250,1066),(-866,650,163),(-670,-845,-190)),3,3,71⟩
/-- Rotation entry 3678 in the panel certificates modulo 73. -/
def e73_3678 : Entry := ⟨((790,194,733),(355,-1030,-110),(670,317,-806)),3,6,33⟩
/-- Rotation entry 3679 in the panel certificates modulo 73. -/
def e73_3679 : Entry := ⟨((-1065,180,180),(36,-660,873),(252,855,636)),0,2,13⟩
/-- Rotation entry 3680 in the panel certificates modulo 73. -/
def e73_3680 : Entry := ⟨((146,-365,1022),(803,730,146),(-730,730,365)),3,3,0⟩
/-- Rotation entry 3681 in the panel certificates modulo 73. -/
def e73_3681 : Entry := ⟨((850,350,595),(-350,-595,850),(-595,850,350)),3,0,72⟩
/-- Rotation entry 3682 in the panel certificates modulo 73. -/
def e73_3682 : Entry := ⟨((360,420,945),(-420,-855,540),(945,-540,-120)),0,0,37⟩
/-- Rotation entry 3683 in the panel certificates modulo 73. -/
def e73_3683 : Entry := ⟨((850,350,595),(-595,850,350),(-350,-595,850)),3,0,72⟩
/-- Rotation entry 3684 in the panel certificates modulo 73. -/
def e73_3684 : Entry := ⟨((279,-972,420),(660,-180,-855),(828,471,540)),0,4,43⟩
/-- Rotation entry 3685 in the panel certificates modulo 73. -/
def e73_3685 : Entry := ⟨((190,845,670),(-770,-370,685),(755,-590,530)),3,0,73⟩
/-- Rotation entry 3686 in the panel certificates modulo 73. -/
def e73_3686 : Entry := ⟨((-135,-120,1080),(-552,945,36),(936,540,177)),0,3,68⟩
/-- Rotation entry 3687 in the panel certificates modulo 73. -/
def e73_3687 : Entry := ⟨((-945,36,552),(-120,-1080,-135),(540,-177,936)),0,6,68⟩
/-- Rotation entry 3688 in the panel certificates modulo 73. -/
def e73_3688 : Entry := ⟨((-442,595,806),(419,910,-442),(-910,130,-595)),3,3,60⟩
/-- Rotation entry 3689 in the panel certificates modulo 73. -/
def e73_3689 : Entry := ⟨((-925,-250,530),(350,-1030,125),(470,275,950)),1,0,21⟩
/-- Rotation entry 3690 in the panel certificates modulo 73. -/
def e73_3690 : Entry := ⟨((230,35,1070),(-355,-1030,110),(1010,-370,-205)),1,0,26⟩
/-- Rotation entry 3691 in the panel certificates modulo 73. -/
def e73_3691 : Entry := ⟨((730,-365,730),(310,1030,205),(-755,70,790)),1,0,31⟩
/-- Rotation entry 3692 in the panel certificates modulo 73. -/
def e73_3692 : Entry := ⟨((130,595,910),(-70,-910,605),(1085,-130,-70)),1,0,43⟩
/-- Rotation entry 3693 in the panel certificates modulo 73. -/
def e73_3693 : Entry := ⟨((-595,-850,350),(350,-595,-850),(850,-350,595)),1,0,69⟩
/-- Rotation entry 3694 in the panel certificates modulo 73. -/
def e73_3694 : Entry := ⟨((960,495,180),(504,-972,-15),(-153,-96,1080)),0,4,66⟩
/-- Rotation entry 3695 in the panel certificates modulo 73. -/
def e73_3695 : Entry := ⟨((-135,1080,120),(-552,36,-945),(-936,-177,540)),0,4,70⟩
/-- Rotation entry 3696 in the panel certificates modulo 73. -/
def e73_3696 : Entry := ⟨((-36,-552,945),(177,-936,-540),(1080,135,120)),0,4,73⟩
/-- Rotation entry 3697 in the panel certificates modulo 73. -/
def e73_3697 : Entry := ⟨((-595,-790,470),(718,-749,-350),(574,118,925)),1,4,38⟩
/-- Rotation entry 3698 in the panel certificates modulo 73. -/
def e73_3698 : Entry := ⟨((70,-755,790),(365,-730,-730),(-1030,-310,-205)),1,0,40⟩
/-- Rotation entry 3699 in the panel certificates modulo 73. -/
def e73_3699 : Entry := ⟨((125,950,530),(1030,-275,250),(-350,-470,925)),1,0,47⟩
/-- Rotation entry 3700 in the panel certificates modulo 73. -/
def e73_3700 : Entry := ⟨((420,-540,855),(945,-120,-540),(360,945,420)),0,0,27⟩
/-- Rotation entry 3701 in the panel certificates modulo 73. -/
def e73_3701 : Entry := ⟨((-660,180,855),(-828,-471,-540),(-279,972,-420)),0,4,43⟩
/-- Rotation entry 3702 in the panel certificates modulo 73. -/
def e73_3702 : Entry := ⟨((370,-770,685),(845,-190,-670),(-590,-755,-530)),1,0,70⟩
/-- Rotation entry 3703 in the panel certificates modulo 73. -/
def e73_3703 : Entry := ⟨((755,-190,770),(530,-670,-685),(-590,-845,370)),1,0,46⟩
/-- Rotation entry 3704 in the panel certificates modulo 73. -/
def e73_3704 : Entry := ⟨((-890,-530,355),(230,-835,-670),(595,-470,790)),1,0,25⟩
/-- Rotation entry 3705 in the panel certificates modulo 73. -/
def e73_3705 : Entry := ⟨((-999,432,120),(-432,-849,-540),(120,540,-945)),0,4,31⟩
/-- Rotation entry 3706 in the panel certificates modulo 73. -/
def e73_3706 : Entry := ⟨((-876,-657,0),(495,-660,720),(-432,576,825)),0,4,65⟩
/-- Rotation entry 3707 in the panel certificates modulo 73. -/
def e73_3707 : Entry := ⟨((-334,1037,110),(163,166,-1070),(-1030,-310,-205)),1,4,40⟩
/-- Rotation entry 3708 in the panel certificates modulo 73. -/
def e73_3708 : Entry := ⟨((36,252,1065),(660,-855,180),(873,636,-180)),0,4,46⟩
/-- Rotation entry 3709 in the panel certificates modulo 73. -/
def e73_3709 : Entry := ⟨((790,355,670),(470,530,-835),(-595,890,230)),1,0,10⟩
/-- Rotation entry 3710 in the panel certificates modulo 73. -/
def e73_3710 : Entry := ⟨((-670,-685,530),(845,-370,590),(190,-770,-755)),1,0,59⟩
/-- Rotation entry 3711 in the panel certificates modulo 73. -/
def e73_3711 : Entry := ⟨((-540,-855,-420),(663,-684,540),(-684,12,855)),0,4,38⟩
/-- Rotation entry 3712 in the panel certificates modulo 73. -/
def e73_3712 : Entry := ⟨((-876,-657,0),(0,0,-1095),(657,-876,0)),0,4,0⟩
/-- Rotation entry 3713 in the panel certificates modulo 73. -/
def e73_3713 : Entry := ⟨((365,730,730),(146,730,-803),(1022,-365,-146)),4,3,0⟩
/-- Rotation entry 3714 in the panel certificates modulo 73. -/
def e73_3714 : Entry := ⟨((146,-803,730),(-365,-730,-730),(-1022,146,365)),4,4,0⟩
/-- Rotation entry 3715 in the panel certificates modulo 73. -/
def e73_3715 : Entry := ⟨((-365,-730,-730),(146,730,-803),(1022,-365,-146)),4,3,0⟩
/-- Rotation entry 3716 in the panel certificates modulo 73. -/
def e73_3716 : Entry := ⟨((420,-540,-855),(360,945,-420),(945,-120,540)),0,0,33⟩
/-- Rotation entry 3717 in the panel certificates modulo 73. -/
def e73_3717 : Entry := ⟨((720,-660,-495),(-495,180,-960),(660,855,-180)),0,0,47⟩
/-- Rotation entry 3718 in the panel certificates modulo 73. -/
def e73_3718 : Entry := ⟨((490,-605,-770),(-770,-770,115),(605,-490,770)),1,0,5⟩
/-- Rotation entry 3719 in the panel certificates modulo 73. -/
def e73_3719 : Entry := ⟨((490,-770,-605),(-770,115,-770),(605,770,-490)),1,0,7⟩
/-- Rotation entry 3720 in the panel certificates modulo 73. -/
def e73_3720 : Entry := ⟨((835,-530,-470),(-230,-890,595),(-670,-355,-790)),1,0,8⟩
/-- Rotation entry 3721 in the panel certificates modulo 73. -/
def e73_3721 : Entry := ⟨((835,-470,-530),(-230,595,-890),(-670,-790,-355)),1,0,11⟩
/-- Rotation entry 3722 in the panel certificates modulo 73. -/
def e73_3722 : Entry := ⟨((650,845,-250),(-595,650,650),(650,-250,845)),1,0,16⟩
/-- Rotation entry 3723 in the panel certificates modulo 73. -/
def e73_3723 : Entry := ⟨((365,-730,-730),(-1030,-205,-310),(-70,-790,755)),1,0,20⟩
/-- Rotation entry 3724 in the panel certificates modulo 73. -/
def e73_3724 : Entry := ⟨((470,-790,-595),(-530,355,-890),(835,670,-230)),1,0,23⟩
/-- Rotation entry 3725 in the panel certificates modulo 73. -/
def e73_3725 : Entry := ⟨((230,-835,-670),(595,-470,790),(890,530,-355)),1,0,25⟩
/-- Rotation entry 3726 in the panel certificates modulo 73. -/
def e73_3726 : Entry := ⟨((730,730,-365),(-790,755,-70),(-205,-310,-1030)),1,0,27⟩
/-- Rotation entry 3727 in the panel certificates modulo 73. -/
def e73_3727 : Entry := ⟨((470,-595,-790),(-530,-890,355),(835,-230,670)),1,0,36⟩
/-- Rotation entry 3728 in the panel certificates modulo 73. -/
def e73_3728 : Entry := ⟨((730,-365,730),(-790,-70,755),(-205,-1030,-310)),1,0,37⟩
/-- Rotation entry 3729 in the panel certificates modulo 73. -/
def e73_3729 : Entry := ⟨((230,-670,-835),(595,790,-470),(890,-355,530)),1,0,38⟩
/-- Rotation entry 3730 in the panel certificates modulo 73. -/
def e73_3730 : Entry := ⟨((365,-730,-730),(70,-755,790),(1030,310,205)),1,0,40⟩
/-- Rotation entry 3731 in the panel certificates modulo 73. -/
def e73_3731 : Entry := ⟨((205,-110,-1070),(-370,-1030,35),(1010,-355,230)),1,0,50⟩
/-- Rotation entry 3732 in the panel certificates modulo 73. -/
def e73_3732 : Entry := ⟨((205,-1070,-110),(-370,35,-1030),(1010,230,-355)),1,0,53⟩
/-- Rotation entry 3733 in the panel certificates modulo 73. -/
def e73_3733 : Entry := ⟨((670,190,-845),(-685,770,-370),(-530,-755,-590)),1,0,72⟩
/-- Rotation entry 3734 in the panel certificates modulo 73. -/
def e73_3734 : Entry := ⟨((960,-153,-504),(180,1080,15),(-495,96,-972)),0,5,14⟩
/-- Rotation entry 3735 in the panel certificates modulo 73. -/
def e73_3735 : Entry := ⟨((960,153,504),(-495,-96,972),(-180,1080,15)),0,5,15⟩
/-- Rotation entry 3736 in the panel certificates modulo 73. -/
def e73_3736 : Entry := ⟨((1080,177,36),(-120,540,945),(-135,936,-552)),0,5,24⟩
/-- Rotation entry 3737 in the panel certificates modulo 73. -/
def e73_3737 : Entry := ⟨((-135,-552,-936),(-120,945,-540),(1080,36,-177)),0,5,28⟩
/-- Rotation entry 3738 in the panel certificates modulo 73. -/
def e73_3738 : Entry := ⟨((420,-1008,81),(-360,-231,-1008),(945,360,-420)),0,5,34⟩
/-- Rotation entry 3739 in the panel certificates modulo 73. -/
def e73_3739 : Entry := ⟨((945,504,-228),(-360,903,504),(-420,360,-945)),0,5,39⟩
/-- Rotation entry 3740 in the panel certificates modulo 73. -/
def e73_3740 : Entry := ⟨((1065,-36,252),(-180,-873,636),(180,-660,-855)),0,5,49⟩
/-- Rotation entry 3741 in the panel certificates modulo 73. -/
def e73_3741 : Entry := ⟨((945,-228,504),(-360,504,903),(-420,-945,360)),0,6,22⟩
/-- Rotation entry 3742 in the panel certificates modulo 73. -/
def e73_3742 : Entry := ⟨((1065,252,-36),(-180,636,-873),(180,-855,-660)),0,6,64⟩
/-- Rotation entry 3743 in the panel certificates modulo 73. -/
def e73_3743 : Entry := ⟨((790,-686,-323),(-470,-77,-986),(-595,-850,350)),1,5,69⟩
/-- Rotation entry 3744 in the panel certificates modulo 73. -/
def e73_3744 : Entry := ⟨((890,-34,-637),(-595,350,-850),(230,1037,266)),1,5,74⟩
/-- Rotation entry 3745 in the panel certificates modulo 73. -/
def e73_3745 : Entry := ⟨((1095,0,0),(0,720,825),(0,-825,720)),0,0,18⟩
/-- Rotation entry 3746 in the panel certificates modulo 73. -/
def e73_3746 : Entry := ⟨((495,-660,-720),(-960,-180,-495),(180,855,-660)),0,0,48⟩
/-- Rotation entry 3747 in the panel certificates modulo 73. -/
def e73_3747 : Entry := ⟨((890,-355,-530),(230,-670,835),(595,790,470)),2,0,24⟩
/-- Rotation entry 3748 in the panel certificates modulo 73. -/
def e73_3748 : Entry := ⟨((370,-1010,-205),(-1030,-355,-110),(35,230,-1070)),2,0,25⟩
/-- Rotation entry 3749 in the panel certificates modulo 73. -/
def e73_3749 : Entry := ⟨((125,-1030,-350),(-950,-275,470),(530,-250,925)),2,0,28⟩
/-- Rotation entry 3750 in the panel certificates modulo 73. -/
def e73_3750 : Entry := ⟨((310,205,-1030),(-755,790,-70),(730,730,365)),2,0,34⟩
/-- Rotation entry 3751 in the panel certificates modulo 73. -/
def e73_3751 : Entry := ⟨((1030,250,275),(-350,925,470),(125,530,-950)),2,0,43⟩
/-- Rotation entry 3752 in the panel certificates modulo 73. -/
def e73_3752 : Entry := ⟨((1010,230,355),(-370,35,1030),(205,-1070,110)),2,0,47⟩
/-- Rotation entry 3753 in the panel certificates modulo 73. -/
def e73_3753 : Entry := ⟨((755,-190,-770),(-590,-845,-370),(-530,670,-685)),2,0,52⟩
/-- Rotation entry 3754 in the panel certificates modulo 73. -/
def e73_3754 : Entry := ⟨((1085,-130,70),(70,910,605),(-130,-595,910)),2,0,54⟩
/-- Rotation entry 3755 in the panel certificates modulo 73. -/
def e73_3755 : Entry := ⟨((310,-1030,205),(-755,-70,790),(730,365,730)),3,0,24⟩
/-- Rotation entry 3756 in the panel certificates modulo 73. -/
def e73_3756 : Entry := ⟨((530,-890,-355),(835,230,670),(-470,-595,790)),3,0,27⟩
/-- Rotation entry 3757 in the panel certificates modulo 73. -/
def e73_3757 : Entry := ⟨((205,-1030,310),(-790,70,755),(-730,-365,-730)),3,0,30⟩
/-- Rotation entry 3758 in the panel certificates modulo 73. -/
def e73_3758 : Entry := ⟨((125,-350,-1030),(-950,470,-275),(530,925,-250)),3,0,31⟩
/-- Rotation entry 3759 in the panel certificates modulo 73. -/
def e73_3759 : Entry := ⟨((890,-530,-355),(230,835,-670),(595,470,790)),3,0,34⟩
/-- Rotation entry 3760 in the panel certificates modulo 73. -/
def e73_3760 : Entry := ⟨((370,-205,-1010),(-1030,-110,-355),(35,-1070,230)),3,0,38⟩
/-- Rotation entry 3761 in the panel certificates modulo 73. -/
def e73_3761 : Entry := ⟨((755,-770,-190),(-590,-370,-845),(-530,-685,670)),3,0,43⟩
/-- Rotation entry 3762 in the panel certificates modulo 73. -/
def e73_3762 : Entry := ⟨((1030,275,250),(-350,470,925),(125,-950,530)),3,0,52⟩
/-- Rotation entry 3763 in the panel certificates modulo 73. -/
def e73_3763 : Entry := ⟨((1010,355,230),(-370,1030,35),(205,110,-1070)),3,0,54⟩
/-- Rotation entry 3764 in the panel certificates modulo 73. -/
def e73_3764 : Entry := ⟨((1080,-36,177),(120,945,-540),(135,-552,-936)),0,5,25⟩
/-- Rotation entry 3765 in the panel certificates modulo 73. -/
def e73_3765 : Entry := ⟨((420,-855,-540),(-855,12,-684),(540,684,-663)),0,5,30⟩
/-- Rotation entry 3766 in the panel certificates modulo 73. -/
def e73_3766 : Entry := ⟨((945,-120,540),(540,432,-849),(120,-999,-432)),0,5,33⟩
/-- Rotation entry 3767 in the panel certificates modulo 73. -/
def e73_3767 : Entry := ⟨((180,-783,-744),(-1080,-120,-135),(-15,-756,792)),0,5,70⟩
/-- Rotation entry 3768 in the panel certificates modulo 73. -/
def e73_3768 : Entry := ⟨((945,36,-552),(540,177,936),(-120,1080,-135)),0,5,73⟩
/-- Rotation entry 3769 in the panel certificates modulo 73. -/
def e73_3769 : Entry := ⟨((1080,177,-36),(120,-540,945),(135,-936,-552)),0,6,38⟩
/-- Rotation entry 3770 in the panel certificates modulo 73. -/
def e73_3770 : Entry := ⟨((-730,-146,803),(730,365,730),(-365,1022,-146)),3,6,0⟩
/-- Rotation entry 3771 in the panel certificates modulo 73. -/
def e73_3771 : Entry := ⟨((-950,470,275),(530,925,250),(125,-350,1030)),4,0,29⟩
/-- Rotation entry 3772 in the panel certificates modulo 73. -/
def e73_3772 : Entry := ⟨((-950,275,470),(530,250,925),(125,1030,-350)),4,0,35⟩
/-- Rotation entry 3773 in the panel certificates modulo 73. -/
def e73_3773 : Entry := ⟨((230,355,-1010),(-35,-1030,-370),(-1070,110,-205)),4,0,59⟩
/-- Rotation entry 3774 in the panel certificates modulo 73. -/
def e73_3774 : Entry := ⟨((0,825,-720),(657,-576,-660),(-876,-432,-495)),0,4,18⟩
/-- Rotation entry 3775 in the panel certificates modulo 73. -/
def e73_3775 : Entry := ⟨((-663,684,540),(684,-12,855),(-540,-855,420)),0,4,24⟩
/-- Rotation entry 3776 in the panel certificates modulo 73. -/
def e73_3776 : Entry := ⟨((-540,120,-945),(849,-432,-540),(432,999,-120)),0,4,41⟩
/-- Rotation entry 3777 in the panel certificates modulo 73. -/
def e73_3777 : Entry := ⟨((-660,-495,720),(576,432,825),(-657,876,0)),0,4,56⟩
/-- Rotation entry 3778 in the panel certificates modulo 73. -/
def e73_3778 : Entry := ⟨((-1080,-15,-180),(135,-792,-744),(120,756,-783)),0,6,11⟩
/-- Rotation entry 3779 in the panel certificates modulo 73. -/
def e73_3779 : Entry := ⟨((-1095,0,0),(0,228,1071),(0,-1071,228)),0,6,17⟩
/-- Rotation entry 3780 in the panel certificates modulo 73. -/
def e73_3780 : Entry := ⟨((-890,-355,530),(-541,-62,-950),(-338,1034,125)),4,4,31⟩
/-- Rotation entry 3781 in the panel certificates modulo 73. -/
def e73_3781 : Entry := ⟨((-670,-806,-317),(-355,-110,1030),(-790,733,-194)),4,6,37⟩
/-- Rotation entry 3782 in the panel certificates modulo 73. -/
def e73_3782 : Entry := ⟨((-730,803,-146),(730,730,365),(-365,-146,1022)),2,5,0⟩
/-- Rotation entry 3783 in the panel certificates modulo 73. -/
def e73_3783 : Entry := ⟨((-205,790,730),(310,755,-730),(-1030,70,-365)),4,0,1⟩
/-- Rotation entry 3784 in the panel certificates modulo 73. -/
def e73_3784 : Entry := ⟨((-355,670,790),(530,835,-470),(-890,230,-595)),4,0,15⟩
/-- Rotation entry 3785 in the panel certificates modulo 73. -/
def e73_3785 : Entry := ⟨((-530,-925,-250),(125,-350,1030),(-950,470,275)),4,0,29⟩
/-- Rotation entry 3786 in the panel certificates modulo 73. -/
def e73_3786 : Entry := ⟨((230,-1010,355),(-35,-370,-1030),(-1070,-205,110)),4,0,57⟩
/-- Rotation entry 3787 in the panel certificates modulo 73. -/
def e73_3787 : Entry := ⟨((0,-720,825),(657,-660,-576),(-876,-495,-432)),0,3,17⟩
/-- Rotation entry 3788 in the panel certificates modulo 73. -/
def e73_3788 : Entry := ⟨((-540,-945,120),(849,-540,-432),(432,-120,999)),0,3,21⟩
/-- Rotation entry 3789 in the panel certificates modulo 73. -/
def e73_3789 : Entry := ⟨((-663,540,684),(684,855,-12),(-540,420,-855)),0,3,34⟩
/-- Rotation entry 3790 in the panel certificates modulo 73. -/
def e73_3790 : Entry := ⟨((-660,720,-495),(576,825,432),(-657,0,876)),0,3,62⟩
/-- Rotation entry 3791 in the panel certificates modulo 73. -/
def e73_3791 : Entry := ⟨((-1080,-180,-15),(135,-744,-792),(120,-783,756)),0,5,8⟩
/-- Rotation entry 3792 in the panel certificates modulo 73. -/
def e73_3792 : Entry := ⟨((-1095,0,0),(0,1071,228),(0,228,-1071)),0,5,18⟩
/-- Rotation entry 3793 in the panel certificates modulo 73. -/
def e73_3793 : Entry := ⟨((-890,530,-355),(-541,-950,-62),(-338,125,1034)),4,3,28⟩
/-- Rotation entry 3794 in the panel certificates modulo 73. -/
def e73_3794 : Entry := ⟨((-670,-317,-806),(-355,1030,-110),(-790,-194,733)),4,5,27⟩
/-- Rotation entry 3795 in the panel certificates modulo 73. -/
def e73_3795 : Entry := ⟨((-230,355,1010),(1070,110,205),(-35,1030,-370)),2,0,61⟩
/-- Rotation entry 3796 in the panel certificates modulo 73. -/
def e73_3796 : Entry := ⟨((-825,0,720),(576,-657,660),(432,876,495)),0,1,3⟩
/-- Rotation entry 3797 in the panel certificates modulo 73. -/
def e73_3797 : Entry := ⟨((-360,420,-945),(-1008,81,420),(231,1008,360)),0,1,30⟩
/-- Rotation entry 3798 in the panel certificates modulo 73. -/
def e73_3798 : Entry := ⟨((660,855,-180),(-873,636,-180),(-36,252,1065)),0,1,47⟩
/-- Rotation entry 3799 in the panel certificates modulo 73. -/
def e73_3799 : Entry := ⟨((936,-177,540),(552,36,-945),(135,1080,120)),0,1,67⟩
/-- Rotation entry 3800 in the panel certificates modulo 73. -/
def e73_3800 : Entry := ⟨((120,135,1080),(-783,-744,180),(756,-792,15)),0,1,71⟩
/-- Rotation entry 3801 in the panel certificates modulo 73. -/
def e73_3801 : Entry := ⟨((153,960,-504),(-1080,180,15),(96,495,972)),0,3,9⟩
/-- Rotation entry 3802 in the panel certificates modulo 73. -/
def e73_3802 : Entry := ⟨((-360,420,-945),(903,-360,-504),(504,945,228)),0,3,30⟩
/-- Rotation entry 3803 in the panel certificates modulo 73. -/
def e73_3803 : Entry := ⟨((-756,783,120),(-15,-180,1080),(792,744,135)),0,4,9⟩
/-- Rotation entry 3804 in the panel certificates modulo 73. -/
def e73_3804 : Entry := ⟨((-720,660,495),(-231,-792,720),(-792,-369,-660)),0,4,47⟩
/-- Rotation entry 3805 in the panel certificates modulo 73. -/
def e73_3805 : Entry := ⟨((-783,744,180),(-756,-792,-15),(-120,135,-1080)),0,4,67⟩
/-- Rotation entry 3806 in the panel certificates modulo 73. -/
def e73_3806 : Entry := ⟨((120,783,-756),(-135,-744,-792),(-1080,180,15)),0,5,9⟩
/-- Rotation entry 3807 in the panel certificates modulo 73. -/
def e73_3807 : Entry := ⟨((-15,756,-792),(1080,-120,-135),(180,783,744)),0,5,67⟩
/-- Rotation entry 3808 in the panel certificates modulo 73. -/
def e73_3808 : Entry := ⟨((720,660,-495),(-825,576,-432),(0,657,876)),0,5,52⟩
/-- Rotation entry 3809 in the panel certificates modulo 73. -/
def e73_3809 : Entry := ⟨((-972,96,495),(-504,-153,-960),(15,1080,-180)),0,4,11⟩
/-- Rotation entry 3810 in the panel certificates modulo 73. -/
def e73_3810 : Entry := ⟨((-540,420,-855),(-828,279,660),(471,972,180)),0,4,34⟩
/-- Rotation entry 3811 in the panel certificates modulo 73. -/
def e73_3811 : Entry := ⟨((-231,792,720),(-720,-660,495),(-792,369,-660)),0,1,52⟩
/-- Rotation entry 3812 in the panel certificates modulo 73. -/
def e73_3812 : Entry := ⟨((-120,-135,1080),(-783,-744,-180),(-756,792,15)),0,1,70⟩
/-- Rotation entry 3813 in the panel certificates modulo 73. -/
def e73_3813 : Entry := ⟨((-1042,194,-275),(-310,-205,1030),(131,1058,250)),2,1,34⟩
/-- Rotation entry 3814 in the panel certificates modulo 73. -/
def e73_3814 : Entry := ⟨((-730,365,730),(730,-146,803),(365,1022,-146)),2,6,0⟩
/-- Rotation entry 3815 in the panel certificates modulo 73. -/
def e73_3815 : Entry := ⟨((355,1030,110),(1010,-370,205),(230,35,-1070)),2,0,36⟩
/-- Rotation entry 3816 in the panel certificates modulo 73. -/
def e73_3816 : Entry := ⟨((-15,1080,180),(972,96,-495),(-504,153,-960)),0,1,5⟩
/-- Rotation entry 3817 in the panel certificates modulo 73. -/
def e73_3817 : Entry := ⟨((81,1008,-420),(-1008,231,360),(420,360,945)),0,1,20⟩
/-- Rotation entry 3818 in the panel certificates modulo 73. -/
def e73_3818 : Entry := ⟨((828,279,660),(471,-972,-180),(540,420,-855)),0,1,35⟩
/-- Rotation entry 3819 in the panel certificates modulo 73. -/
def e73_3819 : Entry := ⟨((849,432,540),(540,120,-945),(432,-999,120)),0,1,40⟩
/-- Rotation entry 3820 in the panel certificates modulo 73. -/
def e73_3820 : Entry := ⟨((657,876,0),(660,-495,-720),(-576,432,-825)),0,1,58⟩
/-- Rotation entry 3821 in the panel certificates modulo 73. -/
def e73_3821 : Entry := ⟨((792,744,-135),(-15,-180,-1080),(756,-783,120)),0,4,10⟩
/-- Rotation entry 3822 in the panel certificates modulo 73. -/
def e73_3822 : Entry := ⟨((504,903,-360),(-945,360,-420),(-228,504,945)),0,4,35⟩
/-- Rotation entry 3823 in the panel certificates modulo 73. -/
def e73_3823 : Entry := ⟨((1080,135,-120),(177,-936,540),(36,552,945)),0,4,69⟩
/-- Rotation entry 3824 in the panel certificates modulo 73. -/
def e73_3824 : Entry := ⟨((441,960,-288),(960,-495,-180),(-288,-180,-1041)),0,3,63⟩
/-- Rotation entry 3825 in the panel certificates modulo 73. -/
def e73_3825 : Entry := ⟨((135,1080,120),(744,-180,783),(792,-15,-756)),0,3,67⟩
/-- Rotation entry 3826 in the panel certificates modulo 73. -/
def e73_3826 : Entry := ⟨((177,540,-936),(1080,-120,135),(36,945,552)),0,3,74⟩
/-- Rotation entry 3827 in the panel certificates modulo 73. -/
def e73_3827 : Entry := ⟨((-999,432,-120),(-120,-540,-945),(432,849,-540)),0,4,29⟩
/-- Rotation entry 3828 in the panel certificates modulo 73. -/
def e73_3828 : Entry := ⟨((-495,660,720),(-876,-657,0),(432,-576,825)),0,4,48⟩
/-- Rotation entry 3829 in the panel certificates modulo 73. -/
def e73_3829 : Entry := ⟨((-890,595,-230),(637,850,-266),(-34,350,1037)),1,3,15⟩
/-- Rotation entry 3830 in the panel certificates modulo 73. -/
def e73_3830 : Entry := ⟨((230,1070,35),(1010,-205,-370),(-355,110,-1030)),1,0,32⟩
/-- Rotation entry 3831 in the panel certificates modulo 73. -/
def e73_3831 : Entry := ⟨((-190,770,755),(-670,-685,530),(845,-370,590)),1,0,59⟩
/-- Rotation entry 3832 in the panel certificates modulo 73. -/
def e73_3832 : Entry := ⟨((595,850,-350),(850,-350,595),(-350,595,850)),1,0,69⟩
/-- Rotation entry 3833 in the panel certificates modulo 73. -/
def e73_3833 : Entry := ⟨((-876,0,-657),(495,720,-660),(-432,825,576)),0,3,44⟩
/-- Rotation entry 3834 in the panel certificates modulo 73. -/
def e73_3834 : Entry := ⟨((-783,744,-180),(-756,-792,15),(120,-135,-1080)),0,4,74⟩
/-- Rotation entry 3835 in the panel certificates modulo 73. -/
def e73_3835 : Entry := ⟨((173,1010,386),(890,-355,530),(614,230,-877)),1,3,38⟩
/-- Rotation entry 3836 in the panel certificates modulo 73. -/
def e73_3836 : Entry := ⟨((730,-730,365),(-803,-730,146),(146,-365,-1022)),4,2,0⟩
/-- Rotation entry 3837 in the panel certificates modulo 73. -/
def e73_3837 : Entry := ⟨((-720,-825,0),(-825,720,0),(0,0,-1095)),0,0,4⟩
/-- Rotation entry 3838 in the panel certificates modulo 73. -/
def e73_3838 : Entry := ⟨((15,-1080,-180),(1080,-15,180),(-180,-180,1065)),0,0,5⟩
/-- Rotation entry 3839 in the panel certificates modulo 73. -/
def e73_3839 : Entry := ⟨((1080,-180,-15),(15,180,-1080),(-180,-1065,-180)),0,0,9⟩
/-- Rotation entry 3840 in the panel certificates modulo 73. -/
def e73_3840 : Entry := ⟨((420,-945,360),(-540,120,945),(-855,-540,-420)),0,0,19⟩
/-- Rotation entry 3841 in the panel certificates modulo 73. -/
def e73_3841 : Entry := ⟨((-420,-360,-945),(855,420,-540),(540,-945,120)),0,0,20⟩
/-- Rotation entry 3842 in the panel certificates modulo 73. -/
def e73_3842 : Entry := ⟨((-945,-120,-540),(420,540,-855),(360,-945,-420)),0,0,26⟩
/-- Rotation entry 3843 in the panel certificates modulo 73. -/
def e73_3843 : Entry := ⟨((945,-120,-540),(420,-540,855),(-360,-945,-420)),0,0,27⟩
/-- Rotation entry 3844 in the panel certificates modulo 73. -/
def e73_3844 : Entry := ⟨((495,-720,-660),(-180,660,-855),(960,495,180)),0,0,66⟩
/-- Rotation entry 3845 in the panel certificates modulo 73. -/
def e73_3845 : Entry := ⟨((135,-120,-1080),(1080,135,120),(120,-1080,135)),0,0,73⟩
/-- Rotation entry 3846 in the panel certificates modulo 73. -/
def e73_3846 : Entry := ⟨((-205,-110,-1070),(-370,1030,-35),(1010,355,-230)),4,0,43⟩
/-- Rotation entry 3847 in the panel certificates modulo 73. -/
def e73_3847 : Entry := ⟨((-910,-605,70),(130,-70,1085),(595,-910,-130)),4,0,45⟩
/-- Rotation entry 3848 in the panel certificates modulo 73. -/
def e73_3848 : Entry := ⟨((130,-595,-910),(-1085,-130,-70),(-70,910,-605)),4,0,50⟩
/-- Rotation entry 3849 in the panel certificates modulo 73. -/
def e73_3849 : Entry := ⟨((-205,-1070,-110),(-370,-35,1030),(1010,-230,355)),4,0,52⟩
/-- Rotation entry 3850 in the panel certificates modulo 73. -/
def e73_3850 : Entry := ⟨((230,-1010,355),(-1070,-205,110),(-35,-370,-1030)),4,0,57⟩
/-- Rotation entry 3851 in the panel certificates modulo 73. -/
def e73_3851 : Entry := ⟨((-275,-250,-1030),(-470,-925,350),(950,-530,-125)),4,0,61⟩
/-- Rotation entry 3852 in the panel certificates modulo 73. -/
def e73_3852 : Entry := ⟨((530,-590,-755),(685,-370,770),(670,845,-190)),4,0,70⟩
/-- Rotation entry 3853 in the panel certificates modulo 73. -/
def e73_3853 : Entry := ⟨((-350,-850,-595),(-850,595,-350),(595,350,-850)),4,0,71⟩
/-- Rotation entry 3854 in the panel certificates modulo 73. -/
def e73_3854 : Entry := ⟨((-770,-685,-370),(-190,670,-845),(755,-530,-590)),4,0,74⟩
/-- Rotation entry 3855 in the panel certificates modulo 73. -/
def e73_3855 : Entry := ⟨((180,-1065,180),(-873,-36,660),(-636,-252,-855)),0,4,7⟩
/-- Rotation entry 3856 in the panel certificates modulo 73. -/
def e73_3856 : Entry := ⟨((-783,-756,120),(180,-15,1080),(744,-792,-135)),0,4,13⟩
/-- Rotation entry 3857 in the panel certificates modulo 73. -/
def e73_3857 : Entry := ⟨((0,-825,-720),(876,432,-495),(-657,576,-660)),0,4,17⟩
/-- Rotation entry 3858 in the panel certificates modulo 73. -/
def e73_3858 : Entry := ⟨((-684,12,-855),(540,855,-420),(663,-684,-540)),0,4,24⟩
/-- Rotation entry 3859 in the panel certificates modulo 73. -/
def e73_3859 : Entry := ⟨((663,-684,540),(684,-12,-855),(-540,-855,-420)),0,4,38⟩
/-- Rotation entry 3860 in the panel certificates modulo 73. -/
def e73_3860 : Entry := ⟨((-12,-684,-855),(-855,540,-420),(-684,-663,540)),0,4,40⟩
/-- Rotation entry 3861 in the panel certificates modulo 73. -/
def e73_3861 : Entry := ⟨((-180,-960,495),(-1041,288,180),(-288,-441,-960)),0,4,58⟩
/-- Rotation entry 3862 in the panel certificates modulo 73. -/
def e73_3862 : Entry := ⟨((120,-756,783),(-1080,15,180),(-135,-792,-744)),0,6,6⟩
/-- Rotation entry 3863 in the panel certificates modulo 73. -/
def e73_3863 : Entry := ⟨((-420,-1008,-81),(-945,360,420),(360,-231,1008)),0,6,25⟩
/-- Rotation entry 3864 in the panel certificates modulo 73. -/
def e73_3864 : Entry := ⟨((15,-972,-504),(-1080,-96,153),(180,-495,960)),0,6,60⟩
/-- Rotation entry 3865 in the panel certificates modulo 73. -/
def e73_3865 : Entry := ⟨((180,-873,-636),(1065,36,252),(180,660,-855)),0,6,63⟩
/-- Rotation entry 3866 in the panel certificates modulo 73. -/
def e73_3866 : Entry := ⟨((-15,180,1080),(972,-495,96),(-504,-960,153)),0,2,7⟩
/-- Rotation entry 3867 in the panel certificates modulo 73. -/
def e73_3867 : Entry := ⟨((849,540,432),(540,-945,120),(432,120,-999)),0,2,20⟩
/-- Rotation entry 3868 in the panel certificates modulo 73. -/
def e73_3868 : Entry := ⟨((828,660,279),(471,-180,-972),(540,-855,420)),0,2,29⟩
/-- Rotation entry 3869 in the panel certificates modulo 73. -/
def e73_3869 : Entry := ⟨((81,-420,1008),(-1008,360,231),(420,945,360)),0,2,40⟩
/-- Rotation entry 3870 in the panel certificates modulo 73. -/
def e73_3870 : Entry := ⟨((657,0,876),(660,-720,-495),(-576,-825,432)),0,2,60⟩
/-- Rotation entry 3871 in the panel certificates modulo 73. -/
def e73_3871 : Entry := ⟨((792,-135,744),(-15,-1080,-180),(756,120,-783)),0,3,12⟩
/-- Rotation entry 3872 in the panel certificates modulo 73. -/
def e73_3872 : Entry := ⟨((504,-360,903),(-945,-420,360),(-228,945,504)),0,3,29⟩
/-- Rotation entry 3873 in the panel certificates modulo 73. -/
def e73_3873 : Entry := ⟨((1080,-120,135),(177,540,-936),(36,945,552)),0,3,74⟩
/-- Rotation entry 3874 in the panel certificates modulo 73. -/
def e73_3874 : Entry := ⟨((-252,36,1065),(-855,-660,-180),(636,-873,180)),0,4,60⟩
/-- Rotation entry 3875 in the panel certificates modulo 73. -/
def e73_3875 : Entry := ⟨((660,873,36),(-855,636,252),(180,-180,1065)),0,6,12⟩
/-- Rotation entry 3876 in the panel certificates modulo 73. -/
def e73_3876 : Entry := ⟨((660,-180,855),(-873,-180,636),(-36,1065,252)),0,2,54⟩
/-- Rotation entry 3877 in the panel certificates modulo 73. -/
def e73_3877 : Entry := ⟨((120,1080,135),(-783,180,-744),(756,15,-792)),0,2,68⟩
/-- Rotation entry 3878 in the panel certificates modulo 73. -/
def e73_3878 : Entry := ⟨((936,540,-177),(552,-945,36),(135,120,1080)),0,2,72⟩
/-- Rotation entry 3879 in the panel certificates modulo 73. -/
def e73_3879 : Entry := ⟨((-756,120,783),(-15,1080,-180),(792,135,744)),0,3,6⟩
/-- Rotation entry 3880 in the panel certificates modulo 73. -/
def e73_3880 : Entry := ⟨((-720,495,660),(-231,720,-792),(-792,-660,-369)),0,3,54⟩
/-- Rotation entry 3881 in the panel certificates modulo 73. -/
def e73_3881 : Entry := ⟨((-783,180,744),(-756,-15,-792),(-120,-1080,135)),0,3,72⟩
/-- Rotation entry 3882 in the panel certificates modulo 73. -/
def e73_3882 : Entry := ⟨((153,-504,960),(-1080,15,180),(96,972,495)),0,4,6⟩
/-- Rotation entry 3883 in the panel certificates modulo 73. -/
def e73_3883 : Entry := ⟨((-360,-945,420),(903,-504,-360),(504,228,945)),0,4,33⟩
/-- Rotation entry 3884 in the panel certificates modulo 73. -/
def e73_3884 : Entry := ⟨((120,-756,783),(-135,-792,-744),(-1080,15,180)),0,6,6⟩
/-- Rotation entry 3885 in the panel certificates modulo 73. -/
def e73_3885 : Entry := ⟨((-231,720,792),(-720,495,-660),(-792,-660,369)),0,2,43⟩
/-- Rotation entry 3886 in the panel certificates modulo 73. -/
def e73_3886 : Entry := ⟨((-120,1080,-135),(-783,-180,-744),(-756,15,792)),0,2,73⟩
/-- Rotation entry 3887 in the panel certificates modulo 73. -/
def e73_3887 : Entry := ⟨((-1042,-275,194),(-310,1030,-205),(131,250,1058)),3,2,24⟩
/-- Rotation entry 3888 in the panel certificates modulo 73. -/
def e73_3888 : Entry := ⟨((-972,495,96),(-504,-960,-153),(15,-180,1080)),0,3,8⟩
/-- Rotation entry 3889 in the panel certificates modulo 73. -/
def e73_3889 : Entry := ⟨((96,495,972),(153,960,-504),(1080,-180,-15)),0,3,9⟩
/-- Rotation entry 3890 in the panel certificates modulo 73. -/
def e73_3890 : Entry := ⟨((-855,-420,540),(-12,-855,-684),(684,-540,663)),0,3,20⟩
/-- Rotation entry 3891 in the panel certificates modulo 73. -/
def e73_3891 : Entry := ⟨((-999,-120,432),(-120,-945,-540),(432,-540,849)),0,3,35⟩
/-- Rotation entry 3892 in the panel certificates modulo 73. -/
def e73_3892 : Entry := ⟨((972,420,279),(-180,855,-660),(-471,540,828)),0,3,45⟩
/-- Rotation entry 3893 in the panel certificates modulo 73. -/
def e73_3893 : Entry := ⟨((-495,720,660),(-876,0,-657),(432,825,-576)),0,3,66⟩
/-- Rotation entry 3894 in the panel certificates modulo 73. -/
def e73_3894 : Entry := ⟨((-783,-180,744),(-756,15,-792),(120,-1080,-135)),0,3,69⟩
/-- Rotation entry 3895 in the panel certificates modulo 73. -/
def e73_3895 : Entry := ⟨((602,35,914),(-211,1070,98),(-890,-230,595)),1,3,14⟩
/-- Rotation entry 3896 in the panel certificates modulo 73. -/
def e73_3896 : Entry := ⟨((-650,595,-650),(-845,-650,250),(-250,650,845)),1,0,9⟩
/-- Rotation entry 3897 in the panel certificates modulo 73. -/
def e73_3897 : Entry := ⟨((595,-350,850),(850,595,-350),(-350,850,595)),1,0,74⟩
/-- Rotation entry 3898 in the panel certificates modulo 73. -/
def e73_3898 : Entry := ⟨((-96,1080,153),(-972,-15,-504),(-495,-180,960)),0,3,46⟩
/-- Rotation entry 3899 in the panel certificates modulo 73. -/
def e73_3899 : Entry := ⟨((-792,720,231),(369,660,-792),(-660,-495,-720)),0,3,59⟩
/-- Rotation entry 3900 in the panel certificates modulo 73. -/
def e73_3900 : Entry := ⟨((-718,350,749),(-595,470,-790),(-574,-925,-118)),1,3,25⟩
/-- Rotation entry 3901 in the panel certificates modulo 73. -/
def e73_3901 : Entry := ⟨((1080,-15,-180),(15,-1080,180),(-180,-180,-1065)),0,0,6⟩
/-- Rotation entry 3902 in the panel certificates modulo 73. -/
def e73_3902 : Entry := ⟨((180,-660,-855),(-960,-495,180),(-495,720,-660)),0,0,49⟩
/-- Rotation entry 3903 in the panel certificates modulo 73. -/
def e73_3903 : Entry := ⟨((720,495,-660),(660,180,855),(495,-960,-180)),0,0,50⟩
/-- Rotation entry 3904 in the panel certificates modulo 73. -/
def e73_3904 : Entry := ⟨((-230,-670,-835),(-595,790,-470),(890,355,-530)),4,0,31⟩
/-- Rotation entry 3905 in the panel certificates modulo 73. -/
def e73_3905 : Entry := ⟨((130,-910,-595),(-1085,-70,-130),(-70,-605,910)),4,0,53⟩
/-- Rotation entry 3906 in the panel certificates modulo 73. -/
def e73_3906 : Entry := ⟨((-275,-1030,-250),(-470,350,-925),(950,-125,-530)),4,0,55⟩
/-- Rotation entry 3907 in the panel certificates modulo 73. -/
def e73_3907 : Entry := ⟨((230,355,-1010),(-1070,110,-205),(-35,-1030,-370)),4,0,59⟩
/-- Rotation entry 3908 in the panel certificates modulo 73. -/
def e73_3908 : Entry := ⟨((-910,70,-605),(130,1085,-70),(595,-130,-910)),4,0,63⟩
/-- Rotation entry 3909 in the panel certificates modulo 73. -/
def e73_3909 : Entry := ⟨((-770,-370,-685),(-190,-845,670),(755,-590,-530)),4,0,69⟩
/-- Rotation entry 3910 in the panel certificates modulo 73. -/
def e73_3910 : Entry := ⟨((530,-755,-590),(685,770,-370),(670,-190,845)),4,0,73⟩
/-- Rotation entry 3911 in the panel certificates modulo 73. -/
def e73_3911 : Entry := ⟨((-783,120,-756),(180,1080,-15),(744,-135,-792)),0,3,13⟩
/-- Rotation entry 3912 in the panel certificates modulo 73. -/
def e73_3912 : Entry := ⟨((0,-720,-825),(876,-495,432),(-657,-660,576)),0,3,18⟩
/-- Rotation entry 3913 in the panel certificates modulo 73. -/
def e73_3913 : Entry := ⟨((-12,-855,-684),(-855,-420,540),(-684,540,-663)),0,3,20⟩
/-- Rotation entry 3914 in the panel certificates modulo 73. -/
def e73_3914 : Entry := ⟨((663,540,-684),(684,-855,-12),(-540,-420,-855)),0,3,25⟩
/-- Rotation entry 3915 in the panel certificates modulo 73. -/
def e73_3915 : Entry := ⟨((-684,-855,12),(540,-420,855),(663,-540,-684)),0,3,34⟩
/-- Rotation entry 3916 in the panel certificates modulo 73. -/
def e73_3916 : Entry := ⟨((-180,495,-960),(-1041,180,288),(-288,-960,-441)),0,3,60⟩
/-- Rotation entry 3917 in the panel certificates modulo 73. -/
def e73_3917 : Entry := ⟨((120,783,-756),(-1080,180,15),(-135,-744,-792)),0,5,9⟩
/-- Rotation entry 3918 in the panel certificates modulo 73. -/
def e73_3918 : Entry := ⟨((-420,-81,-1008),(-945,420,360),(360,1008,-231)),0,5,38⟩
/-- Rotation entry 3919 in the panel certificates modulo 73. -/
def e73_3919 : Entry := ⟨((-180,855,-660),(-1065,-252,-36),(180,-636,-873)),0,5,45⟩
/-- Rotation entry 3920 in the panel certificates modulo 73. -/
def e73_3920 : Entry := ⟨((15,-504,-972),(-1080,153,-96),(180,960,-495)),0,5,58⟩
/-- Rotation entry 3921 in the panel certificates modulo 73. -/
def e73_3921 : Entry := ⟨((1095,0,0),(0,0,1095),(0,1095,0)),0,0,0⟩
/-- Rotation entry 3922 in the panel certificates modulo 73. -/
def e73_3922 : Entry := ⟨((730,365,730),(-730,730,365),(-365,-730,730)),3,0,0⟩
/-- Rotation entry 3923 in the panel certificates modulo 73. -/
def e73_3923 : Entry := ⟨((657,876,0),(-876,657,0),(0,0,-1095)),0,1,0⟩
/-- Rotation entry 3924 in the panel certificates modulo 73. -/
def e73_3924 : Entry := ⟨((876,657,0),(0,0,-1095),(657,-876,0)),0,4,0⟩
/-- Rotation entry 3925 in the panel certificates modulo 73. -/
def e73_3925 : Entry := ⟨((0,-657,876),(-1095,0,0),(0,876,657)),0,6,0⟩
/-- Rotation entry 3926 in the panel certificates modulo 73. -/
def e73_3926 : Entry := ⟨((-146,365,1022),(-730,730,-365),(803,730,-146)),4,2,0⟩
/-- Rotation entry 3927 in the panel certificates modulo 73. -/
def e73_3927 : Entry := ⟨((0,0,1095),(-825,-720,0),(720,-825,0)),0,0,1⟩
/-- Rotation entry 3928 in the panel certificates modulo 73. -/
def e73_3928 : Entry := ⟨((1080,-15,180),(180,180,-1065),(15,-1080,-180)),0,0,5⟩
/-- Rotation entry 3929 in the panel certificates modulo 73. -/
def e73_3929 : Entry := ⟨((1080,-15,-180),(-180,-180,-1065),(-15,1080,-180)),0,0,6⟩
/-- Rotation entry 3930 in the panel certificates modulo 73. -/
def e73_3930 : Entry := ⟨((-15,180,1080),(180,-1065,180),(1080,180,-15)),0,0,7⟩
/-- Rotation entry 3931 in the panel certificates modulo 73. -/
def e73_3931 : Entry := ⟨((-15,-180,1080),(-180,-1065,-180),(-1080,180,15)),0,0,9⟩
/-- Rotation entry 3932 in the panel certificates modulo 73. -/
def e73_3932 : Entry := ⟨((1080,15,-180),(-15,-1080,-180),(180,-180,1065)),0,0,12⟩
/-- Rotation entry 3933 in the panel certificates modulo 73. -/
def e73_3933 : Entry := ⟨((180,1080,15),(-180,15,1080),(1065,-180,180)),0,0,14⟩
/-- Rotation entry 3934 in the panel certificates modulo 73. -/
def e73_3934 : Entry := ⟨((180,15,1080),(-1065,-180,180),(-180,1080,15)),0,0,15⟩
/-- Rotation entry 3935 in the panel certificates modulo 73. -/
def e73_3935 : Entry := ⟨((1095,0,0),(0,-825,-720),(0,-720,825)),0,0,17⟩
/-- Rotation entry 3936 in the panel certificates modulo 73. -/
def e73_3936 : Entry := ⟨((1095,0,0),(0,825,-720),(0,-720,-825)),0,0,18⟩
/-- Rotation entry 3937 in the panel certificates modulo 73. -/
def e73_3937 : Entry := ⟨((855,540,420),(540,-120,-945),(420,-945,360)),0,0,19⟩
/-- Rotation entry 3938 in the panel certificates modulo 73. -/
def e73_3938 : Entry := ⟨((855,-540,-420),(-420,-945,360),(540,120,945)),0,0,22⟩
/-- Rotation entry 3939 in the panel certificates modulo 73. -/
def e73_3939 : Entry := ⟨((420,855,540),(360,420,-945),(945,-540,120)),0,0,23⟩
/-- Rotation entry 3940 in the panel certificates modulo 73. -/
def e73_3940 : Entry := ⟨((945,360,420),(-120,945,-540),(540,-420,-855)),0,0,28⟩
/-- Rotation entry 3941 in the panel certificates modulo 73. -/
def e73_3941 : Entry := ⟨((540,-855,420),(-945,-420,360),(120,540,945)),0,0,29⟩
/-- Rotation entry 3942 in the panel certificates modulo 73. -/
def e73_3942 : Entry := ⟨((945,540,-120),(420,-855,-540),(360,-420,945)),0,0,30⟩
/-- Rotation entry 3943 in the panel certificates modulo 73. -/
def e73_3943 : Entry := ⟨((-420,540,855),(360,945,-420),(945,-120,540)),0,0,33⟩
/-- Rotation entry 3944 in the panel certificates modulo 73. -/
def e73_3944 : Entry := ⟨((540,-420,855),(-945,-360,420),(-120,945,540)),0,0,34⟩
/-- Rotation entry 3945 in the panel certificates modulo 73. -/
def e73_3945 : Entry := ⟨((-420,945,360),(855,540,-420),(540,-120,945)),0,0,41⟩
/-- Rotation entry 3946 in the panel certificates modulo 73. -/
def e73_3946 : Entry := ⟨((180,660,855),(-495,-720,660),(-960,495,-180)),0,0,44⟩
/-- Rotation entry 3947 in the panel certificates modulo 73. -/
def e73_3947 : Entry := ⟨((495,660,720),(-180,855,-660),(960,-180,-495)),0,0,45⟩
/-- Rotation entry 3948 in the panel certificates modulo 73. -/
def e73_3948 : Entry := ⟨((660,180,855),(-495,960,180),(720,495,-660)),0,0,50⟩
/-- Rotation entry 3949 in the panel certificates modulo 73. -/
def e73_3949 : Entry := ⟨((720,495,660),(-495,960,-180),(660,180,-855)),0,0,51⟩
/-- Rotation entry 3950 in the panel certificates modulo 73. -/
def e73_3950 : Entry := ⟨((720,-660,495),(-660,-855,-180),(-495,180,960)),0,0,53⟩
/-- Rotation entry 3951 in the panel certificates modulo 73. -/
def e73_3951 : Entry := ⟨((495,960,-180),(720,-495,-660),(660,-180,855)),0,0,54⟩
/-- Rotation entry 3952 in the panel certificates modulo 73. -/
def e73_3952 : Entry := ⟨((660,720,-495),(855,-660,180),(180,495,960)),0,0,55⟩
/-- Rotation entry 3953 in the panel certificates modulo 73. -/
def e73_3953 : Entry := ⟨((855,-180,-660),(180,-960,495),(660,495,720)),0,0,59⟩
/-- Rotation entry 3954 in the panel certificates modulo 73. -/
def e73_3954 : Entry := ⟨((855,660,180),(-660,720,495),(-180,495,-960)),0,0,60⟩
/-- Rotation entry 3955 in the panel certificates modulo 73. -/
def e73_3955 : Entry := ⟨((660,-495,720),(-180,-960,-495),(-855,-180,660)),0,0,61⟩
/-- Rotation entry 3956 in the panel certificates modulo 73. -/
def e73_3956 : Entry := ⟨((660,-720,495),(180,-495,-960),(-855,-660,180)),0,0,62⟩
/-- Rotation entry 3957 in the panel certificates modulo 73. -/
def e73_3957 : Entry := ⟨((495,720,660),(-960,495,180),(180,660,-855)),0,0,63⟩
/-- Rotation entry 3958 in the panel certificates modulo 73. -/
def e73_3958 : Entry := ⟨((135,1080,120),(1080,-120,-135),(120,-135,1080)),0,0,67⟩
/-- Rotation entry 3959 in the panel certificates modulo 73. -/
def e73_3959 : Entry := ⟨((120,1080,135),(-1080,135,-120),(135,120,-1080)),0,0,68⟩
/-- Rotation entry 3960 in the panel certificates modulo 73. -/
def e73_3960 : Entry := ⟨((135,120,1080),(120,1080,-135),(1080,-135,-120)),0,0,72⟩
/-- Rotation entry 3961 in the panel certificates modulo 73. -/
def e73_3961 : Entry := ⟨((-230,835,670),(-595,470,-790),(890,530,-355)),1,0,25⟩
/-- Rotation entry 3962 in the panel certificates modulo 73. -/
def e73_3962 : Entry := ⟨((1030,-275,250),(-350,-470,925),(-125,-950,-530)),1,0,47⟩
/-- Rotation entry 3963 in the panel certificates modulo 73. -/
def e73_3963 : Entry := ⟨((910,-605,70),(130,70,-1085),(595,910,130)),1,0,48⟩
/-- Rotation entry 3964 in the panel certificates modulo 73. -/
def e73_3964 : Entry := ⟨((670,-530,685),(-845,-590,370),(190,-755,-770)),1,0,57⟩
/-- Rotation entry 3965 in the panel certificates modulo 73. -/
def e73_3965 : Entry := ⟨((0,1095,0),(81,0,-1092),(1092,0,81)),0,2,2⟩
/-- Rotation entry 3966 in the panel certificates modulo 73. -/
def e73_3966 : Entry := ⟨((231,-360,1008),(-1008,-420,81),(360,-945,-420)),0,2,26⟩
/-- Rotation entry 3967 in the panel certificates modulo 73. -/
def e73_3967 : Entry := ⟨((540,420,-855),(-684,855,-12),(663,540,684)),0,2,35⟩
/-- Rotation entry 3968 in the panel certificates modulo 73. -/
def e73_3968 : Entry := ⟨((-36,945,552),(-177,540,-936),(-1080,-120,135)),0,2,71⟩
/-- Rotation entry 3969 in the panel certificates modulo 73. -/
def e73_3969 : Entry := ⟨((835,-530,-470),(-586,-925,2),(398,-250,989)),1,2,8⟩
/-- Rotation entry 3970 in the panel certificates modulo 73. -/
def e73_3970 : Entry := ⟨((134,1085,62),(62,-70,1091),(1085,-130,-70)),1,2,43⟩
/-- Rotation entry 3971 in the panel certificates modulo 73. -/
def e73_3971 : Entry := ⟨((-530,670,685),(-958,-355,-394),(-19,-790,758)),1,2,46⟩
/-- Rotation entry 3972 in the panel certificates modulo 73. -/
def e73_3972 : Entry := ⟨((1080,15,180),(180,-180,-1065),(-15,-1080,180)),0,0,11⟩
/-- Rotation entry 3973 in the panel certificates modulo 73. -/
def e73_3973 : Entry := ⟨((650,-595,650),(-845,-650,250),(-250,650,845)),1,0,9⟩
/-- Rotation entry 3974 in the panel certificates modulo 73. -/
def e73_3974 : Entry := ⟨((-125,-350,1030),(-950,-470,-275),(530,-925,-250)),1,0,24⟩
/-- Rotation entry 3975 in the panel certificates modulo 73. -/
def e73_3975 : Entry := ⟨((1030,355,-110),(370,-1010,205),(-35,-230,-1070)),1,0,35⟩
/-- Rotation entry 3976 in the panel certificates modulo 73. -/
def e73_3976 : Entry := ⟨((1085,-130,-70),(-70,-910,605),(-130,-595,-910)),1,0,43⟩
/-- Rotation entry 3977 in the panel certificates modulo 73. -/
def e73_3977 : Entry := ⟨((250,-275,1030),(925,-470,-350),(530,950,125)),1,0,64⟩
/-- Rotation entry 3978 in the panel certificates modulo 73. -/
def e73_3978 : Entry := ⟨((770,-685,-370),(-755,-530,-590),(-190,-670,845)),1,0,71⟩
/-- Rotation entry 3979 in the panel certificates modulo 73. -/
def e73_3979 : Entry := ⟨((441,960,288),(-960,495,-180),(-288,-180,1041)),0,2,44⟩
/-- Rotation entry 3980 in the panel certificates modulo 73. -/
def e73_3980 : Entry := ⟨((828,540,-471),(-660,855,-180),(-279,-420,-972)),0,2,46⟩
/-- Rotation entry 3981 in the panel certificates modulo 73. -/
def e73_3981 : Entry := ⟨((783,-180,744),(-756,-15,792),(120,1080,135)),0,2,68⟩
/-- Rotation entry 3982 in the panel certificates modulo 73. -/
def e73_3982 : Entry := ⟨((135,-120,1080),(-552,-945,-36),(936,-540,-177)),0,2,69⟩
/-- Rotation entry 3983 in the panel certificates modulo 73. -/
def e73_3983 : Entry := ⟨((925,-530,250),(-166,-685,-838),(562,670,-659)),1,2,41⟩
/-- Rotation entry 3984 in the panel certificates modulo 73. -/
def e73_3984 : Entry := ⟨((660,-855,180),(495,180,-960),(-720,-660,-495)),0,0,46⟩
/-- Rotation entry 3985 in the panel certificates modulo 73. -/
def e73_3985 : Entry := ⟨((855,-660,180),(660,720,-495),(-180,-495,-960)),0,0,55⟩
/-- Rotation entry 3986 in the panel certificates modulo 73. -/
def e73_3986 : Entry := ⟨((-495,-660,720),(-180,855,660),(960,-180,495)),0,0,64⟩
/-- Rotation entry 3987 in the panel certificates modulo 73. -/
def e73_3987 : Entry := ⟨((370,-1010,205),(1030,355,-110),(35,230,1070)),1,0,35⟩
/-- Rotation entry 3988 in the panel certificates modulo 73. -/
def e73_3988 : Entry := ⟨((-350,595,850),(-850,350,-595),(595,850,-350)),1,0,69⟩
/-- Rotation entry 3989 in the panel certificates modulo 73. -/
def e73_3989 : Entry := ⟨((960,495,180),(-288,180,1041),(-441,960,-288)),0,2,66⟩
/-- Rotation entry 3990 in the panel certificates modulo 73. -/
def e73_3990 : Entry := ⟨((-770,370,685),(-190,845,-670),(755,590,530)),1,0,68⟩
/-- Rotation entry 3991 in the panel certificates modulo 73. -/
def e73_3991 : Entry := ⟨((657,0,-876),(0,-1095,0),(876,0,657)),0,3,0⟩
/-- Rotation entry 3992 in the panel certificates modulo 73. -/
def e73_3992 : Entry := ⟨((146,-1022,-365),(-730,-365,730),(803,-146,730)),4,1,0⟩
/-- Rotation entry 3993 in the panel certificates modulo 73. -/
def e73_3993 : Entry := ⟨((-180,-1065,-180),(-15,-180,1080),(1080,-180,-15)),0,0,9⟩
/-- Rotation entry 3994 in the panel certificates modulo 73. -/
def e73_3994 : Entry := ⟨((-180,-1080,-15),(-1065,180,-180),(-180,15,1080)),0,0,14⟩
/-- Rotation entry 3995 in the panel certificates modulo 73. -/
def e73_3995 : Entry := ⟨((420,-360,-945),(-540,-945,120),(855,-420,540)),0,0,21⟩
/-- Rotation entry 3996 in the panel certificates modulo 73. -/
def e73_3996 : Entry := ⟨((945,-360,420),(120,945,540),(540,420,-855)),0,0,35⟩
/-- Rotation entry 3997 in the panel certificates modulo 73. -/
def e73_3997 : Entry := ⟨((120,-540,945),(540,855,420),(945,-420,-360)),0,0,38⟩
/-- Rotation entry 3998 in the panel certificates modulo 73. -/
def e73_3998 : Entry := ⟨((-495,-720,660),(180,660,855),(960,-495,180)),0,0,44⟩
/-- Rotation entry 3999 in the panel certificates modulo 73. -/
def e73_3999 : Entry := ⟨((660,-855,-180),(720,660,-495),(-495,-180,-960)),0,0,52⟩
/-- Rotation entry 4000 in the panel certificates modulo 73. -/
def e73_4000 : Entry := ⟨((-180,-960,495),(-660,495,720),(855,180,660)),0,0,58⟩
/-- Rotation entry 4001 in the panel certificates modulo 73. -/
def e73_4001 : Entry := ⟨((495,-720,-660),(180,-660,855),(960,495,180)),0,0,66⟩
/-- Rotation entry 4002 in the panel certificates modulo 73. -/
def e73_4002 : Entry := ⟨((135,-1080,120),(-120,-135,-1080),(-1080,-120,135)),0,0,71⟩
/-- Rotation entry 4003 in the panel certificates modulo 73. -/
def e73_4003 : Entry := ⟨((310,-755,730),(-1030,-70,365),(205,790,730)),1,0,4⟩
/-- Rotation entry 4004 in the panel certificates modulo 73. -/
def e73_4004 : Entry := ⟨((1010,-205,-370),(-355,110,-1030),(230,1070,35)),1,0,32⟩
/-- Rotation entry 4005 in the panel certificates modulo 73. -/
def e73_4005 : Entry := ⟨((250,-530,925),(-275,-950,-470),(-1030,125,350)),1,0,33⟩
/-- Rotation entry 4006 in the panel certificates modulo 73. -/
def e73_4006 : Entry := ⟨((350,-925,470),(-125,-530,-950),(1030,250,-275)),1,0,54⟩
/-- Rotation entry 4007 in the panel certificates modulo 73. -/
def e73_4007 : Entry := ⟨((845,-190,-670),(-590,-755,-530),(370,-770,685)),1,0,70⟩
/-- Rotation entry 4008 in the panel certificates modulo 73. -/
def e73_4008 : Entry := ⟨((1030,365,-70),(205,-730,-790),(310,-730,755)),4,0,2⟩
/-- Rotation entry 4009 in the panel certificates modulo 73. -/
def e73_4009 : Entry := ⟨((70,-1030,365),(-790,205,730),(755,310,730)),4,0,4⟩
/-- Rotation entry 4010 in the panel certificates modulo 73. -/
def e73_4010 : Entry := ⟨((790,-70,755),(730,365,-730),(-205,1030,310)),4,0,32⟩
/-- Rotation entry 4011 in the panel certificates modulo 73. -/
def e73_4011 : Entry := ⟨((470,595,790),(-530,890,-355),(835,230,-670)),4,0,33⟩
/-- Rotation entry 4012 in the panel certificates modulo 73. -/
def e73_4012 : Entry := ⟨((365,730,730),(70,755,-790),(1030,-310,-205)),4,0,41⟩
/-- Rotation entry 4013 in the panel certificates modulo 73. -/
def e73_4013 : Entry := ⟨((205,110,1070),(-370,1030,-35),(1010,355,-230)),4,0,43⟩
/-- Rotation entry 4014 in the panel certificates modulo 73. -/
def e73_4014 : Entry := ⟨((590,-845,370),(755,190,-770),(530,670,685)),4,0,47⟩
/-- Rotation entry 4015 in the panel certificates modulo 73. -/
def e73_4015 : Entry := ⟨((685,-670,530),(-770,-190,755),(370,845,590)),4,0,48⟩
/-- Rotation entry 4016 in the panel certificates modulo 73. -/
def e73_4016 : Entry := ⟨((755,-770,190),(-530,-685,-670),(590,370,-845)),4,0,54⟩
/-- Rotation entry 4017 in the panel certificates modulo 73. -/
def e73_4017 : Entry := ⟨((35,370,1030),(1070,205,-110),(230,-1010,355)),4,0,57⟩
/-- Rotation entry 4018 in the panel certificates modulo 73. -/
def e73_4018 : Entry := ⟨((595,-850,350),(850,350,-595),(-350,-595,-850)),4,0,68⟩
/-- Rotation entry 4019 in the panel certificates modulo 73. -/
def e73_4019 : Entry := ⟨((755,-590,-530),(-190,-845,670),(770,370,685)),4,0,69⟩
/-- Rotation entry 4020 in the panel certificates modulo 73. -/
def e73_4020 : Entry := ⟨((825,0,720),(-576,657,660),(432,876,-495)),0,1,2⟩
/-- Rotation entry 4021 in the panel certificates modulo 73. -/
def e73_4021 : Entry := ⟨((855,540,-420),(-684,663,-540),(-12,684,855)),0,1,41⟩
/-- Rotation entry 4022 in the panel certificates modulo 73. -/
def e73_4022 : Entry := ⟨((660,855,-180),(36,-252,-1065),(873,-636,180)),0,1,47⟩
/-- Rotation entry 4023 in the panel certificates modulo 73. -/
def e73_4023 : Entry := ⟨((1080,-135,120),(177,936,-540),(36,-552,-945)),0,1,68⟩
/-- Rotation entry 4024 in the panel certificates modulo 73. -/
def e73_4024 : Entry := ⟨((135,-120,1080),(792,756,-15),(744,-783,-180)),0,1,69⟩
/-- Rotation entry 4025 in the panel certificates modulo 73. -/
def e73_4025 : Entry := ⟨((1092,0,81),(81,0,-1092),(0,1095,0)),0,2,2⟩
/-- Rotation entry 4026 in the panel certificates modulo 73. -/
def e73_4026 : Entry := ⟨((-177,-1080,-36),(936,-135,-552),(540,-120,945)),0,2,41⟩
/-- Rotation entry 4027 in the panel certificates modulo 73. -/
def e73_4027 : Entry := ⟨((495,-180,960),(-972,15,504),(-96,-1080,-153)),0,2,47⟩
/-- Rotation entry 4028 in the panel certificates modulo 73. -/
def e73_4028 : Entry := ⟨((720,0,-825),(660,657,576),(495,-876,432)),0,5,2⟩
/-- Rotation entry 4029 in the panel certificates modulo 73. -/
def e73_4029 : Entry := ⟨((420,-945,-360),(360,504,-903),(945,228,504)),0,5,41⟩
/-- Rotation entry 4030 in the panel certificates modulo 73. -/
def e73_4030 : Entry := ⟨((495,-180,960),(-960,-288,441),(-180,1041,288)),0,5,47⟩
/-- Rotation entry 4031 in the panel certificates modulo 73. -/
def e73_4031 : Entry := ⟨((1080,-135,120),(180,744,-783),(15,792,756)),0,5,68⟩
/-- Rotation entry 4032 in the panel certificates modulo 73. -/
def e73_4032 : Entry := ⟨((1080,135,-120),(-15,792,756),(180,-744,783)),0,5,69⟩
/-- Rotation entry 4033 in the panel certificates modulo 73. -/
def e73_4033 : Entry := ⟨((-365,730,730),(146,803,-730),(1022,146,365)),1,1,0⟩
/-- Rotation entry 4034 in the panel certificates modulo 73. -/
def e73_4034 : Entry := ⟨((-730,-365,730),(146,-1022,-365),(803,-146,730)),4,1,0⟩
/-- Rotation entry 4035 in the panel certificates modulo 73. -/
def e73_4035 : Entry := ⟨((0,0,1095),(-720,-825,0),(-825,720,0)),0,0,4⟩
/-- Rotation entry 4036 in the panel certificates modulo 73. -/
def e73_4036 : Entry := ⟨((-230,-890,595),(-670,-355,-790),(835,-530,-470)),1,0,8⟩
/-- Rotation entry 4037 in the panel certificates modulo 73. -/
def e73_4037 : Entry := ⟨((-650,-595,650),(-250,-650,-845),(845,-650,250)),4,0,8⟩
/-- Rotation entry 4038 in the panel certificates modulo 73. -/
def e73_4038 : Entry := ⟨((495,960,180),(180,-288,1041),(960,-441,-288)),0,5,43⟩
/-- Rotation entry 4039 in the panel certificates modulo 73. -/
def e73_4039 : Entry := ⟨((365,-730,-730),(146,-730,803),(1022,365,146)),1,2,0⟩
/-- Rotation entry 4040 in the panel certificates modulo 73. -/
def e73_4040 : Entry := ⟨((230,-835,-670),(890,530,-355),(595,-470,790)),1,0,25⟩
/-- Rotation entry 4041 in the panel certificates modulo 73. -/
def e73_4041 : Entry := ⟨((-310,205,1030),(-755,-790,-70),(730,-730,365)),4,0,25⟩
/-- Rotation entry 4042 in the panel certificates modulo 73. -/
def e73_4042 : Entry := ⟨((-252,-636,855),(36,873,660),(1065,-180,180)),0,1,14⟩
/-- Rotation entry 4043 in the panel certificates modulo 73. -/
def e73_4043 : Entry := ⟨((960,-153,-504),(-495,96,-972),(-180,-1080,-15)),0,5,14⟩
/-- Rotation entry 4044 in the panel certificates modulo 73. -/
def e73_4044 : Entry := ⟨((120,-783,756),(-1080,-180,-15),(-135,744,792)),0,5,8⟩
/-- Rotation entry 4045 in the panel certificates modulo 73. -/
def e73_4045 : Entry := ⟨((-120,-945,540),(-432,540,849),(999,120,432)),0,2,25⟩
/-- Rotation entry 4046 in the panel certificates modulo 73. -/
def e73_4046 : Entry := ⟨((950,-275,-470),(125,1030,-350),(530,250,925)),4,0,35⟩
/-- Rotation entry 4047 in the panel certificates modulo 73. -/
def e73_4047 : Entry := ⟨((230,-1010,355),(1070,205,-110),(35,370,1030)),4,0,57⟩
/-- Rotation entry 4048 in the panel certificates modulo 73. -/
def e73_4048 : Entry := ⟨((660,657,576),(720,0,-825),(-495,876,-432)),0,5,2⟩
/-- Rotation entry 4049 in the panel certificates modulo 73. -/
def e73_4049 : Entry := ⟨((1080,-36,177),(-135,552,936),(120,945,-540)),0,5,25⟩
/-- Rotation entry 4050 in the panel certificates modulo 73. -/
def e73_4050 : Entry := ⟨((180,-873,636),(-1065,-36,252),(-180,-660,-855)),0,5,44⟩
/-- Rotation entry 4051 in the panel certificates modulo 73. -/
def e73_4051 : Entry := ⟨((945,-552,-36),(-120,-135,-1080),(540,936,-177)),0,5,71⟩
/-- Rotation entry 4052 in the panel certificates modulo 73. -/
def e73_4052 : Entry := ⟨((1030,110,-355),(-35,1070,230),(-370,205,-1010)),4,0,24⟩
/-- Rotation entry 4053 in the panel certificates modulo 73. -/
def e73_4053 : Entry := ⟨((720,0,-825),(-660,-657,-576),(495,-876,432)),0,5,2⟩
/-- Rotation entry 4054 in the panel certificates modulo 73. -/
def e73_4054 : Entry := ⟨((-420,-1008,81),(-360,231,1008),(945,-360,420)),0,5,35⟩
/-- Rotation entry 4055 in the panel certificates modulo 73. -/
def e73_4055 : Entry := ⟨((855,-660,-180),(540,828,-471),(420,279,972)),0,5,57⟩
/-- Rotation entry 4056 in the panel certificates modulo 73. -/
def e73_4056 : Entry := ⟨((317,-670,806),(-1030,-355,110),(194,-790,-733)),1,2,35⟩
/-- Rotation entry 4057 in the panel certificates modulo 73. -/
def e73_4057 : Entry := ⟨((850,350,-595),(595,-850,350),(350,595,850)),4,0,68⟩
/-- Rotation entry 4058 in the panel certificates modulo 73. -/
def e73_4058 : Entry := ⟨((250,-422,979),(-275,946,478),(-1030,-355,110)),1,5,35⟩
/-- Rotation entry 4059 in the panel certificates modulo 73. -/
def e73_4059 : Entry := ⟨((135,-936,552),(120,-540,-945),(1080,177,36)),0,5,24⟩
/-- Rotation entry 4060 in the panel certificates modulo 73. -/
def e73_4060 : Entry := ⟨((355,670,790),(394,685,-758),(-958,530,-19)),1,2,14⟩
/-- Rotation entry 4061 in the panel certificates modulo 73. -/
def e73_4061 : Entry := ⟨((205,-922,554),(-370,-590,-845),(1010,-29,-422)),4,5,66⟩
/-- Rotation entry 4062 in the panel certificates modulo 73. -/
def e73_4062 : Entry := ⟨((0,0,1095),(1095,0,0),(0,-1095,0)),0,0,0⟩
/-- Rotation entry 4063 in the panel certificates modulo 73. -/
def e73_4063 : Entry := ⟨((-180,-15,1080),(-180,1080,-15),(1065,180,180)),0,0,16⟩
/-- Rotation entry 4064 in the panel certificates modulo 73. -/
def e73_4064 : Entry := ⟨((120,-540,-945),(-540,-855,420),(945,-420,360)),0,0,24⟩
/-- Rotation entry 4065 in the panel certificates modulo 73. -/
def e73_4065 : Entry := ⟨((360,-945,420),(-945,-120,540),(420,540,855)),0,0,36⟩
/-- Rotation entry 4066 in the panel certificates modulo 73. -/
def e73_4066 : Entry := ⟨((855,540,-420),(-420,945,360),(-540,120,-945)),0,0,41⟩
/-- Rotation entry 4067 in the panel certificates modulo 73. -/
def e73_4067 : Entry := ⟨((250,-530,925),(-1030,125,350),(-275,-950,-470)),1,0,33⟩
/-- Rotation entry 4068 in the panel certificates modulo 73. -/
def e73_4068 : Entry := ⟨((1030,355,-110),(35,230,1070),(-370,1010,-205)),1,0,35⟩
/-- Rotation entry 4069 in the panel certificates modulo 73. -/
def e73_4069 : Entry := ⟨((730,-730,365),(310,-205,-1030),(-755,-790,-70)),4,0,25⟩
/-- Rotation entry 4070 in the panel certificates modulo 73. -/
def e73_4070 : Entry := ⟨((835,230,-670),(-470,-595,-790),(-530,890,-355)),4,0,33⟩
/-- Rotation entry 4071 in the panel certificates modulo 73. -/
def e73_4071 : Entry := ⟨((1070,205,-110),(35,370,1030),(-230,1010,-355)),4,0,57⟩
/-- Rotation entry 4072 in the panel certificates modulo 73. -/
def e73_4072 : Entry := ⟨((744,180,-783),(-792,-15,-756),(-135,1080,120)),0,2,70⟩
/-- Rotation entry 4073 in the panel certificates modulo 73. -/
def e73_4073 : Entry := ⟨((1080,-36,177),(-135,552,936),(-120,-945,540)),0,5,25⟩
/-- Rotation entry 4074 in the panel certificates modulo 73. -/
def e73_4074 : Entry := ⟨((540,-849,-432),(-120,432,-999),(-945,-540,-120)),0,5,32⟩
/-- Rotation entry 4075 in the panel certificates modulo 73. -/
def e73_4075 : Entry := ⟨((194,-275,1042),(-1058,-250,131),(-205,1030,310)),4,2,32⟩
/-- Rotation entry 4076 in the panel certificates modulo 73. -/
def e73_4076 : Entry := ⟨((250,-1030,275),(-422,-355,-946),(979,110,-478)),4,2,44⟩
/-- Rotation entry 4077 in the panel certificates modulo 73. -/
def e73_4077 : Entry := ⟨((637,890,-34),(-850,595,-350),(-266,230,1037)),4,2,71⟩
/-- Rotation entry 4078 in the panel certificates modulo 73. -/
def e73_4078 : Entry := ⟨((1080,-180,-15),(135,744,792),(120,783,-756)),0,5,9⟩
/-- Rotation entry 4079 in the panel certificates modulo 73. -/
def e73_4079 : Entry := ⟨((637,-850,266),(-890,-595,230),(34,350,1037)),4,2,14⟩
/-- Rotation entry 4080 in the panel certificates modulo 73. -/
def e73_4080 : Entry := ⟨((-470,-950,-275),(-350,-125,1030),(925,-530,250)),1,0,41⟩
/-- Rotation entry 4081 in the panel certificates modulo 73. -/
def e73_4081 : Entry := ⟨((-495,-960,-180),(96,153,-1080),(972,-504,15)),0,1,43⟩
/-- Rotation entry 4082 in the panel certificates modulo 73. -/
def e73_4082 : Entry := ⟨((135,-1080,-120),(120,135,-1080),(-1080,-120,-135)),0,0,70⟩
/-- Rotation entry 4083 in the panel certificates modulo 73. -/
def e73_4083 : Entry := ⟨((-730,-365,-730),(365,730,-730),(-730,730,365)),3,0,0⟩
/-- Rotation entry 4084 in the panel certificates modulo 73. -/
def e73_4084 : Entry := ⟨((365,730,730),(730,-730,365),(-730,-365,730)),4,0,0⟩
/-- Rotation entry 4085 in the panel certificates modulo 73. -/
def e73_4085 : Entry := ⟨((-1095,0,0),(0,-657,876),(0,-876,-657)),0,6,0⟩
/-- Rotation entry 4086 in the panel certificates modulo 73. -/
def e73_4086 : Entry := ⟨((-803,-146,730),(730,-365,730),(-146,-1022,-365)),1,4,0⟩
/-- Rotation entry 4087 in the panel certificates modulo 73. -/
def e73_4087 : Entry := ⟨((365,1022,146),(-730,146,803),(-730,365,-730)),1,5,0⟩
/-- Rotation entry 4088 in the panel certificates modulo 73. -/
def e73_4088 : Entry := ⟨((0,1095,0),(825,0,-720),(-720,0,-825)),0,0,3⟩
/-- Rotation entry 4089 in the panel certificates modulo 73. -/
def e73_4089 : Entry := ⟨((-15,1080,-180),(-180,-180,-1065),(1080,-15,-180)),0,0,6⟩
/-- Rotation entry 4090 in the panel certificates modulo 73. -/
def e73_4090 : Entry := ⟨((-180,1065,-180),(1080,180,-15),(-15,180,1080)),0,0,7⟩
/-- Rotation entry 4091 in the panel certificates modulo 73. -/
def e73_4091 : Entry := ⟨((-1080,-180,-15),(180,-1065,-180),(15,-180,1080)),0,0,8⟩
/-- Rotation entry 4092 in the panel certificates modulo 73. -/
def e73_4092 : Entry := ⟨((15,1080,180),(-180,180,-1065),(-1080,-15,180)),0,0,12⟩
/-- Rotation entry 4093 in the panel certificates modulo 73. -/
def e73_4093 : Entry := ⟨((-1065,180,180),(180,-15,1080),(-180,-1080,15)),0,0,13⟩
/-- Rotation entry 4094 in the panel certificates modulo 73. -/
def e73_4094 : Entry := ⟨((-1065,180,-180),(-180,-1080,-15),(180,-15,-1080)),0,0,14⟩
/-- Rotation entry 4095 in the panel certificates modulo 73. -/
def e73_4095 : Entry := ⟨((0,825,-720),(1095,0,0),(0,720,825)),0,0,18⟩
/-- Rotation entry 4096 in the panel certificates modulo 73. -/
def e73_4096 : Entry := ⟨((-945,120,540),(420,-540,855),(-360,-945,-420)),0,0,27⟩
/-- Rotation entry 4097 in the panel certificates modulo 73. -/
def e73_4097 : Entry := ⟨((-120,945,-540),(945,360,420),(-540,420,855)),0,0,28⟩
/-- Rotation entry 4098 in the panel certificates modulo 73. -/
def e73_4098 : Entry := ⟨((-945,-420,360),(540,-855,420),(-120,-540,-945)),0,0,29⟩
/-- Rotation entry 4099 in the panel certificates modulo 73. -/
def e73_4099 : Entry := ⟨((-540,855,420),(-120,-540,945),(-945,-420,-360)),0,0,31⟩
/-- Rotation entry 4100 in the panel certificates modulo 73. -/
def e73_4100 : Entry := ⟨((-945,-360,420),(540,-420,855),(120,-945,-540)),0,0,34⟩
/-- Rotation entry 4101 in the panel certificates modulo 73. -/
def e73_4101 : Entry := ⟨((-945,-120,540),(360,-945,420),(-420,-540,-855)),0,0,36⟩
/-- Rotation entry 4102 in the panel certificates modulo 73. -/
def e73_4102 : Entry := ⟨((540,855,420),(120,-540,945),(-945,420,360)),0,0,38⟩
/-- Rotation entry 4103 in the panel certificates modulo 73. -/
def e73_4103 : Entry := ⟨((495,960,180),(-660,180,855),(-720,495,-660)),0,0,43⟩
/-- Rotation entry 4104 in the panel certificates modulo 73. -/
def e73_4104 : Entry := ⟨((-180,855,-660),(495,660,720),(-960,180,495)),0,0,45⟩
/-- Rotation entry 4105 in the panel certificates modulo 73. -/
def e73_4105 : Entry := ⟨((-660,-855,180),(-495,180,-960),(-720,660,495)),0,0,47⟩
/-- Rotation entry 4106 in the panel certificates modulo 73. -/
def e73_4106 : Entry := ⟨((-960,-180,-495),(180,855,-660),(-495,660,720)),0,0,48⟩
/-- Rotation entry 4107 in the panel certificates modulo 73. -/
def e73_4107 : Entry := ⟨((-495,960,180),(660,180,855),(-720,-495,660)),0,0,50⟩
/-- Rotation entry 4108 in the panel certificates modulo 73. -/
def e73_4108 : Entry := ⟨((-495,960,-180),(720,495,660),(-660,-180,855)),0,0,51⟩
/-- Rotation entry 4109 in the panel certificates modulo 73. -/
def e73_4109 : Entry := ⟨((-660,495,720),(-180,-960,495),(-855,-180,-660)),0,0,58⟩
/-- Rotation entry 4110 in the panel certificates modulo 73. -/
def e73_4110 : Entry := ⟨((-660,720,495),(855,660,180),(180,-495,960)),0,0,60⟩
/-- Rotation entry 4111 in the panel certificates modulo 73. -/
def e73_4111 : Entry := ⟨((-180,855,660),(-495,-660,720),(-960,180,-495)),0,0,64⟩
/-- Rotation entry 4112 in the panel certificates modulo 73. -/
def e73_4112 : Entry := ⟨((180,855,660),(-960,-180,495),(-495,660,-720)),0,0,65⟩
/-- Rotation entry 4113 in the panel certificates modulo 73. -/
def e73_4113 : Entry := ⟨((-135,120,1080),(120,-1080,135),(-1080,-135,-120)),0,0,73⟩
/-- Rotation entry 4114 in the panel certificates modulo 73. -/
def e73_4114 : Entry := ⟨((-790,-355,-670),(470,530,-835),(-595,890,230)),1,0,10⟩
/-- Rotation entry 4115 in the panel certificates modulo 73. -/
def e73_4115 : Entry := ⟨((-835,470,530),(230,-595,890),(-670,-790,-355)),1,0,11⟩
/-- Rotation entry 4116 in the panel certificates modulo 73. -/
def e73_4116 : Entry := ⟨((-950,-470,-275),(-125,-350,1030),(-530,925,250)),1,0,24⟩
/-- Rotation entry 4117 in the panel certificates modulo 73. -/
def e73_4117 : Entry := ⟨((-730,365,-730),(205,1030,310),(-790,-70,755)),1,0,37⟩
/-- Rotation entry 4118 in the panel certificates modulo 73. -/
def e73_4118 : Entry := ⟨((-205,1010,-370),(110,-355,-1030),(1070,230,35)),1,0,39⟩
/-- Rotation entry 4119 in the panel certificates modulo 73. -/
def e73_4119 : Entry := ⟨((-755,190,-770),(530,-670,-685),(-590,-845,370)),1,0,46⟩
/-- Rotation entry 4120 in the panel certificates modulo 73. -/
def e73_4120 : Entry := ⟨((-205,1070,110),(-370,35,-1030),(1010,230,-355)),1,0,53⟩
/-- Rotation entry 4121 in the panel certificates modulo 73. -/
def e73_4121 : Entry := ⟨((125,530,950),(-1030,-250,275),(-350,925,-470)),1,0,54⟩
/-- Rotation entry 4122 in the panel certificates modulo 73. -/
def e73_4122 : Entry := ⟨((-605,910,70),(70,130,-1085),(910,595,130)),1,0,61⟩
/-- Rotation entry 4123 in the panel certificates modulo 73. -/
def e73_4123 : Entry := ⟨((-275,1030,250),(-470,-350,925),(-950,-125,-530)),1,0,62⟩
/-- Rotation entry 4124 in the panel certificates modulo 73. -/
def e73_4124 : Entry := ⟨((-770,-755,190),(370,-590,-845),(-685,530,-670)),1,0,63⟩
/-- Rotation entry 4125 in the panel certificates modulo 73. -/
def e73_4125 : Entry := ⟨((0,720,-825),(657,660,576),(-876,495,432)),0,2,17⟩
/-- Rotation entry 4126 in the panel certificates modulo 73. -/
def e73_4126 : Entry := ⟨((-540,945,-120),(432,120,-999),(-849,-540,-432)),0,2,20⟩
/-- Rotation entry 4127 in the panel certificates modulo 73. -/
def e73_4127 : Entry := ⟨((-855,180,660),(-252,-1065,-36),(-636,180,-873)),0,2,59⟩
/-- Rotation entry 4128 in the panel certificates modulo 73. -/
def e73_4128 : Entry := ⟨((-135,1080,120),(744,180,-783),(792,15,756)),0,2,70⟩
/-- Rotation entry 4129 in the panel certificates modulo 73. -/
def e73_4129 : Entry := ⟨((135,1080,-120),(792,-15,756),(-744,180,783)),0,2,74⟩
/-- Rotation entry 4130 in the panel certificates modulo 73. -/
def e73_4130 : Entry := ⟨((-1037,-230,-266),(350,-595,-850),(-34,890,-637)),1,2,69⟩
/-- Rotation entry 4131 in the panel certificates modulo 73. -/
def e73_4131 : Entry := ⟨((0,0,-1095),(876,657,0),(-657,876,0)),0,4,0⟩
/-- Rotation entry 4132 in the panel certificates modulo 73. -/
def e73_4132 : Entry := ⟨((-365,1022,146),(730,365,-730),(730,146,803)),4,5,0⟩
/-- Rotation entry 4133 in the panel certificates modulo 73. -/
def e73_4133 : Entry := ⟨((-1065,-180,180),(180,15,1080),(180,-1080,-15)),0,0,15⟩
/-- Rotation entry 4134 in the panel certificates modulo 73. -/
def e73_4134 : Entry := ⟨((-540,-855,420),(120,-540,-945),(-945,420,-360)),0,0,24⟩
/-- Rotation entry 4135 in the panel certificates modulo 73. -/
def e73_4135 : Entry := ⟨((120,945,540),(945,-360,420),(-540,-420,855)),0,0,35⟩
/-- Rotation entry 4136 in the panel certificates modulo 73. -/
def e73_4136 : Entry := ⟨((-945,540,120),(420,855,-540),(360,420,945)),0,0,37⟩
/-- Rotation entry 4137 in the panel certificates modulo 73. -/
def e73_4137 : Entry := ⟨((-960,495,180),(495,720,660),(-180,-660,855)),0,0,63⟩
/-- Rotation entry 4138 in the panel certificates modulo 73. -/
def e73_4138 : Entry := ⟨((-845,250,-650),(650,650,-595),(-250,845,650)),1,0,6⟩
/-- Rotation entry 4139 in the panel certificates modulo 73. -/
def e73_4139 : Entry := ⟨((-730,-790,-205),(730,-755,310),(-365,70,1030)),1,0,17⟩
/-- Rotation entry 4140 in the panel certificates modulo 73. -/
def e73_4140 : Entry := ⟨((-670,-835,230),(-355,530,890),(-790,470,-595)),1,0,42⟩
/-- Rotation entry 4141 in the panel certificates modulo 73. -/
def e73_4141 : Entry := ⟨((-370,35,-1030),(-205,1070,110),(-1010,-230,355)),1,0,53⟩
/-- Rotation entry 4142 in the panel certificates modulo 73. -/
def e73_4142 : Entry := ⟨((-1030,-250,275),(125,530,950),(350,-925,470)),1,0,54⟩
/-- Rotation entry 4143 in the panel certificates modulo 73. -/
def e73_4143 : Entry := ⟨((-595,-130,-910),(-910,-70,605),(-130,1085,-70)),1,0,66⟩
/-- Rotation entry 4144 in the panel certificates modulo 73. -/
def e73_4144 : Entry := ⟨((-755,-530,-590),(770,-685,-370),(190,670,-845)),1,0,71⟩
/-- Rotation entry 4145 in the panel certificates modulo 73. -/
def e73_4145 : Entry := ⟨((-770,-115,770),(605,-770,490),(490,770,605)),4,0,10⟩
/-- Rotation entry 4146 in the panel certificates modulo 73. -/
def e73_4146 : Entry := ⟨((-730,790,205),(365,70,1030),(-730,-755,310)),4,0,17⟩
/-- Rotation entry 4147 in the panel certificates modulo 73. -/
def e73_4147 : Entry := ⟨((-925,250,-530),(470,-275,-950),(350,1030,-125)),4,0,20⟩
/-- Rotation entry 4148 in the panel certificates modulo 73. -/
def e73_4148 : Entry := ⟨((205,1010,-370),(1070,-230,-35),(110,355,1030)),4,0,42⟩
/-- Rotation entry 4149 in the panel certificates modulo 73. -/
def e73_4149 : Entry := ⟨((-370,1030,-35),(205,110,1070),(-1010,-355,230)),4,0,43⟩
/-- Rotation entry 4150 in the panel certificates modulo 73. -/
def e73_4150 : Entry := ⟨((-350,470,-925),(125,-950,-530),(-1030,-275,250)),4,0,46⟩
/-- Rotation entry 4151 in the panel certificates modulo 73. -/
def e73_4151 : Entry := ⟨((-1085,-70,-130),(70,605,-910),(130,-910,-595)),4,0,53⟩
/-- Rotation entry 4152 in the panel certificates modulo 73. -/
def e73_4152 : Entry := ⟨((-590,-370,845),(-530,-685,-670),(-755,770,-190)),4,0,54⟩
/-- Rotation entry 4153 in the panel certificates modulo 73. -/
def e73_4153 : Entry := ⟨((-1070,110,-205),(-35,-1030,-370),(-230,-355,1010)),4,0,59⟩
/-- Rotation entry 4154 in the panel certificates modulo 73. -/
def e73_4154 : Entry := ⟨((-605,-70,-910),(-70,-1085,130),(-910,130,595)),4,0,62⟩
/-- Rotation entry 4155 in the panel certificates modulo 73. -/
def e73_4155 : Entry := ⟨((-770,755,-190),(685,530,-670),(370,590,845)),4,0,66⟩
/-- Rotation entry 4156 in the panel certificates modulo 73. -/
def e73_4156 : Entry := ⟨((-530,590,755),(670,845,-190),(685,-370,770)),4,0,70⟩
/-- Rotation entry 4157 in the panel certificates modulo 73. -/
def e73_4157 : Entry := ⟨((350,850,595),(-595,-350,850),(-850,595,-350)),4,0,71⟩
/-- Rotation entry 4158 in the panel certificates modulo 73. -/
def e73_4158 : Entry := ⟨((-873,660,36),(636,855,-252),(-180,-180,-1065)),0,2,6⟩
/-- Rotation entry 4159 in the panel certificates modulo 73. -/
def e73_4159 : Entry := ⟨((-756,-120,-783),(-15,-1080,180),(-792,135,744)),0,2,11⟩
/-- Rotation entry 4160 in the panel certificates modulo 73. -/
def e73_4160 : Entry := ⟨((-720,495,-660),(-792,-660,369),(231,-720,-792)),0,2,43⟩
/-- Rotation entry 4161 in the panel certificates modulo 73. -/
def e73_4161 : Entry := ⟨((-855,-180,660),(252,-1065,36),(636,180,873)),0,2,61⟩
/-- Rotation entry 4162 in the panel certificates modulo 73. -/
def e73_4162 : Entry := ⟨((-552,-945,-36),(135,-120,1080),(-936,540,177)),0,2,69⟩
/-- Rotation entry 4163 in the panel certificates modulo 73. -/
def e73_4163 : Entry := ⟨((-180,972,471),(855,420,-540),(660,-279,828)),0,5,20⟩
/-- Rotation entry 4164 in the panel certificates modulo 73. -/
def e73_4164 : Entry := ⟨((-180,960,-495),(-15,-504,-972),(-1080,-153,96)),0,5,59⟩
/-- Rotation entry 4165 in the panel certificates modulo 73. -/
def e73_4165 : Entry := ⟨((-120,135,1080),(-945,-552,-36),(-540,936,-177)),0,5,74⟩
/-- Rotation entry 4166 in the panel certificates modulo 73. -/
def e73_4166 : Entry := ⟨((-730,365,-730),(-730,-730,365),(365,-730,-730)),1,0,0⟩
/-- Rotation entry 4167 in the panel certificates modulo 73. -/
def e73_4167 : Entry := ⟨((-146,803,-730),(1022,-146,-365),(365,730,730)),4,4,0⟩
/-- Rotation entry 4168 in the panel certificates modulo 73. -/
def e73_4168 : Entry := ⟨((-876,657,0),(657,876,0),(0,0,1095)),0,1,0⟩
/-- Rotation entry 4169 in the panel certificates modulo 73. -/
def e73_4169 : Entry := ⟨((-720,0,-825),(825,0,-720),(0,1095,0)),0,0,3⟩
/-- Rotation entry 4170 in the panel certificates modulo 73. -/
def e73_4170 : Entry := ⟨((-720,-825,0),(0,0,1095),(825,-720,0)),0,0,4⟩
/-- Rotation entry 4171 in the panel certificates modulo 73. -/
def e73_4171 : Entry := ⟨((-180,-180,-1065),(-15,1080,-180),(-1080,15,180)),0,0,6⟩
/-- Rotation entry 4172 in the panel certificates modulo 73. -/
def e73_4172 : Entry := ⟨((-15,-1080,-180),(1080,15,-180),(-180,180,-1065)),0,0,12⟩
/-- Rotation entry 4173 in the panel certificates modulo 73. -/
def e73_4173 : Entry := ⟨((0,-825,-720),(1095,0,0),(0,720,-825)),0,0,17⟩
/-- Rotation entry 4174 in the panel certificates modulo 73. -/
def e73_4174 : Entry := ⟨((-420,-540,855),(360,-945,-420),(-945,-120,-540)),0,0,26⟩
/-- Rotation entry 4175 in the panel certificates modulo 73. -/
def e73_4175 : Entry := ⟨((-660,-855,-180),(720,-660,495),(495,-180,-960)),0,0,53⟩
/-- Rotation entry 4176 in the panel certificates modulo 73. -/
def e73_4176 : Entry := ⟨((180,-960,495),(855,-180,-660),(-660,-495,-720)),0,0,59⟩
/-- Rotation entry 4177 in the panel certificates modulo 73. -/
def e73_4177 : Entry := ⟨((-135,-1080,120),(1080,-120,135),(120,-135,-1080)),0,0,74⟩
/-- Rotation entry 4178 in the panel certificates modulo 73. -/
def e73_4178 : Entry := ⟨((-605,490,-770),(770,770,-115),(490,-605,-770)),1,0,5⟩
/-- Rotation entry 4179 in the panel certificates modulo 73. -/
def e73_4179 : Entry := ⟨((-355,-670,-790),(890,230,-595),(530,-835,470)),1,0,14⟩
/-- Rotation entry 4180 in the panel certificates modulo 73. -/
def e73_4180 : Entry := ⟨((-730,-205,-790),(730,310,-755),(365,-1030,-70)),1,0,18⟩
/-- Rotation entry 4181 in the panel certificates modulo 73. -/
def e73_4181 : Entry := ⟨((-835,-670,230),(530,-355,890),(470,-790,-595)),1,0,23⟩
/-- Rotation entry 4182 in the panel certificates modulo 73. -/
def e73_4182 : Entry := ⟨((-1030,350,125),(275,470,950),(-250,-925,530)),1,0,30⟩
/-- Rotation entry 4183 in the panel certificates modulo 73. -/
def e73_4183 : Entry := ⟨((230,-670,-835),(-595,-790,470),(-890,355,-530)),1,0,38⟩
/-- Rotation entry 4184 in the panel certificates modulo 73. -/
def e73_4184 : Entry := ⟨((-70,755,-790),(365,-730,-730),(-1030,-310,-205)),1,0,40⟩
/-- Rotation entry 4185 in the panel certificates modulo 73. -/
def e73_4185 : Entry := ⟨((35,-370,-1030),(1070,-205,110),(-230,-1010,355)),1,0,60⟩
/-- Rotation entry 4186 in the panel certificates modulo 73. -/
def e73_4186 : Entry := ⟨((-530,-755,-590),(685,-770,370),(670,190,-845)),1,0,72⟩
/-- Rotation entry 4187 in the panel certificates modulo 73. -/
def e73_4187 : Entry := ⟨((-845,250,650),(250,-845,650),(-650,-650,-595)),2,0,5⟩
/-- Rotation entry 4188 in the panel certificates modulo 73. -/
def e73_4188 : Entry := ⟨((-730,-790,205),(-730,755,310),(365,-70,1030)),2,0,18⟩
/-- Rotation entry 4189 in the panel certificates modulo 73. -/
def e73_4189 : Entry := ⟨((-355,530,-890),(-790,470,595),(-670,-835,-230)),2,0,20⟩
/-- Rotation entry 4190 in the panel certificates modulo 73. -/
def e73_4190 : Entry := ⟨((-125,-350,-1030),(-530,925,-250),(-950,-470,275)),2,0,38⟩
/-- Rotation entry 4191 in the panel certificates modulo 73. -/
def e73_4191 : Entry := ⟨((-1030,-205,310),(365,-730,730),(-70,-790,-755)),2,0,42⟩
/-- Rotation entry 4192 in the panel certificates modulo 73. -/
def e73_4192 : Entry := ⟨((350,-925,-470),(125,530,-950),(-1030,-250,-275)),2,0,43⟩
/-- Rotation entry 4193 in the panel certificates modulo 73. -/
def e73_4193 : Entry := ⟨((-370,-1030,-35),(1010,-355,-230),(-205,110,-1070)),2,0,51⟩
/-- Rotation entry 4194 in the panel certificates modulo 73. -/
def e73_4194 : Entry := ⟨((-925,350,-470),(530,125,-950),(-250,-1030,-275)),2,0,66⟩
/-- Rotation entry 4195 in the panel certificates modulo 73. -/
def e73_4195 : Entry := ⟨((190,-845,-670),(-770,370,-685),(-755,-590,530)),2,0,72⟩
/-- Rotation entry 4196 in the panel certificates modulo 73. -/
def e73_4196 : Entry := ⟨((-744,135,-792),(180,1080,15),(-783,120,756)),0,2,14⟩
/-- Rotation entry 4197 in the panel certificates modulo 73. -/
def e73_4197 : Entry := ⟨((-420,945,-360),(81,420,1008),(-1008,-360,231)),0,2,19⟩
/-- Rotation entry 4198 in the panel certificates modulo 73. -/
def e73_4198 : Entry := ⟨((-849,-540,-432),(-432,-120,999),(540,-945,120)),0,2,20⟩
/-- Rotation entry 4199 in the panel certificates modulo 73. -/
def e73_4199 : Entry := ⟨((-279,-660,828),(-420,855,540),(-972,-180,-471)),0,2,30⟩
/-- Rotation entry 4200 in the panel certificates modulo 73. -/
def e73_4200 : Entry := ⟨((-231,-720,792),(-792,660,369),(-720,-495,-660)),0,2,51⟩
/-- Rotation entry 4201 in the panel certificates modulo 73. -/
def e73_4201 : Entry := ⟨((120,-1080,135),(783,180,744),(-756,15,792)),0,2,73⟩
/-- Rotation entry 4202 in the panel certificates modulo 73. -/
def e73_4202 : Entry := ⟨((-855,-540,-420),(180,471,-972),(-660,828,279)),0,5,19⟩
/-- Rotation entry 4203 in the panel certificates modulo 73. -/
def e73_4203 : Entry := ⟨((180,-1041,-288),(-960,-288,441),(-495,180,-960)),0,5,47⟩
/-- Rotation entry 4204 in the panel certificates modulo 73. -/
def e73_4204 : Entry := ⟨((-825,432,576),(0,-876,657),(-720,-495,-660)),0,5,51⟩
/-- Rotation entry 4205 in the panel certificates modulo 73. -/
def e73_4205 : Entry := ⟨((-605,-602,-686),(70,790,-755),(910,-461,-398)),1,5,20⟩
/-- Rotation entry 4206 in the panel certificates modulo 73. -/
def e73_4206 : Entry := ⟨((-595,806,-442),(-910,-442,419),(-130,-595,-910)),1,5,43⟩
/-- Rotation entry 4207 in the panel certificates modulo 73. -/
def e73_4207 : Entry := ⟨((-945,360,420),(120,945,-540),(540,420,855)),0,0,25⟩
/-- Rotation entry 4208 in the panel certificates modulo 73. -/
def e73_4208 : Entry := ⟨((-845,-650,250),(650,-595,650),(250,-650,-845)),1,0,9⟩
/-- Rotation entry 4209 in the panel certificates modulo 73. -/
def e73_4209 : Entry := ⟨((355,-1010,-230),(-110,205,-1070),(-1030,-370,35)),1,0,44⟩
/-- Rotation entry 4210 in the panel certificates modulo 73. -/
def e73_4210 : Entry := ⟨((-120,1080,-135),(-756,15,792),(-783,-180,-744)),0,2,73⟩
/-- Rotation entry 4211 in the panel certificates modulo 73. -/
def e73_4211 : Entry := ⟨((-180,15,1080),(180,1080,15),(-1065,180,-180)),0,0,14⟩
/-- Rotation entry 4212 in the panel certificates modulo 73. -/
def e73_4212 : Entry := ⟨((-1080,135,-120),(120,1080,135),(-135,-120,1080)),0,0,68⟩
/-- Rotation entry 4213 in the panel certificates modulo 73. -/
def e73_4213 : Entry := ⟨((-605,-770,490),(770,-115,770),(-490,770,605)),1,0,7⟩
/-- Rotation entry 4214 in the panel certificates modulo 73. -/
def e73_4214 : Entry := ⟨((-350,-125,1030),(-470,-950,-275),(-925,530,-250)),1,0,41⟩
/-- Rotation entry 4215 in the panel certificates modulo 73. -/
def e73_4215 : Entry := ⟨((70,130,-1085),(-605,910,70),(-910,-595,-130)),1,0,61⟩
/-- Rotation entry 4216 in the panel certificates modulo 73. -/
def e73_4216 : Entry := ⟨((-873,-660,36),(180,-180,1065),(636,-855,-252)),0,2,12⟩
/-- Rotation entry 4217 in the panel certificates modulo 73. -/
def e73_4217 : Entry := ⟨((-792,15,-756),(744,-180,-783),(-135,-1080,120)),0,2,74⟩
/-- Rotation entry 4218 in the panel certificates modulo 73. -/
def e73_4218 : Entry := ⟨((-1080,-15,180),(-120,-756,-783),(135,-792,744)),0,5,12⟩
/-- Rotation entry 4219 in the panel certificates modulo 73. -/
def e73_4219 : Entry := ⟨((-1065,-36,252),(180,-873,636),(180,660,855)),0,5,44⟩
/-- Rotation entry 4220 in the panel certificates modulo 73. -/
def e73_4220 : Entry := ⟨((-945,-552,-36),(-120,135,1080),(540,-936,177)),0,5,74⟩
/-- Rotation entry 4221 in the panel certificates modulo 73. -/
def e73_4221 : Entry := ⟨((-730,-730,365),(755,-790,-70),(-310,-205,-1030)),1,0,28⟩
/-- Rotation entry 4222 in the panel certificates modulo 73. -/
def e73_4222 : Entry := ⟨((-845,670,190),(370,685,-770),(590,530,755)),1,0,73⟩
/-- Rotation entry 4223 in the panel certificates modulo 73. -/
def e73_4223 : Entry := ⟨((-166,-685,-838),(925,-530,250),(-562,-670,659)),1,2,41⟩
/-- Rotation entry 4224 in the panel certificates modulo 73. -/
def e73_4224 : Entry := ⟨((360,420,-945),(420,855,540),(-945,540,-120)),0,0,23⟩
/-- Rotation entry 4225 in the panel certificates modulo 73. -/
def e73_4225 : Entry := ⟨((360,945,-420),(-420,540,855),(-945,120,-540)),0,0,33⟩
/-- Rotation entry 4226 in the panel certificates modulo 73. -/
def e73_4226 : Entry := ⟨((120,1080,-135),(135,120,1080),(-1080,135,120)),0,0,72⟩
/-- Rotation entry 4227 in the panel certificates modulo 73. -/
def e73_4227 : Entry := ⟨((-125,-530,-950),(350,-925,470),(-1030,-250,275)),1,0,54⟩
/-- Rotation entry 4228 in the panel certificates modulo 73. -/
def e73_4228 : Entry := ⟨((360,504,-903),(420,-945,-360),(-945,-228,-504)),0,5,41⟩
/-- Rotation entry 4229 in the panel certificates modulo 73. -/
def e73_4229 : Entry := ⟨((-130,1085,-70),(-910,-70,605),(-595,-130,-910)),1,0,66⟩
/-- Rotation entry 4230 in the panel certificates modulo 73. -/
def e73_4230 : Entry := ⟨((-595,470,-790),(-230,835,670),(-890,-530,355)),1,0,25⟩
/-- Rotation entry 4231 in the panel certificates modulo 73. -/
def e73_4231 : Entry := ⟨((-470,925,-350),(-275,250,1030),(-950,-530,-125)),1,0,56⟩
/-- Rotation entry 4232 in the panel certificates modulo 73. -/
def e73_4232 : Entry := ⟨((0,-657,-876),(0,-876,657),(1095,0,0)),0,5,0⟩
/-- Rotation entry 4233 in the panel certificates modulo 73. -/
def e73_4233 : Entry := ⟨((0,-876,657),(0,-657,-876),(-1095,0,0)),0,5,0⟩
/-- Rotation entry 4234 in the panel certificates modulo 73. -/
def e73_4234 : Entry := ⟨((-1022,365,-146),(146,730,803),(-365,-730,730)),3,2,0⟩
/-- Rotation entry 4235 in the panel certificates modulo 73. -/
def e73_4235 : Entry := ⟨((-730,-803,146),(730,-730,-365),(-365,146,-1022)),3,5,0⟩
/-- Rotation entry 4236 in the panel certificates modulo 73. -/
def e73_4236 : Entry := ⟨((-180,-960,-495),(660,-495,720),(855,180,-660)),0,0,61⟩
/-- Rotation entry 4237 in the panel certificates modulo 73. -/
def e73_4237 : Entry := ⟨((-790,-355,670),(595,-890,230),(-470,-530,-835)),2,0,9⟩
/-- Rotation entry 4238 in the panel certificates modulo 73. -/
def e73_4238 : Entry := ⟨((-115,770,-770),(770,605,490),(-770,490,605)),2,0,14⟩
/-- Rotation entry 4239 in the panel certificates modulo 73. -/
def e73_4239 : Entry := ⟨((-355,890,-530),(790,595,470),(-670,230,835)),2,0,41⟩
/-- Rotation entry 4240 in the panel certificates modulo 73. -/
def e73_4240 : Entry := ⟨((-685,530,670),(370,-590,845),(-770,-755,-190)),2,0,44⟩
/-- Rotation entry 4241 in the panel certificates modulo 73. -/
def e73_4241 : Entry := ⟨((-770,370,-685),(190,-845,-670),(755,590,-530)),2,0,72⟩
/-- Rotation entry 4242 in the panel certificates modulo 73. -/
def e73_4242 : Entry := ⟨((-420,-945,-360),(-81,420,-1008),(-1008,360,231)),0,2,40⟩
/-- Rotation entry 4243 in the panel certificates modulo 73. -/
def e73_4243 : Entry := ⟨((-873,180,636),(-36,-1065,252),(-660,-180,-855)),0,2,50⟩
/-- Rotation entry 4244 in the panel certificates modulo 73. -/
def e73_4244 : Entry := ⟨((-792,-15,-756),(744,180,-783),(135,-1080,-120)),0,2,70⟩
/-- Rotation entry 4245 in the panel certificates modulo 73. -/
def e73_4245 : Entry := ⟨((-1021,230,322),(322,-35,1046),(230,1070,-35)),2,2,30⟩
/-- Rotation entry 4246 in the panel certificates modulo 73. -/
def e73_4246 : Entry := ⟨((-803,730,146),(590,755,-530),(-454,-310,-947)),2,2,71⟩
/-- Rotation entry 4247 in the panel certificates modulo 73. -/
def e73_4247 : Entry := ⟨((180,180,-1065),(1080,-15,180),(-15,1080,180)),0,0,5⟩
/-- Rotation entry 4248 in the panel certificates modulo 73. -/
def e73_4248 : Entry := ⟨((120,945,-540),(-945,360,420),(-540,-420,-855)),0,0,25⟩
/-- Rotation entry 4249 in the panel certificates modulo 73. -/
def e73_4249 : Entry := ⟨((420,-855,-540),(945,540,-120),(-360,420,-945)),0,0,30⟩
/-- Rotation entry 4250 in the panel certificates modulo 73. -/
def e73_4250 : Entry := ⟨((540,120,-945),(420,945,360),(-855,540,-420)),0,0,40⟩
/-- Rotation entry 4251 in the panel certificates modulo 73. -/
def e73_4251 : Entry := ⟨((720,-495,-660),(495,960,-180),(-660,180,-855)),0,0,54⟩
/-- Rotation entry 4252 in the panel certificates modulo 73. -/
def e73_4252 : Entry := ⟨((-120,-135,-1080),(135,-1080,120),(1080,120,-135)),0,0,71⟩
/-- Rotation entry 4253 in the panel certificates modulo 73. -/
def e73_4253 : Entry := ⟨((-530,-890,-355),(470,-595,790),(835,-230,-670)),2,0,26⟩
/-- Rotation entry 4254 in the panel certificates modulo 73. -/
def e73_4254 : Entry := ⟨((-250,-1030,-275),(925,-350,470),(530,125,-950)),2,0,66⟩
/-- Rotation entry 4255 in the panel certificates modulo 73. -/
def e73_4255 : Entry := ⟨((-177,540,-936),(-36,945,552),(1080,120,-135)),0,2,71⟩
/-- Rotation entry 4256 in the panel certificates modulo 73. -/
def e73_4256 : Entry := ⟨((-135,-120,-1080),(-552,945,-36),(-936,-540,177)),0,2,72⟩
/-- Rotation entry 4257 in the panel certificates modulo 73. -/
def e73_4257 : Entry := ⟨((180,-960,-495),(855,-180,660),(660,495,-720)),0,0,56⟩
/-- Rotation entry 4258 in the panel certificates modulo 73. -/
def e73_4258 : Entry := ⟨((180,-495,-960),(660,-720,495),(855,660,-180)),0,0,62⟩
/-- Rotation entry 4259 in the panel certificates modulo 73. -/
def e73_4259 : Entry := ⟨((36,-1065,-252),(660,-180,855),(873,180,-636)),0,2,54⟩
/-- Rotation entry 4260 in the panel certificates modulo 73. -/
def e73_4260 : Entry := ⟨((-876,0,657),(0,1095,0),(657,0,876)),0,2,0⟩
/-- Rotation entry 4261 in the panel certificates modulo 73. -/
def e73_4261 : Entry := ⟨((-960,-495,180),(-495,720,-660),(-180,660,855)),0,0,49⟩
/-- Rotation entry 4262 in the panel certificates modulo 73. -/
def e73_4262 : Entry := ⟨((180,-660,855),(495,-720,-660),(-960,-495,-180)),0,0,66⟩
/-- Rotation entry 4263 in the panel certificates modulo 73. -/
def e73_4263 : Entry := ⟨((-792,744,135),(-15,180,-1080),(-756,-783,-120)),0,1,8⟩
/-- Rotation entry 4264 in the panel certificates modulo 73. -/
def e73_4264 : Entry := ⟨((-231,-1008,-360),(1008,-81,-420),(360,-420,945)),0,1,30⟩
/-- Rotation entry 4265 in the panel certificates modulo 73. -/
def e73_4265 : Entry := ⟨((-855,-540,420),(-12,684,855),(684,-663,540)),0,1,41⟩
/-- Rotation entry 4266 in the panel certificates modulo 73. -/
def e73_4266 : Entry := ⟨((180,-1065,-180),(636,252,-855),(-873,-36,-660)),0,4,8⟩
/-- Rotation entry 4267 in the panel certificates modulo 73. -/
def e73_4267 : Entry := ⟨((-36,-177,-1080),(-552,936,-135),(-945,-540,120)),0,4,30⟩
/-- Rotation entry 4268 in the panel certificates modulo 73. -/
def e73_4268 : Entry := ⟨((-432,-999,120),(540,-120,945),(-849,432,540)),0,4,41⟩
/-- Rotation entry 4269 in the panel certificates modulo 73. -/
def e73_4269 : Entry := ⟨((-154,-778,-755),(1078,-29,-190),(-115,770,-770)),2,4,14⟩
/-- Rotation entry 4270 in the panel certificates modulo 73. -/
def e73_4270 : Entry := ⟨((-540,-945,-120),(420,-360,945),(855,-420,-540)),0,0,39⟩
/-- Rotation entry 4271 in the panel certificates modulo 73. -/
def e73_4271 : Entry := ⟨((-1030,110,355),(370,205,1010),(-35,-1070,230)),2,0,31⟩
/-- Rotation entry 4272 in the panel certificates modulo 73. -/
def e73_4272 : Entry := ⟨((-590,-845,-370),(-755,190,770),(530,-670,685)),2,0,52⟩
/-- Rotation entry 4273 in the panel certificates modulo 73. -/
def e73_4273 : Entry := ⟨((-230,-1010,-355),(1070,-205,-110),(-35,370,-1030)),2,0,62⟩
/-- Rotation entry 4274 in the panel certificates modulo 73. -/
def e73_4274 : Entry := ⟨((-999,-432,120),(-120,540,945),(432,-849,540)),0,1,24⟩
/-- Rotation entry 4275 in the panel certificates modulo 73. -/
def e73_4275 : Entry := ⟨((744,-792,135),(180,-15,-1080),(-783,-756,-120)),0,4,14⟩
/-- Rotation entry 4276 in the panel certificates modulo 73. -/
def e73_4276 : Entry := ⟨((-540,-855,420),(684,-12,855),(-663,684,540)),0,4,24⟩
/-- Rotation entry 4277 in the panel certificates modulo 73. -/
def e73_4277 : Entry := ⟨((-365,730,-730),(146,803,730),(-1022,-146,365)),2,1,0⟩
/-- Rotation entry 4278 in the panel certificates modulo 73. -/
def e73_4278 : Entry := ⟨((-890,-530,-355),(595,-470,-790),(-230,835,-670)),2,0,35⟩
/-- Rotation entry 4279 in the panel certificates modulo 73. -/
def e73_4279 : Entry := ⟨((-890,355,530),(595,790,470),(230,-670,835)),2,0,24⟩
/-- Rotation entry 4280 in the panel certificates modulo 73. -/
def e73_4280 : Entry := ⟨((-792,369,-660),(231,-792,-720),(-720,-660,495)),0,1,52⟩
/-- Rotation entry 4281 in the panel certificates modulo 73. -/
def e73_4281 : Entry := ⟨((-154,-1078,115),(755,-190,-770),(-778,29,-770)),2,4,52⟩
/-- Rotation entry 4282 in the panel certificates modulo 73. -/
def e73_4282 : Entry := ⟨((365,730,730),(146,730,-803),(-1022,365,146)),4,3,0⟩
/-- Rotation entry 4283 in the panel certificates modulo 73. -/
def e73_4283 : Entry := ⟨((0,1095,0),(-876,0,657),(-657,0,-876)),0,2,0⟩
/-- Rotation entry 4284 in the panel certificates modulo 73. -/
def e73_4284 : Entry := ⟨((-825,0,-720),(-720,0,825),(0,-1095,0)),0,0,2⟩
/-- Rotation entry 4285 in the panel certificates modulo 73. -/
def e73_4285 : Entry := ⟨((420,360,-945),(855,420,540),(-540,945,120)),0,0,42⟩
/-- Rotation entry 4286 in the panel certificates modulo 73. -/
def e73_4286 : Entry := ⟨((-495,180,-960),(-660,-855,180),(720,-660,-495)),0,0,47⟩
/-- Rotation entry 4287 in the panel certificates modulo 73. -/
def e73_4287 : Entry := ⟨((-660,-720,-495),(180,495,-960),(-855,660,180)),0,0,57⟩
/-- Rotation entry 4288 in the panel certificates modulo 73. -/
def e73_4288 : Entry := ⟨((-790,205,730),(70,-1030,365),(-755,-310,-730)),4,0,4⟩
/-- Rotation entry 4289 in the panel certificates modulo 73. -/
def e73_4289 : Entry := ⟨((-230,890,-595),(670,-355,-790),(835,530,470)),4,0,9⟩
/-- Rotation entry 4290 in the panel certificates modulo 73. -/
def e73_4290 : Entry := ⟨((-755,-70,-790),(310,-1030,-205),(730,365,-730)),4,0,38⟩
/-- Rotation entry 4291 in the panel certificates modulo 73. -/
def e73_4291 : Entry := ⟨((-250,1030,-275),(530,-125,-950),(925,350,470)),4,0,44⟩
/-- Rotation entry 4292 in the panel certificates modulo 73. -/
def e73_4292 : Entry := ⟨((-15,-180,-1080),(972,495,-96),(-504,960,-153)),0,3,10⟩
/-- Rotation entry 4293 in the panel certificates modulo 73. -/
def e73_4293 : Entry := ⟨((-873,-660,-36),(636,-855,252),(180,-180,-1065)),0,3,11⟩
/-- Rotation entry 4294 in the panel certificates modulo 73. -/
def e73_4294 : Entry := ⟨((-972,15,-504),(-495,180,960),(-96,-1080,153)),0,3,53⟩
/-- Rotation entry 4295 in the panel certificates modulo 73. -/
def e73_4295 : Entry := ⟨((-660,495,-720),(369,-660,-792),(792,720,-231)),0,3,61⟩
/-- Rotation entry 4296 in the panel certificates modulo 73. -/
def e73_4296 : Entry := ⟨((-783,-180,744),(120,-1080,-135),(-756,15,-792)),0,3,69⟩
/-- Rotation entry 4297 in the panel certificates modulo 73. -/
def e73_4297 : Entry := ⟨((-1080,-120,-135),(36,-945,552),(-177,540,936)),0,3,70⟩
/-- Rotation entry 4298 in the panel certificates modulo 73. -/
def e73_4298 : Entry := ⟨((-1080,120,-135),(-36,-945,-552),(177,540,-936)),0,3,74⟩
/-- Rotation entry 4299 in the panel certificates modulo 73. -/
def e73_4299 : Entry := ⟨((307,650,-826),(910,-595,-130),(-526,-650,-707)),4,3,56⟩
/-- Rotation entry 4300 in the panel certificates modulo 73. -/
def e73_4300 : Entry := ⟨((125,1030,-350),(950,-275,-470),(-530,-250,-925)),4,0,35⟩
/-- Rotation entry 4301 in the panel certificates modulo 73. -/
def e73_4301 : Entry := ⟨((-925,-530,250),(350,-125,1030),(470,-950,-275)),4,0,40⟩
/-- Rotation entry 4302 in the panel certificates modulo 73. -/
def e73_4302 : Entry := ⟨((-365,-730,-730),(1022,-365,-146),(146,730,-803)),4,3,0⟩
/-- Rotation entry 4303 in the panel certificates modulo 73. -/
def e73_4303 : Entry := ⟨((180,-180,-1065),(1080,15,180),(15,1080,-180)),0,0,11⟩
/-- Rotation entry 4304 in the panel certificates modulo 73. -/
def e73_4304 : Entry := ⟨((-770,770,-115),(605,490,-770),(-490,-605,-770)),4,0,12⟩
/-- Rotation entry 4305 in the panel certificates modulo 73. -/
def e73_4305 : Entry := ⟨((-1070,35,230),(205,-370,1010),(-110,-1030,-355)),4,0,19⟩
/-- Rotation entry 4306 in the panel certificates modulo 73. -/
def e73_4306 : Entry := ⟨((70,755,-790),(365,730,730),(-1030,310,205)),4,0,41⟩
/-- Rotation entry 4307 in the panel certificates modulo 73. -/
def e73_4307 : Entry := ⟨((-685,670,-530),(-770,-190,755),(370,845,590)),4,0,48⟩
/-- Rotation entry 4308 in the panel certificates modulo 73. -/
def e73_4308 : Entry := ⟨((-530,-685,-670),(755,-770,190),(-590,-370,845)),4,0,54⟩
/-- Rotation entry 4309 in the panel certificates modulo 73. -/
def e73_4309 : Entry := ⟨((-275,-250,-1030),(950,-530,-125),(-470,-925,350)),4,0,61⟩
/-- Rotation entry 4310 in the panel certificates modulo 73. -/
def e73_4310 : Entry := ⟨((180,1065,-180),(-855,252,636),(-660,-36,-873)),0,5,10⟩
/-- Rotation entry 4311 in the panel certificates modulo 73. -/
def e73_4311 : Entry := ⟨((-855,540,420),(-660,-828,-279),(-180,471,-972)),0,5,22⟩
/-- Rotation entry 4312 in the panel certificates modulo 73. -/
def e73_4312 : Entry := ⟨((540,684,-663),(420,-855,-540),(-855,12,-684)),0,5,30⟩
/-- Rotation entry 4313 in the panel certificates modulo 73. -/
def e73_4313 : Entry := ⟨((0,-657,-876),(825,576,-432),(-720,660,-495)),0,5,53⟩
/-- Rotation entry 4314 in the panel certificates modulo 73. -/
def e73_4314 : Entry := ⟨((-855,180,-660),(540,-471,-828),(420,972,-279)),0,5,56⟩
/-- Rotation entry 4315 in the panel certificates modulo 73. -/
def e73_4315 : Entry := ⟨((540,-120,-945),(855,540,420),(-420,945,-360)),0,0,19⟩
/-- Rotation entry 4316 in the panel certificates modulo 73. -/
def e73_4316 : Entry := ⟨((120,135,-1080),(135,-1080,-120),(1080,120,135)),0,0,70⟩
/-- Rotation entry 4317 in the panel certificates modulo 73. -/
def e73_4317 : Entry := ⟨((-790,-755,70),(730,-730,365),(205,-310,-1030)),4,0,26⟩
/-- Rotation entry 4318 in the panel certificates modulo 73. -/
def e73_4318 : Entry := ⟨((-365,-730,-730),(-1030,310,205),(70,755,-790)),4,0,41⟩
/-- Rotation entry 4319 in the panel certificates modulo 73. -/
def e73_4319 : Entry := ⟨((-530,950,125),(-250,-275,1030),(-925,-470,-350)),4,0,65⟩
/-- Rotation entry 4320 in the panel certificates modulo 73. -/
def e73_4320 : Entry := ⟨((120,-540,-945),(135,-936,552),(-1080,-177,-36)),0,5,24⟩
/-- Rotation entry 4321 in the panel certificates modulo 73. -/
def e73_4321 : Entry := ⟨((-146,-365,-1022),(803,-730,146),(730,730,-365)),1,3,0⟩
/-- Rotation entry 4322 in the panel certificates modulo 73. -/
def e73_4322 : Entry := ⟨((-420,-945,360),(855,-540,-420),(-540,-120,-945)),0,0,22⟩
/-- Rotation entry 4323 in the panel certificates modulo 73. -/
def e73_4323 : Entry := ⟨((-790,355,670),(-595,-890,-230),(-470,530,-835)),4,0,7⟩
/-- Rotation entry 4324 in the panel certificates modulo 73. -/
def e73_4324 : Entry := ⟨((-495,96,-972),(960,-153,-504),(180,1080,15)),0,5,14⟩
/-- Rotation entry 4325 in the panel certificates modulo 73. -/
def e73_4325 : Entry := ⟨((-360,-903,-504),(945,-504,228),(420,360,-945)),0,5,42⟩
/-- Rotation entry 4326 in the panel certificates modulo 73. -/
def e73_4326 : Entry := ⟨((-960,-288,441),(495,-180,960),(180,-1041,-288)),0,5,47⟩
/-- Rotation entry 4327 in the panel certificates modulo 73. -/
def e73_4327 : Entry := ⟨((-540,177,936),(120,1080,-135),(-945,36,-552)),0,5,72⟩
/-- Rotation entry 4328 in the panel certificates modulo 73. -/
def e73_4328 : Entry := ⟨((-605,770,-490),(-70,547,946),(-910,-554,253)),4,5,10⟩
/-- Rotation entry 4329 in the panel certificates modulo 73. -/
def e73_4329 : Entry := ⟨((-230,-58,-1069),(670,845,-190),(835,-694,-142)),4,5,70⟩
/-- Rotation entry 4330 in the panel certificates modulo 73. -/
def e73_4330 : Entry := ⟨((-730,-755,310),(730,-790,-205),(365,70,1030)),4,0,17⟩
/-- Rotation entry 4331 in the panel certificates modulo 73. -/
def e73_4331 : Entry := ⟨((-540,945,120),(-432,-120,-999),(-849,-540,432)),0,3,42⟩
/-- Rotation entry 4332 in the panel certificates modulo 73. -/
def e73_4332 : Entry := ⟨((-792,-15,756),(135,-1080,120),(744,180,783)),0,3,71⟩
/-- Rotation entry 4333 in the panel certificates modulo 73. -/
def e73_4333 : Entry := ⟨((-1080,-135,120),(-120,1080,135),(135,-120,1080)),0,0,69⟩
/-- Rotation entry 4334 in the panel certificates modulo 73. -/
def e73_4334 : Entry := ⟨((-310,755,-730),(-205,-790,-730),(-1030,-70,365)),1,0,4⟩
/-- Rotation entry 4335 in the panel certificates modulo 73. -/
def e73_4335 : Entry := ⟨((-590,-755,-530),(845,-190,-670),(-370,770,-685)),1,0,70⟩
/-- Rotation entry 4336 in the panel certificates modulo 73. -/
def e73_4336 : Entry := ⟨((-855,-420,540),(-12,-855,-684),(-684,540,-663)),0,3,20⟩
/-- Rotation entry 4337 in the panel certificates modulo 73. -/
def e73_4337 : Entry := ⟨((-432,540,-849),(999,120,-432),(120,945,540)),0,3,35⟩
/-- Rotation entry 4338 in the panel certificates modulo 73. -/
def e73_4338 : Entry := ⟨((-660,-495,-720),(369,660,-792),(-792,720,231)),0,3,59⟩
/-- Rotation entry 4339 in the panel certificates modulo 73. -/
def e73_4339 : Entry := ⟨((-177,-540,936),(36,945,552),(-1080,120,-135)),0,3,74⟩
/-- Rotation entry 4340 in the panel certificates modulo 73. -/
def e73_4340 : Entry := ⟨((-360,231,1008),(-420,-1008,81),(-945,360,-420)),0,5,35⟩
/-- Rotation entry 4341 in the panel certificates modulo 73. -/
def e73_4341 : Entry := ⟨((-945,420,360),(-360,-1008,231),(-420,-81,-1008)),0,5,38⟩
/-- Rotation entry 4342 in the panel certificates modulo 73. -/
def e73_4342 : Entry := ⟨((-614,-230,877),(-173,-1010,-386),(-890,355,-530)),1,3,38⟩
/-- Rotation entry 4343 in the panel certificates modulo 73. -/
def e73_4343 : Entry := ⟨((70,790,-755),(605,602,686),(-910,461,398)),1,5,20⟩
/-- Rotation entry 4344 in the panel certificates modulo 73. -/
def e73_4344 : Entry := ⟨((-230,670,835),(890,-355,530),(-595,-790,470)),1,0,38⟩
/-- Rotation entry 4345 in the panel certificates modulo 73. -/
def e73_4345 : Entry := ⟨((-432,-120,-999),(540,-945,-120),(849,540,-432)),0,3,42⟩
/-- Rotation entry 4346 in the panel certificates modulo 73. -/
def e73_4346 : Entry := ⟨((-910,605,-70),(130,70,-1085),(595,910,130)),1,0,48⟩
/-- Rotation entry 4347 in the panel certificates modulo 73. -/
def e73_4347 : Entry := ⟨((-250,-845,-650),(650,-650,595),(-845,-250,650)),4,0,11⟩
/-- Rotation entry 4348 in the panel certificates modulo 73. -/
def e73_4348 : Entry := ⟨((-770,-190,755),(685,-670,530),(-370,-845,-590)),4,0,48⟩
/-- Rotation entry 4349 in the panel certificates modulo 73. -/
def e73_4349 : Entry := ⟨((-420,-360,945),(360,903,504),(-945,504,-228)),0,5,42⟩
/-- Rotation entry 4350 in the panel certificates modulo 73. -/
def e73_4350 : Entry := ⟨((-110,205,-1070),(1037,-310,-166),(-334,-1030,-163)),1,3,44⟩
/-- Rotation entry 4351 in the panel certificates modulo 73. -/
def e73_4351 : Entry := ⟨((-925,118,574),(350,-749,718),(470,790,595)),4,5,30⟩
/-- Rotation entry 4352 in the panel certificates modulo 73. -/
def e73_4352 : Entry := ⟨((-850,266,-637),(-350,-1037,34),(595,-230,-890)),1,5,12⟩
/-- Rotation entry 4353 in the panel certificates modulo 73. -/
def e73_4353 : Entry := ⟨((-110,205,-1070),(355,-1010,-230),(1030,370,-35)),1,0,44⟩
/-- Rotation entry 4354 in the panel certificates modulo 73. -/
def e73_4354 : Entry := ⟨((0,-1095,0),(657,0,-876),(-876,0,-657)),0,3,0⟩
/-- Rotation entry 4355 in the panel certificates modulo 73. -/
def e73_4355 : Entry := ⟨((-595,-130,-910),(-442,-910,419),(806,-595,-442)),1,2,66⟩
/-- Rotation entry 4356 in the panel certificates modulo 73. -/
def e73_4356 : Entry := ⟨((-130,-595,-910),(-910,-442,419),(-595,806,-442)),1,5,43⟩
/-- Rotation entry 4357 in the panel certificates modulo 73. -/
def e73_4357 : Entry := ⟨((205,1010,-370),(1070,-230,-35),(-110,-355,-1030)),4,0,42⟩
/-- Rotation entry 4358 in the panel certificates modulo 73. -/
def e73_4358 : Entry := ⟨((-1030,275,-250),(-125,-950,-530),(350,470,-925)),1,0,47⟩
/-- Rotation entry 4359 in the panel certificates modulo 73. -/
def e73_4359 : Entry := ⟨((70,130,-1085),(605,-910,-70),(-910,-595,-130)),1,0,61⟩
/-- Rotation entry 4360 in the panel certificates modulo 73. -/
def e73_4360 : Entry := ⟨((-850,350,-595),(-350,595,850),(595,850,-350)),1,0,69⟩
/-- Rotation entry 4361 in the panel certificates modulo 73. -/
def e73_4361 : Entry := ⟨((-730,730,-365),(-146,365,1022),(-803,-730,146)),4,2,0⟩
/-- Rotation entry 4362 in the panel certificates modulo 73. -/
def e73_4362 : Entry := ⟨((-684,855,-12),(540,420,-855),(663,540,684)),0,2,35⟩
/-- Rotation entry 4363 in the panel certificates modulo 73. -/
def e73_4363 : Entry := ⟨((730,730,365),(365,-730,730),(-730,365,730)),2,0,0⟩
/-- Rotation entry 4364 in the panel certificates modulo 73. -/
def e73_4364 : Entry := ⟨((1080,180,15),(15,-180,1080),(-180,1065,180)),0,0,8⟩
/-- Rotation entry 4365 in the panel certificates modulo 73. -/
def e73_4365 : Entry := ⟨((180,-15,1080),(-1065,180,180),(180,1080,-15)),0,0,13⟩
/-- Rotation entry 4366 in the panel certificates modulo 73. -/
def e73_4366 : Entry := ⟨((420,360,945),(540,-945,120),(-855,-420,540)),0,0,20⟩
/-- Rotation entry 4367 in the panel certificates modulo 73. -/
def e73_4367 : Entry := ⟨((945,540,120),(420,-855,540),(-360,420,945)),0,0,32⟩
/-- Rotation entry 4368 in the panel certificates modulo 73. -/
def e73_4368 : Entry := ⟨((420,-360,945),(-540,-945,-120),(-855,420,540)),0,0,39⟩
/-- Rotation entry 4369 in the panel certificates modulo 73. -/
def e73_4369 : Entry := ⟨((420,945,360),(540,120,-945),(855,-540,420)),0,0,40⟩
/-- Rotation entry 4370 in the panel certificates modulo 73. -/
def e73_4370 : Entry := ⟨((855,-180,660),(180,-960,-495),(-660,-495,720)),0,0,56⟩
/-- Rotation entry 4371 in the panel certificates modulo 73. -/
def e73_4371 : Entry := ⟨((-120,1080,135),(-1080,-135,120),(-135,120,-1080)),0,0,69⟩
/-- Rotation entry 4372 in the panel certificates modulo 73. -/
def e73_4372 : Entry := ⟨((1080,-120,135),(-135,-1080,120),(-120,135,1080)),0,0,74⟩
/-- Rotation entry 4373 in the panel certificates modulo 73. -/
def e73_4373 : Entry := ⟨((835,-230,670),(470,-595,-790),(530,890,-355)),1,0,36⟩
/-- Rotation entry 4374 in the panel certificates modulo 73. -/
def e73_4374 : Entry := ⟨((-530,670,685),(-590,-845,370),(-755,190,-770)),1,0,46⟩
/-- Rotation entry 4375 in the panel certificates modulo 73. -/
def e73_4375 : Entry := ⟨((420,540,-855),(855,-684,-12),(540,663,684)),0,5,26⟩
/-- Rotation entry 4376 in the panel certificates modulo 73. -/
def e73_4376 : Entry := ⟨((945,-36,552),(540,-177,-936),(-120,-1080,135)),0,5,72⟩
/-- Rotation entry 4377 in the panel certificates modulo 73. -/
def e73_4377 : Entry := ⟨((-530,835,-470),(-925,-586,2),(-250,398,989)),1,5,14⟩
/-- Rotation entry 4378 in the panel certificates modulo 73. -/
def e73_4378 : Entry := ⟨((670,-530,685),(-355,-958,-394),(-790,-19,758)),1,5,57⟩
/-- Rotation entry 4379 in the panel certificates modulo 73. -/
def e73_4379 : Entry := ⟨((1085,134,62),(-70,62,1091),(-130,1085,-70)),1,5,66⟩
/-- Rotation entry 4380 in the panel certificates modulo 73. -/
def e73_4380 : Entry := ⟨((720,660,-495),(660,-855,-180),(495,180,960)),0,0,52⟩
/-- Rotation entry 4381 in the panel certificates modulo 73. -/
def e73_4381 : Entry := ⟨((-595,650,650),(-650,-845,250),(650,-250,845)),1,0,16⟩
/-- Rotation entry 4382 in the panel certificates modulo 73. -/
def e73_4382 : Entry := ⟨((355,1030,-110),(-1010,370,205),(-230,-35,-1070)),1,0,26⟩
/-- Rotation entry 4383 in the panel certificates modulo 73. -/
def e73_4383 : Entry := ⟨((-275,250,1030),(-470,925,-350),(950,530,125)),1,0,56⟩
/-- Rotation entry 4384 in the panel certificates modulo 73. -/
def e73_4384 : Entry := ⟨((-685,770,-370),(-530,-755,-590),(-670,-190,845)),1,0,72⟩
/-- Rotation entry 4385 in the panel certificates modulo 73. -/
def e73_4385 : Entry := ⟨((960,441,288),(495,-960,-180),(-180,-288,1041)),0,5,50⟩
/-- Rotation entry 4386 in the panel certificates modulo 73. -/
def e73_4386 : Entry := ⟨((540,828,-471),(855,-660,-180),(-420,-279,-972)),0,5,57⟩
/-- Rotation entry 4387 in the panel certificates modulo 73. -/
def e73_4387 : Entry := ⟨((-530,925,250),(-685,-166,-838),(670,562,-659)),1,5,24⟩
/-- Rotation entry 4388 in the panel certificates modulo 73. -/
def e73_4388 : Entry := ⟨((-1010,370,205),(355,1030,-110),(230,35,1070)),1,0,26⟩
/-- Rotation entry 4389 in the panel certificates modulo 73. -/
def e73_4389 : Entry := ⟨((595,-350,850),(350,-850,-595),(850,595,-350)),1,0,74⟩
/-- Rotation entry 4390 in the panel certificates modulo 73. -/
def e73_4390 : Entry := ⟨((-890,-230,595),(-355,-670,-790),(-530,835,-470)),1,0,14⟩
/-- Rotation entry 4391 in the panel certificates modulo 73. -/
def e73_4391 : Entry := ⟨((-945,-120,540),(540,-432,849),(120,999,432)),0,5,36⟩
/-- Rotation entry 4392 in the panel certificates modulo 73. -/
def e73_4392 : Entry := ⟨((730,365,730),(755,70,-790),(-310,1030,-205)),3,0,24⟩
/-- Rotation entry 4393 in the panel certificates modulo 73. -/
def e73_4393 : Entry := ⟨((-275,950,-470),(1030,125,-350),(250,530,925)),3,0,26⟩
/-- Rotation entry 4394 in the panel certificates modulo 73. -/
def e73_4394 : Entry := ⟨((205,-310,1030),(-790,-755,-70),(-730,730,365)),3,0,36⟩
/-- Rotation entry 4395 in the panel certificates modulo 73. -/
def e73_4395 : Entry := ⟨((-1010,230,355),(205,1070,-110),(370,35,1030)),3,0,46⟩
/-- Rotation entry 4396 in the panel certificates modulo 73. -/
def e73_4396 : Entry := ⟨((-845,590,370),(190,755,-770),(670,530,685)),3,0,62⟩
/-- Rotation entry 4397 in the panel certificates modulo 73. -/
def e73_4397 : Entry := ⟨((110,205,1070),(1030,-370,-35),(355,1010,-230)),3,0,66⟩
/-- Rotation entry 4398 in the panel certificates modulo 73. -/
def e73_4398 : Entry := ⟨((657,660,576),(0,720,-825),(876,-495,-432)),0,2,17⟩
/-- Rotation entry 4399 in the panel certificates modulo 73. -/
def e73_4399 : Entry := ⟨((-945,420,-360),(504,360,-903),(228,945,504)),0,2,24⟩
/-- Rotation entry 4400 in the panel certificates modulo 73. -/
def e73_4400 : Entry := ⟨((-36,1080,177),(552,-135,936),(945,120,-540)),0,2,36⟩
/-- Rotation entry 4401 in the panel certificates modulo 73. -/
def e73_4401 : Entry := ⟨((135,120,1080),(-936,-540,177),(552,-945,36)),0,2,72⟩
/-- Rotation entry 4402 in the panel certificates modulo 73. -/
def e73_4402 : Entry := ⟨((0,1092,81),(0,81,-1092),(1095,0,0)),0,5,17⟩
/-- Rotation entry 4403 in the panel certificates modulo 73. -/
def e73_4403 : Entry := ⟨((-925,530,-250),(-470,-950,-275),(-350,-125,1030)),1,0,41⟩
/-- Rotation entry 4404 in the panel certificates modulo 73. -/
def e73_4404 : Entry := ⟨((350,850,-595),(-850,595,350),(595,350,850)),3,0,70⟩
/-- Rotation entry 4405 in the panel certificates modulo 73. -/
def e73_4405 : Entry := ⟨((-660,855,-180),(828,540,-471),(279,420,972)),0,2,46⟩
/-- Rotation entry 4406 in the panel certificates modulo 73. -/
def e73_4406 : Entry := ⟨((-422,250,979),(-355,-1030,110),(946,-275,478)),1,2,26⟩
/-- Rotation entry 4407 in the panel certificates modulo 73. -/
def e73_4407 : Entry := ⟨((0,720,-825),(-657,-660,-576),(-876,495,432)),0,2,17⟩
/-- Rotation entry 4408 in the panel certificates modulo 73. -/
def e73_4408 : Entry := ⟨((-1008,-420,81),(231,-360,1008),(-360,945,420)),0,2,26⟩
/-- Rotation entry 4409 in the panel certificates modulo 73. -/
def e73_4409 : Entry := ⟨((-552,945,-36),(-135,-120,-1080),(936,540,-177)),0,2,72⟩
/-- Rotation entry 4410 in the panel certificates modulo 73. -/
def e73_4410 : Entry := ⟨((-365,-730,730),(-1022,146,-365),(-146,803,730)),3,4,0⟩
/-- Rotation entry 4411 in the panel certificates modulo 73. -/
def e73_4411 : Entry := ⟨((-153,960,-504),(96,-495,-972),(-1080,-180,-15)),0,2,8⟩
/-- Rotation entry 4412 in the panel certificates modulo 73. -/
def e73_4412 : Entry := ⟨((-936,135,552),(-540,120,-945),(177,1080,36)),0,2,41⟩
/-- Rotation entry 4413 in the panel certificates modulo 73. -/
def e73_4413 : Entry := ⟨((670,355,790),(685,394,-758),(530,-958,-19)),1,5,8⟩
/-- Rotation entry 4414 in the panel certificates modulo 73. -/
def e73_4414 : Entry := ⟨((-922,205,554),(-590,-370,-845),(-29,1010,-422)),3,2,43⟩
/-- Rotation entry 4415 in the panel certificates modulo 73. -/
def e73_4415 : Entry := ⟨((-595,-650,650),(-650,-250,-845),(-650,845,250)),3,0,14⟩
/-- Rotation entry 4416 in the panel certificates modulo 73. -/
def e73_4416 : Entry := ⟨((-1080,-177,-36),(-135,936,-552),(-120,540,945)),0,5,24⟩
/-- Rotation entry 4417 in the panel certificates modulo 73. -/
def e73_4417 : Entry := ⟨((-835,230,-670),(530,890,-355),(-470,595,790)),1,0,36⟩
/-- Rotation entry 4418 in the panel certificates modulo 73. -/
def e73_4418 : Entry := ⟨((0,825,720),(657,-576,660),(876,432,-495)),0,4,17⟩
/-- Rotation entry 4419 in the panel certificates modulo 73. -/
def e73_4419 : Entry := ⟨((540,855,-420),(663,-684,-540),(684,-12,855)),0,4,24⟩
/-- Rotation entry 4420 in the panel certificates modulo 73. -/
def e73_4420 : Entry := ⟨((-135,1080,120),(936,177,-540),(-552,36,-945)),0,4,70⟩
/-- Rotation entry 4421 in the panel certificates modulo 73. -/
def e73_4421 : Entry := ⟨((-120,135,1080),(756,792,-15),(-783,744,-180)),0,4,74⟩
/-- Rotation entry 4422 in the panel certificates modulo 73. -/
def e73_4422 : Entry := ⟨((-755,310,730),(-70,-1030,365),(790,205,730)),1,0,1⟩
/-- Rotation entry 4423 in the panel certificates modulo 73. -/
def e73_4423 : Entry := ⟨((-1030,70,365),(205,-790,730),(310,755,730)),3,0,1⟩
/-- Rotation entry 4424 in the panel certificates modulo 73. -/
def e73_4424 : Entry := ⟨((-636,-252,855),(873,36,660),(-180,1065,180)),0,4,8⟩
/-- Rotation entry 4425 in the panel certificates modulo 73. -/
def e73_4425 : Entry := ⟨((-530,250,925),(125,-1030,350),(-950,-275,-470)),1,0,34⟩
/-- Rotation entry 4426 in the panel certificates modulo 73. -/
def e73_4426 : Entry := ⟨((-925,350,470),(-530,-125,-950),(250,1030,-275)),1,0,49⟩
/-- Rotation entry 4427 in the panel certificates modulo 73. -/
def e73_4427 : Entry := ⟨((-70,790,755),(365,730,-730),(1030,-205,310)),3,0,39⟩
/-- Rotation entry 4428 in the panel certificates modulo 73. -/
def e73_4428 : Entry := ⟨((370,35,1030),(205,1070,-110),(-1010,230,355)),3,0,46⟩
/-- Rotation entry 4429 in the panel certificates modulo 73. -/
def e73_4429 : Entry := ⟨((-770,755,190),(-685,-530,-670),(370,590,-845)),3,0,49⟩
/-- Rotation entry 4430 in the panel certificates modulo 73. -/
def e73_4430 : Entry := ⟨((-180,495,960),(-288,-960,441),(1041,-180,288)),0,2,62⟩
/-- Rotation entry 4431 in the panel certificates modulo 73. -/
def e73_4431 : Entry := ⟨((855,660,-180),(-252,36,-1065),(-636,873,180)),0,4,62⟩
/-- Rotation entry 4432 in the panel certificates modulo 73. -/
def e73_4432 : Entry := ⟨((-180,495,960),(15,-972,504),(-1080,-96,-153)),0,5,62⟩
/-- Rotation entry 4433 in the panel certificates modulo 73. -/
def e73_4433 : Entry := ⟨((-720,825,0),(0,0,1095),(-825,-720,0)),0,0,1⟩
/-- Rotation entry 4434 in the panel certificates modulo 73. -/
def e73_4434 : Entry := ⟨((355,1030,-110),(230,35,1070),(1010,-370,-205)),1,0,26⟩
/-- Rotation entry 4435 in the panel certificates modulo 73. -/
def e73_4435 : Entry := ⟨((-730,730,365),(-205,310,-1030),(-790,-755,-70)),3,0,36⟩
/-- Rotation entry 4436 in the panel certificates modulo 73. -/
def e73_4436 : Entry := ⟨((-36,1080,177),(552,-135,936),(-945,-120,540)),0,2,36⟩
/-- Rotation entry 4437 in the panel certificates modulo 73. -/
def e73_4437 : Entry := ⟨((180,744,-783),(-15,-792,-756),(1080,-135,120)),0,5,68⟩
/-- Rotation entry 4438 in the panel certificates modulo 73. -/
def e73_4438 : Entry := ⟨((-275,194,1042),(-250,-1058,131),(1030,-205,310)),3,5,39⟩
/-- Rotation entry 4439 in the panel certificates modulo 73. -/
def e73_4439 : Entry := ⟨((-1030,250,275),(-355,-422,-946),(110,979,-478)),3,5,50⟩
/-- Rotation entry 4440 in the panel certificates modulo 73. -/
def e73_4440 : Entry := ⟨((890,637,-34),(595,-850,-350),(230,-266,1037)),3,5,72⟩
/-- Rotation entry 4441 in the panel certificates modulo 73. -/
def e73_4441 : Entry := ⟨((-180,1080,-15),(744,135,792),(783,120,-756)),0,2,16⟩
/-- Rotation entry 4442 in the panel certificates modulo 73. -/
def e73_4442 : Entry := ⟨((-850,637,266),(-595,-890,230),(350,34,1037)),3,5,8⟩
/-- Rotation entry 4443 in the panel certificates modulo 73. -/
def e73_4443 : Entry := ⟨((-1041,180,-288),(-288,-960,441),(180,-495,-960)),0,2,62⟩
/-- Rotation entry 4444 in the panel certificates modulo 73. -/
def e73_4444 : Entry := ⟨((-960,-495,-180),(153,96,-1080),(-504,972,15)),0,4,66⟩
/-- Rotation entry 4445 in the panel certificates modulo 73. -/
def e73_4445 : Entry := ⟨((365,-730,730),(730,730,365),(730,-365,-730)),2,0,0⟩
/-- Rotation entry 4446 in the panel certificates modulo 73. -/
def e73_4446 : Entry := ⟨((1022,365,146),(146,-730,803),(365,-730,-730)),1,2,0⟩
/-- Rotation entry 4447 in the panel certificates modulo 73. -/
def e73_4447 : Entry := ⟨((15,-180,1080),(1080,180,15),(180,-1065,-180)),0,0,8⟩
/-- Rotation entry 4448 in the panel certificates modulo 73. -/
def e73_4448 : Entry := ⟨((1080,-180,15),(15,180,1080),(180,1065,-180)),0,0,10⟩
/-- Rotation entry 4449 in the panel certificates modulo 73. -/
def e73_4449 : Entry := ⟨((-120,-540,945),(-540,855,420),(945,420,360)),0,0,31⟩
/-- Rotation entry 4450 in the panel certificates modulo 73. -/
def e73_4450 : Entry := ⟨((855,420,540),(420,360,-945),(540,-945,-120)),0,0,42⟩
/-- Rotation entry 4451 in the panel certificates modulo 73. -/
def e73_4451 : Entry := ⟨((470,-835,530),(-595,230,890),(-790,-670,-355)),1,0,12⟩
/-- Rotation entry 4452 in the panel certificates modulo 73. -/
def e73_4452 : Entry := ⟨((-355,-790,-670),(530,470,-835),(890,-595,230)),1,0,15⟩
/-- Rotation entry 4453 in the panel certificates modulo 73. -/
def e73_4453 : Entry := ⟨((365,-730,-730),(1030,205,310),(-70,-790,755)),1,0,20⟩
/-- Rotation entry 4454 in the panel certificates modulo 73. -/
def e73_4454 : Entry := ⟨((530,-355,890),(-835,-670,230),(-470,790,595)),1,0,23⟩
/-- Rotation entry 4455 in the panel certificates modulo 73. -/
def e73_4455 : Entry := ⟨((355,-110,1030),(1010,-205,-370),(-230,-1070,-35)),1,0,32⟩
/-- Rotation entry 4456 in the panel certificates modulo 73. -/
def e73_4456 : Entry := ⟨((-125,-950,-530),(-1030,275,-250),(-350,-470,925)),1,0,47⟩
/-- Rotation entry 4457 in the panel certificates modulo 73. -/
def e73_4457 : Entry := ⟨((530,125,950),(-250,-1030,275),(925,-350,-470)),1,0,49⟩
/-- Rotation entry 4458 in the panel certificates modulo 73. -/
def e73_4458 : Entry := ⟨((-755,-770,190),(-590,370,-845),(530,-685,-670)),1,0,51⟩
/-- Rotation entry 4459 in the panel certificates modulo 73. -/
def e73_4459 : Entry := ⟨((190,-755,-770),(-670,530,-685),(-845,-590,370)),1,0,57⟩
/-- Rotation entry 4460 in the panel certificates modulo 73. -/
def e73_4460 : Entry := ⟨((1070,-205,110),(35,-370,-1030),(230,1010,-355)),1,0,60⟩
/-- Rotation entry 4461 in the panel certificates modulo 73. -/
def e73_4461 : Entry := ⟨((945,-540,-120),(120,432,-999),(-540,-849,-432)),0,5,37⟩
/-- Rotation entry 4462 in the panel certificates modulo 73. -/
def e73_4462 : Entry := ⟨((1065,252,36),(180,-636,-873),(180,-855,660)),0,5,45⟩
/-- Rotation entry 4463 in the panel certificates modulo 73. -/
def e73_4463 : Entry := ⟨((-230,-1037,-266),(-595,350,-850),(890,-34,-637)),1,5,74⟩
/-- Rotation entry 4464 in the panel certificates modulo 73. -/
def e73_4464 : Entry := ⟨((420,-855,540),(945,540,120),(360,-420,-945)),0,0,32⟩
/-- Rotation entry 4465 in the panel certificates modulo 73. -/
def e73_4465 : Entry := ⟨((-790,-730,-205),(-755,730,310),(70,-365,1030)),1,0,2⟩
/-- Rotation entry 4466 in the panel certificates modulo 73. -/
def e73_4466 : Entry := ⟨((250,-845,-650),(650,650,-595),(845,-250,650)),1,0,6⟩
/-- Rotation entry 4467 in the panel certificates modulo 73. -/
def e73_4467 : Entry := ⟨((-130,-595,-910),(-70,-910,605),(1085,-130,-70)),1,0,43⟩
/-- Rotation entry 4468 in the panel certificates modulo 73. -/
def e73_4468 : Entry := ⟨((-250,-1030,275),(530,125,950),(-925,350,470)),1,0,49⟩
/-- Rotation entry 4469 in the panel certificates modulo 73. -/
def e73_4469 : Entry := ⟨((-530,-755,-590),(-685,770,-370),(670,190,-845)),1,0,72⟩
/-- Rotation entry 4470 in the panel certificates modulo 73. -/
def e73_4470 : Entry := ⟨((-115,-770,770),(-770,605,490),(770,490,605)),3,0,15⟩
/-- Rotation entry 4471 in the panel certificates modulo 73. -/
def e73_4471 : Entry := ⟨((250,-925,-530),(-275,470,-950),(1030,350,-125)),3,0,37⟩
/-- Rotation entry 4472 in the panel certificates modulo 73. -/
def e73_4472 : Entry := ⟨((110,-1070,-205),(-1030,-35,-370),(-355,-230,1010)),3,0,45⟩
/-- Rotation entry 4473 in the panel certificates modulo 73. -/
def e73_4473 : Entry := ⟨((-70,-605,-910),(-1085,-70,130),(130,-910,595)),3,0,47⟩
/-- Rotation entry 4474 in the panel certificates modulo 73. -/
def e73_4474 : Entry := ⟨((470,-350,-925),(-950,125,-530),(-275,-1030,250)),3,0,57⟩
/-- Rotation entry 4475 in the panel certificates modulo 73. -/
def e73_4475 : Entry := ⟨((-70,-1085,-130),(605,70,-910),(-910,130,-595)),3,0,60⟩
/-- Rotation entry 4476 in the panel certificates modulo 73. -/
def e73_4476 : Entry := ⟨((1030,-370,-35),(110,205,1070),(-355,-1010,230)),3,0,66⟩
/-- Rotation entry 4477 in the panel certificates modulo 73. -/
def e73_4477 : Entry := ⟨((972,-180,471),(-279,660,828),(420,855,-540)),0,2,37⟩
/-- Rotation entry 4478 in the panel certificates modulo 73. -/
def e73_4478 : Entry := ⟨((960,-180,-495),(153,1080,-96),(504,15,972)),0,2,45⟩
/-- Rotation entry 4479 in the panel certificates modulo 73. -/
def e73_4479 : Entry := ⟨((792,-15,756),(135,1080,-120),(744,-180,-783)),0,2,74⟩
/-- Rotation entry 4480 in the panel certificates modulo 73. -/
def e73_4480 : Entry := ⟨((855,636,-252),(180,180,1065),(660,-873,36)),0,5,6⟩
/-- Rotation entry 4481 in the panel certificates modulo 73. -/
def e73_4481 : Entry := ⟨((-120,-756,-783),(-1080,-15,180),(135,-792,744)),0,5,12⟩
/-- Rotation entry 4482 in the panel certificates modulo 73. -/
def e73_4482 : Entry := ⟨((-180,-855,660),(-1065,252,36),(180,636,873)),0,5,48⟩
/-- Rotation entry 4483 in the panel certificates modulo 73. -/
def e73_4483 : Entry := ⟨((495,-720,-660),(-660,-792,369),(-720,231,-792)),0,5,66⟩
/-- Rotation entry 4484 in the panel certificates modulo 73. -/
def e73_4484 : Entry := ⟨((-15,-792,-756),(180,744,-783),(-1080,135,-120)),0,5,68⟩
/-- Rotation entry 4485 in the panel certificates modulo 73. -/
def e73_4485 : Entry := ⟨((15,-792,-756),(-180,744,-783),(-1080,-135,120)),0,5,69⟩
/-- Rotation entry 4486 in the panel certificates modulo 73. -/
def e73_4486 : Entry := ⟨((730,365,730),(730,146,-803),(365,-1022,146)),3,6,0⟩
/-- Rotation entry 4487 in the panel certificates modulo 73. -/
def e73_4487 : Entry := ⟨((360,-945,-420),(-420,-540,855),(945,120,540)),0,0,26⟩
/-- Rotation entry 4488 in the panel certificates modulo 73. -/
def e73_4488 : Entry := ⟨((1080,-120,-135),(135,1080,120),(-120,135,-1080)),0,0,67⟩
/-- Rotation entry 4489 in the panel certificates modulo 73. -/
def e73_4489 : Entry := ⟨((120,-1080,135),(-135,120,1080),(1080,135,120)),0,0,73⟩
/-- Rotation entry 4490 in the panel certificates modulo 73. -/
def e73_4490 : Entry := ⟨((1030,-250,-275),(-125,530,-950),(350,925,470)),3,0,50⟩
/-- Rotation entry 4491 in the panel certificates modulo 73. -/
def e73_4491 : Entry := ⟨((-180,-15,-1080),(495,972,-96),(960,-504,-153)),0,6,15⟩
/-- Rotation entry 4492 in the panel certificates modulo 73. -/
def e73_4492 : Entry := ⟨((15,-972,-504),(180,-495,960),(-1080,-96,153)),0,6,60⟩
/-- Rotation entry 4493 in the panel certificates modulo 73. -/
def e73_4493 : Entry := ⟨((-120,-1080,-135),(-945,36,552),(540,-177,936)),0,6,68⟩
/-- Rotation entry 4494 in the panel certificates modulo 73. -/
def e73_4494 : Entry := ⟨((15,-756,-792),(180,783,-744),(-1080,120,-135)),0,6,74⟩
/-- Rotation entry 4495 in the panel certificates modulo 73. -/
def e73_4495 : Entry := ⟨((650,307,-826),(-595,910,-130),(-650,-526,-707)),3,6,64⟩
/-- Rotation entry 4496 in the panel certificates modulo 73. -/
def e73_4496 : Entry := ⟨((1010,205,-370),(-230,1070,-35),(-355,-110,-1030)),3,0,23⟩
/-- Rotation entry 4497 in the panel certificates modulo 73. -/
def e73_4497 : Entry := ⟨((1030,125,-350),(-275,950,-470),(-250,-530,-925)),3,0,26⟩
/-- Rotation entry 4498 in the panel certificates modulo 73. -/
def e73_4498 : Entry := ⟨((0,-228,-1071),(-1095,0,0),(0,-1071,228)),0,6,17⟩
/-- Rotation entry 4499 in the panel certificates modulo 73. -/
def e73_4499 : Entry := ⟨((755,70,-790),(730,365,730),(310,-1030,205)),3,0,24⟩
/-- Rotation entry 4500 in the panel certificates modulo 73. -/
def e73_4500 : Entry := ⟨((-250,-275,-1030),(-530,950,-125),(-925,-470,350)),3,0,48⟩
/-- Rotation entry 4501 in the panel certificates modulo 73. -/
def e73_4501 : Entry := ⟨((-685,-530,-670),(-770,755,190),(-370,-590,845)),3,0,49⟩
/-- Rotation entry 4502 in the panel certificates modulo 73. -/
def e73_4502 : Entry := ⟨((670,-685,-530),(-190,-770,755),(845,370,590)),3,0,61⟩
/-- Rotation entry 4503 in the panel certificates modulo 73. -/
def e73_4503 : Entry := ⟨((1065,180,-180),(252,-855,636),(-36,-660,-873)),0,2,15⟩
/-- Rotation entry 4504 in the panel certificates modulo 73. -/
def e73_4504 : Entry := ⟨((684,540,-663),(-855,420,-540),(12,-855,-684)),0,2,21⟩
/-- Rotation entry 4505 in the panel certificates modulo 73. -/
def e73_4505 : Entry := ⟨((-36,-1065,252),(-873,180,636),(660,180,855)),0,2,50⟩
/-- Rotation entry 4506 in the panel certificates modulo 73. -/
def e73_4506 : Entry := ⟨((471,-540,828),(972,420,-279),(180,-855,-660)),0,2,64⟩
/-- Rotation entry 4507 in the panel certificates modulo 73. -/
def e73_4507 : Entry := ⟨((-135,120,-1080),(-552,-945,-36),(936,-540,-177)),0,2,69⟩
/-- Rotation entry 4508 in the panel certificates modulo 73. -/
def e73_4508 : Entry := ⟨((730,-730,365),(365,730,730),(730,365,-730)),4,0,0⟩
/-- Rotation entry 4509 in the panel certificates modulo 73. -/
def e73_4509 : Entry := ⟨((540,-945,120),(420,360,945),(855,420,-540)),0,0,20⟩
/-- Rotation entry 4510 in the panel certificates modulo 73. -/
def e73_4510 : Entry := ⟨((180,495,-960),(-660,-720,-495),(855,-660,-180)),0,0,57⟩
/-- Rotation entry 4511 in the panel certificates modulo 73. -/
def e73_4511 : Entry := ⟨((-755,-790,70),(-730,730,365),(-310,205,-1030)),3,0,35⟩
/-- Rotation entry 4512 in the panel certificates modulo 73. -/
def e73_4512 : Entry := ⟨((950,-530,125),(-275,-250,1030),(-470,-925,-350)),3,0,58⟩
/-- Rotation entry 4513 in the panel certificates modulo 73. -/
def e73_4513 : Entry := ⟨((-360,-945,420),(231,360,1008),(1008,-420,-81)),0,2,33⟩
/-- Rotation entry 4514 in the panel certificates modulo 73. -/
def e73_4514 : Entry := ⟨((-540,120,-945),(-936,135,552),(-177,-1080,-36)),0,2,41⟩
/-- Rotation entry 4515 in the panel certificates modulo 73. -/
def e73_4515 : Entry := ⟨((825,0,-720),(-720,0,-825),(0,-1095,0)),0,0,3⟩
/-- Rotation entry 4516 in the panel certificates modulo 73. -/
def e73_4516 : Entry := ⟨((355,-790,670),(-890,-595,-230),(530,-470,-835)),3,0,13⟩
/-- Rotation entry 4517 in the panel certificates modulo 73. -/
def e73_4517 : Entry := ⟨((96,-495,-972),(-153,960,-504),(1080,180,15)),0,2,8⟩
/-- Rotation entry 4518 in the panel certificates modulo 73. -/
def e73_4518 : Entry := ⟨((-288,-960,441),(-180,495,960),(-1041,180,-288)),0,2,62⟩
/-- Rotation entry 4519 in the panel certificates modulo 73. -/
def e73_4519 : Entry := ⟨((177,-540,936),(1080,120,-135),(36,-945,-552)),0,2,71⟩
/-- Rotation entry 4520 in the panel certificates modulo 73. -/
def e73_4520 : Entry := ⟨((770,-605,-490),(547,-70,946),(-554,-910,253)),3,2,15⟩
/-- Rotation entry 4521 in the panel certificates modulo 73. -/
def e73_4521 : Entry := ⟨((-58,-230,-1069),(845,670,-190),(-694,835,-142)),3,2,68⟩
/-- Rotation entry 4522 in the panel certificates modulo 73. -/
def e73_4522 : Entry := ⟨((-120,-432,-999),(-945,540,-120),(540,849,-432)),0,6,23⟩
/-- Rotation entry 4523 in the panel certificates modulo 73. -/
def e73_4523 : Entry := ⟨((-755,-730,310),(-790,730,-205),(70,365,1030)),3,0,2⟩
/-- Rotation entry 4524 in the panel certificates modulo 73. -/
def e73_4524 : Entry := ⟨((945,-540,120),(-120,-432,-999),(-540,-849,432)),0,6,23⟩
/-- Rotation entry 4525 in the panel certificates modulo 73. -/
def e73_4525 : Entry := ⟨((-540,-177,936),(945,36,552),(120,-1080,-135)),0,6,69⟩
/-- Rotation entry 4526 in the panel certificates modulo 73. -/
def e73_4526 : Entry := ⟨((-15,-792,756),(-1080,135,120),(180,744,783)),0,6,72⟩
/-- Rotation entry 4527 in the panel certificates modulo 73. -/
def e73_4527 : Entry := ⟨((755,-310,-730),(-790,-205,-730),(-70,-1030,365)),1,0,1⟩
/-- Rotation entry 4528 in the panel certificates modulo 73. -/
def e73_4528 : Entry := ⟨((595,-650,-650),(-650,250,-845),(-650,-845,250)),1,0,16⟩
/-- Rotation entry 4529 in the panel certificates modulo 73. -/
def e73_4529 : Entry := ⟨((350,-1030,125),(470,275,950),(-925,-250,530)),1,0,21⟩
/-- Rotation entry 4530 in the panel certificates modulo 73. -/
def e73_4530 : Entry := ⟨((755,-70,-790),(-730,365,-730),(-310,-1030,-205)),1,0,31⟩
/-- Rotation entry 4531 in the panel certificates modulo 73. -/
def e73_4531 : Entry := ⟨((-530,-125,-950),(-925,350,470),(-250,-1030,275)),1,0,49⟩
/-- Rotation entry 4532 in the panel certificates modulo 73. -/
def e73_4532 : Entry := ⟨((-755,-590,-530),(-190,845,-670),(770,-370,-685)),1,0,68⟩
/-- Rotation entry 4533 in the panel certificates modulo 73. -/
def e73_4533 : Entry := ⟨((420,-945,360),(-1008,-360,231),(-81,-420,-1008)),0,2,19⟩
/-- Rotation entry 4534 in the panel certificates modulo 73. -/
def e73_4534 : Entry := ⟨((540,-432,-849),(120,999,-432),(945,120,540)),0,6,26⟩
/-- Rotation entry 4535 in the panel certificates modulo 73. -/
def e73_4535 : Entry := ⟨((-420,-855,540),(-855,-12,-684),(540,-684,-663)),0,6,37⟩
/-- Rotation entry 4536 in the panel certificates modulo 73. -/
def e73_4536 : Entry := ⟨((-495,-660,-720),(660,369,-792),(720,-792,231)),0,6,45⟩
/-- Rotation entry 4537 in the panel certificates modulo 73. -/
def e73_4537 : Entry := ⟨((790,70,-755),(602,605,686),(461,-910,398)),1,2,37⟩
/-- Rotation entry 4538 in the panel certificates modulo 73. -/
def e73_4538 : Entry := ⟨((-230,-614,877),(-1010,-173,-386),(355,-890,-530)),1,6,19⟩
/-- Rotation entry 4539 in the panel certificates modulo 73. -/
def e73_4539 : Entry := ⟨((670,-230,835),(-355,890,530),(-790,-595,470)),1,0,19⟩
/-- Rotation entry 4540 in the panel certificates modulo 73. -/
def e73_4540 : Entry := ⟨((1065,-36,-252),(180,873,636),(-180,660,-855)),0,6,66⟩
/-- Rotation entry 4541 in the panel certificates modulo 73. -/
def e73_4541 : Entry := ⟨((-845,-250,-650),(-650,650,595),(-250,-845,650)),3,0,12⟩
/-- Rotation entry 4542 in the panel certificates modulo 73. -/
def e73_4542 : Entry := ⟨((130,70,-1085),(-910,605,-70),(-595,-910,-130)),1,0,48⟩
/-- Rotation entry 4543 in the panel certificates modulo 73. -/
def e73_4543 : Entry := ⟨((205,-110,-1070),(-1010,355,-230),(370,1030,-35)),1,0,50⟩
/-- Rotation entry 4544 in the panel certificates modulo 73. -/
def e73_4544 : Entry := ⟨((605,-910,-70),(70,130,-1085),(910,595,130)),1,0,61⟩
/-- Rotation entry 4545 in the panel certificates modulo 73. -/
def e73_4545 : Entry := ⟨((275,-1030,-250),(-950,-125,-530),(470,350,-925)),1,0,62⟩
/-- Rotation entry 4546 in the panel certificates modulo 73. -/
def e73_4546 : Entry := ⟨((350,-850,-595),(595,-350,850),(850,595,-350)),1,0,74⟩
/-- Rotation entry 4547 in the panel certificates modulo 73. -/
def e73_4547 : Entry := ⟨((130,70,-1085),(910,-605,70),(-595,-910,-130)),1,0,48⟩
/-- Rotation entry 4548 in the panel certificates modulo 73. -/
def e73_4548 : Entry := ⟨((-190,-770,755),(-670,685,530),(-845,-370,-590)),3,0,61⟩
/-- Rotation entry 4549 in the panel certificates modulo 73. -/
def e73_4549 : Entry := ⟨((-360,-420,945),(903,360,504),(504,-945,-228)),0,2,23⟩
/-- Rotation entry 4550 in the panel certificates modulo 73. -/
def e73_4550 : Entry := ⟨((205,-110,-1070),(-310,1037,-166),(-1030,-334,-163)),1,6,50⟩
/-- Rotation entry 4551 in the panel certificates modulo 73. -/
def e73_4551 : Entry := ⟨((118,-925,574),(-749,350,718),(790,470,595)),3,2,21⟩
/-- Rotation entry 4552 in the panel certificates modulo 73. -/
def e73_4552 : Entry := ⟨((925,-470,-350),(250,-275,1030),(-530,-950,-125)),1,0,64⟩
/-- Rotation entry 4553 in the panel certificates modulo 73. -/
def e73_4553 : Entry := ⟨((-15,-1080,180),(-756,-120,-783),(-792,135,744)),0,2,11⟩
/-- Rotation entry 4554 in the panel certificates modulo 73. -/
def e73_4554 : Entry := ⟨((504,360,-903),(-945,420,-360),(-228,-945,-504)),0,2,24⟩
/-- Rotation entry 4555 in the panel certificates modulo 73. -/
def e73_4555 : Entry := ⟨((-670,-355,-790),(230,890,-595),(-835,530,470)),1,0,8⟩
/-- Rotation entry 4556 in the panel certificates modulo 73. -/
def e73_4556 : Entry := ⟨((-770,-605,490),(-115,770,770),(770,-490,605)),1,0,13⟩
/-- Rotation entry 4557 in the panel certificates modulo 73. -/
def e73_4557 : Entry := ⟨((670,-845,190),(685,370,-770),(530,590,755)),1,0,67⟩
/-- Rotation entry 4558 in the panel certificates modulo 73. -/
def e73_4558 : Entry := ⟨((-540,-855,-420),(471,180,-972),(828,-660,279)),0,2,38⟩
/-- Rotation entry 4559 in the panel certificates modulo 73. -/
def e73_4559 : Entry := ⟨((-288,-960,441),(-1041,180,-288),(-180,495,960)),0,2,62⟩
/-- Rotation entry 4560 in the panel certificates modulo 73. -/
def e73_4560 : Entry := ⟨((855,-636,252),(-180,180,1065),(660,873,-36)),0,5,11⟩
/-- Rotation entry 4561 in the panel certificates modulo 73. -/
def e73_4561 : Entry := ⟨((945,-420,-360),(420,81,1008),(-360,-1008,231)),0,5,38⟩
/-- Rotation entry 4562 in the panel certificates modulo 73. -/
def e73_4562 : Entry := ⟨((180,-855,660),(-1065,-252,-36),(180,-636,-873)),0,5,45⟩
/-- Rotation entry 4563 in the panel certificates modulo 73. -/
def e73_4563 : Entry := ⟨((495,-960,-180),(960,441,288),(180,288,-1041)),0,5,50⟩
/-- Rotation entry 4564 in the panel certificates modulo 73. -/
def e73_4564 : Entry := ⟨((15,-972,504),(-180,495,960),(1080,96,153)),0,5,62⟩
/-- Rotation entry 4565 in the panel certificates modulo 73. -/
def e73_4565 : Entry := ⟨((266,-850,-637),(-1037,-350,34),(-230,595,-890)),1,2,11⟩
/-- Rotation entry 4566 in the panel certificates modulo 73. -/
def e73_4566 : Entry := ⟨((-670,230,-835),(-790,-595,470),(355,-890,-530)),1,0,19⟩
/-- Rotation entry 4567 in the panel certificates modulo 73. -/
def e73_4567 : Entry := ⟨((960,-180,-495),(-504,-15,-972),(-153,-1080,96)),0,2,45⟩
/-- Rotation entry 4568 in the panel certificates modulo 73. -/
def e73_4568 : Entry := ⟨((-685,-166,-838),(-530,925,250),(-670,-562,659)),1,5,24⟩
/-- Rotation entry 4569 in the panel certificates modulo 73. -/
def e73_4569 : Entry := ⟨((855,-684,-12),(420,540,-855),(540,663,684)),0,5,26⟩
/-- Rotation entry 4570 in the panel certificates modulo 73. -/
def e73_4570 : Entry := ⟨((-730,-730,365),(-730,365,-730),(-365,730,730)),1,0,0⟩
/-- Rotation entry 4571 in the panel certificates modulo 73. -/
def e73_4571 : Entry := ⟨((-755,-530,-590),(-770,685,370),(190,670,-845)),1,0,71⟩
/-- Rotation entry 4572 in the panel certificates modulo 73. -/
def e73_4572 : Entry := ⟨((-602,-605,-686),(790,70,-755),(-461,910,-398)),1,2,37⟩
/-- Rotation entry 4573 in the panel certificates modulo 73. -/
def e73_4573 : Entry := ⟨((-730,-730,365),(205,310,1030),(790,-755,70)),1,0,27⟩
/-- Rotation entry 4574 in the panel certificates modulo 73. -/
def e73_4574 : Entry := ⟨((490,-605,-770),(770,770,-115),(-605,490,-770)),1,0,5⟩
/-- Rotation entry 4575 in the panel certificates modulo 73. -/
def e73_4575 : Entry := ⟨((470,-595,-790),(835,-230,670),(-530,-890,355)),1,0,36⟩
/-- Rotation entry 4576 in the panel certificates modulo 73. -/
def e73_4576 : Entry := ⟨((-660,-873,36),(-180,180,1065),(-855,636,-252)),0,5,11⟩
/-- Rotation entry 4577 in the panel certificates modulo 73. -/
def e73_4577 : Entry := ⟨((1080,-120,-135),(15,-756,792),(-180,-783,-744)),0,5,67⟩
/-- Rotation entry 4578 in the panel certificates modulo 73. -/
def e73_4578 : Entry := ⟨((-1010,355,-230),(205,-110,-1070),(-370,-1030,35)),1,0,50⟩
/-- Rotation entry 4579 in the panel certificates modulo 73. -/
def e73_4579 : Entry := ⟨((803,-730,-146),(146,365,-1022),(-730,-730,-365)),2,2,0⟩
/-- Rotation entry 4580 in the panel certificates modulo 73. -/
def e73_4580 : Entry := ⟨((-205,-730,-790),(310,730,-755),(-1030,365,-70)),1,0,3⟩
/-- Rotation entry 4581 in the panel certificates modulo 73. -/
def e73_4581 : Entry := ⟨((925,-530,-250),(470,950,-275),(-350,-125,-1030)),2,0,19⟩
/-- Rotation entry 4582 in the panel certificates modulo 73. -/
def e73_4582 : Entry := ⟨((-1030,-370,-35),(-355,1010,-230),(110,-205,-1070)),2,0,63⟩
/-- Rotation entry 4583 in the panel certificates modulo 73. -/
def e73_4583 : Entry := ⟨((-850,-595,-350),(-595,350,850),(350,-850,595)),2,0,67⟩
/-- Rotation entry 4584 in the panel certificates modulo 73. -/
def e73_4584 : Entry := ⟨((432,-825,576),(-876,0,657),(-495,-720,-660)),0,2,63⟩
/-- Rotation entry 4585 in the panel certificates modulo 73. -/
def e73_4585 : Entry := ⟨((-36,-945,552),(177,540,936),(1080,-120,-135)),0,2,67⟩
/-- Rotation entry 4586 in the panel certificates modulo 73. -/
def e73_4586 : Entry := ⟨((135,-744,-792),(1080,180,15),(120,-783,756)),0,5,8⟩
/-- Rotation entry 4587 in the panel certificates modulo 73. -/
def e73_4587 : Entry := ⟨((-660,-279,828),(855,-420,540),(-180,-972,-471)),0,5,21⟩
/-- Rotation entry 4588 in the panel certificates modulo 73. -/
def e73_4588 : Entry := ⟨((-720,-231,792),(660,-792,369),(-495,-720,-660)),0,5,63⟩
/-- Rotation entry 4589 in the panel certificates modulo 73. -/
def e73_4589 : Entry := ⟨((-720,231,-792),(-660,-792,369),(495,-720,-660)),0,5,66⟩
/-- Rotation entry 4590 in the panel certificates modulo 73. -/
def e73_4590 : Entry := ⟨((-1080,120,135),(180,783,744),(15,-756,792)),0,5,67⟩
/-- Rotation entry 4591 in the panel certificates modulo 73. -/
def e73_4591 : Entry := ⟨((806,-595,-442),(-442,-910,419),(-595,-130,-910)),1,2,66⟩
/-- Rotation entry 4592 in the panel certificates modulo 73. -/
def e73_4592 : Entry := ⟨((-803,-730,146),(-730,730,-365),(146,-365,-1022)),4,2,0⟩
/-- Rotation entry 4593 in the panel certificates modulo 73. -/
def e73_4593 : Entry := ⟨((770,-115,-770),(605,770,490),(490,-770,605)),2,0,8⟩
/-- Rotation entry 4594 in the panel certificates modulo 73. -/
def e73_4594 : Entry := ⟨((890,-355,-530),(595,790,470),(230,-670,835)),2,0,24⟩
/-- Rotation entry 4595 in the panel certificates modulo 73. -/
def e73_4595 : Entry := ⟨((-275,-950,470),(-250,530,925),(1030,-125,350)),2,0,27⟩
/-- Rotation entry 4596 in the panel certificates modulo 73. -/
def e73_4596 : Entry := ⟨((-355,-1030,-110),(-230,-35,1070),(1010,-370,205)),2,0,36⟩
/-- Rotation entry 4597 in the panel certificates modulo 73. -/
def e73_4597 : Entry := ⟨((-530,-950,125),(925,-470,350),(250,-275,-1030)),2,0,45⟩
/-- Rotation entry 4598 in the panel certificates modulo 73. -/
def e73_4598 : Entry := ⟨((770,-190,-755),(-370,845,-590),(-685,-670,-530)),2,0,64⟩
/-- Rotation entry 4599 in the panel certificates modulo 73. -/
def e73_4599 : Entry := ⟨((845,-670,190),(590,530,-755),(-370,-685,-770)),2,0,69⟩
/-- Rotation entry 4600 in the panel certificates modulo 73. -/
def e73_4600 : Entry := ⟨((370,-770,-685),(-845,190,-670),(590,755,-530)),2,0,71⟩
/-- Rotation entry 4601 in the panel certificates modulo 73. -/
def e73_4601 : Entry := ⟨((-180,15,-1080),(-960,-504,153),(495,-972,-96)),0,5,13⟩
/-- Rotation entry 4602 in the panel certificates modulo 73. -/
def e73_4602 : Entry := ⟨((-945,-420,-360),(420,-81,-1008),(360,-1008,231)),0,5,31⟩
/-- Rotation entry 4603 in the panel certificates modulo 73. -/
def e73_4603 : Entry := ⟨((230,-1021,322),(-35,322,1046),(1070,230,-35)),2,5,21⟩
/-- Rotation entry 4604 in the panel certificates modulo 73. -/
def e73_4604 : Entry := ⟨((730,-803,146),(755,590,-530),(-310,-454,-947)),2,5,72⟩
/-- Rotation entry 4605 in the panel certificates modulo 73. -/
def e73_4605 : Entry := ⟨((-890,-530,-355),(-595,470,790),(-230,835,-670)),2,0,35⟩
/-- Rotation entry 4606 in the panel certificates modulo 73. -/
def e73_4606 : Entry := ⟨((605,-910,70),(70,130,1085),(-910,-595,130)),2,0,58⟩
/-- Rotation entry 4607 in the panel certificates modulo 73. -/
def e73_4607 : Entry := ⟨((540,-177,-936),(945,-36,552),(120,1080,-135)),0,5,72⟩
/-- Rotation entry 4608 in the panel certificates modulo 73. -/
def e73_4608 : Entry := ⟨((-1065,36,-252),(-180,660,855),(180,873,-636)),0,5,49⟩
/-- Rotation entry 4609 in the panel certificates modulo 73. -/
def e73_4609 : Entry := ⟨((-177,-36,-1080),(936,-552,-135),(-540,-945,120)),0,1,21⟩
/-- Rotation entry 4610 in the panel certificates modulo 73. -/
def e73_4610 : Entry := ⟨((-1008,-231,-360),(-81,1008,-420),(-420,360,945)),0,4,21⟩
/-- Rotation entry 4611 in the panel certificates modulo 73. -/
def e73_4611 : Entry := ⟨((-778,-154,-755),(-29,1078,-190),(770,-115,-770)),2,1,8⟩
/-- Rotation entry 4612 in the panel certificates modulo 73. -/
def e73_4612 : Entry := ⟨((-960,-180,495),(180,855,660),(495,-660,720)),0,0,65⟩
/-- Rotation entry 4613 in the panel certificates modulo 73. -/
def e73_4613 : Entry := ⟨((-845,-590,-370),(190,-755,770),(-670,530,685)),2,0,55⟩
/-- Rotation entry 4614 in the panel certificates modulo 73. -/
def e73_4614 : Entry := ⟨((663,-684,-540),(540,855,-420),(-684,12,-855)),0,4,24⟩
/-- Rotation entry 4615 in the panel certificates modulo 73. -/
def e73_4615 : Entry := ⟨((369,-792,-660),(-792,231,-720),(-660,-720,495)),0,4,55⟩
/-- Rotation entry 4616 in the panel certificates modulo 73. -/
def e73_4616 : Entry := ⟨((-1078,-154,115),(-190,755,-770),(29,-778,-770)),2,1,55⟩
/-- Rotation entry 4617 in the panel certificates modulo 73. -/
def e73_4617 : Entry := ⟨((-70,365,1030),(755,-730,310),(-790,-730,205)),2,0,3⟩
/-- Rotation entry 4618 in the panel certificates modulo 73. -/
def e73_4618 : Entry := ⟨((605,770,490),(770,-115,-770),(-490,770,-605)),2,0,8⟩
/-- Rotation entry 4619 in the panel certificates modulo 73. -/
def e73_4619 : Entry := ⟨((770,605,490),(-115,770,-770),(770,-490,-605)),2,0,14⟩
/-- Rotation entry 4620 in the panel certificates modulo 73. -/
def e73_4620 : Entry := ⟨((365,-70,1030),(-730,755,310),(-730,-790,205)),2,0,18⟩
/-- Rotation entry 4621 in the panel certificates modulo 73. -/
def e73_4621 : Entry := ⟨((470,-595,790),(-530,-890,-355),(-835,230,670)),2,0,26⟩
/-- Rotation entry 4622 in the panel certificates modulo 73. -/
def e73_4622 : Entry := ⟨((-595,470,790),(-890,-530,-355),(230,-835,670)),2,0,35⟩
/-- Rotation entry 4623 in the panel certificates modulo 73. -/
def e73_4623 : Entry := ⟨((1085,-70,130),(70,-605,-910),(-130,-910,595)),2,0,46⟩
/-- Rotation entry 4624 in the panel certificates modulo 73. -/
def e73_4624 : Entry := ⟨((605,-70,910),(-910,-130,595),(-70,1085,130)),2,0,57⟩
/-- Rotation entry 4625 in the panel certificates modulo 73. -/
def e73_4625 : Entry := ⟨((1070,-205,-110),(-230,-1010,-355),(35,-370,1030)),2,0,62⟩
/-- Rotation entry 4626 in the panel certificates modulo 73. -/
def e73_4626 : Entry := ⟨((-370,770,685),(590,755,-530),(845,-190,670)),2,0,71⟩
/-- Rotation entry 4627 in the panel certificates modulo 73. -/
def e73_4627 : Entry := ⟨((365,730,-730),(-730,-365,-730),(730,-730,-365)),3,0,0⟩
/-- Rotation entry 4628 in the panel certificates modulo 73. -/
def e73_4628 : Entry := ⟨((1080,180,-15),(-180,1065,-180),(15,-180,-1080)),0,0,7⟩
/-- Rotation entry 4629 in the panel certificates modulo 73. -/
def e73_4629 : Entry := ⟨((420,855,-540),(-945,540,120),(-360,-420,-945)),0,0,37⟩
/-- Rotation entry 4630 in the panel certificates modulo 73. -/
def e73_4630 : Entry := ⟨((495,180,-960),(660,-855,180),(720,660,495)),0,0,46⟩
/-- Rotation entry 4631 in the panel certificates modulo 73. -/
def e73_4631 : Entry := ⟨((180,855,-660),(-960,-180,-495),(495,-660,-720)),0,0,48⟩
/-- Rotation entry 4632 in the panel certificates modulo 73. -/
def e73_4632 : Entry := ⟨((-755,310,-730),(790,205,-730),(-70,-1030,-365)),2,0,1⟩
/-- Rotation entry 4633 in the panel certificates modulo 73. -/
def e73_4633 : Entry := ⟨((650,-250,-845),(650,845,250),(-595,650,-650)),2,0,15⟩
/-- Rotation entry 4634 in the panel certificates modulo 73. -/
def e73_4634 : Entry := ⟨((-755,70,-790),(-730,365,730),(310,1030,-205)),2,0,29⟩
/-- Rotation entry 4635 in the panel certificates modulo 73. -/
def e73_4635 : Entry := ⟨((925,-470,350),(-530,-950,125),(250,-275,-1030)),2,0,45⟩
/-- Rotation entry 4636 in the panel certificates modulo 73. -/
def e73_4636 : Entry := ⟨((180,-1080,15),(-495,-96,-972),(960,153,-504)),0,6,16⟩
/-- Rotation entry 4637 in the panel certificates modulo 73. -/
def e73_4637 : Entry := ⟨((-720,-231,-792),(-660,792,369),(-495,-720,660)),0,6,44⟩
/-- Rotation entry 4638 in the panel certificates modulo 73. -/
def e73_4638 : Entry := ⟨((720,495,-660),(825,-432,576),(0,-876,-657)),0,6,50⟩
/-- Rotation entry 4639 in the panel certificates modulo 73. -/
def e73_4639 : Entry := ⟨((770,-490,-605),(685,22,854),(-370,-979,322)),2,6,14⟩
/-- Rotation entry 4640 in the panel certificates modulo 73. -/
def e73_4640 : Entry := ⟨((205,-1058,194),(-310,131,1042),(-1030,-250,-275)),2,6,43⟩
/-- Rotation entry 4641 in the panel certificates modulo 73. -/
def e73_4641 : Entry := ⟨((950,275,-470),(-125,1030,350),(-530,250,-925)),2,0,28⟩
/-- Rotation entry 4642 in the panel certificates modulo 73. -/
def e73_4642 : Entry := ⟨((595,-470,-790),(-890,-530,-355),(230,-835,670)),2,0,35⟩
/-- Rotation entry 4643 in the panel certificates modulo 73. -/
def e73_4643 : Entry := ⟨((-495,-96,-972),(180,-1080,15),(-960,-153,504)),0,6,16⟩
/-- Rotation entry 4644 in the panel certificates modulo 73. -/
def e73_4644 : Entry := ⟨((70,-755,-790),(365,-730,730),(1030,310,-205)),2,0,22⟩
/-- Rotation entry 4645 in the panel certificates modulo 73. -/
def e73_4645 : Entry := ⟨((-250,-925,-530),(-1030,350,-125),(-275,-470,950)),2,0,32⟩
/-- Rotation entry 4646 in the panel certificates modulo 73. -/
def e73_4646 : Entry := ⟨((-370,-685,-770),(845,-670,190),(-590,-530,755)),2,0,69⟩
/-- Rotation entry 4647 in the panel certificates modulo 73. -/
def e73_4647 : Entry := ⟨((590,755,-530),(-370,770,685),(-845,190,-670)),2,0,71⟩
/-- Rotation entry 4648 in the panel certificates modulo 73. -/
def e73_4648 : Entry := ⟨((205,-790,-730),(1030,-70,365),(310,755,-730)),4,0,1⟩
/-- Rotation entry 4649 in the panel certificates modulo 73. -/
def e73_4649 : Entry := ⟨((650,250,-845),(595,650,650),(650,-845,250)),4,0,13⟩
/-- Rotation entry 4650 in the panel certificates modulo 73. -/
def e73_4650 : Entry := ⟨((355,-790,-670),(-890,-595,230),(-530,470,-835)),4,0,14⟩
/-- Rotation entry 4651 in the panel certificates modulo 73. -/
def e73_4651 : Entry := ⟨((355,-670,-790),(-530,-835,470),(-890,230,-595)),4,0,15⟩
/-- Rotation entry 4652 in the panel certificates modulo 73. -/
def e73_4652 : Entry := ⟨((-115,-770,-770),(770,-605,490),(770,490,-605)),4,0,16⟩
/-- Rotation entry 4653 in the panel certificates modulo 73. -/
def e73_4653 : Entry := ⟨((-355,-890,-530),(790,-595,470),(670,230,-835)),4,0,22⟩
/-- Rotation entry 4654 in the panel certificates modulo 73. -/
def e73_4654 : Entry := ⟨((595,470,-790),(230,835,670),(-890,530,-355)),4,0,28⟩
/-- Rotation entry 4655 in the panel certificates modulo 73. -/
def e73_4655 : Entry := ⟨((-530,-925,-250),(125,-350,1030),(950,-470,-275)),4,0,29⟩
/-- Rotation entry 4656 in the panel certificates modulo 73. -/
def e73_4656 : Entry := ⟨((730,365,-730),(790,-70,755),(205,-1030,-310)),4,0,32⟩
/-- Rotation entry 4657 in the panel certificates modulo 73. -/
def e73_4657 : Entry := ⟨((-530,-250,-925),(-950,275,470),(-125,-1030,350)),4,0,35⟩
/-- Rotation entry 4658 in the panel certificates modulo 73. -/
def e73_4658 : Entry := ⟨((-925,-350,-470),(-250,1030,-275),(530,-125,-950)),4,0,44⟩
/-- Rotation entry 4659 in the panel certificates modulo 73. -/
def e73_4659 : Entry := ⟨((130,-595,-910),(-1085,-130,-70),(70,-910,605)),4,0,50⟩
/-- Rotation entry 4660 in the panel certificates modulo 73. -/
def e73_4660 : Entry := ⟨((-1030,250,-275),(350,925,-470),(125,-530,-950)),4,0,51⟩
/-- Rotation entry 4661 in the panel certificates modulo 73. -/
def e73_4661 : Entry := ⟨((845,370,-590),(-670,685,-530),(-190,-770,-755)),4,0,58⟩
/-- Rotation entry 4662 in the panel certificates modulo 73. -/
def e73_4662 : Entry := ⟨((-130,-1085,70),(-910,70,-605),(595,-130,-910)),4,0,63⟩
/-- Rotation entry 4663 in the panel certificates modulo 73. -/
def e73_4663 : Entry := ⟨((250,275,-1030),(-530,950,125),(925,470,350)),4,0,65⟩
/-- Rotation entry 4664 in the panel certificates modulo 73. -/
def e73_4664 : Entry := ⟨((530,-590,-755),(685,-370,770),(-670,-845,190)),4,0,70⟩
/-- Rotation entry 4665 in the panel certificates modulo 73. -/
def e73_4665 : Entry := ⟨((-495,432,-876),(-660,576,657),(-720,-825,0)),0,6,4⟩
/-- Rotation entry 4666 in the panel certificates modulo 73. -/
def e73_4666 : Entry := ⟨((-120,-783,-756),(-135,-744,792),(1080,-180,15)),0,6,10⟩
/-- Rotation entry 4667 in the panel certificates modulo 73. -/
def e73_4667 : Entry := ⟨((180,-1080,15),(495,96,972),(960,153,-504)),0,6,16⟩
/-- Rotation entry 4668 in the panel certificates modulo 73. -/
def e73_4668 : Entry := ⟨((-540,663,-684),(-855,-684,12),(420,-540,-855)),0,6,33⟩
/-- Rotation entry 4669 in the panel certificates modulo 73. -/
def e73_4669 : Entry := ⟨((-495,-660,-720),(-720,792,-231),(-660,-369,792)),0,6,45⟩
/-- Rotation entry 4670 in the panel certificates modulo 73. -/
def e73_4670 : Entry := ⟨((-855,-180,-660),(-540,-471,828),(-420,972,279)),0,6,58⟩
/-- Rotation entry 4671 in the panel certificates modulo 73. -/
def e73_4671 : Entry := ⟨((-540,-936,-177),(-120,-135,1080),(945,-552,36)),0,6,70⟩
/-- Rotation entry 4672 in the panel certificates modulo 73. -/
def e73_4672 : Entry := ⟨((-180,783,-744),(-1080,-120,135),(-15,-756,-792)),0,6,71⟩
/-- Rotation entry 4673 in the panel certificates modulo 73. -/
def e73_4673 : Entry := ⟨((180,-744,-783),(-1080,-135,-120),(15,-792,756)),0,6,73⟩
/-- Rotation entry 4674 in the panel certificates modulo 73. -/
def e73_4674 : Entry := ⟨((370,-1010,-205),(-35,-230,1070),(1030,355,110)),2,0,25⟩
/-- Rotation entry 4675 in the panel certificates modulo 73. -/
def e73_4675 : Entry := ⟨((0,657,-876),(720,660,495),(825,-576,-432)),0,6,46⟩
/-- Rotation entry 4676 in the panel certificates modulo 73. -/
def e73_4676 : Entry := ⟨((1065,-252,36),(180,855,660),(-180,-636,873)),0,6,65⟩
/-- Rotation entry 4677 in the panel certificates modulo 73. -/
def e73_4677 : Entry := ⟨((-730,-803,-146),(-365,146,1022),(730,-730,365)),4,6,0⟩
/-- Rotation entry 4678 in the panel certificates modulo 73. -/
def e73_4678 : Entry := ⟨((-365,-1022,146),(-730,365,730),(730,-146,803)),2,6,0⟩
/-- Rotation entry 4679 in the panel certificates modulo 73. -/
def e73_4679 : Entry := ⟨((205,790,-730),(310,-755,-730),(1030,70,365)),2,0,4⟩
/-- Rotation entry 4680 in the panel certificates modulo 73. -/
def e73_4680 : Entry := ⟨((670,355,-790),(230,890,595),(-835,530,-470)),2,0,7⟩
/-- Rotation entry 4681 in the panel certificates modulo 73. -/
def e73_4681 : Entry := ⟨((-470,595,-790),(-530,-890,-355),(-835,230,670)),2,0,26⟩
/-- Rotation entry 4682 in the panel certificates modulo 73. -/
def e73_4682 : Entry := ⟨((310,205,-1030),(730,730,365),(-755,790,-70)),2,0,34⟩
/-- Rotation entry 4683 in the panel certificates modulo 73. -/
def e73_4683 : Entry := ⟨((-470,925,350),(-950,-530,125),(-275,250,-1030)),2,0,59⟩
/-- Rotation entry 4684 in the panel certificates modulo 73. -/
def e73_4684 : Entry := ⟨((-355,1010,-230),(-110,205,1070),(-1030,-370,-35)),2,0,63⟩
/-- Rotation entry 4685 in the panel certificates modulo 73. -/
def e73_4685 : Entry := ⟨((-910,605,70),(130,70,1085),(-595,-910,130)),2,0,65⟩
/-- Rotation entry 4686 in the panel certificates modulo 73. -/
def e73_4686 : Entry := ⟨((-685,-370,-770),(-670,845,190),(-530,-590,755)),2,0,74⟩
/-- Rotation entry 4687 in the panel certificates modulo 73. -/
def e73_4687 : Entry := ⟨((-96,-495,-972),(-1080,180,15),(-153,-960,504)),0,3,9⟩
/-- Rotation entry 4688 in the panel certificates modulo 73. -/
def e73_4688 : Entry := ⟨((-231,-720,-792),(792,-660,369),(-720,-495,660)),0,3,50⟩
/-- Rotation entry 4689 in the panel certificates modulo 73. -/
def e73_4689 : Entry := ⟨((-490,770,-605),(22,685,854),(-979,-370,322)),2,3,8⟩
/-- Rotation entry 4690 in the panel certificates modulo 73. -/
def e73_4690 : Entry := ⟨((-1080,180,15),(96,495,972),(153,960,-504)),0,3,9⟩
/-- Rotation entry 4691 in the panel certificates modulo 73. -/
def e73_4691 : Entry := ⟨((910,595,-130),(-307,650,826),(-526,650,-707)),2,3,58⟩
/-- Rotation entry 4692 in the panel certificates modulo 73. -/
def e73_4692 : Entry := ⟨((310,-755,-730),(205,790,-730),(-1030,-70,-365)),2,0,4⟩
/-- Rotation entry 4693 in the panel certificates modulo 73. -/
def e73_4693 : Entry := ⟨((-1058,205,194),(131,-310,1042),(-250,-1030,-275)),2,3,66⟩
/-- Rotation entry 4694 in the panel certificates modulo 73. -/
def e73_4694 : Entry := ⟨((-925,-250,-530),(350,-1030,-125),(-470,-275,950)),2,0,39⟩
/-- Rotation entry 4695 in the panel certificates modulo 73. -/
def e73_4695 : Entry := ⟨((755,310,-730),(-70,1030,365),(-790,205,-730)),3,0,4⟩
/-- Rotation entry 4696 in the panel certificates modulo 73. -/
def e73_4696 : Entry := ⟨((250,650,-845),(650,595,650),(-845,650,250)),3,0,7⟩
/-- Rotation entry 4697 in the panel certificates modulo 73. -/
def e73_4697 : Entry := ⟨((-790,355,-670),(-595,-890,230),(470,-530,-835)),3,0,8⟩
/-- Rotation entry 4698 in the panel certificates modulo 73. -/
def e73_4698 : Entry := ⟨((-670,355,-790),(-835,-530,470),(230,-890,-595)),3,0,10⟩
/-- Rotation entry 4699 in the panel certificates modulo 73. -/
def e73_4699 : Entry := ⟨((-925,-530,-250),(-350,125,1030),(-470,950,-275)),3,0,22⟩
/-- Rotation entry 4700 in the panel certificates modulo 73. -/
def e73_4700 : Entry := ⟨((-250,-530,-925),(275,-950,470),(-1030,-125,350)),3,0,26⟩
/-- Rotation entry 4701 in the panel certificates modulo 73. -/
def e73_4701 : Entry := ⟨((-890,-355,-530),(-595,790,470),(230,670,-835)),3,0,29⟩
/-- Rotation entry 4702 in the panel certificates modulo 73. -/
def e73_4702 : Entry := ⟨((365,730,-730),(-70,790,755),(-1030,205,-310)),3,0,39⟩
/-- Rotation entry 4703 in the panel certificates modulo 73. -/
def e73_4703 : Entry := ⟨((-595,130,-910),(-130,-1085,-70),(-910,70,605)),3,0,44⟩
/-- Rotation entry 4704 in the panel certificates modulo 73. -/
def e73_4704 : Entry := ⟨((-1085,-130,70),(70,-910,-605),(-130,595,-910)),3,0,51⟩
/-- Rotation entry 4705 in the panel certificates modulo 73. -/
def e73_4705 : Entry := ⟨((275,250,-1030),(950,-530,125),(470,925,350)),3,0,58⟩
/-- Rotation entry 4706 in the panel certificates modulo 73. -/
def e73_4706 : Entry := ⟨((250,-1030,-275),(925,350,-470),(-530,125,-950)),3,0,63⟩
/-- Rotation entry 4707 in the panel certificates modulo 73. -/
def e73_4707 : Entry := ⟨((685,-670,-530),(370,845,-590),(-770,-190,-755)),3,0,65⟩
/-- Rotation entry 4708 in the panel certificates modulo 73. -/
def e73_4708 : Entry := ⟨((-590,530,-755),(-370,685,770),(-845,-670,190)),3,0,68⟩
/-- Rotation entry 4709 in the panel certificates modulo 73. -/
def e73_4709 : Entry := ⟨((432,-495,-876),(576,-660,657),(-825,-720,0)),0,3,1⟩
/-- Rotation entry 4710 in the panel certificates modulo 73. -/
def e73_4710 : Entry := ⟨((-180,-855,-660),(-471,-540,828),(972,-420,279)),0,3,65⟩
/-- Rotation entry 4711 in the panel certificates modulo 73. -/
def e73_4711 : Entry := ⟨((-744,180,-783),(-135,-1080,-120),(-792,15,756)),0,3,67⟩
/-- Rotation entry 4712 in the panel certificates modulo 73. -/
def e73_4712 : Entry := ⟨((783,-180,-744),(-120,-1080,135),(-756,-15,-792)),0,3,72⟩
/-- Rotation entry 4713 in the panel certificates modulo 73. -/
def e73_4713 : Entry := ⟨((125,950,-530),(350,470,925),(-1030,275,250)),2,0,53⟩
/-- Rotation entry 4714 in the panel certificates modulo 73. -/
def e73_4714 : Entry := ⟨((420,945,-360),(1008,-360,231),(-81,420,1008)),0,3,22⟩
/-- Rotation entry 4715 in the panel certificates modulo 73. -/
def e73_4715 : Entry := ⟨((657,0,-876),(660,720,495),(-576,825,-432)),0,3,57⟩
/-- Rotation entry 4716 in the panel certificates modulo 73. -/
def e73_4716 : Entry := ⟨((-252,1065,36),(855,180,660),(-636,-180,873)),0,3,58⟩
/-- Rotation entry 4717 in the panel certificates modulo 73. -/
def e73_4717 : Entry := ⟨((-495,720,660),(-432,-825,576),(-876,0,-657)),0,3,66⟩
/-- Rotation entry 4718 in the panel certificates modulo 73. -/
def e73_4718 : Entry := ⟨((530,-470,-835),(890,595,230),(-355,790,-670)),3,0,13⟩
/-- Rotation entry 4719 in the panel certificates modulo 73. -/
def e73_4719 : Entry := ⟨((365,70,-1030),(730,755,310),(-730,790,-205)),3,0,18⟩
/-- Rotation entry 4720 in the panel certificates modulo 73. -/
def e73_4720 : Entry := ⟨((70,365,-1030),(755,730,310),(790,-730,-205)),4,0,3⟩
/-- Rotation entry 4721 in the panel certificates modulo 73. -/
def e73_4721 : Entry := ⟨((-470,530,-835),(595,890,230),(790,-355,-670)),4,0,7⟩
/-- Rotation entry 4722 in the panel certificates modulo 73. -/
def e73_4722 : Entry := ⟨((730,-205,-790),(365,1030,70),(-730,310,-755)),4,0,18⟩
/-- Rotation entry 4723 in the panel certificates modulo 73. -/
def e73_4723 : Entry := ⟨((230,-35,-1070),(1010,370,205),(-355,1030,-110)),4,0,27⟩
/-- Rotation entry 4724 in the panel certificates modulo 73. -/
def e73_4724 : Entry := ⟨((350,925,-470),(-125,530,950),(-1030,250,-275)),4,0,51⟩
/-- Rotation entry 4725 in the panel certificates modulo 73. -/
def e73_4725 : Entry := ⟨((-825,-720,0),(576,-660,657),(432,-495,-876)),0,3,1⟩
/-- Rotation entry 4726 in the panel certificates modulo 73. -/
def e73_4726 : Entry := ⟨((-1092,0,81),(0,-1095,0),(-81,0,-1092)),0,3,3⟩
/-- Rotation entry 4727 in the panel certificates modulo 73. -/
def e73_4727 : Entry := ⟨((432,495,-876),(576,660,657),(825,-720,0)),0,3,4⟩
/-- Rotation entry 4728 in the panel certificates modulo 73. -/
def e73_4728 : Entry := ⟨((36,660,-873),(1065,180,180),(-252,855,636)),0,3,16⟩
/-- Rotation entry 4729 in the panel certificates modulo 73. -/
def e73_4729 : Entry := ⟨((-36,945,-552),(-1080,-120,-135),(177,-540,-936)),0,3,70⟩
/-- Rotation entry 4730 in the panel certificates modulo 73. -/
def e73_4730 : Entry := ⟨((495,432,-876),(660,576,657),(-720,825,0)),0,6,1⟩
/-- Rotation entry 4731 in the panel certificates modulo 73. -/
def e73_4731 : Entry := ⟨((660,36,-873),(180,1065,180),(855,-252,636)),0,6,9⟩
/-- Rotation entry 4732 in the panel certificates modulo 73. -/
def e73_4732 : Entry := ⟨((0,-1092,81),(-1095,0,0),(0,-81,-1092)),0,6,18⟩
/-- Rotation entry 4733 in the panel certificates modulo 73. -/
def e73_4733 : Entry := ⟨((945,-36,-552),(-120,-1080,-135),(-540,177,-936)),0,6,68⟩
/-- Rotation entry 4734 in the panel certificates modulo 73. -/
def e73_4734 : Entry := ⟨((307,-650,-826),(910,595,-130),(526,-650,707)),2,3,58⟩
/-- Rotation entry 4735 in the panel certificates modulo 73. -/
def e73_4735 : Entry := ⟨((530,755,-590),(947,-310,454),(146,-730,-803)),2,3,68⟩
/-- Rotation entry 4736 in the panel certificates modulo 73. -/
def e73_4736 : Entry := ⟨((-650,307,-826),(595,910,-130),(-650,526,707)),2,6,65⟩
/-- Rotation entry 4737 in the panel certificates modulo 73. -/
def e73_4737 : Entry := ⟨((755,530,-590),(-310,947,454),(-730,146,-803)),2,6,70⟩
/-- Rotation entry 4738 in the panel certificates modulo 73. -/
def e73_4738 : Entry := ⟨((350,-1030,125),(-470,-275,-950),(-925,-250,530)),1,0,21⟩
/-- Rotation entry 4739 in the panel certificates modulo 73. -/
def e73_4739 : Entry := ⟨((972,180,471),(-420,855,540),(279,660,-828)),0,2,30⟩
/-- Rotation entry 4740 in the panel certificates modulo 73. -/
def e73_4740 : Entry := ⟨((420,-360,945),(-945,-504,228),(360,-903,-504)),0,5,39⟩
/-- Rotation entry 4741 in the panel certificates modulo 73. -/
def e73_4741 : Entry := ⟨((730,730,-365),(-365,-146,-1022),(730,-803,-146)),1,6,0⟩
/-- Rotation entry 4742 in the panel certificates modulo 73. -/
def e73_4742 : Entry := ⟨((1030,275,-250),(125,-950,-530),(350,-470,925)),4,0,46⟩
/-- Rotation entry 4743 in the panel certificates modulo 73. -/
def e73_4743 : Entry := ⟨((355,230,1010),(-1030,-35,370),(-110,1070,-205)),4,0,64⟩
/-- Rotation entry 4744 in the panel certificates modulo 73. -/
def e73_4744 : Entry := ⟨((504,-960,-153),(-972,-495,-96),(15,180,-1080)),0,2,9⟩
/-- Rotation entry 4745 in the panel certificates modulo 73. -/
def e73_4745 : Entry := ⟨((120,-432,999),(540,-849,-432),(945,540,120)),0,5,32⟩
/-- Rotation entry 4746 in the panel certificates modulo 73. -/
def e73_4746 : Entry := ⟨((540,684,663),(-420,855,-540),(855,-12,-684)),0,6,32⟩
/-- Rotation entry 4747 in the panel certificates modulo 73. -/
def e73_4747 : Entry := ⟨((540,936,177),(-120,-135,1080),(945,-552,36)),0,6,70⟩
/-- Rotation entry 4748 in the panel certificates modulo 73. -/
def e73_4748 : Entry := ⟨((718,770,-301),(-35,-370,-1030),(826,-685,218)),4,2,57⟩
/-- Rotation entry 4749 in the panel certificates modulo 73. -/
def e73_4749 : Entry := ⟨((370,-590,-845),(-770,-755,190),(685,-530,670)),1,0,63⟩
/-- Rotation entry 4750 in the panel certificates modulo 73. -/
def e73_4750 : Entry := ⟨((530,670,685),(755,190,-770),(590,-845,370)),4,0,47⟩
/-- Rotation entry 4751 in the panel certificates modulo 73. -/
def e73_4751 : Entry := ⟨((1008,-231,-360),(81,1008,-420),(-420,-360,-945)),0,1,20⟩
/-- Rotation entry 4752 in the panel certificates modulo 73. -/
def e73_4752 : Entry := ⟨((-504,-945,228),(-360,420,945),(903,-360,504)),0,2,32⟩
/-- Rotation entry 4753 in the panel certificates modulo 73. -/
def e73_4753 : Entry := ⟨((660,-279,828),(-180,972,471),(-855,-420,540)),0,5,20⟩
/-- Rotation entry 4754 in the panel certificates modulo 73. -/
def e73_4754 : Entry := ⟨((-1030,125,350),(250,-530,925),(275,950,470)),1,0,33⟩
/-- Rotation entry 4755 in the panel certificates modulo 73. -/
def e73_4755 : Entry := ⟨((-35,1070,230),(1030,110,-355),(370,-205,1010)),4,0,24⟩
/-- Rotation entry 4756 in the panel certificates modulo 73. -/
def e73_4756 : Entry := ⟨((-530,890,-355),(470,595,790),(-835,-230,670)),4,0,33⟩
/-- Rotation entry 4757 in the panel certificates modulo 73. -/
def e73_4757 : Entry := ⟨((636,855,-252),(180,180,1065),(-873,660,36)),0,2,6⟩
/-- Rotation entry 4758 in the panel certificates modulo 73. -/
def e73_4758 : Entry := ⟨((-1080,180,-15),(-96,-495,972),(-153,-960,-504)),0,2,10⟩
/-- Rotation entry 4759 in the panel certificates modulo 73. -/
def e73_4759 : Entry := ⟨((-1008,360,231),(-420,-945,-360),(81,-420,1008)),0,2,40⟩
/-- Rotation entry 4760 in the panel certificates modulo 73. -/
def e73_4760 : Entry := ⟨((-972,420,279),(471,540,828),(-180,-855,660)),0,2,48⟩
/-- Rotation entry 4761 in the panel certificates modulo 73. -/
def e73_4761 : Entry := ⟨((-972,-15,504),(495,180,960),(-96,1080,-153)),0,2,52⟩
/-- Rotation entry 4762 in the panel certificates modulo 73. -/
def e73_4762 : Entry := ⟨((-855,-180,660),(-636,-180,-873),(-252,1065,-36)),0,2,61⟩
/-- Rotation entry 4763 in the panel certificates modulo 73. -/
def e73_4763 : Entry := ⟨((-228,945,504),(504,-360,903),(945,420,-360)),0,3,29⟩
/-- Rotation entry 4764 in the panel certificates modulo 73. -/
def e73_4764 : Entry := ⟨((-22,1030,-371),(1085,70,130),(146,-365,-1022)),4,2,53⟩
/-- Rotation entry 4765 in the panel certificates modulo 73. -/
def e73_4765 : Entry := ⟨((-1030,-70,365),(310,-755,730),(-205,-790,-730)),1,0,4⟩
/-- Rotation entry 4766 in the panel certificates modulo 73. -/
def e73_4766 : Entry := ⟨((-605,-770,490),(490,-770,-605),(-770,115,-770)),1,0,7⟩
/-- Rotation entry 4767 in the panel certificates modulo 73. -/
def e73_4767 : Entry := ⟨((-790,-355,-670),(470,530,-835),(595,-890,-230)),1,0,10⟩
/-- Rotation entry 4768 in the panel certificates modulo 73. -/
def e73_4768 : Entry := ⟨((-1070,-35,-230),(-205,-370,1010),(-110,1030,355)),1,0,22⟩
/-- Rotation entry 4769 in the panel certificates modulo 73. -/
def e73_4769 : Entry := ⟨((-925,470,350),(250,-275,1030),(-530,-950,-125)),1,0,64⟩
/-- Rotation entry 4770 in the panel certificates modulo 73. -/
def e73_4770 : Entry := ⟨((81,0,-1092),(0,1095,0),(-1092,0,-81)),0,2,2⟩
/-- Rotation entry 4771 in the panel certificates modulo 73. -/
def e73_4771 : Entry := ⟨((-972,-495,-96),(504,-960,-153),(-15,-180,1080)),0,2,9⟩
/-- Rotation entry 4772 in the panel certificates modulo 73. -/
def e73_4772 : Entry := ⟨((-999,120,-432),(-120,945,540),(-432,-540,849)),0,2,34⟩
/-- Rotation entry 4773 in the panel certificates modulo 73. -/
def e73_4773 : Entry := ⟨((-660,-855,-180),(279,-420,972),(-828,540,471)),0,2,53⟩
/-- Rotation entry 4774 in the panel certificates modulo 73. -/
def e73_4774 : Entry := ⟨((-504,15,-972),(153,-1080,-96),(-960,-180,495)),0,2,65⟩
/-- Rotation entry 4775 in the panel certificates modulo 73. -/
def e73_4775 : Entry := ⟨((-1080,-15,180),(-120,-756,-783),(-135,792,-744)),0,5,12⟩
/-- Rotation entry 4776 in the panel certificates modulo 73. -/
def e73_4776 : Entry := ⟨((-770,770,-115),(490,605,770),(-605,-490,770)),4,0,12⟩
/-- Rotation entry 4777 in the panel certificates modulo 73. -/
def e73_4777 : Entry := ⟨((-950,125,530),(-275,-1030,-250),(-470,350,-925)),4,0,55⟩
/-- Rotation entry 4778 in the panel certificates modulo 73. -/
def e73_4778 : Entry := ⟨((-432,120,-999),(-540,-945,120),(-849,540,432)),0,3,21⟩
/-- Rotation entry 4779 in the panel certificates modulo 73. -/
def e73_4779 : Entry := ⟨((-828,660,279),(471,180,972),(540,855,-420)),0,3,24⟩
/-- Rotation entry 4780 in the panel certificates modulo 73. -/
def e73_4780 : Entry := ⟨((-540,420,-855),(-684,-855,12),(663,-540,-684)),0,3,34⟩
/-- Rotation entry 4781 in the panel certificates modulo 73. -/
def e73_4781 : Entry := ⟨((-120,-540,-945),(1080,-177,-36),(135,936,-552)),0,5,29⟩
/-- Rotation entry 4782 in the panel certificates modulo 73. -/
def e73_4782 : Entry := ⟨((-504,-945,-228),(360,-420,945),(-903,360,504)),0,3,30⟩
/-- Rotation entry 4783 in the panel certificates modulo 73. -/
def e73_4783 : Entry := ⟨((-1065,252,36),(-180,-855,660),(-180,-636,-873)),0,5,48⟩
/-- Rotation entry 4784 in the panel certificates modulo 73. -/
def e73_4784 : Entry := ⟨((-1030,350,125),(-275,-470,-950),(-250,-925,530)),1,0,30⟩
/-- Rotation entry 4785 in the panel certificates modulo 73. -/
def e73_4785 : Entry := ⟨((-180,-495,960),(-1041,-180,-288),(-288,960,441)),0,2,57⟩
/-- Rotation entry 4786 in the panel certificates modulo 73. -/
def e73_4786 : Entry := ⟨((730,730,-365),(-146,-365,-1022),(-803,730,-146)),1,3,0⟩
/-- Rotation entry 4787 in the panel certificates modulo 73. -/
def e73_4787 : Entry := ⟨((-432,120,999),(-849,540,-432),(540,945,120)),0,2,39⟩
/-- Rotation entry 4788 in the panel certificates modulo 73. -/
def e73_4788 : Entry := ⟨((684,540,663),(855,-420,-540),(-12,855,-684)),0,3,39⟩
/-- Rotation entry 4789 in the panel certificates modulo 73. -/
def e73_4789 : Entry := ⟨((936,540,177),(-135,-120,1080),(-552,945,36)),0,3,68⟩
/-- Rotation entry 4790 in the panel certificates modulo 73. -/
def e73_4790 : Entry := ⟨((-960,504,-153),(-495,-972,-96),(180,15,-1080)),0,5,16⟩
/-- Rotation entry 4791 in the panel certificates modulo 73. -/
def e73_4791 : Entry := ⟨((-58,835,-706),(1010,-230,-355),(419,670,758)),3,3,46⟩
/-- Rotation entry 4792 in the panel certificates modulo 73. -/
def e73_4792 : Entry := ⟨((-590,370,-845),(-755,-770,190),(-530,685,670)),1,0,51⟩
/-- Rotation entry 4793 in the panel certificates modulo 73. -/
def e73_4793 : Entry := ⟨((-279,660,828),(972,-180,471),(-420,-855,540)),0,2,37⟩
/-- Rotation entry 4794 in the panel certificates modulo 73. -/
def e73_4794 : Entry := ⟨((-792,660,369),(-231,-720,792),(720,495,660)),0,2,51⟩
/-- Rotation entry 4795 in the panel certificates modulo 73. -/
def e73_4795 : Entry := ⟨((-177,936,-540),(1080,135,-120),(36,552,945)),0,4,69⟩
/-- Rotation entry 4796 in the panel certificates modulo 73. -/
def e73_4796 : Entry := ⟨((-950,-125,-530),(275,-1030,-250),(-470,-350,925)),1,0,62⟩
/-- Rotation entry 4797 in the panel certificates modulo 73. -/
def e73_4797 : Entry := ⟨((-855,420,-540),(684,540,-663),(-12,855,684)),0,2,21⟩
/-- Rotation entry 4798 in the panel certificates modulo 73. -/
def e73_4798 : Entry := ⟨((-360,420,945),(-504,-945,228),(-903,360,-504)),0,2,32⟩
/-- Rotation entry 4799 in the panel certificates modulo 73. -/
def e73_4799 : Entry := ⟨((125,-1030,350),(-530,250,925),(950,275,470)),1,0,34⟩
/-- Rotation entry 4800 in the panel certificates modulo 73. -/
def e73_4800 : Entry := ⟨((355,-1030,-110),(-230,35,-1070),(-1010,-370,205)),3,0,33⟩
/-- Rotation entry 4801 in the panel certificates modulo 73. -/
def e73_4801 : Entry := ⟨((890,-530,-355),(595,470,790),(-230,-835,670)),3,0,34⟩
/-- Rotation entry 4802 in the panel certificates modulo 73. -/
def e73_4802 : Entry := ⟨((180,-1080,-15),(-495,-96,972),(-960,-153,-504)),0,5,15⟩
/-- Rotation entry 4803 in the panel certificates modulo 73. -/
def e73_4803 : Entry := ⟨((360,-1008,231),(-945,-420,-360),(-420,81,1008)),0,5,31⟩
/-- Rotation entry 4804 in the panel certificates modulo 73. -/
def e73_4804 : Entry := ⟨((-180,-855,660),(-180,-636,-873),(1065,-252,-36)),0,5,48⟩
/-- Rotation entry 4805 in the panel certificates modulo 73. -/
def e73_4805 : Entry := ⟨((-15,-972,504),(180,495,960),(1080,-96,-153)),0,5,55⟩
/-- Rotation entry 4806 in the panel certificates modulo 73. -/
def e73_4806 : Entry := ⟨((420,-972,279),(540,471,828),(-855,-180,660)),0,5,61⟩
/-- Rotation entry 4807 in the panel certificates modulo 73. -/
def e73_4807 : Entry := ⟨((945,-228,504),(-360,504,903),(420,945,-360)),0,6,22⟩
/-- Rotation entry 4808 in the panel certificates modulo 73. -/
def e73_4808 : Entry := ⟨((1030,-22,-371),(70,1085,130),(-365,146,-1022)),3,5,60⟩
/-- Rotation entry 4809 in the panel certificates modulo 73. -/
def e73_4809 : Entry := ⟨((590,-845,-370),(-530,-670,685),(755,190,770)),3,0,53⟩
/-- Rotation entry 4810 in the panel certificates modulo 73. -/
def e73_4810 : Entry := ⟨((-540,-120,-945),(-177,1080,-36),(936,135,-552)),0,2,22⟩
/-- Rotation entry 4811 in the panel certificates modulo 73. -/
def e73_4811 : Entry := ⟨((744,180,-783),(-135,1080,120),(-792,-15,-756)),0,2,70⟩
/-- Rotation entry 4812 in the panel certificates modulo 73. -/
def e73_4812 : Entry := ⟨((120,-432,-999),(-945,-540,120),(540,-849,432)),0,6,30⟩
/-- Rotation entry 4813 in the panel certificates modulo 73. -/
def e73_4813 : Entry := ⟨((660,-828,279),(180,471,972),(855,540,-420)),0,6,41⟩
/-- Rotation entry 4814 in the panel certificates modulo 73. -/
def e73_4814 : Entry := ⟨((-70,-1030,365),(-755,310,730),(-790,-205,-730)),1,0,1⟩
/-- Rotation entry 4815 in the panel certificates modulo 73. -/
def e73_4815 : Entry := ⟨((-770,-605,490),(-770,490,-605),(115,-770,-770)),1,0,13⟩
/-- Rotation entry 4816 in the panel certificates modulo 73. -/
def e73_4816 : Entry := ⟨((-355,-790,-670),(530,470,-835),(-890,595,-230)),1,0,15⟩
/-- Rotation entry 4817 in the panel certificates modulo 73. -/
def e73_4817 : Entry := ⟨((-35,-1070,-230),(-370,-205,1010),(1030,-110,355)),1,0,29⟩
/-- Rotation entry 4818 in the panel certificates modulo 73. -/
def e73_4818 : Entry := ⟨((-470,-950,-275),(-925,530,-250),(350,125,-1030)),1,0,41⟩
/-- Rotation entry 4819 in the panel certificates modulo 73. -/
def e73_4819 : Entry := ⟨((470,-925,350),(-275,250,1030),(-950,-530,-125)),1,0,56⟩
/-- Rotation entry 4820 in the panel certificates modulo 73. -/
def e73_4820 : Entry := ⟨((540,420,-855),(-684,855,-12),(-663,-540,-684)),0,2,35⟩
/-- Rotation entry 4821 in the panel certificates modulo 73. -/
def e73_4821 : Entry := ⟨((828,-660,279),(471,180,-972),(-540,-855,-420)),0,2,38⟩
/-- Rotation entry 4822 in the panel certificates modulo 73. -/
def e73_4822 : Entry := ⟨((-441,-960,-288),(-960,495,-180),(-288,-180,1041)),0,2,44⟩
/-- Rotation entry 4823 in the panel certificates modulo 73. -/
def e73_4823 : Entry := ⟨((-495,-972,-96),(-960,504,-153),(-180,-15,1080)),0,5,16⟩
/-- Rotation entry 4824 in the panel certificates modulo 73. -/
def e73_4824 : Entry := ⟨((15,-504,-972),(-1080,153,-96),(-180,-960,495)),0,5,58⟩
/-- Rotation entry 4825 in the panel certificates modulo 73. -/
def e73_4825 : Entry := ⟨((252,-1065,36),(-855,-180,660),(-636,-180,-873)),0,2,61⟩
/-- Rotation entry 4826 in the panel certificates modulo 73. -/
def e73_4826 : Entry := ⟨((-945,-504,-228),(-420,360,945),(360,-903,504)),0,6,21⟩
/-- Rotation entry 4827 in the panel certificates modulo 73. -/
def e73_4827 : Entry := ⟨((-470,-350,925),(-275,1030,250),(950,125,530)),1,0,62⟩
/-- Rotation entry 4828 in the panel certificates modulo 73. -/
def e73_4828 : Entry := ⟨((0,1095,0),(1071,0,228),(-228,0,1071)),0,2,3⟩
/-- Rotation entry 4829 in the panel certificates modulo 73. -/
def e73_4829 : Entry := ⟨((0,720,825),(-657,660,-576),(-876,-495,432)),0,2,18⟩
/-- Rotation entry 4830 in the panel certificates modulo 73. -/
def e73_4830 : Entry := ⟨((146,803,730),(-365,730,-730),(1022,146,-365)),2,1,0⟩
end Sun273568.Panels
