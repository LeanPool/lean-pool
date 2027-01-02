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
noncomputable def e73x0 : Entry := ⟨((1095,0,0),(0,0,-1095),(0,1095,0)),0,0,0⟩
/-- Rotation entry 1 in the panel certificates modulo 73. -/
noncomputable def e73x1 : Entry := ⟨((0,0,-1095),(-1095,0,0),(0,-1095,0)),0,0,0⟩
/-- Rotation entry 2 in the panel certificates modulo 73. -/
noncomputable def e73x2 : Entry := ⟨((730,-365,730),(-365,730,730),(730,730,-365)),1,0,0⟩
/-- Rotation entry 3 in the panel certificates modulo 73. -/
noncomputable def e73x3 : Entry := ⟨((730,-730,-365),(365,730,-730),(730,365,730)),3,0,0⟩
/-- Rotation entry 4 in the panel certificates modulo 73. -/
noncomputable def e73x4 : Entry := ⟨((365,730,730),(-730,-365,730),(730,-730,365)),4,0,0⟩
/-- Rotation entry 5 in the panel certificates modulo 73. -/
noncomputable def e73x5 : Entry := ⟨((657,876,0),(-876,657,0),(0,0,1095)),0,1,0⟩
/-- Rotation entry 6 in the panel certificates modulo 73. -/
noncomputable def e73x6 : Entry := ⟨((657,0,876),(0,-1095,0),(876,0,-657)),0,2,0⟩
/-- Rotation entry 7 in the panel certificates modulo 73. -/
noncomputable def e73x7 : Entry := ⟨((876,657,0),(-657,876,0),(0,0,-1095)),0,4,0⟩
/-- Rotation entry 8 in the panel certificates modulo 73. -/
noncomputable def e73x8 : Entry := ⟨((1095,0,0),(0,-657,-876),(0,-876,657)),0,5,0⟩
/-- Rotation entry 9 in the panel certificates modulo 73. -/
noncomputable def e73x9 : Entry := ⟨((365,-730,730),(146,-730,-803),(1022,365,-146)),2,3,0⟩
/-- Rotation entry 10 in the panel certificates modulo 73. -/
noncomputable def e73x10 : Entry := ⟨((365,1022,-146),(-730,365,730),(-730,146,-803)),2,6,0⟩
/-- Rotation entry 11 in the panel certificates modulo 73. -/
noncomputable def e73x11 : Entry := ⟨((730,-730,-365),(730,365,730),(365,730,-730)),3,0,0⟩
/-- Rotation entry 12 in the panel certificates modulo 73. -/
noncomputable def e73x12 : Entry := ⟨((0,-876,-657),(0,-657,876),(1095,0,0)),0,6,0⟩
/-- Rotation entry 13 in the panel certificates modulo 73. -/
noncomputable def e73x13 : Entry := ⟨((146,730,-803),(-1022,365,146),(365,730,730)),4,3,0⟩
/-- Rotation entry 14 in the panel certificates modulo 73. -/
noncomputable def e73x14 : Entry := ⟨((-365,730,-730),(-730,-730,-365),(730,-365,-730)),2,0,0⟩
/-- Rotation entry 15 in the panel certificates modulo 73. -/
noncomputable def e73x15 : Entry := ⟨((730,-730,365),(-730,-803,-146),(365,-146,-1022)),4,6,0⟩
/-- Rotation entry 16 in the panel certificates modulo 73. -/
noncomputable def e73x16 : Entry := ⟨((-1095,0,0),(0,0,-1095),(0,1095,0)),0,0,0⟩
/-- Rotation entry 17 in the panel certificates modulo 73. -/
noncomputable def e73x17 : Entry := ⟨((0,0,-1095),(1095,0,0),(0,-1095,0)),0,0,0⟩
/-- Rotation entry 18 in the panel certificates modulo 73. -/
noncomputable def e73x18 : Entry := ⟨((-365,730,730),(730,-365,730),(-730,-730,365)),1,0,0⟩
/-- Rotation entry 19 in the panel certificates modulo 73. -/
noncomputable def e73x19 : Entry := ⟨((-730,-730,-365),(-365,730,-730),(-730,365,730)),2,0,0⟩
/-- Rotation entry 20 in the panel certificates modulo 73. -/
noncomputable def e73x20 : Entry := ⟨((-730,-365,730),(365,730,730),(-730,730,-365)),4,0,0⟩
/-- Rotation entry 21 in the panel certificates modulo 73. -/
noncomputable def e73x21 : Entry := ⟨((-876,657,0),(657,876,0),(0,0,-1095)),0,1,0⟩
/-- Rotation entry 22 in the panel certificates modulo 73. -/
noncomputable def e73x22 : Entry := ⟨((-657,0,876),(0,-1095,0),(-876,0,-657)),0,3,0⟩
/-- Rotation entry 23 in the panel certificates modulo 73. -/
noncomputable def e73x23 : Entry := ⟨((-657,876,0),(876,657,0),(0,0,1095)),0,4,0⟩
/-- Rotation entry 24 in the panel certificates modulo 73. -/
noncomputable def e73x24 : Entry := ⟨((-1095,0,0),(0,-657,-876),(0,-876,657)),0,5,0⟩
/-- Rotation entry 25 in the panel certificates modulo 73. -/
noncomputable def e73x25 : Entry := ⟨((-365,-730,730),(-146,-730,-803),(-1022,365,-146)),3,2,0⟩
/-- Rotation entry 26 in the panel certificates modulo 73. -/
noncomputable def e73x26 : Entry := ⟨((-365,1022,-146),(730,365,730),(730,146,-803)),3,6,0⟩
/-- Rotation entry 27 in the panel certificates modulo 73. -/
noncomputable def e73x27 : Entry := ⟨((-730,-730,-365),(-730,365,730),(-365,730,-730)),2,0,0⟩
/-- Rotation entry 28 in the panel certificates modulo 73. -/
noncomputable def e73x28 : Entry := ⟨((0,-876,-657),(0,-657,876),(-1095,0,0)),0,6,0⟩
/-- Rotation entry 29 in the panel certificates modulo 73. -/
noncomputable def e73x29 : Entry := ⟨((-146,730,-803),(1022,365,146),(-365,730,730)),1,2,0⟩
/-- Rotation entry 30 in the panel certificates modulo 73. -/
noncomputable def e73x30 : Entry := ⟨((365,730,-730),(730,-730,-365),(-730,-365,-730)),3,0,0⟩
/-- Rotation entry 31 in the panel certificates modulo 73. -/
noncomputable def e73x31 : Entry := ⟨((-730,-730,365),(730,-803,-146),(-365,-146,-1022)),1,6,0⟩
/-- Rotation entry 32 in the panel certificates modulo 73. -/
noncomputable def e73x32 : Entry := ⟨((730,730,-365),(365,-730,-730),(-730,365,-730)),1,0,0⟩
/-- Rotation entry 33 in the panel certificates modulo 73. -/
noncomputable def e73x33 : Entry := ⟨((-730,730,-365),(-365,-730,-730),(730,365,-730)),4,0,0⟩
/-- Rotation entry 34 in the panel certificates modulo 73. -/
noncomputable def e73x34 : Entry := ⟨((365,-730,-730),(730,730,-365),(730,-365,730)),1,0,0⟩
/-- Rotation entry 35 in the panel certificates modulo 73. -/
noncomputable def e73x35 : Entry := ⟨((730,365,730),(730,-730,-365),(-365,-730,730)),3,0,0⟩
/-- Rotation entry 36 in the panel certificates modulo 73. -/
noncomputable def e73x36 : Entry := ⟨((0,0,1095),(-876,657,0),(657,876,0)),0,1,0⟩
/-- Rotation entry 37 in the panel certificates modulo 73. -/
noncomputable def e73x37 : Entry := ⟨((0,-1095,0),(-657,0,876),(876,0,657)),0,3,0⟩
/-- Rotation entry 38 in the panel certificates modulo 73. -/
noncomputable def e73x38 : Entry := ⟨((0,-657,876),(0,-876,-657),(1095,0,0)),0,6,0⟩
/-- Rotation entry 39 in the panel certificates modulo 73. -/
noncomputable def e73x39 : Entry := ⟨((-146,-1022,365),(730,-365,-730),(-803,-146,-730)),2,4,0⟩
/-- Rotation entry 40 in the panel certificates modulo 73. -/
noncomputable def e73x40 : Entry := ⟨((-803,-730,146),(-146,365,1022),(730,-730,365)),4,2,0⟩
/-- Rotation entry 41 in the panel certificates modulo 73. -/
noncomputable def e73x41 : Entry := ⟨((720,-825,0),(0,0,-1095),(-825,-720,0)),0,0,1⟩
/-- Rotation entry 42 in the panel certificates modulo 73. -/
noncomputable def e73x42 : Entry := ⟨((825,0,720),(-720,0,825),(0,-1095,0)),0,0,2⟩
/-- Rotation entry 43 in the panel certificates modulo 73. -/
noncomputable def e73x43 : Entry := ⟨((-720,-825,0),(0,0,-1095),(825,-720,0)),0,0,4⟩
/-- Rotation entry 44 in the panel certificates modulo 73. -/
noncomputable def e73x44 : Entry := ⟨((-180,-180,1065),(-15,1080,180),(-1080,15,-180)),0,0,5⟩
/-- Rotation entry 45 in the panel certificates modulo 73. -/
noncomputable def e73x45 : Entry := ⟨((15,-1080,180),(-1080,15,180),(180,180,1065)),0,0,6⟩
/-- Rotation entry 46 in the panel certificates modulo 73. -/
noncomputable def e73x46 : Entry := ⟨((180,-1065,180),(15,-180,-1080),(-1080,-180,15)),0,0,7⟩
/-- Rotation entry 47 in the panel certificates modulo 73. -/
noncomputable def e73x47 : Entry := ⟨((1080,180,15),(-180,1065,180),(15,-180,1080)),0,0,8⟩
/-- Rotation entry 48 in the panel certificates modulo 73. -/
noncomputable def e73x48 : Entry := ⟨((1080,-180,-15),(15,180,-1080),(180,1065,180)),0,0,9⟩
/-- Rotation entry 49 in the panel certificates modulo 73. -/
noncomputable def e73x49 : Entry := ⟨((-180,-1065,180),(-15,-180,-1080),(1080,-180,15)),0,0,10⟩
/-- Rotation entry 50 in the panel certificates modulo 73. -/
noncomputable def e73x50 : Entry := ⟨((1080,15,-180),(180,-180,1065),(-15,-1080,-180)),0,0,12⟩
/-- Rotation entry 51 in the panel certificates modulo 73. -/
noncomputable def e73x51 : Entry := ⟨((1065,-180,-180),(-180,15,-1080),(-180,-1080,15)),0,0,13⟩
/-- Rotation entry 52 in the panel certificates modulo 73. -/
noncomputable def e73x52 : Entry := ⟨((1065,180,-180),(-180,-15,-1080),(180,-1080,-15)),0,0,15⟩
/-- Rotation entry 53 in the panel certificates modulo 73. -/
noncomputable def e73x53 : Entry := ⟨((1095,0,0),(0,825,720),(0,-720,825)),0,0,17⟩
/-- Rotation entry 54 in the panel certificates modulo 73. -/
noncomputable def e73x54 : Entry := ⟨((0,-825,720),(-1095,0,0),(0,720,825)),0,0,18⟩
/-- Rotation entry 55 in the panel certificates modulo 73. -/
noncomputable def e73x55 : Entry := ⟨((540,-945,120),(-420,-360,-945),(-855,-420,540)),0,0,20⟩
/-- Rotation entry 56 in the panel certificates modulo 73. -/
noncomputable def e73x56 : Entry := ⟨((-540,-945,120),(420,-360,-945),(855,-420,540)),0,0,21⟩
/-- Rotation entry 57 in the panel certificates modulo 73. -/
noncomputable def e73x57 : Entry := ⟨((540,120,945),(420,945,-360),(-855,540,420)),0,0,22⟩
/-- Rotation entry 58 in the panel certificates modulo 73. -/
noncomputable def e73x58 : Entry := ⟨((-420,-855,-540),(-945,540,-120),(-360,-420,945)),0,0,23⟩
/-- Rotation entry 59 in the panel certificates modulo 73. -/
noncomputable def e73x59 : Entry := ⟨((945,-360,-420),(120,945,-540),(540,420,855)),0,0,25⟩
/-- Rotation entry 60 in the panel certificates modulo 73. -/
noncomputable def e73x60 : Entry := ⟨((360,-945,-420),(-945,-120,-540),(420,540,-855)),0,0,26⟩
/-- Rotation entry 61 in the panel certificates modulo 73. -/
noncomputable def e73x61 : Entry := ⟨((945,-120,-540),(-360,-945,-420),(420,-540,855)),0,0,27⟩
/-- Rotation entry 62 in the panel certificates modulo 73. -/
noncomputable def e73x62 : Entry := ⟨((420,-855,-540),(945,540,-120),(360,-420,945)),0,0,30⟩
/-- Rotation entry 63 in the panel certificates modulo 73. -/
noncomputable def e73x63 : Entry := ⟨((540,-855,-420),(-945,-420,-360),(120,540,-945)),0,0,31⟩
/-- Rotation entry 64 in the panel certificates modulo 73. -/
noncomputable def e73x64 : Entry := ⟨((420,-855,540),(945,540,120),(-360,420,945)),0,0,32⟩
/-- Rotation entry 65 in the panel certificates modulo 73. -/
noncomputable def e73x65 : Entry := ⟨((945,120,-540),(-420,-540,-855),(360,-945,420)),0,0,36⟩
/-- Rotation entry 66 in the panel certificates modulo 73. -/
noncomputable def e73x66 : Entry := ⟨((-420,-855,540),(-945,540,120),(360,420,945)),0,0,37⟩
/-- Rotation entry 67 in the panel certificates modulo 73. -/
noncomputable def e73x67 : Entry := ⟨((945,-420,-360),(-540,-855,-420),(120,-540,945)),0,0,38⟩
/-- Rotation entry 68 in the panel certificates modulo 73. -/
noncomputable def e73x68 : Entry := ⟨((420,-945,-360),(-855,-540,420),(540,-120,945)),0,0,41⟩
/-- Rotation entry 69 in the panel certificates modulo 73. -/
noncomputable def e73x69 : Entry := ⟨((540,-945,-120),(420,360,-945),(855,420,540)),0,0,42⟩
/-- Rotation entry 70 in the panel certificates modulo 73. -/
noncomputable def e73x70 : Entry := ⟨((720,-495,660),(495,960,180),(-660,180,855)),0,0,43⟩
/-- Rotation entry 71 in the panel certificates modulo 73. -/
noncomputable def e73x71 : Entry := ⟨((660,-855,180),(-720,-660,-495),(-495,-180,960)),0,0,46⟩
/-- Rotation entry 72 in the panel certificates modulo 73. -/
noncomputable def e73x72 : Entry := ⟨((-660,-855,180),(-720,660,495),(495,-180,960)),0,0,47⟩
/-- Rotation entry 73 in the panel certificates modulo 73. -/
noncomputable def e73x73 : Entry := ⟨((-720,-495,660),(-495,960,180),(660,180,855)),0,0,50⟩
/-- Rotation entry 74 in the panel certificates modulo 73. -/
noncomputable def e73x74 : Entry := ⟨((-495,180,960),(-660,-855,-180),(720,-660,495)),0,0,53⟩
/-- Rotation entry 75 in the panel certificates modulo 73. -/
noncomputable def e73x75 : Entry := ⟨((180,495,960),(-660,-720,495),(855,-660,180)),0,0,55⟩
/-- Rotation entry 76 in the panel certificates modulo 73. -/
noncomputable def e73x76 : Entry := ⟨((180,-960,-495),(660,495,-720),(-855,180,-660)),0,0,56⟩
/-- Rotation entry 77 in the panel certificates modulo 73. -/
noncomputable def e73x77 : Entry := ⟨((855,-660,-180),(660,720,495),(-180,-495,960)),0,0,57⟩
/-- Rotation entry 78 in the panel certificates modulo 73. -/
noncomputable def e73x78 : Entry := ⟨((-180,-960,495),(-855,-180,-660),(-660,495,720)),0,0,58⟩
/-- Rotation entry 79 in the panel certificates modulo 73. -/
noncomputable def e73x79 : Entry := ⟨((180,-960,495),(-660,-495,-720),(-855,180,660)),0,0,59⟩
/-- Rotation entry 80 in the panel certificates modulo 73. -/
noncomputable def e73x80 : Entry := ⟨((-180,-960,-495),(-855,-180,660),(660,-495,720)),0,0,61⟩
/-- Rotation entry 81 in the panel certificates modulo 73. -/
noncomputable def e73x81 : Entry := ⟨((660,-720,495),(-180,495,960),(855,660,-180)),0,0,62⟩
/-- Rotation entry 82 in the panel certificates modulo 73. -/
noncomputable def e73x82 : Entry := ⟨((960,-180,495),(-180,855,660),(495,660,-720)),0,0,64⟩
/-- Rotation entry 83 in the panel certificates modulo 73. -/
noncomputable def e73x83 : Entry := ⟨((495,-720,-660),(-180,660,-855),(-960,-495,-180)),0,0,66⟩
/-- Rotation entry 84 in the panel certificates modulo 73. -/
noncomputable def e73x84 : Entry := ⟨((-135,-1080,-120),(1080,-120,-135),(120,-135,1080)),0,0,67⟩
/-- Rotation entry 85 in the panel certificates modulo 73. -/
noncomputable def e73x85 : Entry := ⟨((-120,-1080,-135),(135,120,-1080),(-1080,135,-120)),0,0,68⟩
/-- Rotation entry 86 in the panel certificates modulo 73. -/
noncomputable def e73x86 : Entry := ⟨((120,-1080,-135),(-135,120,-1080),(1080,135,-120)),0,0,69⟩
/-- Rotation entry 87 in the panel certificates modulo 73. -/
noncomputable def e73x87 : Entry := ⟨((135,-1080,-120),(-1080,-120,-135),(-120,-135,1080)),0,0,70⟩
/-- Rotation entry 88 in the panel certificates modulo 73. -/
noncomputable def e73x88 : Entry := ⟨((1080,-135,-120),(120,1080,-135),(-135,-120,-1080)),0,0,72⟩
/-- Rotation entry 89 in the panel certificates modulo 73. -/
noncomputable def e73x89 : Entry := ⟨((1080,135,120),(-120,1080,-135),(135,-120,-1080)),0,0,73⟩
/-- Rotation entry 90 in the panel certificates modulo 73. -/
noncomputable def e73x90 : Entry := ⟨((-135,-1080,120),(-120,135,1080),(1080,-120,135)),0,0,74⟩
/-- Rotation entry 91 in the panel certificates modulo 73. -/
noncomputable def e73x91 : Entry := ⟨((-790,-670,355),(-470,835,530),(595,-230,890)),2,0,11⟩
/-- Rotation entry 92 in the panel certificates modulo 73. -/
noncomputable def e73x92 : Entry := ⟨((115,-770,770),(-770,-605,-490),(-770,490,605)),2,0,14⟩
/-- Rotation entry 93 in the panel certificates modulo 73. -/
noncomputable def e73x93 : Entry := ⟨((925,-530,-250),(-350,-125,-1030),(-470,-950,275)),2,0,19⟩
/-- Rotation entry 94 in the panel certificates modulo 73. -/
noncomputable def e73x94 : Entry := ⟨((890,-355,-530),(-230,670,-835),(595,790,470)),2,0,24⟩
/-- Rotation entry 95 in the panel certificates modulo 73. -/
noncomputable def e73x95 : Entry := ⟨((125,-1030,-350),(-530,250,-925),(950,275,-470)),2,0,28⟩
/-- Rotation entry 96 in the panel certificates modulo 73. -/
noncomputable def e73x96 : Entry := ⟨((755,-70,790),(-730,365,730),(-310,-1030,205)),2,0,29⟩
/-- Rotation entry 97 in the panel certificates modulo 73. -/
noncomputable def e73x97 : Entry := ⟨((790,-755,-70),(-730,-730,-365),(-205,-310,1030)),2,0,33⟩
/-- Rotation entry 98 in the panel certificates modulo 73. -/
noncomputable def e73x98 : Entry := ⟨((755,-790,70),(-730,-730,-365),(310,205,-1030)),2,0,34⟩
/-- Rotation entry 99 in the panel certificates modulo 73. -/
noncomputable def e73x99 : Entry := ⟨((-470,-275,950),(925,250,530),(350,-1030,-125)),2,0,39⟩
/-- Rotation entry 100 in the panel certificates modulo 73. -/
noncomputable def e73x100 : Entry := ⟨((1070,35,-230),(-205,-370,-1010),(110,-1030,355)),2,0,40⟩
/-- Rotation entry 101 in the panel certificates modulo 73. -/
noncomputable def e73x101 : Entry := ⟨((1030,-35,-370),(-355,230,-1010),(-110,-1070,-205)),2,0,48⟩
/-- Rotation entry 102 in the panel certificates modulo 73. -/
noncomputable def e73x102 : Entry := ⟨((-130,-595,910),(-70,-910,-605),(1085,-130,70)),2,0,54⟩
/-- Rotation entry 103 in the panel certificates modulo 73. -/
noncomputable def e73x103 : Entry := ⟨((275,-1030,250),(950,125,-530),(-470,-350,-925)),2,0,60⟩
/-- Rotation entry 104 in the panel certificates modulo 73. -/
noncomputable def e73x104 : Entry := ⟨((130,70,1085),(-910,605,70),(-595,-910,130)),2,0,65⟩
/-- Rotation entry 105 in the panel certificates modulo 73. -/
noncomputable def e73x105 : Entry := ⟨((530,-470,835),(890,595,-230),(-355,790,670)),4,0,14⟩
/-- Rotation entry 106 in the panel certificates modulo 73. -/
noncomputable def e73x106 : Entry := ⟨((1030,110,-355),(-370,205,-1010),(35,-1070,-230)),4,0,24⟩
/-- Rotation entry 107 in the panel certificates modulo 73. -/
noncomputable def e73x107 : Entry := ⟨((125,-350,1030),(530,925,250),(950,-470,-275)),4,0,29⟩
/-- Rotation entry 108 in the panel certificates modulo 73. -/
noncomputable def e73x108 : Entry := ⟨((470,595,790),(-835,-230,670),(530,-890,355)),4,0,33⟩
/-- Rotation entry 109 in the panel certificates modulo 73. -/
noncomputable def e73x109 : Entry := ⟨((-370,-1010,205),(35,-230,-1070),(-1030,355,-110)),4,0,34⟩
/-- Rotation entry 110 in the panel certificates modulo 73. -/
noncomputable def e73x110 : Entry := ⟨((355,530,890),(790,470,-595),(670,-835,230)),4,0,39⟩
/-- Rotation entry 111 in the panel certificates modulo 73. -/
noncomputable def e73x111 : Entry := ⟨((250,-1030,275),(-925,-350,-470),(-530,125,950)),4,0,44⟩
/-- Rotation entry 112 in the panel certificates modulo 73. -/
noncomputable def e73x112 : Entry := ⟨((685,-670,530),(370,845,590),(-770,-190,755)),4,0,48⟩
/-- Rotation entry 113 in the panel certificates modulo 73. -/
noncomputable def e73x113 : Entry := ⟨((-350,-925,470),(-125,530,950),(1030,-250,275)),4,0,51⟩
/-- Rotation entry 114 in the panel certificates modulo 73. -/
noncomputable def e73x114 : Entry := ⟨((-250,-275,1030),(-530,950,125),(-925,-470,-350)),4,0,65⟩
/-- Rotation entry 115 in the panel certificates modulo 73. -/
noncomputable def e73x115 : Entry := ⟨((850,-595,350),(595,350,-850),(-350,-850,-595)),4,0,71⟩
/-- Rotation entry 116 in the panel certificates modulo 73. -/
noncomputable def e73x116 : Entry := ⟨((0,-1095,0),(228,0,-1071),(1071,0,228)),0,2,3⟩
/-- Rotation entry 117 in the panel certificates modulo 73. -/
noncomputable def e73x117 : Entry := ⟨((744,135,792),(-180,1080,-15),(783,120,-756)),0,2,16⟩
/-- Rotation entry 118 in the panel certificates modulo 73. -/
noncomputable def e73x118 : Entry := ⟨((-540,-420,855),(-663,-540,-684),(684,-855,12)),0,2,35⟩
/-- Rotation entry 119 in the panel certificates modulo 73. -/
noncomputable def e73x119 : Entry := ⟨((-153,-1080,96),(-960,180,495),(-504,-15,-972)),0,2,45⟩
/-- Rotation entry 120 in the panel certificates modulo 73. -/
noncomputable def e73x120 : Entry := ⟨((792,-660,-369),(-720,-495,-660),(231,720,-792)),0,2,51⟩
/-- Rotation entry 121 in the panel certificates modulo 73. -/
noncomputable def e73x121 : Entry := ⟨((96,-1080,153),(-495,-180,-960),(972,15,-504)),0,2,52⟩
/-- Rotation entry 122 in the panel certificates modulo 73. -/
noncomputable def e73x122 : Entry := ⟨((876,0,-657),(-495,-720,-660),(432,-825,576)),0,2,63⟩
/-- Rotation entry 123 in the panel certificates modulo 73. -/
noncomputable def e73x123 : Entry := ⟨((36,-945,-552),(-177,540,-936),(-1080,-120,135)),0,2,71⟩
/-- Rotation entry 124 in the panel certificates modulo 73. -/
noncomputable def e73x124 : Entry := ⟨((576,657,660),(825,0,-720),(432,-876,495)),0,4,3⟩
/-- Rotation entry 125 in the panel certificates modulo 73. -/
noncomputable def e73x125 : Entry := ⟨((972,-96,-495),(15,1080,-180),(504,153,960)),0,4,11⟩
/-- Rotation entry 126 in the panel certificates modulo 73. -/
noncomputable def e73x126 : Entry := ⟨((849,-432,540),(540,-120,-945),(432,999,120)),0,4,19⟩
/-- Rotation entry 127 in the panel certificates modulo 73. -/
noncomputable def e73x127 : Entry := ⟨((945,-360,420),(-228,504,945),(-504,-903,360)),0,4,35⟩
/-- Rotation entry 128 in the panel certificates modulo 73. -/
noncomputable def e73x128 : Entry := ⟨((441,-288,960),(288,1041,180),(960,-180,-495)),0,4,45⟩
/-- Rotation entry 129 in the panel certificates modulo 73. -/
noncomputable def e73x129 : Entry := ⟨((153,96,1080),(-960,-495,180),(504,-972,15)),0,4,49⟩
/-- Rotation entry 130 in the panel certificates modulo 73. -/
noncomputable def e73x130 : Entry := ⟨((-36,-252,1065),(-660,855,180),(873,636,180)),0,4,52⟩
/-- Rotation entry 131 in the panel certificates modulo 73. -/
noncomputable def e73x131 : Entry := ⟨((660,-180,855),(828,471,-540),(279,-972,-420)),0,4,54⟩
/-- Rotation entry 132 in the panel certificates modulo 73. -/
noncomputable def e73x132 : Entry := ⟨((471,-828,-540),(972,279,420),(-180,-660,855)),0,4,63⟩
/-- Rotation entry 133 in the panel certificates modulo 73. -/
noncomputable def e73x133 : Entry := ⟨((838,250,659),(-685,530,670),(-166,-925,562)),2,2,44⟩
/-- Rotation entry 134 in the panel certificates modulo 73. -/
noncomputable def e73x134 : Entry := ⟨((547,-946,-70),(-770,-490,605),(-554,-253,-910)),4,4,16⟩
/-- Rotation entry 135 in the panel certificates modulo 73. -/
noncomputable def e73x135 : Entry := ⟨((-179,-1078,-70),(-350,125,-1030),(-1022,146,365)),4,4,40⟩
/-- Rotation entry 136 in the panel certificates modulo 73. -/
noncomputable def e73x136 : Entry := ⟨((1078,-154,-115),(29,778,-770),(190,755,770)),4,4,60⟩
/-- Rotation entry 137 in the panel certificates modulo 73. -/
noncomputable def e73x137 : Entry := ⟨((876,0,-657),(0,1095,0),(-657,0,-876)),0,2,0⟩
/-- Rotation entry 138 in the panel certificates modulo 73. -/
noncomputable def e73x138 : Entry := ⟨((876,657,0),(0,0,1095),(657,-876,0)),0,4,0⟩
/-- Rotation entry 139 in the panel certificates modulo 73. -/
noncomputable def e73x139 : Entry := ⟨((720,0,825),(-825,0,720),(0,1095,0)),0,0,3⟩
/-- Rotation entry 140 in the panel certificates modulo 73. -/
noncomputable def e73x140 : Entry := ⟨((855,420,-540),(420,360,945),(540,-945,120)),0,0,20⟩
/-- Rotation entry 141 in the panel certificates modulo 73. -/
noncomputable def e73x141 : Entry := ⟨((120,-540,-945),(540,855,-420),(945,-420,360)),0,0,24⟩
/-- Rotation entry 142 in the panel certificates modulo 73. -/
noncomputable def e73x142 : Entry := ⟨((420,-540,-855),(-945,120,-540),(360,945,-420)),0,0,33⟩
/-- Rotation entry 143 in the panel certificates modulo 73. -/
noncomputable def e73x143 : Entry := ⟨((945,360,-420),(-120,945,540),(540,-420,855)),0,0,34⟩
/-- Rotation entry 144 in the panel certificates modulo 73. -/
noncomputable def e73x144 : Entry := ⟨((420,-360,945),(-540,-945,-120),(855,-420,-540)),0,0,39⟩
/-- Rotation entry 145 in the panel certificates modulo 73. -/
noncomputable def e73x145 : Entry := ⟨((-180,-660,-855),(-495,-720,660),(960,-495,180)),0,0,44⟩
/-- Rotation entry 146 in the panel certificates modulo 73. -/
noncomputable def e73x146 : Entry := ⟨((960,-180,-495),(-180,855,-660),(-495,-660,-720)),0,0,45⟩
/-- Rotation entry 147 in the panel certificates modulo 73. -/
noncomputable def e73x147 : Entry := ⟨((660,-855,180),(720,660,495),(-495,-180,960)),0,0,46⟩
/-- Rotation entry 148 in the panel certificates modulo 73. -/
noncomputable def e73x148 : Entry := ⟨((495,-660,-720),(180,855,-660),(-960,-180,-495)),0,0,48⟩
/-- Rotation entry 149 in the panel certificates modulo 73. -/
noncomputable def e73x149 : Entry := ⟨((960,495,-180),(-495,720,-660),(180,-660,-855)),0,0,49⟩
/-- Rotation entry 150 in the panel certificates modulo 73. -/
noncomputable def e73x150 : Entry := ⟨((-660,-855,-180),(-495,180,960),(720,-660,495)),0,0,53⟩
/-- Rotation entry 151 in the panel certificates modulo 73. -/
noncomputable def e73x151 : Entry := ⟨((-495,-720,-660),(180,660,-855),(960,-495,-180)),0,0,63⟩
/-- Rotation entry 152 in the panel certificates modulo 73. -/
noncomputable def e73x152 : Entry := ⟨((-135,-1080,-120),(120,-135,1080),(1080,-120,-135)),0,0,67⟩
/-- Rotation entry 153 in the panel certificates modulo 73. -/
noncomputable def e73x153 : Entry := ⟨((135,-1080,-120),(-120,-135,1080),(-1080,-120,-135)),0,0,70⟩
/-- Rotation entry 154 in the panel certificates modulo 73. -/
noncomputable def e73x154 : Entry := ⟨((135,-1080,120),(120,135,1080),(-1080,-120,135)),0,0,71⟩
/-- Rotation entry 155 in the panel certificates modulo 73. -/
noncomputable def e73x155 : Entry := ⟨((530,470,835),(-355,-790,670),(890,-595,-230)),2,0,16⟩
/-- Rotation entry 156 in the panel certificates modulo 73. -/
noncomputable def e73x156 : Entry := ⟨((1030,310,-205),(-70,755,790),(365,-730,730)),2,0,22⟩
/-- Rotation entry 157 in the panel certificates modulo 73. -/
noncomputable def e73x157 : Entry := ⟨((790,70,755),(205,1030,-310),(730,-365,-730)),2,0,23⟩
/-- Rotation entry 158 in the panel certificates modulo 73. -/
noncomputable def e73x158 : Entry := ⟨((-590,-845,-370),(-530,670,-685),(755,-190,-770)),2,0,52⟩
/-- Rotation entry 159 in the panel certificates modulo 73. -/
noncomputable def e73x159 : Entry := ⟨((190,-755,770),(-670,530,685),(-845,-590,-370)),2,0,55⟩
/-- Rotation entry 160 in the panel certificates modulo 73. -/
noncomputable def e73x160 : Entry := ⟨((595,230,890),(-790,670,355),(-470,-835,530)),4,0,5⟩
/-- Rotation entry 161 in the panel certificates modulo 73. -/
noncomputable def e73x161 : Entry := ⟨((845,250,-650),(-250,-845,-650),(650,-650,595)),4,0,11⟩
/-- Rotation entry 162 in the panel certificates modulo 73. -/
noncomputable def e73x162 : Entry := ⟨((-115,-770,-770),(-770,605,-490),(770,490,-605)),4,0,16⟩
/-- Rotation entry 163 in the panel certificates modulo 73. -/
noncomputable def e73x163 : Entry := ⟨((205,-370,1010),(-110,-1030,-355),(1070,-35,-230)),4,0,19⟩
/-- Rotation entry 164 in the panel certificates modulo 73. -/
noncomputable def e73x164 : Entry := ⟨((890,-530,355),(-595,-470,790),(230,835,670)),4,0,28⟩
/-- Rotation entry 165 in the panel certificates modulo 73. -/
noncomputable def e73x165 : Entry := ⟨((70,-910,605),(-1085,-130,-70),(130,-595,-910)),4,0,50⟩
/-- Rotation entry 166 in the panel certificates modulo 73. -/
noncomputable def e73x166 : Entry := ⟨((470,-350,925),(-950,125,530),(-275,-1030,-250)),4,0,55⟩
/-- Rotation entry 167 in the panel certificates modulo 73. -/
noncomputable def e73x167 : Entry := ⟨((530,-950,-125),(-925,-470,-350),(-250,-275,1030)),4,0,65⟩
/-- Rotation entry 168 in the panel certificates modulo 73. -/
noncomputable def e73x168 : Entry := ⟨((1065,-180,180),(252,636,-855),(36,873,660)),0,1,14⟩
/-- Rotation entry 169 in the panel certificates modulo 73. -/
noncomputable def e73x169 : Entry := ⟨((-540,-420,855),(828,279,660),(471,-972,-180)),0,1,35⟩
/-- Rotation entry 170 in the panel certificates modulo 73. -/
noncomputable def e73x170 : Entry := ⟨((849,432,540),(-540,-120,945),(432,-999,120)),0,1,40⟩
/-- Rotation entry 171 in the panel certificates modulo 73. -/
noncomputable def e73x171 : Entry := ⟨((828,-471,-540),(-660,-180,-855),(279,972,-420)),0,1,50⟩
/-- Rotation entry 172 in the panel certificates modulo 73. -/
noncomputable def e73x172 : Entry := ⟨((828,-471,540),(279,972,420),(660,180,-855)),0,1,51⟩
/-- Rotation entry 173 in the panel certificates modulo 73. -/
noncomputable def e73x173 : Entry := ⟨((-495,-960,180),(-96,-153,-1080),(972,-504,-15)),0,1,54⟩
/-- Rotation entry 174 in the panel certificates modulo 73. -/
noncomputable def e73x174 : Entry := ⟨((-369,-792,660),(792,231,720),(660,-720,-495)),0,1,60⟩
/-- Rotation entry 175 in the panel certificates modulo 73. -/
noncomputable def e73x175 : Entry := ⟨((960,180,-495),(-441,-288,-960),(288,-1041,180)),0,1,65⟩
/-- Rotation entry 176 in the panel certificates modulo 73. -/
noncomputable def e73x176 : Entry := ⟨((-194,-317,-1030),(790,670,-355),(733,-806,110)),2,1,11⟩
/-- Rotation entry 177 in the panel certificates modulo 73. -/
noncomputable def e73x177 : Entry := ⟨((-355,-890,-530),(-1034,338,125),(-62,-541,950)),4,1,22⟩
/-- Rotation entry 178 in the panel certificates modulo 73. -/
noncomputable def e73x178 : Entry := ⟨((250,-925,530),(-838,166,685),(-659,-562,-670)),4,1,23⟩
/-- Rotation entry 179 in the panel certificates modulo 73. -/
noncomputable def e73x179 : Entry := ⟨((-540,-945,-120),(-420,360,-945),(-855,420,540)),0,0,39⟩
/-- Rotation entry 180 in the panel certificates modulo 73. -/
noncomputable def e73x180 : Entry := ⟨((-495,-660,-720),(-180,855,-660),(960,-180,-495)),0,0,45⟩
/-- Rotation entry 181 in the panel certificates modulo 73. -/
noncomputable def e73x181 : Entry := ⟨((660,-855,-180),(495,180,960),(720,660,-495)),0,0,52⟩
/-- Rotation entry 182 in the panel certificates modulo 73. -/
noncomputable def e73x182 : Entry := ⟨((-130,-595,910),(1085,-130,70),(-70,-910,-605)),2,0,54⟩
/-- Rotation entry 183 in the panel certificates modulo 73. -/
noncomputable def e73x183 : Entry := ⟨((-180,-15,1080),(-744,-792,-135),(783,-756,120)),0,1,16⟩
/-- Rotation entry 184 in the panel certificates modulo 73. -/
noncomputable def e73x184 : Entry := ⟨((972,-279,420),(-180,660,855),(471,828,-540)),0,1,49⟩
/-- Rotation entry 185 in the panel certificates modulo 73. -/
noncomputable def e73x185 : Entry := ⟨((15,-1080,-180),(-792,-135,744),(-756,120,-783)),0,2,5⟩
/-- Rotation entry 186 in the panel certificates modulo 73. -/
noncomputable def e73x186 : Entry := ⟨((540,420,-855),(-663,-540,-684),(684,-855,12)),0,2,35⟩
/-- Rotation entry 187 in the panel certificates modulo 73. -/
noncomputable def e73x187 : Entry := ⟨((-432,-825,-576),(-495,720,-660),(876,0,-657)),0,2,49⟩
/-- Rotation entry 188 in the panel certificates modulo 73. -/
noncomputable def e73x188 : Entry := ⟨((-36,-1065,252),(-660,-180,-855),(-873,180,636)),0,2,50⟩
/-- Rotation entry 189 in the panel certificates modulo 73. -/
noncomputable def e73x189 : Entry := ⟨((657,0,876),(-660,720,495),(-576,-825,432)),0,2,60⟩
/-- Rotation entry 190 in the panel certificates modulo 73. -/
noncomputable def e73x190 : Entry := ⟨((70,-365,-1030),(179,1022,-350),(1078,-146,125)),2,1,3⟩
/-- Rotation entry 191 in the panel certificates modulo 73. -/
noncomputable def e73x191 : Entry := ⟨((-365,-730,-730),(-730,730,-365),(-730,-365,730)),4,0,0⟩
/-- Rotation entry 192 in the panel certificates modulo 73. -/
noncomputable def e73x192 : Entry := ⟨((15,-180,-1080),(1080,180,-15),(180,-1065,180)),0,0,7⟩
/-- Rotation entry 193 in the panel certificates modulo 73. -/
noncomputable def e73x193 : Entry := ⟨((-15,-180,-1080),(-1080,180,-15),(-180,-1065,180)),0,0,10⟩
/-- Rotation entry 194 in the panel certificates modulo 73. -/
noncomputable def e73x194 : Entry := ⟨((-120,-540,-945),(-540,855,-420),(945,420,-360)),0,0,29⟩
/-- Rotation entry 195 in the panel certificates modulo 73. -/
noncomputable def e73x195 : Entry := ⟨((540,-945,-120),(-420,-360,945),(855,420,540)),0,0,42⟩
/-- Rotation entry 196 in the panel certificates modulo 73. -/
noncomputable def e73x196 : Entry := ⟨((825,0,-720),(-576,657,-660),(432,876,495)),0,1,3⟩
/-- Rotation entry 197 in the panel certificates modulo 73. -/
noncomputable def e73x197 : Entry := ⟨((540,420,-855),(828,279,660),(471,-972,-180)),0,1,35⟩
/-- Rotation entry 198 in the panel certificates modulo 73. -/
noncomputable def e73x198 : Entry := ⟨((-790,-730,205),(-755,730,-310),(70,-365,-1030)),2,0,3⟩
/-- Rotation entry 199 in the panel certificates modulo 73. -/
noncomputable def e73x199 : Entry := ⟨((660,-873,-36),(855,636,252),(-180,-180,1065)),0,6,5⟩
/-- Rotation entry 200 in the panel certificates modulo 73. -/
noncomputable def e73x200 : Entry := ⟨((-120,-945,-540),(-1080,36,177),(135,-552,936)),0,6,35⟩
/-- Rotation entry 201 in the panel certificates modulo 73. -/
noncomputable def e73x201 : Entry := ⟨((720,-231,-792),(-660,-792,-369),(495,-720,660)),0,6,49⟩
/-- Rotation entry 202 in the panel certificates modulo 73. -/
noncomputable def e73x202 : Entry := ⟨((0,-876,-657),(-825,432,-576),(720,495,-660)),0,6,50⟩
/-- Rotation entry 203 in the panel certificates modulo 73. -/
noncomputable def e73x203 : Entry := ⟨((495,-960,180),(960,441,-288),(180,288,1041)),0,6,51⟩
/-- Rotation entry 204 in the panel certificates modulo 73. -/
noncomputable def e73x204 : Entry := ⟨((15,-972,-504),(-180,495,-960),(1080,96,-153)),0,6,60⟩
/-- Rotation entry 205 in the panel certificates modulo 73. -/
noncomputable def e73x205 : Entry := ⟨((-180,-855,-660),(-1065,252,-36),(180,636,-873)),0,6,65⟩
/-- Rotation entry 206 in the panel certificates modulo 73. -/
noncomputable def e73x206 : Entry := ⟨((-855,-660,-180),(-660,720,495),(180,-495,960)),0,0,60⟩
/-- Rotation entry 207 in the panel certificates modulo 73. -/
noncomputable def e73x207 : Entry := ⟨((-730,-365,730),(-146,1022,365),(803,-146,730)),4,1,0⟩
/-- Rotation entry 208 in the panel certificates modulo 73. -/
noncomputable def e73x208 : Entry := ⟨((650,650,595),(-845,250,650),(250,-845,650)),2,0,5⟩
/-- Rotation entry 209 in the panel certificates modulo 73. -/
noncomputable def e73x209 : Entry := ⟨((252,-636,-855),(-36,873,-660),(-1065,-180,-180)),0,4,16⟩
/-- Rotation entry 210 in the panel certificates modulo 73. -/
noncomputable def e73x210 : Entry := ⟨((495,-960,180),(96,-153,-1080),(-972,-504,-15)),0,4,51⟩
/-- Rotation entry 211 in the panel certificates modulo 73. -/
noncomputable def e73x211 : Entry := ⟨((-355,-790,670),(530,470,835),(-890,595,230)),2,0,16⟩
/-- Rotation entry 212 in the panel certificates modulo 73. -/
noncomputable def e73x212 : Entry := ⟨((-660,-657,576),(-720,0,-825),(-495,876,432)),0,6,3⟩
/-- Rotation entry 213 in the panel certificates modulo 73. -/
noncomputable def e73x213 : Entry := ⟨((420,-945,360),(360,504,903),(-945,-228,504)),0,6,19⟩
/-- Rotation entry 214 in the panel certificates modulo 73. -/
noncomputable def e73x214 : Entry := ⟨((855,-540,420),(-180,471,972),(660,828,-279)),0,6,40⟩
/-- Rotation entry 215 in the panel certificates modulo 73. -/
noncomputable def e73x215 : Entry := ⟨((420,-540,-855),(-360,-945,420),(945,-120,540)),0,0,33⟩
/-- Rotation entry 216 in the panel certificates modulo 73. -/
noncomputable def e73x216 : Entry := ⟨((540,-420,-855),(-471,-972,180),(828,-279,660)),0,4,28⟩
/-- Rotation entry 217 in the panel certificates modulo 73. -/
noncomputable def e73x217 : Entry := ⟨((180,-1080,15),(960,153,-504),(495,96,972)),0,6,16⟩
/-- Rotation entry 218 in the panel certificates modulo 73. -/
noncomputable def e73x218 : Entry := ⟨((420,-1008,-81),(360,231,-1008),(-945,-360,-420)),0,6,28⟩
/-- Rotation entry 219 in the panel certificates modulo 73. -/
noncomputable def e73x219 : Entry := ⟨((-180,-1041,288),(-960,288,441),(-495,-180,-960)),0,6,52⟩
/-- Rotation entry 220 in the panel certificates modulo 73. -/
noncomputable def e73x220 : Entry := ⟨((180,-1080,15),(1065,180,180),(180,15,-1080)),0,0,16⟩
/-- Rotation entry 221 in the panel certificates modulo 73. -/
noncomputable def e73x221 : Entry := ⟨((-360,-945,420),(420,-540,-855),(-945,120,-540)),0,0,33⟩
/-- Rotation entry 222 in the panel certificates modulo 73. -/
noncomputable def e73x222 : Entry := ⟨((-595,-850,-350),(-850,350,595),(350,-595,850)),2,0,73⟩
/-- Rotation entry 223 in the panel certificates modulo 73. -/
noncomputable def e73x223 : Entry := ⟨((-925,-530,250),(-470,950,275),(350,-125,1030)),4,0,40⟩
/-- Rotation entry 224 in the panel certificates modulo 73. -/
noncomputable def e73x224 : Entry := ⟨((530,-755,-590),(-685,-770,370),(670,-190,845)),4,0,73⟩
/-- Rotation entry 225 in the panel certificates modulo 73. -/
noncomputable def e73x225 : Entry := ⟨((-120,-756,783),(-1080,-15,-180),(135,-792,-744)),0,6,11⟩
/-- Rotation entry 226 in the panel certificates modulo 73. -/
noncomputable def e73x226 : Entry := ⟨((720,231,792),(660,-792,-369),(-495,-720,660)),0,6,44⟩
/-- Rotation entry 227 in the panel certificates modulo 73. -/
noncomputable def e73x227 : Entry := ⟨((495,-720,660),(876,0,-657),(-432,-825,-576)),0,2,49⟩
/-- Rotation entry 228 in the panel certificates modulo 73. -/
noncomputable def e73x228 : Entry := ⟨((0,-825,720),(1095,0,0),(0,720,825)),0,0,18⟩
/-- Rotation entry 229 in the panel certificates modulo 73. -/
noncomputable def e73x229 : Entry := ⟨((595,-350,-850),(-350,850,-595),(-850,-595,-350)),2,0,67⟩
/-- Rotation entry 230 in the panel certificates modulo 73. -/
noncomputable def e73x230 : Entry := ⟨((-825,0,720),(-720,0,-825),(0,-1095,0)),0,0,3⟩
/-- Rotation entry 231 in the panel certificates modulo 73. -/
noncomputable def e73x231 : Entry := ⟨((-945,-360,-420),(540,-420,-855),(120,-945,540)),0,0,28⟩
/-- Rotation entry 232 in the panel certificates modulo 73. -/
noncomputable def e73x232 : Entry := ⟨((-605,-770,-490),(-490,770,-605),(-770,115,770)),2,0,8⟩
/-- Rotation entry 233 in the panel certificates modulo 73. -/
noncomputable def e73x233 : Entry := ⟨((595,-890,230),(790,355,-670),(-470,-530,-835)),2,0,9⟩
/-- Rotation entry 234 in the panel certificates modulo 73. -/
noncomputable def e73x234 : Entry := ⟨((-730,-730,-365),(-310,-205,1030),(755,-790,70)),2,0,34⟩
/-- Rotation entry 235 in the panel certificates modulo 73. -/
noncomputable def e73x235 : Entry := ⟨((350,-850,595),(595,-350,-850),(850,595,350)),2,0,67⟩
/-- Rotation entry 236 in the panel certificates modulo 73. -/
noncomputable def e73x236 : Entry := ⟨((180,-960,495),(855,-180,-660),(660,495,720)),0,0,59⟩
/-- Rotation entry 237 in the panel certificates modulo 73. -/
noncomputable def e73x237 : Entry := ⟨((1080,-120,135),(135,1080,-120),(-120,135,1080)),0,0,74⟩
/-- Rotation entry 238 in the panel certificates modulo 73. -/
noncomputable def e73x238 : Entry := ⟨((190,-845,-670),(-755,-590,530),(770,-370,685)),2,0,72⟩
/-- Rotation entry 239 in the panel certificates modulo 73. -/
noncomputable def e73x239 : Entry := ⟨((1080,180,15),(96,-495,-972),(153,-960,504)),0,2,8⟩
/-- Rotation entry 240 in the panel certificates modulo 73. -/
noncomputable def e73x240 : Entry := ⟨((-288,-180,1041),(441,960,288),(-960,495,-180)),0,2,44⟩
/-- Rotation entry 241 in the panel certificates modulo 73. -/
noncomputable def e73x241 : Entry := ⟨((660,-36,873),(-855,-252,636),(180,-1065,-180)),0,6,8⟩
/-- Rotation entry 242 in the panel certificates modulo 73. -/
noncomputable def e73x242 : Entry := ⟨((720,-792,231),(495,660,720),(660,369,-792)),0,6,45⟩
/-- Rotation entry 243 in the panel certificates modulo 73. -/
noncomputable def e73x243 : Entry := ⟨((495,-960,-180),(972,504,-15),(96,-153,1080)),0,4,50⟩
/-- Rotation entry 244 in the panel certificates modulo 73. -/
noncomputable def e73x244 : Entry := ⟨((-120,-540,-945),(-540,855,-420),(-945,-420,360)),0,0,29⟩
/-- Rotation entry 245 in the panel certificates modulo 73. -/
noncomputable def e73x245 : Entry := ⟨((-730,-730,-365),(205,310,-1030),(790,-755,-70)),2,0,33⟩
/-- Rotation entry 246 in the panel certificates modulo 73. -/
noncomputable def e73x246 : Entry := ⟨((355,-890,530),(-790,-595,-470),(-670,230,835)),2,0,41⟩
/-- Rotation entry 247 in the panel certificates modulo 73. -/
noncomputable def e73x247 : Entry := ⟨((177,-1080,36),(936,135,-552),(540,120,945)),0,2,22⟩
/-- Rotation entry 248 in the panel certificates modulo 73. -/
noncomputable def e73x248 : Entry := ⟨((855,-540,-420),(12,684,-855),(-684,-663,-540)),0,4,22⟩
/-- Rotation entry 249 in the panel certificates modulo 73. -/
noncomputable def e73x249 : Entry := ⟨((-420,-945,360),(-360,504,903),(945,-228,504)),0,6,22⟩
/-- Rotation entry 250 in the panel certificates modulo 73. -/
noncomputable def e73x250 : Entry := ⟨((674,-418,-755),(-365,730,-730),(782,701,310)),2,1,22⟩
/-- Rotation entry 251 in the panel certificates modulo 73. -/
noncomputable def e73x251 : Entry := ⟨((-730,365,730),(-730,-730,-365),(365,-730,730)),2,0,0⟩
/-- Rotation entry 252 in the panel certificates modulo 73. -/
noncomputable def e73x252 : Entry := ⟨((0,0,1095),(876,657,0),(-657,876,0)),0,4,0⟩
/-- Rotation entry 253 in the panel certificates modulo 73. -/
noncomputable def e73x253 : Entry := ⟨((0,-657,876),(0,-876,-657),(-1095,0,0)),0,6,0⟩
/-- Rotation entry 254 in the panel certificates modulo 73. -/
noncomputable def e73x254 : Entry := ⟨((180,-180,1065),(15,1080,180),(1080,15,-180)),0,0,12⟩
/-- Rotation entry 255 in the panel certificates modulo 73. -/
noncomputable def e73x255 : Entry := ⟨((-540,-120,945),(-855,540,-420),(420,945,360)),0,0,40⟩
/-- Rotation entry 256 in the panel certificates modulo 73. -/
noncomputable def e73x256 : Entry := ⟨((-495,-720,660),(-180,-660,-855),(-960,495,-180)),0,0,44⟩
/-- Rotation entry 257 in the panel certificates modulo 73. -/
noncomputable def e73x257 : Entry := ⟨((495,-720,660),(180,-660,-855),(960,495,-180)),0,0,49⟩
/-- Rotation entry 258 in the panel certificates modulo 73. -/
noncomputable def e73x258 : Entry := ⟨((660,-855,-180),(495,180,960),(-720,-660,495)),0,0,52⟩
/-- Rotation entry 259 in the panel certificates modulo 73. -/
noncomputable def e73x259 : Entry := ⟨((-845,-250,650),(-650,650,-595),(-250,-845,-650)),4,0,11⟩
/-- Rotation entry 260 in the panel certificates modulo 73. -/
noncomputable def e73x260 : Entry := ⟨((-495,-960,180),(-960,441,-288),(-180,288,1041)),0,6,54⟩
/-- Rotation entry 261 in the panel certificates modulo 73. -/
noncomputable def e73x261 : Entry := ⟨((-15,-756,-792),(1080,120,-135),(180,-783,744)),0,6,71⟩
/-- Rotation entry 262 in the panel certificates modulo 73. -/
noncomputable def e73x262 : Entry := ⟨((-825,0,720),(720,0,825),(0,-1095,0)),0,0,3⟩
/-- Rotation entry 263 in the panel certificates modulo 73. -/
noncomputable def e73x263 : Entry := ⟨((495,180,960),(660,-855,-180),(-720,-660,495)),0,0,52⟩
/-- Rotation entry 264 in the panel certificates modulo 73. -/
noncomputable def e73x264 : Entry := ⟨((890,-355,-530),(-230,670,-835),(-595,-790,-470)),2,0,24⟩
/-- Rotation entry 265 in the panel certificates modulo 73. -/
noncomputable def e73x265 : Entry := ⟨((-35,-1070,230),(-370,-205,-1010),(1030,-110,-355)),2,0,31⟩
/-- Rotation entry 266 in the panel certificates modulo 73. -/
noncomputable def e73x266 : Entry := ⟨((-845,-670,-190),(-590,530,755),(370,-685,770)),4,0,72⟩
/-- Rotation entry 267 in the panel certificates modulo 73. -/
noncomputable def e73x267 : Entry := ⟨((36,-1065,-252),(873,180,-636),(-660,180,-855)),0,2,54⟩
/-- Rotation entry 268 in the panel certificates modulo 73. -/
noncomputable def e73x268 : Entry := ⟨((-540,-855,420),(663,-684,-540),(684,-12,855)),0,4,24⟩
/-- Rotation entry 269 in the panel certificates modulo 73. -/
noncomputable def e73x269 : Entry := ⟨((999,-432,-120),(120,540,-945),(-432,-849,-540)),0,4,31⟩
/-- Rotation entry 270 in the panel certificates modulo 73. -/
noncomputable def e73x270 : Entry := ⟨((-360,-1008,-231),(-945,420,-360),(420,81,-1008)),0,6,24⟩
/-- Rotation entry 271 in the panel certificates modulo 73. -/
noncomputable def e73x271 : Entry := ⟨((180,-960,-495),(855,-180,660),(-660,-495,720)),0,0,56⟩
/-- Rotation entry 272 in the panel certificates modulo 73. -/
noncomputable def e73x272 : Entry := ⟨((-670,355,790),(-835,-530,-470),(230,-890,595)),4,0,9⟩
/-- Rotation entry 273 in the panel certificates modulo 73. -/
noncomputable def e73x273 : Entry := ⟨((360,504,903),(945,228,-504),(420,-945,360)),0,6,19⟩
/-- Rotation entry 274 in the panel certificates modulo 73. -/
noncomputable def e73x274 : Entry := ⟨((-120,-540,945),(1080,-177,36),(135,936,552)),0,6,31⟩
/-- Rotation entry 275 in the panel certificates modulo 73. -/
noncomputable def e73x275 : Entry := ⟨((-540,120,945),(-420,945,-360),(855,540,420)),0,0,19⟩
/-- Rotation entry 276 in the panel certificates modulo 73. -/
noncomputable def e73x276 : Entry := ⟨((945,-360,-420),(-540,-420,-855),(-120,-945,540)),0,0,25⟩
/-- Rotation entry 277 in the panel certificates modulo 73. -/
noncomputable def e73x277 : Entry := ⟨((360,-945,420),(-420,-540,-855),(945,120,-540)),0,0,36⟩
/-- Rotation entry 278 in the panel certificates modulo 73. -/
noncomputable def e73x278 : Entry := ⟨((-660,-720,495),(180,495,960),(-855,660,-180)),0,0,55⟩
/-- Rotation entry 279 in the panel certificates modulo 73. -/
noncomputable def e73x279 : Entry := ⟨((355,-1030,110),(230,-35,-1070),(-1010,-370,-205)),4,0,27⟩
/-- Rotation entry 280 in the panel certificates modulo 73. -/
noncomputable def e73x280 : Entry := ⟨((-495,-972,96),(-960,504,153),(-180,-15,-1080)),0,6,15⟩
/-- Rotation entry 281 in the panel certificates modulo 73. -/
noncomputable def e73x281 : Entry := ⟨((365,-730,730),(-1022,-365,146),(-146,730,803)),2,3,0⟩
/-- Rotation entry 282 in the panel certificates modulo 73. -/
noncomputable def e73x282 : Entry := ⟨((470,-835,-530),(595,-230,890),(-790,-670,355)),2,0,11⟩
/-- Rotation entry 283 in the panel certificates modulo 73. -/
noncomputable def e73x283 : Entry := ⟨((595,-650,650),(-650,250,845),(-650,-845,-250)),2,0,15⟩
/-- Rotation entry 284 in the panel certificates modulo 73. -/
noncomputable def e73x284 : Entry := ⟨((-275,-950,470),(250,-530,-925),(1030,-125,350)),2,0,27⟩
/-- Rotation entry 285 in the panel certificates modulo 73. -/
noncomputable def e73x285 : Entry := ⟨((945,-420,360),(228,945,504),(-504,-360,903)),0,2,24⟩
/-- Rotation entry 286 in the panel certificates modulo 73. -/
noncomputable def e73x286 : Entry := ⟨((-471,-540,-828),(-972,420,279),(-180,-855,660)),0,2,48⟩
/-- Rotation entry 287 in the panel certificates modulo 73. -/
noncomputable def e73x287 : Entry := ⟨((-720,-792,231),(-495,660,720),(-660,369,-792)),0,6,48⟩
/-- Rotation entry 288 in the panel certificates modulo 73. -/
noncomputable def e73x288 : Entry := ⟨((0,-1095,0),(657,0,876),(-876,0,657)),0,2,0⟩
/-- Rotation entry 289 in the panel certificates modulo 73. -/
noncomputable def e73x289 : Entry := ⟨((803,-730,146),(146,365,1022),(-730,-730,365)),1,3,0⟩
/-- Rotation entry 290 in the panel certificates modulo 73. -/
noncomputable def e73x290 : Entry := ⟨((-365,-730,730),(1022,-365,146),(146,730,803)),3,2,0⟩
/-- Rotation entry 291 in the panel certificates modulo 73. -/
noncomputable def e73x291 : Entry := ⟨((-15,-1080,180),(1080,15,180),(-180,180,1065)),0,0,11⟩
/-- Rotation entry 292 in the panel certificates modulo 73. -/
noncomputable def e73x292 : Entry := ⟨((-180,-1080,15),(-1065,180,180),(-180,15,-1080)),0,0,13⟩
/-- Rotation entry 293 in the panel certificates modulo 73. -/
noncomputable def e73x293 : Entry := ⟨((-1065,-180,-180),(180,15,-1080),(180,-1080,15)),0,0,16⟩
/-- Rotation entry 294 in the panel certificates modulo 73. -/
noncomputable def e73x294 : Entry := ⟨((-1095,0,0),(0,825,720),(0,-720,825)),0,0,17⟩
/-- Rotation entry 295 in the panel certificates modulo 73. -/
noncomputable def e73x295 : Entry := ⟨((-360,-945,-420),(945,-120,-540),(-420,540,-855)),0,0,27⟩
/-- Rotation entry 296 in the panel certificates modulo 73. -/
noncomputable def e73x296 : Entry := ⟨((-945,-420,-360),(540,-855,-420),(-120,-540,945)),0,0,31⟩
/-- Rotation entry 297 in the panel certificates modulo 73. -/
noncomputable def e73x297 : Entry := ⟨((-420,-945,-360),(855,-540,420),(-540,-120,945)),0,0,40⟩
/-- Rotation entry 298 in the panel certificates modulo 73. -/
noncomputable def e73x298 : Entry := ⟨((540,-120,945),(855,540,-420),(-420,945,360)),0,0,41⟩
/-- Rotation entry 299 in the panel certificates modulo 73. -/
noncomputable def e73x299 : Entry := ⟨((-960,-180,495),(180,855,660),(-495,660,-720)),0,0,65⟩
/-- Rotation entry 300 in the panel certificates modulo 73. -/
noncomputable def e73x300 : Entry := ⟨((-1080,-120,135),(-135,1080,-120),(120,135,1080)),0,0,71⟩
/-- Rotation entry 301 in the panel certificates modulo 73. -/
noncomputable def e73x301 : Entry := ⟨((-470,-835,-530),(-595,-230,890),(790,-670,355)),3,0,6⟩
/-- Rotation entry 302 in the panel certificates modulo 73. -/
noncomputable def e73x302 : Entry := ⟨((-595,-890,230),(-790,355,-670),(470,-530,-835)),3,0,8⟩
/-- Rotation entry 303 in the panel certificates modulo 73. -/
noncomputable def e73x303 : Entry := ⟨((605,-770,-490),(490,770,-605),(770,115,770)),3,0,9⟩
/-- Rotation entry 304 in the panel certificates modulo 73. -/
noncomputable def e73x304 : Entry := ⟨((-595,-650,650),(650,250,845),(650,-845,-250)),3,0,14⟩
/-- Rotation entry 305 in the panel certificates modulo 73. -/
noncomputable def e73x305 : Entry := ⟨((-115,-770,770),(770,-605,-490),(770,490,605)),3,0,15⟩
/-- Rotation entry 306 in the panel certificates modulo 73. -/
noncomputable def e73x306 : Entry := ⟨((-925,-530,-250),(350,-125,-1030),(470,-950,275)),3,0,22⟩
/-- Rotation entry 307 in the panel certificates modulo 73. -/
noncomputable def e73x307 : Entry := ⟨((-755,-70,790),(730,365,730),(310,-1030,205)),3,0,24⟩
/-- Rotation entry 308 in the panel certificates modulo 73. -/
noncomputable def e73x308 : Entry := ⟨((275,-950,470),(-250,-530,-925),(-1030,-125,350)),3,0,26⟩
/-- Rotation entry 309 in the panel certificates modulo 73. -/
noncomputable def e73x309 : Entry := ⟨((-755,-790,70),(730,-730,-365),(-310,205,-1030)),3,0,35⟩
/-- Rotation entry 310 in the panel certificates modulo 73. -/
noncomputable def e73x310 : Entry := ⟨((35,-1070,230),(370,-205,-1010),(-1030,-110,-355)),3,0,38⟩
/-- Rotation entry 311 in the panel certificates modulo 73. -/
noncomputable def e73x311 : Entry := ⟨((130,-595,910),(-1085,-130,70),(70,-910,-605)),3,0,51⟩
/-- Rotation entry 312 in the panel certificates modulo 73. -/
noncomputable def e73x312 : Entry := ⟨((-130,70,1085),(910,605,70),(595,-910,130)),3,0,64⟩
/-- Rotation entry 313 in the panel certificates modulo 73. -/
noncomputable def e73x313 : Entry := ⟨((595,-850,-350),(850,350,595),(-350,-595,850)),3,0,72⟩
/-- Rotation entry 314 in the panel certificates modulo 73. -/
noncomputable def e73x314 : Entry := ⟨((-190,-845,-670),(755,-590,530),(-770,-370,685)),3,0,73⟩
/-- Rotation entry 315 in the panel certificates modulo 73. -/
noncomputable def e73x315 : Entry := ⟨((-945,-420,360),(-228,945,504),(504,-360,903)),0,3,29⟩
/-- Rotation entry 316 in the panel certificates modulo 73. -/
noncomputable def e73x316 : Entry := ⟨((540,-420,855),(663,-540,-684),(-684,-855,12)),0,3,34⟩
/-- Rotation entry 317 in the panel certificates modulo 73. -/
noncomputable def e73x317 : Entry := ⟨((471,-540,-828),(972,420,279),(180,-855,660)),0,3,45⟩
/-- Rotation entry 318 in the panel certificates modulo 73. -/
noncomputable def e73x318 : Entry := ⟨((153,-1080,96),(960,180,495),(504,-15,-972)),0,3,48⟩
/-- Rotation entry 319 in the panel certificates modulo 73. -/
noncomputable def e73x319 : Entry := ⟨((-36,-945,-552),(177,540,-936),(1080,-120,135)),0,3,74⟩
/-- Rotation entry 320 in the panel certificates modulo 73. -/
noncomputable def e73x320 : Entry := ⟨((360,-1008,-231),(945,420,-360),(-420,81,-1008)),0,6,29⟩
/-- Rotation entry 321 in the panel certificates modulo 73. -/
noncomputable def e73x321 : Entry := ⟨((120,-945,-540),(1080,36,177),(-135,-552,936)),0,6,34⟩
/-- Rotation entry 322 in the panel certificates modulo 73. -/
noncomputable def e73x322 : Entry := ⟨((845,-250,650),(650,650,-595),(250,-845,-650)),1,0,6⟩
/-- Rotation entry 323 in the panel certificates modulo 73. -/
noncomputable def e73x323 : Entry := ⟨((670,355,790),(835,-530,-470),(-230,-890,595)),1,0,8⟩
/-- Rotation entry 324 in the panel certificates modulo 73. -/
noncomputable def e73x324 : Entry := ⟨((-530,-470,835),(-890,595,-230),(355,790,670)),1,0,15⟩
/-- Rotation entry 325 in the panel certificates modulo 73. -/
noncomputable def e73x325 : Entry := ⟨((-125,-350,1030),(-530,925,250),(-950,-470,-275)),1,0,24⟩
/-- Rotation entry 326 in the panel certificates modulo 73. -/
noncomputable def e73x326 : Entry := ⟨((-355,-1030,110),(-230,-35,-1070),(1010,-370,-205)),1,0,26⟩
/-- Rotation entry 327 in the panel certificates modulo 73. -/
noncomputable def e73x327 : Entry := ⟨((370,-1010,205),(-35,-230,-1070),(1030,355,-110)),1,0,35⟩
/-- Rotation entry 328 in the panel certificates modulo 73. -/
noncomputable def e73x328 : Entry := ⟨((-685,-670,530),(-370,845,590),(770,-190,755)),1,0,45⟩
/-- Rotation entry 329 in the panel certificates modulo 73. -/
noncomputable def e73x329 : Entry := ⟨((350,-925,470),(125,530,950),(-1030,-250,275)),1,0,54⟩
/-- Rotation entry 330 in the panel certificates modulo 73. -/
noncomputable def e73x330 : Entry := ⟨((250,-275,1030),(530,950,125),(925,-470,-350)),1,0,64⟩
/-- Rotation entry 331 in the panel certificates modulo 73. -/
noncomputable def e73x331 : Entry := ⟨((-530,-755,-590),(685,-770,370),(-670,-190,845)),1,0,72⟩
/-- Rotation entry 332 in the panel certificates modulo 73. -/
noncomputable def e73x332 : Entry := ⟨((845,-670,-190),(590,530,755),(-370,-685,770)),1,0,73⟩
/-- Rotation entry 333 in the panel certificates modulo 73. -/
noncomputable def e73x333 : Entry := ⟨((-850,-595,350),(-595,350,-850),(350,-850,-595)),1,0,74⟩
/-- Rotation entry 334 in the panel certificates modulo 73. -/
noncomputable def e73x334 : Entry := ⟨((-660,-36,873),(855,-252,636),(-180,-1065,-180)),0,6,9⟩
/-- Rotation entry 335 in the panel certificates modulo 73. -/
noncomputable def e73x335 : Entry := ⟨((495,-972,96),(960,504,153),(180,-15,-1080)),0,6,14⟩
/-- Rotation entry 336 in the panel certificates modulo 73. -/
noncomputable def e73x336 : Entry := ⟨((120,-540,945),(-1080,-177,36),(-135,936,552)),0,6,38⟩
/-- Rotation entry 337 in the panel certificates modulo 73. -/
noncomputable def e73x337 : Entry := ⟨((-1080,180,15),(180,1065,180),(-15,-180,1080)),0,0,9⟩
/-- Rotation entry 338 in the panel certificates modulo 73. -/
noncomputable def e73x338 : Entry := ⟨((-1065,180,-180),(180,-15,-1080),(-180,-1080,-15)),0,0,14⟩
/-- Rotation entry 339 in the panel certificates modulo 73. -/
noncomputable def e73x339 : Entry := ⟨((-945,-120,-540),(360,-945,-420),(-420,-540,855)),0,0,26⟩
/-- Rotation entry 340 in the panel certificates modulo 73. -/
noncomputable def e73x340 : Entry := ⟨((-945,-360,-420),(-120,945,-540),(-540,420,855)),0,0,28⟩
/-- Rotation entry 341 in the panel certificates modulo 73. -/
noncomputable def e73x341 : Entry := ⟨((-945,120,-540),(420,-540,-855),(-360,-945,420)),0,0,33⟩
/-- Rotation entry 342 in the panel certificates modulo 73. -/
noncomputable def e73x342 : Entry := ⟨((-470,-350,925),(950,125,530),(275,-1030,-250)),1,0,62⟩
/-- Rotation entry 343 in the panel certificates modulo 73. -/
noncomputable def e73x343 : Entry := ⟨((-360,504,903),(-945,228,-504),(-420,-945,360)),0,6,22⟩
/-- Rotation entry 344 in the panel certificates modulo 73. -/
noncomputable def e73x344 : Entry := ⟨((146,-1022,365),(-730,-365,-730),(803,-146,-730)),3,1,0⟩
/-- Rotation entry 345 in the panel certificates modulo 73. -/
noncomputable def e73x345 : Entry := ⟨((-1080,-180,-15),(-15,180,-1080),(-180,1065,180)),0,0,8⟩
/-- Rotation entry 346 in the panel certificates modulo 73. -/
noncomputable def e73x346 : Entry := ⟨((-180,-960,-495),(-660,495,-720),(855,180,-660)),0,0,61⟩
/-- Rotation entry 347 in the panel certificates modulo 73. -/
noncomputable def e73x347 : Entry := ⟨((925,-530,250),(470,950,275),(-350,-125,1030)),1,0,41⟩
/-- Rotation entry 348 in the panel certificates modulo 73. -/
noncomputable def e73x348 : Entry := ⟨((790,-670,355),(470,835,530),(-595,-230,890)),3,0,6⟩
/-- Rotation entry 349 in the panel certificates modulo 73. -/
noncomputable def e73x349 : Entry := ⟨((-890,-355,-530),(230,670,-835),(595,-790,-470)),3,0,29⟩
/-- Rotation entry 350 in the panel certificates modulo 73. -/
noncomputable def e73x350 : Entry := ⟨((-1070,35,-230),(205,-370,-1010),(-110,-1030,355)),3,0,41⟩
/-- Rotation entry 351 in the panel certificates modulo 73. -/
noncomputable def e73x351 : Entry := ⟨((-1030,-35,-370),(355,230,-1010),(110,-1070,-205)),3,0,45⟩
/-- Rotation entry 352 in the panel certificates modulo 73. -/
noncomputable def e73x352 : Entry := ⟨((-190,-755,770),(670,530,685),(845,-590,-370)),3,0,62⟩
/-- Rotation entry 353 in the panel certificates modulo 73. -/
noncomputable def e73x353 : Entry := ⟨((-849,-432,540),(-540,-120,-945),(-432,999,120)),0,1,22⟩
/-- Rotation entry 354 in the panel certificates modulo 73. -/
noncomputable def e73x354 : Entry := ⟨((540,-855,420),(-663,-684,-540),(-684,-12,855)),0,1,29⟩
/-- Rotation entry 355 in the panel certificates modulo 73. -/
noncomputable def e73x355 : Entry := ⟨((-945,-360,420),(228,504,945),(504,-903,360)),0,1,34⟩
/-- Rotation entry 356 in the panel certificates modulo 73. -/
noncomputable def e73x356 : Entry := ⟨((-999,-432,-120),(-120,540,-945),(432,-849,-540)),0,1,38⟩
/-- Rotation entry 357 in the panel certificates modulo 73. -/
noncomputable def e73x357 : Entry := ⟨((-441,-288,960),(-288,1041,180),(-960,-180,-495)),0,1,48⟩
/-- Rotation entry 358 in the panel certificates modulo 73. -/
noncomputable def e73x358 : Entry := ⟨((-36,-1065,-252),(-873,180,-636),(660,180,-855)),0,3,51⟩
/-- Rotation entry 359 in the panel certificates modulo 73. -/
noncomputable def e73x359 : Entry := ⟨((825,0,720),(720,0,-825),(0,-1095,0)),0,0,2⟩
/-- Rotation entry 360 in the panel certificates modulo 73. -/
noncomputable def e73x360 : Entry := ⟨((-1080,15,-180),(-180,-180,1065),(15,-1080,-180)),0,0,5⟩
/-- Rotation entry 361 in the panel certificates modulo 73. -/
noncomputable def e73x361 : Entry := ⟨((-540,-855,-420),(945,-420,-360),(-120,540,-945)),0,0,38⟩
/-- Rotation entry 362 in the panel certificates modulo 73. -/
noncomputable def e73x362 : Entry := ⟨((-180,-960,495),(660,-495,-720),(855,180,660)),0,0,58⟩
/-- Rotation entry 363 in the panel certificates modulo 73. -/
noncomputable def e73x363 : Entry := ⟨((-1080,-135,-120),(-120,1080,-135),(135,-120,-1080)),0,0,73⟩
/-- Rotation entry 364 in the panel certificates modulo 73. -/
noncomputable def e73x364 : Entry := ⟨((-250,-1030,275),(925,-350,-470),(530,125,950)),1,0,49⟩
/-- Rotation entry 365 in the panel certificates modulo 73. -/
noncomputable def e73x365 : Entry := ⟨((-125,-1030,-350),(530,250,-925),(-950,275,-470)),3,0,25⟩
/-- Rotation entry 366 in the panel certificates modulo 73. -/
noncomputable def e73x366 : Entry := ⟨((130,-595,910),(70,-910,-605),(-1085,-130,70)),3,0,51⟩
/-- Rotation entry 367 in the panel certificates modulo 73. -/
noncomputable def e73x367 : Entry := ⟨((-972,-96,-495),(-15,1080,-180),(-504,153,960)),0,1,6⟩
/-- Rotation entry 368 in the panel certificates modulo 73. -/
noncomputable def e73x368 : Entry := ⟨((-660,-180,855),(-828,471,-540),(-279,-972,-420)),0,1,51⟩
/-- Rotation entry 369 in the panel certificates modulo 73. -/
noncomputable def e73x369 : Entry := ⟨((-471,-828,-540),(-972,279,420),(180,-660,855)),0,1,66⟩
/-- Rotation entry 370 in the panel certificates modulo 73. -/
noncomputable def e73x370 : Entry := ⟨((288,-180,1041),(-441,960,288),(960,495,-180)),0,3,49⟩
/-- Rotation entry 371 in the panel certificates modulo 73. -/
noncomputable def e73x371 : Entry := ⟨((-792,-660,-369),(720,-495,-660),(-231,720,-792)),0,3,54⟩
/-- Rotation entry 372 in the panel certificates modulo 73. -/
noncomputable def e73x372 : Entry := ⟨((-876,0,-657),(495,-720,-660),(-432,-825,576)),0,3,66⟩
/-- Rotation entry 373 in the panel certificates modulo 73. -/
noncomputable def e73x373 : Entry := ⟨((120,-756,783),(1080,-15,-180),(-135,-792,-744)),0,6,6⟩
/-- Rotation entry 374 in the panel certificates modulo 73. -/
noncomputable def e73x374 : Entry := ⟨((-420,-1008,-81),(-360,231,-1008),(945,-360,-420)),0,6,25⟩
/-- Rotation entry 375 in the panel certificates modulo 73. -/
noncomputable def e73x375 : Entry := ⟨((-720,231,792),(-660,-792,-369),(495,-720,660)),0,6,49⟩
/-- Rotation entry 376 in the panel certificates modulo 73. -/
noncomputable def e73x376 : Entry := ⟨((15,-756,-792),(-1080,120,-135),(-180,-783,744)),0,6,74⟩
/-- Rotation entry 377 in the panel certificates modulo 73. -/
noncomputable def e73x377 : Entry := ⟨((-180,495,960),(660,-720,495),(-855,-660,180)),0,0,62⟩
/-- Rotation entry 378 in the panel certificates modulo 73. -/
noncomputable def e73x378 : Entry := ⟨((-1030,110,-355),(370,205,-1010),(-35,-1070,-230)),1,0,29⟩
/-- Rotation entry 379 in the panel certificates modulo 73. -/
noncomputable def e73x379 : Entry := ⟨((180,-660,-855),(495,-720,660),(-960,-495,180)),0,0,49⟩
/-- Rotation entry 380 in the panel certificates modulo 73. -/
noncomputable def e73x380 : Entry := ⟨((-660,-855,-180),(-495,180,960),(-720,660,-495)),0,0,53⟩
/-- Rotation entry 381 in the panel certificates modulo 73. -/
noncomputable def e73x381 : Entry := ⟨((790,-730,205),(755,730,-310),(-70,-365,-1030)),3,0,2⟩
/-- Rotation entry 382 in the panel certificates modulo 73. -/
noncomputable def e73x382 : Entry := ⟨((730,-730,-365),(310,-205,1030),(-755,-790,70)),3,0,35⟩
/-- Rotation entry 383 in the panel certificates modulo 73. -/
noncomputable def e73x383 : Entry := ⟨((730,-730,-365),(-205,310,-1030),(-790,-755,-70)),3,0,36⟩
/-- Rotation entry 384 in the panel certificates modulo 73. -/
noncomputable def e73x384 : Entry := ⟨((-355,-890,530),(790,-595,-470),(670,230,835)),3,0,40⟩
/-- Rotation entry 385 in the panel certificates modulo 73. -/
noncomputable def e73x385 : Entry := ⟨((-595,-350,-850),(350,850,-595),(850,-595,-350)),3,0,70⟩
/-- Rotation entry 386 in the panel certificates modulo 73. -/
noncomputable def e73x386 : Entry := ⟨((-855,-540,-420),(-12,684,-855),(684,-663,-540)),0,1,19⟩
/-- Rotation entry 387 in the panel certificates modulo 73. -/
noncomputable def e73x387 : Entry := ⟨((-153,96,1080),(960,-495,180),(-504,-972,15)),0,1,44⟩
/-- Rotation entry 388 in the panel certificates modulo 73. -/
noncomputable def e73x388 : Entry := ⟨((-15,-1080,-180),(792,-135,744),(756,120,-783)),0,3,12⟩
/-- Rotation entry 389 in the panel certificates modulo 73. -/
noncomputable def e73x389 : Entry := ⟨((-177,-1080,36),(-936,135,-552),(-540,120,945)),0,3,19⟩
/-- Rotation entry 390 in the panel certificates modulo 73. -/
noncomputable def e73x390 : Entry := ⟨((-495,-720,660),(-876,0,-657),(432,-825,-576)),0,3,44⟩
/-- Rotation entry 391 in the panel certificates modulo 73. -/
noncomputable def e73x391 : Entry := ⟨((540,-420,855),(-828,279,660),(-471,-972,-180)),0,4,34⟩
/-- Rotation entry 392 in the panel certificates modulo 73. -/
noncomputable def e73x392 : Entry := ⟨((-972,-279,420),(180,660,855),(471,-828,540)),0,4,44⟩
/-- Rotation entry 393 in the panel certificates modulo 73. -/
noncomputable def e73x393 : Entry := ⟨((-828,-471,540),(-279,972,420),(-660,180,-855)),0,4,54⟩
/-- Rotation entry 394 in the panel certificates modulo 73. -/
noncomputable def e73x394 : Entry := ⟨((-660,-873,-36),(-855,636,252),(180,-180,1065)),0,6,12⟩
/-- Rotation entry 395 in the panel certificates modulo 73. -/
noncomputable def e73x395 : Entry := ⟨((-720,-231,-792),(660,-792,-369),(-495,-720,660)),0,6,44⟩
/-- Rotation entry 396 in the panel certificates modulo 73. -/
noncomputable def e73x396 : Entry := ⟨((-674,-418,-755),(365,730,-730),(-782,701,310)),3,4,19⟩
/-- Rotation entry 397 in the panel certificates modulo 73. -/
noncomputable def e73x397 : Entry := ⟨((-855,420,-540),(-420,360,945),(-540,-945,120)),0,0,21⟩
/-- Rotation entry 398 in the panel certificates modulo 73. -/
noncomputable def e73x398 : Entry := ⟨((-420,-540,-855),(945,120,-540),(-360,945,-420)),0,0,36⟩
/-- Rotation entry 399 in the panel certificates modulo 73. -/
noncomputable def e73x399 : Entry := ⟨((355,-790,670),(-530,470,835),(890,595,230)),3,0,13⟩
/-- Rotation entry 400 in the panel certificates modulo 73. -/
noncomputable def e73x400 : Entry := ⟨((-1030,310,-205),(70,755,790),(-365,-730,730)),3,0,19⟩
/-- Rotation entry 401 in the panel certificates modulo 73. -/
noncomputable def e73x401 : Entry := ⟨((-495,-960,-180),(-972,504,-15),(-96,-153,1080)),0,1,43⟩
/-- Rotation entry 402 in the panel certificates modulo 73. -/
noncomputable def e73x402 : Entry := ⟨((36,-1065,252),(660,-180,-855),(873,180,636)),0,3,43⟩
/-- Rotation entry 403 in the panel certificates modulo 73. -/
noncomputable def e73x403 : Entry := ⟨((-828,-471,-540),(660,-180,-855),(-279,972,-420)),0,4,43⟩
/-- Rotation entry 404 in the panel certificates modulo 73. -/
noncomputable def e73x404 : Entry := ⟨((0,-876,-657),(825,432,-576),(-720,495,-660)),0,6,43⟩
/-- Rotation entry 405 in the panel certificates modulo 73. -/
noncomputable def e73x405 : Entry := ⟨((-1080,180,15),(-96,-495,-972),(-153,-960,504)),0,3,9⟩
/-- Rotation entry 406 in the panel certificates modulo 73. -/
noncomputable def e73x406 : Entry := ⟨((-350,-850,595),(-595,-350,-850),(-850,595,350)),3,0,70⟩
/-- Rotation entry 407 in the panel certificates modulo 73. -/
noncomputable def e73x407 : Entry := ⟨((-960,-180,-495),(180,855,-660),(495,-660,-720)),0,0,48⟩
/-- Rotation entry 408 in the panel certificates modulo 73. -/
noncomputable def e73x408 : Entry := ⟨((-1080,135,120),(120,1080,-135),(-135,-120,-1080)),0,0,72⟩
/-- Rotation entry 409 in the panel certificates modulo 73. -/
noncomputable def e73x409 : Entry := ⟨((432,-825,-576),(495,720,-660),(-876,0,-657)),0,3,44⟩
/-- Rotation entry 410 in the panel certificates modulo 73. -/
noncomputable def e73x410 : Entry := ⟨((-576,657,660),(-825,0,-720),(-432,-876,495)),0,1,2⟩
/-- Rotation entry 411 in the panel certificates modulo 73. -/
noncomputable def e73x411 : Entry := ⟨((660,-657,576),(720,0,-825),(495,876,432)),0,6,2⟩
/-- Rotation entry 412 in the panel certificates modulo 73. -/
noncomputable def e73x412 : Entry := ⟨((730,-365,730),(146,1022,365),(-803,-146,730)),1,4,0⟩
/-- Rotation entry 413 in the panel certificates modulo 73. -/
noncomputable def e73x413 : Entry := ⟨((-420,-540,-855),(360,-945,420),(-945,-120,540)),0,0,36⟩
/-- Rotation entry 414 in the panel certificates modulo 73. -/
noncomputable def e73x414 : Entry := ⟨((-845,250,-650),(250,-845,-650),(-650,-650,595)),1,0,6⟩
/-- Rotation entry 415 in the panel certificates modulo 73. -/
noncomputable def e73x415 : Entry := ⟨((590,-845,-370),(530,670,-685),(-755,-190,-770)),3,0,53⟩
/-- Rotation entry 416 in the panel certificates modulo 73. -/
noncomputable def e73x416 : Entry := ⟨((-540,-420,-855),(471,-972,180),(-828,-279,660)),0,1,25⟩
/-- Rotation entry 417 in the panel certificates modulo 73. -/
noncomputable def e73x417 : Entry := ⟨((36,-252,1065),(660,855,180),(-873,636,180)),0,1,53⟩
/-- Rotation entry 418 in the panel certificates modulo 73. -/
noncomputable def e73x418 : Entry := ⟨((0,-1095,0),(-228,0,-1071),(-1071,0,228)),0,3,2⟩
/-- Rotation entry 419 in the panel certificates modulo 73. -/
noncomputable def e73x419 : Entry := ⟨((-744,135,792),(180,1080,-15),(-783,120,-756)),0,3,13⟩
/-- Rotation entry 420 in the panel certificates modulo 73. -/
noncomputable def e73x420 : Entry := ⟨((180,-15,1080),(744,-792,-135),(-783,-756,120)),0,4,13⟩
/-- Rotation entry 421 in the panel certificates modulo 73. -/
noncomputable def e73x421 : Entry := ⟨((-180,-1080,15),(-960,153,-504),(-495,96,972)),0,6,13⟩
/-- Rotation entry 422 in the panel certificates modulo 73. -/
noncomputable def e73x422 : Entry := ⟨((-855,-540,420),(180,471,972),(-660,828,-279)),0,6,41⟩
/-- Rotation entry 423 in the panel certificates modulo 73. -/
noncomputable def e73x423 : Entry := ⟨((-547,-946,-70),(770,-490,605),(554,-253,-910)),1,1,13⟩
/-- Rotation entry 424 in the panel certificates modulo 73. -/
noncomputable def e73x424 : Entry := ⟨((-945,360,-420),(120,945,540),(-540,-420,855)),0,0,35⟩
/-- Rotation entry 425 in the panel certificates modulo 73. -/
noncomputable def e73x425 : Entry := ⟨((-595,230,890),(790,670,355),(470,-835,530)),1,0,12⟩
/-- Rotation entry 426 in the panel certificates modulo 73. -/
noncomputable def e73x426 : Entry := ⟨((115,-770,-770),(770,605,-490),(-770,490,-605)),1,0,13⟩
/-- Rotation entry 427 in the panel certificates modulo 73. -/
noncomputable def e73x427 : Entry := ⟨((-890,-530,355),(595,-470,790),(-230,835,670)),1,0,25⟩
/-- Rotation entry 428 in the panel certificates modulo 73. -/
noncomputable def e73x428 : Entry := ⟨((-650,650,595),(845,250,650),(-250,-845,650)),3,0,12⟩
/-- Rotation entry 429 in the panel certificates modulo 73. -/
noncomputable def e73x429 : Entry := ⟨((-252,-636,-855),(36,873,-660),(1065,-180,-180)),0,1,13⟩
/-- Rotation entry 430 in the panel certificates modulo 73. -/
noncomputable def e73x430 : Entry := ⟨((-876,657,0),(0,0,1095),(-657,-876,0)),0,1,0⟩
/-- Rotation entry 431 in the panel certificates modulo 73. -/
noncomputable def e73x431 : Entry := ⟨((-960,180,-495),(-441,288,960),(-288,-1041,180)),0,4,64⟩
/-- Rotation entry 432 in the panel certificates modulo 73. -/
noncomputable def e73x432 : Entry := ⟨((180,-855,-660),(1065,252,-36),(-180,636,-873)),0,6,64⟩
/-- Rotation entry 433 in the panel certificates modulo 73. -/
noncomputable def e73x433 : Entry := ⟨((-540,420,-855),(663,-540,-684),(-684,-855,12)),0,3,34⟩
/-- Rotation entry 434 in the panel certificates modulo 73. -/
noncomputable def e73x434 : Entry := ⟨((-657,0,876),(660,720,495),(576,-825,432)),0,3,57⟩
/-- Rotation entry 435 in the panel certificates modulo 73. -/
noncomputable def e73x435 : Entry := ⟨((369,-792,660),(-792,231,720),(-660,-720,-495)),0,4,57⟩
/-- Rotation entry 436 in the panel certificates modulo 73. -/
noncomputable def e73x436 : Entry := ⟨((-15,-972,-504),(180,495,-960),(-1080,96,-153)),0,6,57⟩
/-- Rotation entry 437 in the panel certificates modulo 73. -/
noncomputable def e73x437 : Entry := ⟨((-876,0,-657),(0,1095,0),(657,0,-876)),0,3,0⟩
/-- Rotation entry 438 in the panel certificates modulo 73. -/
noncomputable def e73x438 : Entry := ⟨((120,-540,-945),(540,855,-420),(-945,420,-360)),0,0,24⟩
/-- Rotation entry 439 in the panel certificates modulo 73. -/
noncomputable def e73x439 : Entry := ⟨((-540,-945,-120),(420,-360,945),(-855,420,540)),0,0,39⟩
/-- Rotation entry 440 in the panel certificates modulo 73. -/
noncomputable def e73x440 : Entry := ⟨((-825,0,-720),(576,657,-660),(-432,876,495)),0,4,2⟩
/-- Rotation entry 441 in the panel certificates modulo 73. -/
noncomputable def e73x441 : Entry := ⟨((-540,420,-855),(-828,279,660),(-471,-972,-180)),0,4,34⟩
/-- Rotation entry 442 in the panel certificates modulo 73. -/
noncomputable def e73x442 : Entry := ⟨((194,-317,-1030),(-790,670,-355),(-733,-806,110)),3,4,6⟩
/-- Rotation entry 443 in the panel certificates modulo 73. -/
noncomputable def e73x443 : Entry := ⟨((-205,-370,1010),(110,-1030,-355),(-1070,-35,-230)),1,0,22⟩
/-- Rotation entry 444 in the panel certificates modulo 73. -/
noncomputable def e73x444 : Entry := ⟨((-70,-910,605),(1085,-130,-70),(-130,-595,-910)),1,0,43⟩
/-- Rotation entry 445 in the panel certificates modulo 73. -/
noncomputable def e73x445 : Entry := ⟨((-530,-950,-125),(925,-470,-350),(250,-275,1030)),1,0,64⟩
/-- Rotation entry 446 in the panel certificates modulo 73. -/
noncomputable def e73x446 : Entry := ⟨((-849,432,540),(540,-120,945),(-432,-999,120)),0,4,41⟩
/-- Rotation entry 447 in the panel certificates modulo 73. -/
noncomputable def e73x447 : Entry := ⟨((355,-890,-530),(1034,338,125),(62,-541,950)),1,4,19⟩
/-- Rotation entry 448 in the panel certificates modulo 73. -/
noncomputable def e73x448 : Entry := ⟨((-70,-365,-1030),(-179,1022,-350),(-1078,-146,125)),3,4,2⟩
/-- Rotation entry 449 in the panel certificates modulo 73. -/
noncomputable def e73x449 : Entry := ⟨((-720,0,825),(825,0,720),(0,1095,0)),0,0,2⟩
/-- Rotation entry 450 in the panel certificates modulo 73. -/
noncomputable def e73x450 : Entry := ⟨((-420,-360,945),(540,-945,-120),(-855,-420,-540)),0,0,42⟩
/-- Rotation entry 451 in the panel certificates modulo 73. -/
noncomputable def e73x451 : Entry := ⟨((-960,495,-180),(495,720,-660),(-180,-660,-855)),0,0,44⟩
/-- Rotation entry 452 in the panel certificates modulo 73. -/
noncomputable def e73x452 : Entry := ⟨((-530,470,835),(355,-790,670),(-890,-595,-230)),3,0,13⟩
/-- Rotation entry 453 in the panel certificates modulo 73. -/
noncomputable def e73x453 : Entry := ⟨((-790,70,755),(-205,1030,-310),(-730,-365,-730)),3,0,30⟩
/-- Rotation entry 454 in the panel certificates modulo 73. -/
noncomputable def e73x454 : Entry := ⟨((-1065,-180,180),(-252,636,-855),(-36,873,660)),0,4,15⟩
/-- Rotation entry 455 in the panel certificates modulo 73. -/
noncomputable def e73x455 : Entry := ⟨((-250,-925,530),(838,166,685),(659,-562,-670)),1,4,30⟩
/-- Rotation entry 456 in the panel certificates modulo 73. -/
noncomputable def e73x456 : Entry := ⟨((-660,-855,180),(720,-660,-495),(495,-180,960)),0,0,47⟩
/-- Rotation entry 457 in the panel certificates modulo 73. -/
noncomputable def e73x457 : Entry := ⟨((-470,595,790),(835,-230,670),(-530,-890,355)),1,0,36⟩
/-- Rotation entry 458 in the panel certificates modulo 73. -/
noncomputable def e73x458 : Entry := ⟨((-355,530,890),(-790,470,-595),(-670,-835,230)),1,0,42⟩
/-- Rotation entry 459 in the panel certificates modulo 73. -/
noncomputable def e73x459 : Entry := ⟨((-790,-755,-70),(730,-730,-365),(205,-310,1030)),3,0,36⟩
/-- Rotation entry 460 in the panel certificates modulo 73. -/
noncomputable def e73x460 : Entry := ⟨((470,-275,950),(-925,250,530),(-350,-1030,-125)),3,0,42⟩
/-- Rotation entry 461 in the panel certificates modulo 73. -/
noncomputable def e73x461 : Entry := ⟨((-275,-1030,250),(-950,125,-530),(470,-350,-925)),3,0,57⟩
/-- Rotation entry 462 in the panel certificates modulo 73. -/
noncomputable def e73x462 : Entry := ⟨((-96,-1080,153),(495,-180,-960),(-972,15,-504)),0,3,53⟩
/-- Rotation entry 463 in the panel certificates modulo 73. -/
noncomputable def e73x463 : Entry := ⟨((179,-1078,-70),(350,125,-1030),(1022,146,365)),1,1,41⟩
/-- Rotation entry 464 in the panel certificates modulo 73. -/
noncomputable def e73x464 : Entry := ⟨((-1078,-154,-115),(-29,778,-770),(-190,755,770)),1,1,57⟩
/-- Rotation entry 465 in the panel certificates modulo 73. -/
noncomputable def e73x465 : Entry := ⟨((-910,70,605),(-461,-790,-602),(398,-755,686)),3,3,44⟩
/-- Rotation entry 466 in the panel certificates modulo 73. -/
noncomputable def e73x466 : Entry := ⟨((-730,146,803),(-730,365,-730),(365,1022,146)),1,5,0⟩
/-- Rotation entry 467 in the panel certificates modulo 73. -/
noncomputable def e73x467 : Entry := ⟨((730,146,803),(730,365,-730),(-365,1022,146)),4,5,0⟩
/-- Rotation entry 468 in the panel certificates modulo 73. -/
noncomputable def e73x468 : Entry := ⟨((720,825,0),(0,0,-1095),(825,-720,0)),0,0,4⟩
/-- Rotation entry 469 in the panel certificates modulo 73. -/
noncomputable def e73x469 : Entry := ⟨((-180,-180,1065),(-1080,15,-180),(-15,1080,180)),0,0,5⟩
/-- Rotation entry 470 in the panel certificates modulo 73. -/
noncomputable def e73x470 : Entry := ⟨((180,180,1065),(1080,-15,-180),(-15,1080,-180)),0,0,6⟩
/-- Rotation entry 471 in the panel certificates modulo 73. -/
noncomputable def e73x471 : Entry := ⟨((180,1065,180),(-1080,180,15),(15,180,-1080)),0,0,9⟩
/-- Rotation entry 472 in the panel certificates modulo 73. -/
noncomputable def e73x472 : Entry := ⟨((-180,180,1065),(-1080,-15,-180),(15,1080,-180)),0,0,11⟩
/-- Rotation entry 473 in the panel certificates modulo 73. -/
noncomputable def e73x473 : Entry := ⟨((180,-180,1065),(1080,15,-180),(15,1080,180)),0,0,12⟩
/-- Rotation entry 474 in the panel certificates modulo 73. -/
noncomputable def e73x474 : Entry := ⟨((-1065,180,180),(-180,-1080,15),(180,-15,1080)),0,0,13⟩
/-- Rotation entry 475 in the panel certificates modulo 73. -/
noncomputable def e73x475 : Entry := ⟨((180,1080,15),(180,-15,-1080),(1065,-180,180)),0,0,14⟩
/-- Rotation entry 476 in the panel certificates modulo 73. -/
noncomputable def e73x476 : Entry := ⟨((-180,1080,15),(-180,-15,-1080),(-1065,-180,180)),0,0,15⟩
/-- Rotation entry 477 in the panel certificates modulo 73. -/
noncomputable def e73x477 : Entry := ⟨((1065,180,180),(180,-1080,15),(-180,-15,1080)),0,0,16⟩
/-- Rotation entry 478 in the panel certificates modulo 73. -/
noncomputable def e73x478 : Entry := ⟨((0,825,720),(1095,0,0),(0,720,-825)),0,0,17⟩
/-- Rotation entry 479 in the panel certificates modulo 73. -/
noncomputable def e73x479 : Entry := ⟨((855,540,420),(-420,945,-360),(-540,120,945)),0,0,19⟩
/-- Rotation entry 480 in the panel certificates modulo 73. -/
noncomputable def e73x480 : Entry := ⟨((420,360,945),(855,420,-540),(-540,945,-120)),0,0,20⟩
/-- Rotation entry 481 in the panel certificates modulo 73. -/
noncomputable def e73x481 : Entry := ⟨((-420,360,945),(-855,420,-540),(540,945,-120)),0,0,21⟩
/-- Rotation entry 482 in the panel certificates modulo 73. -/
noncomputable def e73x482 : Entry := ⟨((-855,540,420),(420,945,-360),(540,120,945)),0,0,22⟩
/-- Rotation entry 483 in the panel certificates modulo 73. -/
noncomputable def e73x483 : Entry := ⟨((-360,945,420),(420,540,-855),(945,120,540)),0,0,26⟩
/-- Rotation entry 484 in the panel certificates modulo 73. -/
noncomputable def e73x484 : Entry := ⟨((360,945,420),(-420,540,-855),(-945,120,540)),0,0,27⟩
/-- Rotation entry 485 in the panel certificates modulo 73. -/
noncomputable def e73x485 : Entry := ⟨((-360,420,945),(-420,855,-540),(945,540,120)),0,0,32⟩
/-- Rotation entry 486 in the panel certificates modulo 73. -/
noncomputable def e73x486 : Entry := ⟨((-120,945,540),(945,360,-420),(-540,420,-855)),0,0,34⟩
/-- Rotation entry 487 in the panel certificates modulo 73. -/
noncomputable def e73x487 : Entry := ⟨((120,945,540),(-945,360,-420),(540,420,-855)),0,0,35⟩
/-- Rotation entry 488 in the panel certificates modulo 73. -/
noncomputable def e73x488 : Entry := ⟨((495,960,180),(-720,495,-660),(660,-180,-855)),0,0,43⟩
/-- Rotation entry 489 in the panel certificates modulo 73. -/
noncomputable def e73x489 : Entry := ⟨((495,720,-660),(-960,495,-180),(180,660,855)),0,0,44⟩
/-- Rotation entry 490 in the panel certificates modulo 73. -/
noncomputable def e73x490 : Entry := ⟨((-180,855,-660),(960,-180,-495),(495,660,720)),0,0,45⟩
/-- Rotation entry 491 in the panel certificates modulo 73. -/
noncomputable def e73x491 : Entry := ⟨((720,660,495),(660,-855,180),(495,180,-960)),0,0,46⟩
/-- Rotation entry 492 in the panel certificates modulo 73. -/
noncomputable def e73x492 : Entry := ⟨((-720,660,495),(-660,-855,180),(-495,180,-960)),0,0,47⟩
/-- Rotation entry 493 in the panel certificates modulo 73. -/
noncomputable def e73x493 : Entry := ⟨((180,855,-660),(-960,-180,-495),(-495,660,720)),0,0,48⟩
/-- Rotation entry 494 in the panel certificates modulo 73. -/
noncomputable def e73x494 : Entry := ⟨((-495,960,-180),(660,180,-855),(720,495,660)),0,0,51⟩
/-- Rotation entry 495 in the panel certificates modulo 73. -/
noncomputable def e73x495 : Entry := ⟨((495,180,960),(660,-855,-180),(720,660,-495)),0,0,52⟩
/-- Rotation entry 496 in the panel certificates modulo 73. -/
noncomputable def e73x496 : Entry := ⟨((-495,180,960),(-660,-855,-180),(-720,660,-495)),0,0,53⟩
/-- Rotation entry 497 in the panel certificates modulo 73. -/
noncomputable def e73x497 : Entry := ⟨((495,960,-180),(-660,180,-855),(720,-495,-660)),0,0,54⟩
/-- Rotation entry 498 in the panel certificates modulo 73. -/
noncomputable def e73x498 : Entry := ⟨((-855,660,-180),(660,720,-495),(180,495,960)),0,0,55⟩
/-- Rotation entry 499 in the panel certificates modulo 73. -/
noncomputable def e73x499 : Entry := ⟨((855,-180,660),(180,-960,-495),(660,495,-720)),0,0,56⟩
/-- Rotation entry 500 in the panel certificates modulo 73. -/
noncomputable def e73x500 : Entry := ⟨((-180,-495,960),(-660,-720,-495),(-855,660,180)),0,0,57⟩
/-- Rotation entry 501 in the panel certificates modulo 73. -/
noncomputable def e73x501 : Entry := ⟨((180,-495,960),(660,-720,-495),(855,660,180)),0,0,60⟩
/-- Rotation entry 502 in the panel certificates modulo 73. -/
noncomputable def e73x502 : Entry := ⟨((855,660,-180),(-660,720,-495),(-180,495,960)),0,0,62⟩
/-- Rotation entry 503 in the panel certificates modulo 73. -/
noncomputable def e73x503 : Entry := ⟨((495,720,660),(960,-495,-180),(-180,-660,855)),0,0,63⟩
/-- Rotation entry 504 in the panel certificates modulo 73. -/
noncomputable def e73x504 : Entry := ⟨((-180,855,660),(495,660,-720),(-960,180,-495)),0,0,64⟩
/-- Rotation entry 505 in the panel certificates modulo 73. -/
noncomputable def e73x505 : Entry := ⟨((180,855,660),(-495,660,-720),(960,180,-495)),0,0,65⟩
/-- Rotation entry 506 in the panel certificates modulo 73. -/
noncomputable def e73x506 : Entry := ⟨((-495,720,660),(-960,-495,-180),(180,-660,855)),0,0,66⟩
/-- Rotation entry 507 in the panel certificates modulo 73. -/
noncomputable def e73x507 : Entry := ⟨((120,-135,1080),(-135,-1080,-120),(-1080,120,135)),0,0,67⟩
/-- Rotation entry 508 in the panel certificates modulo 73. -/
noncomputable def e73x508 : Entry := ⟨((120,1080,135),(135,120,-1080),(-1080,135,-120)),0,0,68⟩
/-- Rotation entry 509 in the panel certificates modulo 73. -/
noncomputable def e73x509 : Entry := ⟨((-120,1080,135),(-135,120,-1080),(1080,135,-120)),0,0,69⟩
/-- Rotation entry 510 in the panel certificates modulo 73. -/
noncomputable def e73x510 : Entry := ⟨((-120,-135,1080),(135,-1080,-120),(1080,120,135)),0,0,70⟩
/-- Rotation entry 511 in the panel certificates modulo 73. -/
noncomputable def e73x511 : Entry := ⟨((120,135,1080),(135,-1080,120),(1080,120,-135)),0,0,71⟩
/-- Rotation entry 512 in the panel certificates modulo 73. -/
noncomputable def e73x512 : Entry := ⟨((120,1080,-135),(-1080,135,120),(135,120,1080)),0,0,72⟩
/-- Rotation entry 513 in the panel certificates modulo 73. -/
noncomputable def e73x513 : Entry := ⟨((-120,1080,-135),(1080,135,120),(-135,120,1080)),0,0,73⟩
/-- Rotation entry 514 in the panel certificates modulo 73. -/
noncomputable def e73x514 : Entry := ⟨((-120,135,1080),(-135,-1080,120),(-1080,120,-135)),0,0,74⟩
/-- Rotation entry 515 in the panel certificates modulo 73. -/
noncomputable def e73x515 : Entry := ⟨((-755,310,730),(70,1030,-365),(790,205,730)),1,0,1⟩
/-- Rotation entry 516 in the panel certificates modulo 73. -/
noncomputable def e73x516 : Entry := ⟨((-490,770,605),(605,770,-490),(770,-115,770)),1,0,7⟩
/-- Rotation entry 517 in the panel certificates modulo 73. -/
noncomputable def e73x517 : Entry := ⟨((790,355,670),(595,-890,-230),(-470,-530,835)),1,0,10⟩
/-- Rotation entry 518 in the panel certificates modulo 73. -/
noncomputable def e73x518 : Entry := ⟨((530,-355,890),(470,-790,-595),(835,670,-230)),1,0,23⟩
/-- Rotation entry 519 in the panel certificates modulo 73. -/
noncomputable def e73x519 : Entry := ⟨((-125,-350,1030),(-950,-470,-275),(-530,925,250)),1,0,24⟩
/-- Rotation entry 520 in the panel certificates modulo 73. -/
noncomputable def e73x520 : Entry := ⟨((-755,790,70),(-310,-205,-1030),(730,730,-365)),1,0,28⟩
/-- Rotation entry 521 in the panel certificates modulo 73. -/
noncomputable def e73x521 : Entry := ⟨((275,470,950),(250,925,-530),(1030,-350,-125)),1,0,30⟩
/-- Rotation entry 522 in the panel certificates modulo 73. -/
noncomputable def e73x522 : Entry := ⟨((730,-365,730),(-310,-1030,-205),(-755,70,790)),1,0,31⟩
/-- Rotation entry 523 in the panel certificates modulo 73. -/
noncomputable def e73x523 : Entry := ⟨((275,950,470),(-1030,125,350),(-250,530,-925)),1,0,33⟩
/-- Rotation entry 524 in the panel certificates modulo 73. -/
noncomputable def e73x524 : Entry := ⟨((-790,-70,755),(-205,-1030,-310),(730,-365,730)),1,0,37⟩
/-- Rotation entry 525 in the panel certificates modulo 73. -/
noncomputable def e73x525 : Entry := ⟨((595,790,-470),(-890,355,-530),(-230,670,835)),1,0,38⟩
/-- Rotation entry 526 in the panel certificates modulo 73. -/
noncomputable def e73x526 : Entry := ⟨((-205,110,1070),(-1010,355,-230),(370,1030,-35)),1,0,50⟩
/-- Rotation entry 527 in the panel certificates modulo 73. -/
noncomputable def e73x527 : Entry := ⟨((-35,1030,370),(-230,355,-1010),(-1070,-110,205)),1,0,58⟩
/-- Rotation entry 528 in the panel certificates modulo 73. -/
noncomputable def e73x528 : Entry := ⟨((-605,910,70),(910,595,130),(-70,-130,1085)),1,0,61⟩
/-- Rotation entry 529 in the panel certificates modulo 73. -/
noncomputable def e73x529 : Entry := ⟨((-205,790,730),(-310,-755,730),(-1030,70,-365)),4,0,1⟩
/-- Rotation entry 530 in the panel certificates modulo 73. -/
noncomputable def e73x530 : Entry := ⟨((-790,355,670),(-595,-890,-230),(470,-530,835)),4,0,7⟩
/-- Rotation entry 531 in the panel certificates modulo 73. -/
noncomputable def e73x531 : Entry := ⟨((250,650,845),(650,595,-650),(-845,650,-250)),4,0,8⟩
/-- Rotation entry 532 in the panel certificates modulo 73. -/
noncomputable def e73x532 : Entry := ⟨((490,770,605),(-605,770,-490),(-770,-115,770)),4,0,10⟩
/-- Rotation entry 533 in the panel certificates modulo 73. -/
noncomputable def e73x533 : Entry := ⟨((-275,470,950),(-250,925,-530),(-1030,-350,-125)),4,0,23⟩
/-- Rotation entry 534 in the panel certificates modulo 73. -/
noncomputable def e73x534 : Entry := ⟨((755,790,70),(310,-205,-1030),(-730,730,-365)),4,0,25⟩
/-- Rotation entry 535 in the panel certificates modulo 73. -/
noncomputable def e73x535 : Entry := ⟨((125,-350,1030),(950,-470,-275),(530,925,250)),4,0,29⟩
/-- Rotation entry 536 in the panel certificates modulo 73. -/
noncomputable def e73x536 : Entry := ⟨((-530,-355,890),(-470,-790,-595),(-835,670,-230)),4,0,30⟩
/-- Rotation entry 537 in the panel certificates modulo 73. -/
noncomputable def e73x537 : Entry := ⟨((-595,790,-470),(890,355,-530),(230,670,835)),4,0,31⟩
/-- Rotation entry 538 in the panel certificates modulo 73. -/
noncomputable def e73x538 : Entry := ⟨((-355,-110,1030),(-1010,-205,-370),(-230,1070,35)),4,0,37⟩
/-- Rotation entry 539 in the panel certificates modulo 73. -/
noncomputable def e73x539 : Entry := ⟨((-730,-365,730),(310,-1030,-205),(755,70,790)),4,0,38⟩
/-- Rotation entry 540 in the panel certificates modulo 73. -/
noncomputable def e73x540 : Entry := ⟨((-1070,230,35),(205,1010,-370),(110,355,1030)),4,0,42⟩
/-- Rotation entry 541 in the panel certificates modulo 73. -/
noncomputable def e73x541 : Entry := ⟨((355,1010,230),(110,205,-1070),(1030,-370,35)),4,0,49⟩
/-- Rotation entry 542 in the panel certificates modulo 73. -/
noncomputable def e73x542 : Entry := ⟨((-130,595,910),(-1085,-130,-70),(-70,910,-605)),4,0,50⟩
/-- Rotation entry 543 in the panel certificates modulo 73. -/
noncomputable def e73x543 : Entry := ⟨((35,1030,370),(230,355,-1010),(1070,-110,205)),4,0,59⟩
/-- Rotation entry 544 in the panel certificates modulo 73. -/
noncomputable def e73x544 : Entry := ⟨((275,250,1030),(950,-530,-125),(470,925,-350)),4,0,61⟩
/-- Rotation entry 545 in the panel certificates modulo 73. -/
noncomputable def e73x545 : Entry := ⟨((-945,360,420),(-360,231,-1008),(420,1008,81)),0,6,25⟩
/-- Rotation entry 546 in the panel certificates modulo 73. -/
noncomputable def e73x546 : Entry := ⟨((-420,540,855),(-855,-684,12),(-540,663,-684)),0,6,33⟩
/-- Rotation entry 547 in the panel certificates modulo 73. -/
noncomputable def e73x547 : Entry := ⟨((420,540,855),(855,-684,12),(540,663,-684)),0,6,36⟩
/-- Rotation entry 548 in the panel certificates modulo 73. -/
noncomputable def e73x548 : Entry := ⟨((855,180,660),(540,471,-828),(-420,972,279)),0,6,58⟩
/-- Rotation entry 549 in the panel certificates modulo 73. -/
noncomputable def e73x549 : Entry := ⟨((-855,180,660),(-540,471,-828),(420,972,279)),0,6,59⟩
/-- Rotation entry 550 in the panel certificates modulo 73. -/
noncomputable def e73x550 : Entry := ⟨((420,855,540),(-945,540,-120),(-360,-420,945)),0,0,23⟩
/-- Rotation entry 551 in the panel certificates modulo 73. -/
noncomputable def e73x551 : Entry := ⟨((-420,855,540),(945,540,-120),(360,-420,945)),0,0,30⟩
/-- Rotation entry 552 in the panel certificates modulo 73. -/
noncomputable def e73x552 : Entry := ⟨((-120,-540,945),(540,-855,-420),(-945,-420,-360)),0,0,31⟩
/-- Rotation entry 553 in the panel certificates modulo 73. -/
noncomputable def e73x553 : Entry := ⟨((-120,945,540),(945,360,-420),(540,-420,855)),0,0,34⟩
/-- Rotation entry 554 in the panel certificates modulo 73. -/
noncomputable def e73x554 : Entry := ⟨((120,945,540),(-945,360,-420),(-540,-420,855)),0,0,35⟩
/-- Rotation entry 555 in the panel certificates modulo 73. -/
noncomputable def e73x555 : Entry := ⟨((120,-540,945),(-540,-855,-420),(945,-420,-360)),0,0,38⟩
/-- Rotation entry 556 in the panel certificates modulo 73. -/
noncomputable def e73x556 : Entry := ⟨((855,-540,420),(-420,-945,-360),(540,120,-945)),0,0,40⟩
/-- Rotation entry 557 in the panel certificates modulo 73. -/
noncomputable def e73x557 : Entry := ⟨((595,-470,790),(-890,-530,355),(230,-835,-670)),1,0,25⟩
/-- Rotation entry 558 in the panel certificates modulo 73. -/
noncomputable def e73x558 : Entry := ⟨((310,205,1030),(730,730,-365),(-755,790,70)),1,0,28⟩
/-- Rotation entry 559 in the panel certificates modulo 73. -/
noncomputable def e73x559 : Entry := ⟨((-130,-70,1085),(-595,-910,-130),(-910,605,-70)),1,0,48⟩
/-- Rotation entry 560 in the panel certificates modulo 73. -/
noncomputable def e73x560 : Entry := ⟨((350,-925,470),(-1030,-250,275),(125,530,950)),1,0,54⟩
/-- Rotation entry 561 in the panel certificates modulo 73. -/
noncomputable def e73x561 : Entry := ⟨((-190,-670,845),(770,-685,-370),(-755,-530,-590)),1,0,71⟩
/-- Rotation entry 562 in the panel certificates modulo 73. -/
noncomputable def e73x562 : Entry := ⟨((685,-770,370),(-530,-755,-590),(670,190,-845)),1,0,72⟩
/-- Rotation entry 563 in the panel certificates modulo 73. -/
noncomputable def e73x563 : Entry := ⟨((590,530,755),(845,-670,-190),(370,685,-770)),1,0,73⟩
/-- Rotation entry 564 in the panel certificates modulo 73. -/
noncomputable def e73x564 : Entry := ⟨((825,-720,0),(-576,-660,-657),(-432,-495,876)),0,3,4⟩
/-- Rotation entry 565 in the panel certificates modulo 73. -/
noncomputable def e73x565 : Entry := ⟨((783,-120,756),(180,1080,-15),(744,-135,-792)),0,3,13⟩
/-- Rotation entry 566 in the panel certificates modulo 73. -/
noncomputable def e73x566 : Entry := ⟨((-36,660,873),(-1065,180,-180),(252,855,-636)),0,3,14⟩
/-- Rotation entry 567 in the panel certificates modulo 73. -/
noncomputable def e73x567 : Entry := ⟨((945,-120,540),(552,135,-936),(36,1080,177)),0,3,33⟩
/-- Rotation entry 568 in the panel certificates modulo 73. -/
noncomputable def e73x568 : Entry := ⟨((-660,-180,855),(36,1065,252),(873,-180,636)),0,3,51⟩
/-- Rotation entry 569 in the panel certificates modulo 73. -/
noncomputable def e73x569 : Entry := ⟨((660,-495,720),(369,-660,-792),(792,720,-231)),0,3,61⟩
/-- Rotation entry 570 in the panel certificates modulo 73. -/
noncomputable def e73x570 : Entry := ⟨((-657,0,876),(-660,720,-495),(576,825,432)),0,3,62⟩
/-- Rotation entry 571 in the panel certificates modulo 73. -/
noncomputable def e73x571 : Entry := ⟨((-135,-120,1080),(-552,945,36),(-936,-540,-177)),0,3,68⟩
/-- Rotation entry 572 in the panel certificates modulo 73. -/
noncomputable def e73x572 : Entry := ⟨((910,130,595),(-419,910,442),(442,595,-806)),1,3,55⟩
/-- Rotation entry 573 in the panel certificates modulo 73. -/
noncomputable def e73x573 : Entry := ⟨((323,-790,686),(350,-595,-850),(986,470,77)),1,3,69⟩
/-- Rotation entry 574 in the panel certificates modulo 73. -/
noncomputable def e73x574 : Entry := ⟨((120,1080,-135),(1080,-135,-120),(135,120,1080)),0,0,72⟩
/-- Rotation entry 575 in the panel certificates modulo 73. -/
noncomputable def e73x575 : Entry := ⟨((-250,650,845),(-650,595,-650),(845,650,-250)),1,0,9⟩
/-- Rotation entry 576 in the panel certificates modulo 73. -/
noncomputable def e73x576 : Entry := ⟨((-770,370,685),(190,-845,670),(755,590,530)),1,0,68⟩
/-- Rotation entry 577 in the panel certificates modulo 73. -/
noncomputable def e73x577 : Entry := ⟨((590,530,755),(370,685,-770),(845,-670,-190)),1,0,73⟩
/-- Rotation entry 578 in the panel certificates modulo 73. -/
noncomputable def e73x578 : Entry := ⟨((910,130,595),(442,595,-806),(-419,910,442)),1,3,55⟩
/-- Rotation entry 579 in the panel certificates modulo 73. -/
noncomputable def e73x579 : Entry := ⟨((-180,855,660),(960,-180,495),(-495,-660,720)),0,0,64⟩
/-- Rotation entry 580 in the panel certificates modulo 73. -/
noncomputable def e73x580 : Entry := ⟨((180,855,660),(-960,-180,495),(495,-660,720)),0,0,65⟩
/-- Rotation entry 581 in the panel certificates modulo 73. -/
noncomputable def e73x581 : Entry := ⟨((595,-470,790),(-230,835,670),(890,530,-355)),1,0,25⟩
/-- Rotation entry 582 in the panel certificates modulo 73. -/
noncomputable def e73x582 : Entry := ⟨((790,-755,70),(-205,-310,-1030),(-730,-730,365)),1,0,27⟩
/-- Rotation entry 583 in the panel certificates modulo 73. -/
noncomputable def e73x583 : Entry := ⟨((-1041,-180,288),(-180,-495,-960),(288,-960,441)),0,3,55⟩
/-- Rotation entry 584 in the panel certificates modulo 73. -/
noncomputable def e73x584 : Entry := ⟨((-720,825,0),(0,0,-1095),(-825,-720,0)),0,0,1⟩
/-- Rotation entry 585 in the panel certificates modulo 73. -/
noncomputable def e73x585 : Entry := ⟨((-180,1065,180),(1080,180,15),(-15,180,-1080)),0,0,8⟩
/-- Rotation entry 586 in the panel certificates modulo 73. -/
noncomputable def e73x586 : Entry := ⟨((360,420,945),(420,855,-540),(-945,540,120)),0,0,37⟩
/-- Rotation entry 587 in the panel certificates modulo 73. -/
noncomputable def e73x587 : Entry := ⟨((-495,720,-660),(960,495,-180),(-180,660,855)),0,0,49⟩
/-- Rotation entry 588 in the panel certificates modulo 73. -/
noncomputable def e73x588 : Entry := ⟨((-495,960,180),(720,495,-660),(-660,-180,-855)),0,0,50⟩
/-- Rotation entry 589 in the panel certificates modulo 73. -/
noncomputable def e73x589 : Entry := ⟨((-495,960,-180),(660,180,-855),(-720,-495,-660)),0,0,51⟩
/-- Rotation entry 590 in the panel certificates modulo 73. -/
noncomputable def e73x590 : Entry := ⟨((495,960,-180),(-660,180,-855),(-720,495,660)),0,0,54⟩
/-- Rotation entry 591 in the panel certificates modulo 73. -/
noncomputable def e73x591 : Entry := ⟨((-855,-180,660),(-180,-960,-495),(-660,495,-720)),0,0,61⟩
/-- Rotation entry 592 in the panel certificates modulo 73. -/
noncomputable def e73x592 : Entry := ⟨((205,790,730),(310,-755,730),(1030,70,-365)),1,0,4⟩
/-- Rotation entry 593 in the panel certificates modulo 73. -/
noncomputable def e73x593 : Entry := ⟨((355,-110,1030),(1010,-205,-370),(230,1070,35)),1,0,32⟩
/-- Rotation entry 594 in the panel certificates modulo 73. -/
noncomputable def e73x594 : Entry := ⟨((1070,230,35),(-205,1010,-370),(-110,355,1030)),1,0,39⟩
/-- Rotation entry 595 in the panel certificates modulo 73. -/
noncomputable def e73x595 : Entry := ⟨((130,595,910),(1085,-130,-70),(70,910,-605)),1,0,43⟩
/-- Rotation entry 596 in the panel certificates modulo 73. -/
noncomputable def e73x596 : Entry := ⟨((-355,1010,230),(-110,205,-1070),(-1030,-370,35)),1,0,44⟩
/-- Rotation entry 597 in the panel certificates modulo 73. -/
noncomputable def e73x597 : Entry := ⟨((-275,250,1030),(-950,-530,-125),(-470,925,-350)),1,0,56⟩
/-- Rotation entry 598 in the panel certificates modulo 73. -/
noncomputable def e73x598 : Entry := ⟨((755,310,730),(-70,1030,-365),(-790,205,730)),4,0,4⟩
/-- Rotation entry 599 in the panel certificates modulo 73. -/
noncomputable def e73x599 : Entry := ⟨((790,-70,755),(205,-1030,-310),(-730,-365,730)),4,0,32⟩
/-- Rotation entry 600 in the panel certificates modulo 73. -/
noncomputable def e73x600 : Entry := ⟨((-275,950,470),(1030,125,350),(250,530,-925)),4,0,36⟩
/-- Rotation entry 601 in the panel certificates modulo 73. -/
noncomputable def e73x601 : Entry := ⟨((205,110,1070),(1010,355,-230),(-370,1030,-35)),4,0,43⟩
/-- Rotation entry 602 in the panel certificates modulo 73. -/
noncomputable def e73x602 : Entry := ⟨((605,910,70),(-910,595,130),(70,-130,1085)),4,0,56⟩
/-- Rotation entry 603 in the panel certificates modulo 73. -/
noncomputable def e73x603 : Entry := ⟨((945,360,420),(360,231,-1008),(-420,1008,81)),0,6,28⟩
/-- Rotation entry 604 in the panel certificates modulo 73. -/
noncomputable def e73x604 : Entry := ⟨((-855,-540,420),(420,-945,-360),(-540,120,-945)),0,0,41⟩
/-- Rotation entry 605 in the panel certificates modulo 73. -/
noncomputable def e73x605 : Entry := ⟨((-120,1080,-135),(-1080,-135,-120),(-135,120,1080)),0,0,73⟩
/-- Rotation entry 606 in the panel certificates modulo 73. -/
noncomputable def e73x606 : Entry := ⟨((-310,205,1030),(-730,730,-365),(755,790,70)),4,0,25⟩
/-- Rotation entry 607 in the panel certificates modulo 73. -/
noncomputable def e73x607 : Entry := ⟨((-595,-470,790),(890,-530,355),(-230,-835,-670)),4,0,28⟩
/-- Rotation entry 608 in the panel certificates modulo 73. -/
noncomputable def e73x608 : Entry := ⟨((130,-70,1085),(595,-910,-130),(910,605,-70)),4,0,45⟩
/-- Rotation entry 609 in the panel certificates modulo 73. -/
noncomputable def e73x609 : Entry := ⟨((-350,-925,470),(1030,-250,275),(-125,530,950)),4,0,51⟩
/-- Rotation entry 610 in the panel certificates modulo 73. -/
noncomputable def e73x610 : Entry := ⟨((770,370,685),(-190,-845,670),(-755,590,530)),4,0,69⟩
/-- Rotation entry 611 in the panel certificates modulo 73. -/
noncomputable def e73x611 : Entry := ⟨((-590,530,755),(-845,-670,-190),(-370,685,-770)),4,0,72⟩
/-- Rotation entry 612 in the panel certificates modulo 73. -/
noncomputable def e73x612 : Entry := ⟨((-825,-720,0),(576,-660,-657),(432,-495,876)),0,2,1⟩
/-- Rotation entry 613 in the panel certificates modulo 73. -/
noncomputable def e73x613 : Entry := ⟨((36,660,873),(1065,180,-180),(-252,855,-636)),0,2,15⟩
/-- Rotation entry 614 in the panel certificates modulo 73. -/
noncomputable def e73x614 : Entry := ⟨((660,-180,855),(-36,1065,252),(-873,-180,636)),0,2,54⟩
/-- Rotation entry 615 in the panel certificates modulo 73. -/
noncomputable def e73x615 : Entry := ⟨((657,0,876),(660,720,-495),(-576,825,432)),0,2,55⟩
/-- Rotation entry 616 in the panel certificates modulo 73. -/
noncomputable def e73x616 : Entry := ⟨((-660,-495,720),(-369,-660,-792),(-792,720,-231)),0,2,56⟩
/-- Rotation entry 617 in the panel certificates modulo 73. -/
noncomputable def e73x617 : Entry := ⟨((-910,130,595),(419,910,442),(-442,595,-806)),4,2,62⟩
/-- Rotation entry 618 in the panel certificates modulo 73. -/
noncomputable def e73x618 : Entry := ⟨((-590,530,755),(-370,685,-770),(-845,-670,-190)),4,0,72⟩
/-- Rotation entry 619 in the panel certificates modulo 73. -/
noncomputable def e73x619 : Entry := ⟨((-685,-770,370),(530,-755,-590),(-670,190,-845)),4,0,73⟩
/-- Rotation entry 620 in the panel certificates modulo 73. -/
noncomputable def e73x620 : Entry := ⟨((135,-120,1080),(552,945,36),(936,-540,-177)),0,2,69⟩
/-- Rotation entry 621 in the panel certificates modulo 73. -/
noncomputable def e73x621 : Entry := ⟨((-910,130,595),(-442,595,-806),(419,910,442)),4,2,62⟩
/-- Rotation entry 622 in the panel certificates modulo 73. -/
noncomputable def e73x622 : Entry := ⟨((-790,-755,70),(205,-310,-1030),(730,-730,365)),4,0,26⟩
/-- Rotation entry 623 in the panel certificates modulo 73. -/
noncomputable def e73x623 : Entry := ⟨((-595,-470,790),(230,835,670),(-890,530,-355)),4,0,28⟩
/-- Rotation entry 624 in the panel certificates modulo 73. -/
noncomputable def e73x624 : Entry := ⟨((1041,-180,288),(180,-495,-960),(-288,-960,441)),0,2,62⟩
/-- Rotation entry 625 in the panel certificates modulo 73. -/
noncomputable def e73x625 : Entry := ⟨((-120,-1080,-135),(756,15,-792),(783,-180,744)),0,2,68⟩
/-- Rotation entry 626 in the panel certificates modulo 73. -/
noncomputable def e73x626 : Entry := ⟨((190,-670,845),(-770,-685,-370),(755,-530,-590)),4,0,74⟩
/-- Rotation entry 627 in the panel certificates modulo 73. -/
noncomputable def e73x627 : Entry := ⟨((-783,-120,756),(-180,1080,-15),(-744,-135,-792)),0,2,16⟩
/-- Rotation entry 628 in the panel certificates modulo 73. -/
noncomputable def e73x628 : Entry := ⟨((-945,-120,540),(-552,135,-936),(-36,1080,177)),0,2,36⟩
/-- Rotation entry 629 in the panel certificates modulo 73. -/
noncomputable def e73x629 : Entry := ⟨((-323,-790,686),(-350,-595,-850),(-986,470,77)),4,2,68⟩
/-- Rotation entry 630 in the panel certificates modulo 73. -/
noncomputable def e73x630 : Entry := ⟨((730,730,365),(-365,-146,1022),(730,-803,146)),2,5,0⟩
/-- Rotation entry 631 in the panel certificates modulo 73. -/
noncomputable def e73x631 : Entry := ⟨((803,-146,-730),(-730,-365,-730),(146,-1022,365)),3,1,0⟩
/-- Rotation entry 632 in the panel certificates modulo 73. -/
noncomputable def e73x632 : Entry := ⟨((803,-146,730),(146,-1022,-365),(730,365,-730)),4,1,0⟩
/-- Rotation entry 633 in the panel certificates modulo 73. -/
noncomputable def e73x633 : Entry := ⟨((420,945,-360),(540,120,945),(855,-540,-420)),0,0,22⟩
/-- Rotation entry 634 in the panel certificates modulo 73. -/
noncomputable def e73x634 : Entry := ⟨((540,855,-420),(120,-540,-945),(945,-420,360)),0,0,24⟩
/-- Rotation entry 635 in the panel certificates modulo 73. -/
noncomputable def e73x635 : Entry := ⟨((540,-420,-855),(-945,-360,-420),(-120,945,-540)),0,0,28⟩
/-- Rotation entry 636 in the panel certificates modulo 73. -/
noncomputable def e73x636 : Entry := ⟨((945,540,-120),(-420,855,540),(-360,420,-945)),0,0,30⟩
/-- Rotation entry 637 in the panel certificates modulo 73. -/
noncomputable def e73x637 : Entry := ⟨((945,360,-420),(-120,945,540),(-540,420,-855)),0,0,34⟩
/-- Rotation entry 638 in the panel certificates modulo 73. -/
noncomputable def e73x638 : Entry := ⟨((420,855,-540),(360,420,945),(945,-540,-120)),0,0,37⟩
/-- Rotation entry 639 in the panel certificates modulo 73. -/
noncomputable def e73x639 : Entry := ⟨((720,-660,-495),(-660,-855,180),(-495,180,-960)),0,0,47⟩
/-- Rotation entry 640 in the panel certificates modulo 73. -/
noncomputable def e73x640 : Entry := ⟨((720,495,-660),(-495,960,180),(660,180,855)),0,0,50⟩
/-- Rotation entry 641 in the panel certificates modulo 73. -/
noncomputable def e73x641 : Entry := ⟨((660,180,-855),(-495,960,-180),(-720,-495,-660)),0,0,51⟩
/-- Rotation entry 642 in the panel certificates modulo 73. -/
noncomputable def e73x642 : Entry := ⟨((660,720,-495),(-855,660,-180),(-180,-495,-960)),0,0,55⟩
/-- Rotation entry 643 in the panel certificates modulo 73. -/
noncomputable def e73x643 : Entry := ⟨((660,-495,-720),(-180,-960,495),(-855,-180,-660)),0,0,58⟩
/-- Rotation entry 644 in the panel certificates modulo 73. -/
noncomputable def e73x644 : Entry := ⟨((495,660,-720),(-180,855,660),(960,-180,495)),0,0,64⟩
/-- Rotation entry 645 in the panel certificates modulo 73. -/
noncomputable def e73x645 : Entry := ⟨((135,120,-1080),(120,1080,135),(1080,-135,120)),0,0,68⟩
/-- Rotation entry 646 in the panel certificates modulo 73. -/
noncomputable def e73x646 : Entry := ⟨((835,470,-530),(-230,-595,-890),(670,-790,355)),3,0,5⟩
/-- Rotation entry 647 in the panel certificates modulo 73. -/
noncomputable def e73x647 : Entry := ⟨((845,-650,-250),(-650,-595,-650),(-250,-650,845)),3,0,7⟩
/-- Rotation entry 648 in the panel certificates modulo 73. -/
noncomputable def e73x648 : Entry := ⟨((605,-770,-490),(-490,-770,605),(770,115,770)),3,0,9⟩
/-- Rotation entry 649 in the panel certificates modulo 73. -/
noncomputable def e73x649 : Entry := ⟨((670,-355,790),(-230,890,595),(835,530,-470)),3,0,10⟩
/-- Rotation entry 650 in the panel certificates modulo 73. -/
noncomputable def e73x650 : Entry := ⟨((845,250,650),(-650,650,595),(250,845,-650)),3,0,12⟩
/-- Rotation entry 651 in the panel certificates modulo 73. -/
noncomputable def e73x651 : Entry := ⟨((650,250,845),(-595,-650,650),(650,-845,-250)),3,0,14⟩
/-- Rotation entry 652 in the panel certificates modulo 73. -/
noncomputable def e73x652 : Entry := ⟨((770,-605,-490),(-115,-770,770),(-770,-490,-605)),3,0,15⟩
/-- Rotation entry 653 in the panel certificates modulo 73. -/
noncomputable def e73x653 : Entry := ⟨((365,70,-1030),(-730,790,-205),(730,755,310)),3,0,18⟩
/-- Rotation entry 654 in the panel certificates modulo 73. -/
noncomputable def e73x654 : Entry := ⟨((365,730,-730),(70,755,790),(1030,-310,205)),3,0,19⟩
/-- Rotation entry 655 in the panel certificates modulo 73. -/
noncomputable def e73x655 : Entry := ⟨((670,-835,-230),(-790,-470,-595),(355,530,-890)),3,0,21⟩
/-- Rotation entry 656 in the panel certificates modulo 73. -/
noncomputable def e73x656 : Entry := ⟨((230,-1070,35),(-355,-110,-1030),(1010,205,-370)),3,0,23⟩
/-- Rotation entry 657 in the panel certificates modulo 73. -/
noncomputable def e73x657 : Entry := ⟨((835,230,670),(-530,890,355),(470,595,-790)),3,0,27⟩
/-- Rotation entry 658 in the panel certificates modulo 73. -/
noncomputable def e73x658 : Entry := ⟨((835,-670,-230),(-530,-355,-890),(-470,-790,595)),3,0,32⟩
/-- Rotation entry 659 in the panel certificates modulo 73. -/
noncomputable def e73x659 : Entry := ⟨((730,-730,-365),(-755,-790,70),(310,-205,1030)),3,0,35⟩
/-- Rotation entry 660 in the panel certificates modulo 73. -/
noncomputable def e73x660 : Entry := ⟨((910,-70,-605),(130,1085,70),(-595,130,-910)),3,0,44⟩
/-- Rotation entry 661 in the panel certificates modulo 73. -/
noncomputable def e73x661 : Entry := ⟨((925,470,-350),(-250,-275,-1030),(530,-950,125)),3,0,48⟩
/-- Rotation entry 662 in the panel certificates modulo 73. -/
noncomputable def e73x662 : Entry := ⟨((1030,275,250),(125,-950,530),(350,-470,-925)),3,0,52⟩
/-- Rotation entry 663 in the panel certificates modulo 73. -/
noncomputable def e73x663 : Entry := ⟨((530,670,-685),(755,190,770),(590,-845,-370)),3,0,53⟩
/-- Rotation entry 664 in the panel certificates modulo 73. -/
noncomputable def e73x664 : Entry := ⟨((910,-130,595),(-70,-1085,-130),(605,70,-910)),3,0,60⟩
/-- Rotation entry 665 in the panel certificates modulo 73. -/
noncomputable def e73x665 : Entry := ⟨((845,370,590),(-670,685,530),(-190,-770,755)),3,0,61⟩
/-- Rotation entry 666 in the panel certificates modulo 73. -/
noncomputable def e73x666 : Entry := ⟨((685,-670,-530),(-770,-190,-755),(370,845,-590)),3,0,65⟩
/-- Rotation entry 667 in the panel certificates modulo 73. -/
noncomputable def e73x667 : Entry := ⟨((850,350,595),(350,595,-850),(595,-850,-350)),3,0,72⟩
/-- Rotation entry 668 in the panel certificates modulo 73. -/
noncomputable def e73x668 : Entry := ⟨((755,-590,530),(-190,-845,-670),(770,370,-685)),3,0,73⟩
/-- Rotation entry 669 in the panel certificates modulo 73. -/
noncomputable def e73x669 : Entry := ⟨((70,365,-1030),(-755,-730,-310),(790,-730,-205)),4,0,3⟩
/-- Rotation entry 670 in the panel certificates modulo 73. -/
noncomputable def e73x670 : Entry := ⟨((790,-355,-670),(-595,-890,-230),(470,-530,835)),4,0,7⟩
/-- Rotation entry 671 in the panel certificates modulo 73. -/
noncomputable def e73x671 : Entry := ⟨((770,-770,115),(-490,-605,-770),(-605,-490,770)),4,0,12⟩
/-- Rotation entry 672 in the panel certificates modulo 73. -/
noncomputable def e73x672 : Entry := ⟨((890,595,-230),(-530,470,-835),(355,-790,-670)),4,0,14⟩
/-- Rotation entry 673 in the panel certificates modulo 73. -/
noncomputable def e73x673 : Entry := ⟨((950,-470,-275),(125,-350,1030),(-530,-925,-250)),4,0,29⟩
/-- Rotation entry 674 in the panel certificates modulo 73. -/
noncomputable def e73x674 : Entry := ⟨((1010,355,-230),(205,110,1070),(370,-1030,35)),4,0,43⟩
/-- Rotation entry 675 in the panel certificates modulo 73. -/
noncomputable def e73x675 : Entry := ⟨((925,350,470),(250,-1030,275),(530,-125,-950)),4,0,44⟩
/-- Rotation entry 676 in the panel certificates modulo 73. -/
noncomputable def e73x676 : Entry := ⟨((370,35,-1030),(-1010,230,-355),(-205,-1070,-110)),4,0,52⟩
/-- Rotation entry 677 in the panel certificates modulo 73. -/
noncomputable def e73x677 : Entry := ⟨((950,-530,-125),(275,250,1030),(-470,-925,350)),4,0,61⟩
/-- Rotation entry 678 in the panel certificates modulo 73. -/
noncomputable def e73x678 : Entry := ⟨((595,-130,-910),(-910,70,-605),(130,1085,-70)),4,0,63⟩
/-- Rotation entry 679 in the panel certificates modulo 73. -/
noncomputable def e73x679 : Entry := ⟨((685,530,-670),(-370,-590,-845),(770,-755,190)),4,0,66⟩
/-- Rotation entry 680 in the panel certificates modulo 73. -/
noncomputable def e73x680 : Entry := ⟨((685,-370,770),(-670,-845,190),(530,-590,-755)),4,0,70⟩
/-- Rotation entry 681 in the panel certificates modulo 73. -/
noncomputable def e73x681 : Entry := ⟨((850,-595,350),(-595,-350,850),(-350,-850,-595)),4,0,71⟩
/-- Rotation entry 682 in the panel certificates modulo 73. -/
noncomputable def e73x682 : Entry := ⟨((825,720,0),(-432,495,876),(576,-660,657)),0,3,1⟩
/-- Rotation entry 683 in the panel certificates modulo 73. -/
noncomputable def e73x683 : Entry := ⟨((873,-660,36),(-636,-855,-252),(-180,-180,1065)),0,3,5⟩
/-- Rotation entry 684 in the panel certificates modulo 73. -/
noncomputable def e73x684 : Entry := ⟨((756,-120,-783),(-792,-135,-744),(15,-1080,180)),0,3,6⟩
/-- Rotation entry 685 in the panel certificates modulo 73. -/
noncomputable def e73x685 : Entry := ⟨((972,495,-96),(-504,960,-153),(-15,-180,-1080)),0,3,10⟩
/-- Rotation entry 686 in the panel certificates modulo 73. -/
noncomputable def e73x686 : Entry := ⟨((180,-180,-1065),(-873,-660,-36),(636,-855,252)),0,3,11⟩
/-- Rotation entry 687 in the panel certificates modulo 73. -/
noncomputable def e73x687 : Entry := ⟨((783,120,756),(-180,1080,15),(744,135,-792)),0,3,15⟩
/-- Rotation entry 688 in the panel certificates modulo 73. -/
noncomputable def e73x688 : Entry := ⟨((1065,180,180),(36,660,-873),(-252,855,636)),0,3,16⟩
/-- Rotation entry 689 in the panel certificates modulo 73. -/
noncomputable def e73x689 : Entry := ⟨((657,660,-576),(0,720,825),(876,-495,432)),0,3,18⟩
/-- Rotation entry 690 in the panel certificates modulo 73. -/
noncomputable def e73x690 : Entry := ⟨((972,-180,-471),(-279,660,-828),(-420,-855,-540)),0,3,23⟩
/-- Rotation entry 691 in the panel certificates modulo 73. -/
noncomputable def e73x691 : Entry := ⟨((945,420,-360),(-228,945,504),(504,-360,903)),0,3,29⟩
/-- Rotation entry 692 in the panel certificates modulo 73. -/
noncomputable def e73x692 : Entry := ⟨((420,-855,540),(279,660,828),(972,180,-471)),0,3,32⟩
/-- Rotation entry 693 in the panel certificates modulo 73. -/
noncomputable def e73x693 : Entry := ⟨((-120,-945,-540),(-432,540,-849),(999,120,-432)),0,3,35⟩
/-- Rotation entry 694 in the panel certificates modulo 73. -/
noncomputable def e73x694 : Entry := ⟨((873,180,636),(-660,180,855),(-36,1065,-252)),0,3,43⟩
/-- Rotation entry 695 in the panel certificates modulo 73. -/
noncomputable def e73x695 : Entry := ⟨((960,180,495),(-153,1080,-96),(-504,15,972)),0,3,48⟩
/-- Rotation entry 696 in the panel certificates modulo 73. -/
noncomputable def e73x696 : Entry := ⟨((495,-180,-960),(-96,-1080,153),(972,-15,504)),0,3,53⟩
/-- Rotation entry 697 in the panel certificates modulo 73. -/
noncomputable def e73x697 : Entry := ⟨((576,-825,432),(-660,-720,-495),(657,0,-876)),0,3,57⟩
/-- Rotation entry 698 in the panel certificates modulo 73. -/
noncomputable def e73x698 : Entry := ⟨((369,660,-792),(660,495,720),(792,-720,-231)),0,3,59⟩
/-- Rotation entry 699 in the panel certificates modulo 73. -/
noncomputable def e73x699 : Entry := ⟨((495,-720,-660),(-876,0,-657),(432,825,-576)),0,3,66⟩
/-- Rotation entry 700 in the panel certificates modulo 73. -/
noncomputable def e73x700 : Entry := ⟨((783,-180,-744),(-756,-15,-792),(120,1080,-135)),0,3,72⟩
/-- Rotation entry 701 in the panel certificates modulo 73. -/
noncomputable def e73x701 : Entry := ⟨((660,-657,-576),(-495,-876,432),(720,0,825)),0,5,3⟩
/-- Rotation entry 702 in the panel certificates modulo 73. -/
noncomputable def e73x702 : Entry := ⟨((855,540,420),(180,471,-972),(660,-828,-279)),0,5,19⟩
/-- Rotation entry 703 in the panel certificates modulo 73. -/
noncomputable def e73x703 : Entry := ⟨((855,684,12),(-420,540,-855),(540,-663,-684)),0,5,27⟩
/-- Rotation entry 704 in the panel certificates modulo 73. -/
noncomputable def e73x704 : Entry := ⟨((720,231,-792),(-660,792,-369),(-495,-720,-660)),0,5,63⟩
/-- Rotation entry 705 in the panel certificates modulo 73. -/
noncomputable def e73x705 : Entry := ⟨((614,-890,173),(-877,-530,386),(230,355,1010)),3,3,56⟩
/-- Rotation entry 706 in the panel certificates modulo 73. -/
noncomputable def e73x706 : Entry := ⟨((950,211,-502),(125,898,614),(-530,590,-755)),3,5,71⟩
/-- Rotation entry 707 in the panel certificates modulo 73. -/
noncomputable def e73x707 : Entry := ⟨((835,530,470),(-398,-250,989),(586,-925,2)),4,3,9⟩
/-- Rotation entry 708 in the panel certificates modulo 73. -/
noncomputable def e73x708 : Entry := ⟨((674,-755,418),(-782,-310,701),(365,730,730)),4,3,21⟩
/-- Rotation entry 709 in the panel certificates modulo 73. -/
noncomputable def e73x709 : Entry := ⟨((365,-1022,-146),(70,-130,1085),(1030,371,-22)),4,5,56⟩
/-- Rotation entry 710 in the panel certificates modulo 73. -/
noncomputable def e73x710 : Entry := ⟨((730,365,-730),(730,146,803),(365,-1022,-146)),4,5,0⟩
/-- Rotation entry 711 in the panel certificates modulo 73. -/
noncomputable def e73x711 : Entry := ⟨((730,146,-803),(-365,1022,-146),(-730,-365,-730)),3,6,0⟩
/-- Rotation entry 712 in the panel certificates modulo 73. -/
noncomputable def e73x712 : Entry := ⟨((-803,-146,730),(-146,-1022,-365),(-730,365,-730)),1,4,0⟩
/-- Rotation entry 713 in the panel certificates modulo 73. -/
noncomputable def e73x713 : Entry := ⟨((-803,-146,-730),(730,-365,-730),(-146,-1022,365)),2,4,0⟩
/-- Rotation entry 714 in the panel certificates modulo 73. -/
noncomputable def e73x714 : Entry := ⟨((-730,730,365),(365,-146,1022),(-730,-803,146)),3,5,0⟩
/-- Rotation entry 715 in the panel certificates modulo 73. -/
noncomputable def e73x715 : Entry := ⟨((-420,945,-360),(-540,120,945),(-855,-540,-420)),0,0,19⟩
/-- Rotation entry 716 in the panel certificates modulo 73. -/
noncomputable def e73x716 : Entry := ⟨((-945,540,-120),(420,855,540),(360,420,-945)),0,0,23⟩
/-- Rotation entry 717 in the panel certificates modulo 73. -/
noncomputable def e73x717 : Entry := ⟨((-540,-420,-855),(945,-360,-420),(120,945,-540)),0,0,25⟩
/-- Rotation entry 718 in the panel certificates modulo 73. -/
noncomputable def e73x718 : Entry := ⟨((-540,855,-420),(-120,-540,-945),(-945,-420,360)),0,0,29⟩
/-- Rotation entry 719 in the panel certificates modulo 73. -/
noncomputable def e73x719 : Entry := ⟨((-420,855,-540),(-360,420,945),(-945,-540,-120)),0,0,32⟩
/-- Rotation entry 720 in the panel certificates modulo 73. -/
noncomputable def e73x720 : Entry := ⟨((-945,360,-420),(120,945,540),(540,420,-855)),0,0,35⟩
/-- Rotation entry 721 in the panel certificates modulo 73. -/
noncomputable def e73x721 : Entry := ⟨((-720,495,-660),(495,960,180),(-660,180,855)),0,0,43⟩
/-- Rotation entry 722 in the panel certificates modulo 73. -/
noncomputable def e73x722 : Entry := ⟨((-720,-660,-495),(660,-855,180),(495,180,-960)),0,0,46⟩
/-- Rotation entry 723 in the panel certificates modulo 73. -/
noncomputable def e73x723 : Entry := ⟨((-660,180,-855),(495,960,-180),(720,-495,-660)),0,0,54⟩
/-- Rotation entry 724 in the panel certificates modulo 73. -/
noncomputable def e73x724 : Entry := ⟨((-660,-495,-720),(180,-960,495),(855,-180,-660)),0,0,59⟩
/-- Rotation entry 725 in the panel certificates modulo 73. -/
noncomputable def e73x725 : Entry := ⟨((-660,720,-495),(855,660,-180),(180,-495,-960)),0,0,62⟩
/-- Rotation entry 726 in the panel certificates modulo 73. -/
noncomputable def e73x726 : Entry := ⟨((-495,660,-720),(180,855,660),(-960,-180,495)),0,0,65⟩
/-- Rotation entry 727 in the panel certificates modulo 73. -/
noncomputable def e73x727 : Entry := ⟨((-135,120,-1080),(-120,1080,135),(-1080,-135,120)),0,0,69⟩
/-- Rotation entry 728 in the panel certificates modulo 73. -/
noncomputable def e73x728 : Entry := ⟨((-70,365,-1030),(755,-730,-310),(-790,-730,-205)),1,0,2⟩
/-- Rotation entry 729 in the panel certificates modulo 73. -/
noncomputable def e73x729 : Entry := ⟨((-770,-770,115),(490,-605,-770),(605,-490,770)),1,0,5⟩
/-- Rotation entry 730 in the panel certificates modulo 73. -/
noncomputable def e73x730 : Entry := ⟨((-790,-355,-670),(595,-890,-230),(-470,-530,835)),1,0,10⟩
/-- Rotation entry 731 in the panel certificates modulo 73. -/
noncomputable def e73x731 : Entry := ⟨((-890,595,-230),(530,470,-835),(-355,-790,-670)),1,0,15⟩
/-- Rotation entry 732 in the panel certificates modulo 73. -/
noncomputable def e73x732 : Entry := ⟨((-950,-470,-275),(-125,-350,1030),(530,-925,-250)),1,0,24⟩
/-- Rotation entry 733 in the panel certificates modulo 73. -/
noncomputable def e73x733 : Entry := ⟨((-925,350,470),(-250,-1030,275),(-530,-125,-950)),1,0,49⟩
/-- Rotation entry 734 in the panel certificates modulo 73. -/
noncomputable def e73x734 : Entry := ⟨((-1010,355,-230),(-205,110,1070),(-370,-1030,35)),1,0,50⟩
/-- Rotation entry 735 in the panel certificates modulo 73. -/
noncomputable def e73x735 : Entry := ⟨((-370,35,-1030),(1010,230,-355),(205,-1070,-110)),1,0,53⟩
/-- Rotation entry 736 in the panel certificates modulo 73. -/
noncomputable def e73x736 : Entry := ⟨((-950,-530,-125),(-275,250,1030),(470,-925,350)),1,0,56⟩
/-- Rotation entry 737 in the panel certificates modulo 73. -/
noncomputable def e73x737 : Entry := ⟨((-685,530,-670),(370,-590,-845),(-770,-755,190)),1,0,63⟩
/-- Rotation entry 738 in the panel certificates modulo 73. -/
noncomputable def e73x738 : Entry := ⟨((-595,-130,-910),(910,70,-605),(-130,1085,-70)),1,0,66⟩
/-- Rotation entry 739 in the panel certificates modulo 73. -/
noncomputable def e73x739 : Entry := ⟨((-685,-370,770),(670,-845,190),(-530,-590,-755)),1,0,67⟩
/-- Rotation entry 740 in the panel certificates modulo 73. -/
noncomputable def e73x740 : Entry := ⟨((-850,-595,350),(595,-350,850),(350,-850,-595)),1,0,74⟩
/-- Rotation entry 741 in the panel certificates modulo 73. -/
noncomputable def e73x741 : Entry := ⟨((-845,250,650),(650,650,595),(-250,845,-650)),2,0,5⟩
/-- Rotation entry 742 in the panel certificates modulo 73. -/
noncomputable def e73x742 : Entry := ⟨((-670,-355,790),(230,890,595),(-835,530,-470)),2,0,7⟩
/-- Rotation entry 743 in the panel certificates modulo 73. -/
noncomputable def e73x743 : Entry := ⟨((-605,-770,-490),(490,-770,605),(-770,115,770)),2,0,8⟩
/-- Rotation entry 744 in the panel certificates modulo 73. -/
noncomputable def e73x744 : Entry := ⟨((-845,-650,-250),(650,-595,-650),(250,-650,845)),2,0,10⟩
/-- Rotation entry 745 in the panel certificates modulo 73. -/
noncomputable def e73x745 : Entry := ⟨((-835,470,-530),(230,-595,-890),(-670,-790,355)),2,0,12⟩
/-- Rotation entry 746 in the panel certificates modulo 73. -/
noncomputable def e73x746 : Entry := ⟨((-770,-605,-490),(115,-770,770),(770,-490,-605)),2,0,14⟩
/-- Rotation entry 747 in the panel certificates modulo 73. -/
noncomputable def e73x747 : Entry := ⟨((-650,250,845),(595,-650,650),(-650,-845,-250)),2,0,15⟩
/-- Rotation entry 748 in the panel certificates modulo 73. -/
noncomputable def e73x748 : Entry := ⟨((-365,70,-1030),(730,790,-205),(-730,755,310)),2,0,18⟩
/-- Rotation entry 749 in the panel certificates modulo 73. -/
noncomputable def e73x749 : Entry := ⟨((-670,-835,-230),(790,-470,-595),(-355,530,-890)),2,0,20⟩
/-- Rotation entry 750 in the panel certificates modulo 73. -/
noncomputable def e73x750 : Entry := ⟨((-365,730,-730),(-70,755,790),(-1030,-310,205)),2,0,22⟩
/-- Rotation entry 751 in the panel certificates modulo 73. -/
noncomputable def e73x751 : Entry := ⟨((-835,230,670),(530,890,355),(-470,595,-790)),2,0,26⟩
/-- Rotation entry 752 in the panel certificates modulo 73. -/
noncomputable def e73x752 : Entry := ⟨((-230,-1070,35),(355,-110,-1030),(-1010,205,-370)),2,0,30⟩
/-- Rotation entry 753 in the panel certificates modulo 73. -/
noncomputable def e73x753 : Entry := ⟨((-730,-730,-365),(755,-790,70),(-310,-205,1030)),2,0,34⟩
/-- Rotation entry 754 in the panel certificates modulo 73. -/
noncomputable def e73x754 : Entry := ⟨((-835,-670,-230),(530,-355,-890),(470,-790,595)),2,0,37⟩
/-- Rotation entry 755 in the panel certificates modulo 73. -/
noncomputable def e73x755 : Entry := ⟨((-925,470,-350),(250,-275,-1030),(-530,-950,125)),2,0,45⟩
/-- Rotation entry 756 in the panel certificates modulo 73. -/
noncomputable def e73x756 : Entry := ⟨((-910,-70,-605),(-130,1085,70),(595,130,-910)),2,0,49⟩
/-- Rotation entry 757 in the panel certificates modulo 73. -/
noncomputable def e73x757 : Entry := ⟨((-530,670,-685),(-755,190,770),(-590,-845,-370)),2,0,52⟩
/-- Rotation entry 758 in the panel certificates modulo 73. -/
noncomputable def e73x758 : Entry := ⟨((-1030,275,250),(-125,-950,530),(-350,-470,-925)),2,0,53⟩
/-- Rotation entry 759 in the panel certificates modulo 73. -/
noncomputable def e73x759 : Entry := ⟨((-845,370,590),(670,685,530),(190,-770,755)),2,0,56⟩
/-- Rotation entry 760 in the panel certificates modulo 73. -/
noncomputable def e73x760 : Entry := ⟨((-910,-130,595),(70,-1085,-130),(-605,70,-910)),2,0,57⟩
/-- Rotation entry 761 in the panel certificates modulo 73. -/
noncomputable def e73x761 : Entry := ⟨((-685,-670,-530),(770,-190,-755),(-370,845,-590)),2,0,64⟩
/-- Rotation entry 762 in the panel certificates modulo 73. -/
noncomputable def e73x762 : Entry := ⟨((-755,-590,530),(190,-845,-670),(-770,370,-685)),2,0,72⟩
/-- Rotation entry 763 in the panel certificates modulo 73. -/
noncomputable def e73x763 : Entry := ⟨((-850,350,595),(-350,595,-850),(-595,-850,-350)),2,0,73⟩
/-- Rotation entry 764 in the panel certificates modulo 73. -/
noncomputable def e73x764 : Entry := ⟨((-825,720,0),(432,495,876),(-576,-660,657)),0,2,4⟩
/-- Rotation entry 765 in the panel certificates modulo 73. -/
noncomputable def e73x765 : Entry := ⟨((-180,-180,-1065),(873,-660,-36),(-636,-855,252)),0,2,6⟩
/-- Rotation entry 766 in the panel certificates modulo 73. -/
noncomputable def e73x766 : Entry := ⟨((-972,495,-96),(504,960,-153),(15,-180,-1080)),0,2,7⟩
/-- Rotation entry 767 in the panel certificates modulo 73. -/
noncomputable def e73x767 : Entry := ⟨((-756,-120,-783),(792,-135,-744),(-15,-1080,180)),0,2,11⟩
/-- Rotation entry 768 in the panel certificates modulo 73. -/
noncomputable def e73x768 : Entry := ⟨((-873,-660,36),(636,-855,-252),(180,-180,1065)),0,2,12⟩
/-- Rotation entry 769 in the panel certificates modulo 73. -/
noncomputable def e73x769 : Entry := ⟨((-1065,180,180),(-36,660,-873),(252,855,636)),0,2,13⟩
/-- Rotation entry 770 in the panel certificates modulo 73. -/
noncomputable def e73x770 : Entry := ⟨((-783,120,756),(180,1080,15),(-744,135,-792)),0,2,14⟩
/-- Rotation entry 771 in the panel certificates modulo 73. -/
noncomputable def e73x771 : Entry := ⟨((-657,660,-576),(0,720,825),(-876,-495,432)),0,2,18⟩
/-- Rotation entry 772 in the panel certificates modulo 73. -/
noncomputable def e73x772 : Entry := ⟨((-945,420,-360),(228,945,504),(-504,-360,903)),0,2,24⟩
/-- Rotation entry 773 in the panel certificates modulo 73. -/
noncomputable def e73x773 : Entry := ⟨((-972,-180,-471),(279,660,-828),(420,-855,-540)),0,2,30⟩
/-- Rotation entry 774 in the panel certificates modulo 73. -/
noncomputable def e73x774 : Entry := ⟨((120,-945,-540),(432,540,-849),(-999,120,-432)),0,2,34⟩
/-- Rotation entry 775 in the panel certificates modulo 73. -/
noncomputable def e73x775 : Entry := ⟨((-420,-855,540),(-279,660,828),(-972,180,-471)),0,2,37⟩
/-- Rotation entry 776 in the panel certificates modulo 73. -/
noncomputable def e73x776 : Entry := ⟨((-960,180,495),(153,1080,-96),(504,15,972)),0,2,45⟩
/-- Rotation entry 777 in the panel certificates modulo 73. -/
noncomputable def e73x777 : Entry := ⟨((-873,180,636),(660,180,855),(36,1065,-252)),0,2,50⟩
/-- Rotation entry 778 in the panel certificates modulo 73. -/
noncomputable def e73x778 : Entry := ⟨((-495,-180,-960),(96,-1080,153),(-972,-15,504)),0,2,52⟩
/-- Rotation entry 779 in the panel certificates modulo 73. -/
noncomputable def e73x779 : Entry := ⟨((-369,660,-792),(-660,495,720),(-792,-720,-231)),0,2,58⟩
/-- Rotation entry 780 in the panel certificates modulo 73. -/
noncomputable def e73x780 : Entry := ⟨((-576,-825,432),(660,-720,-495),(-657,0,-876)),0,2,60⟩
/-- Rotation entry 781 in the panel certificates modulo 73. -/
noncomputable def e73x781 : Entry := ⟨((-495,-720,-660),(876,0,-657),(-432,825,-576)),0,2,63⟩
/-- Rotation entry 782 in the panel certificates modulo 73. -/
noncomputable def e73x782 : Entry := ⟨((-783,-180,-744),(756,-15,-792),(-120,1080,-135)),0,2,73⟩
/-- Rotation entry 783 in the panel certificates modulo 73. -/
noncomputable def e73x783 : Entry := ⟨((-660,-657,-576),(495,-876,432),(-720,0,825)),0,5,2⟩
/-- Rotation entry 784 in the panel certificates modulo 73. -/
noncomputable def e73x784 : Entry := ⟨((-855,540,420),(-180,471,-972),(-660,-828,-279)),0,5,22⟩
/-- Rotation entry 785 in the panel certificates modulo 73. -/
noncomputable def e73x785 : Entry := ⟨((-855,684,12),(420,540,-855),(-540,-663,-684)),0,5,26⟩
/-- Rotation entry 786 in the panel certificates modulo 73. -/
noncomputable def e73x786 : Entry := ⟨((-720,231,-792),(660,792,-369),(495,-720,-660)),0,5,66⟩
/-- Rotation entry 787 in the panel certificates modulo 73. -/
noncomputable def e73x787 : Entry := ⟨((-835,530,470),(398,-250,989),(-586,-925,2)),1,2,8⟩
/-- Rotation entry 788 in the panel certificates modulo 73. -/
noncomputable def e73x788 : Entry := ⟨((-674,-755,418),(782,-310,701),(-365,730,730)),1,2,20⟩
/-- Rotation entry 789 in the panel certificates modulo 73. -/
noncomputable def e73x789 : Entry := ⟨((-670,530,-685),(790,19,-758),(-355,-958,-394)),1,5,57⟩
/-- Rotation entry 790 in the panel certificates modulo 73. -/
noncomputable def e73x790 : Entry := ⟨((-614,-890,173),(877,-530,386),(-230,355,1010)),2,2,61⟩
/-- Rotation entry 791 in the panel certificates modulo 73. -/
noncomputable def e73x791 : Entry := ⟨((-950,211,-502),(-125,898,614),(530,590,-755)),2,5,74⟩
/-- Rotation entry 792 in the panel certificates modulo 73. -/
noncomputable def e73x792 : Entry := ⟨((-730,365,-730),(-730,146,803),(-365,-1022,-146)),1,5,0⟩
/-- Rotation entry 793 in the panel certificates modulo 73. -/
noncomputable def e73x793 : Entry := ⟨((-730,146,-803),(365,1022,-146),(730,-365,-730)),2,6,0⟩
/-- Rotation entry 794 in the panel certificates modulo 73. -/
noncomputable def e73x794 : Entry := ⟨((-530,-125,950),(250,1030,275),(925,-350,470)),2,0,66⟩
/-- Rotation entry 795 in the panel certificates modulo 73. -/
noncomputable def e73x795 : Entry := ⟨((-504,-945,228),(360,-420,-945),(903,-360,504)),0,2,32⟩
/-- Rotation entry 796 in the panel certificates modulo 73. -/
noncomputable def e73x796 : Entry := ⟨((180,660,855),(-972,-279,420),(471,-828,540)),0,4,44⟩
/-- Rotation entry 797 in the panel certificates modulo 73. -/
noncomputable def e73x797 : Entry := ⟨((554,-205,922),(-845,370,590),(-422,-1010,29)),2,2,56⟩
/-- Rotation entry 798 in the panel certificates modulo 73. -/
noncomputable def e73x798 : Entry := ⟨((-470,-835,530),(-790,670,355),(595,230,890)),4,0,5⟩
/-- Rotation entry 799 in the panel certificates modulo 73. -/
noncomputable def e73x799 : Entry := ⟨((540,-120,-945),(-849,432,-540),(-432,-999,-120)),0,4,19⟩
/-- Rotation entry 800 in the panel certificates modulo 73. -/
noncomputable def e73x800 : Entry := ⟨((96,-153,1080),(972,504,-15),(495,-960,-180)),0,4,50⟩
/-- Rotation entry 801 in the panel certificates modulo 73. -/
noncomputable def e73x801 : Entry := ⟨((252,-36,-1065),(855,660,180),(636,-873,180)),0,4,60⟩
/-- Rotation entry 802 in the panel certificates modulo 73. -/
noncomputable def e73x802 : Entry := ⟨((720,0,825),(-660,-657,576),(495,-876,-432)),0,6,3⟩
/-- Rotation entry 803 in the panel certificates modulo 73. -/
noncomputable def e73x803 : Entry := ⟨((1080,15,180),(-135,792,744),(120,756,-783)),0,6,11⟩
/-- Rotation entry 804 in the panel certificates modulo 73. -/
noncomputable def e73x804 : Entry := ⟨((-670,-230,835),(-355,-890,-530),(790,-595,470)),4,0,22⟩
/-- Rotation entry 805 in the panel certificates modulo 73. -/
noncomputable def e73x805 : Entry := ⟨((370,-590,845),(-770,-755,-190),(685,-530,-670)),2,0,44⟩
/-- Rotation entry 806 in the panel certificates modulo 73. -/
noncomputable def e73x806 : Entry := ⟨((792,-744,-135),(-15,180,-1080),(756,783,120)),0,1,8⟩
/-- Rotation entry 807 in the panel certificates modulo 73. -/
noncomputable def e73x807 : Entry := ⟨((960,-495,180),(504,972,-15),(-153,96,1080)),0,1,44⟩
/-- Rotation entry 808 in the panel certificates modulo 73. -/
noncomputable def e73x808 : Entry := ⟨((-432,-576,825),(-876,657,0),(-495,-660,-720)),0,1,45⟩
/-- Rotation entry 809 in the panel certificates modulo 73. -/
noncomputable def e73x809 : Entry := ⟨((-783,-744,180),(-756,792,-15),(-120,-135,-1080)),0,1,71⟩
/-- Rotation entry 810 in the panel certificates modulo 73. -/
noncomputable def e73x810 : Entry := ⟨((-177,-540,-936),(-1080,120,135),(-36,-945,552)),0,2,67⟩
/-- Rotation entry 811 in the panel certificates modulo 73. -/
noncomputable def e73x811 : Entry := ⟨((903,-504,-360),(360,945,-420),(-504,-228,-945)),0,4,33⟩
/-- Rotation entry 812 in the panel certificates modulo 73. -/
noncomputable def e73x812 : Entry := ⟨((783,-744,-180),(756,792,15),(-120,135,-1080)),0,4,67⟩
/-- Rotation entry 813 in the panel certificates modulo 73. -/
noncomputable def e73x813 : Entry := ⟨((-552,36,945),(936,177,540),(135,-1080,120)),0,4,71⟩
/-- Rotation entry 814 in the panel certificates modulo 73. -/
noncomputable def e73x814 : Entry := ⟨((660,-792,-369),(-720,-231,-792),(495,720,-660)),0,6,44⟩
/-- Rotation entry 815 in the panel certificates modulo 73. -/
noncomputable def e73x815 : Entry := ⟨((-670,-835,-230),(-790,470,595),(-355,530,-890)),2,0,20⟩
/-- Rotation entry 816 in the panel certificates modulo 73. -/
noncomputable def e73x816 : Entry := ⟨((-744,-792,-135),(-180,-15,1080),(783,-756,120)),0,1,16⟩
/-- Rotation entry 817 in the panel certificates modulo 73. -/
noncomputable def e73x817 : Entry := ⟨((540,120,945),(936,135,-552),(177,-1080,36)),0,2,22⟩
/-- Rotation entry 818 in the panel certificates modulo 73. -/
noncomputable def e73x818 : Entry := ⟨((595,-650,650),(-650,250,845),(650,845,250)),2,0,15⟩
/-- Rotation entry 819 in the panel certificates modulo 73. -/
noncomputable def e73x819 : Entry := ⟨((-530,-125,950),(-925,350,-470),(-250,-1030,-275)),2,0,66⟩
/-- Rotation entry 820 in the panel certificates modulo 73. -/
noncomputable def e73x820 : Entry := ⟨((910,-595,-130),(-70,130,-1085),(-605,-910,-70)),4,0,56⟩
/-- Rotation entry 821 in the panel certificates modulo 73. -/
noncomputable def e73x821 : Entry := ⟨((110,-1070,205),(-1030,-35,370),(-355,-230,-1010)),4,0,64⟩
/-- Rotation entry 822 in the panel certificates modulo 73. -/
noncomputable def e73x822 : Entry := ⟨((-685,-530,670),(-770,755,-190),(-370,-590,-845)),4,0,66⟩
/-- Rotation entry 823 in the panel certificates modulo 73. -/
noncomputable def e73x823 : Entry := ⟨((360,-945,-420),(-231,360,-1008),(-1008,-420,81)),0,2,26⟩
/-- Rotation entry 824 in the panel certificates modulo 73. -/
noncomputable def e73x824 : Entry := ⟨((1008,-360,-231),(420,945,360),(81,-420,1008)),0,2,40⟩
/-- Rotation entry 825 in the panel certificates modulo 73. -/
noncomputable def e73x825 : Entry := ⟨((-180,-855,660),(-471,-540,-828),(972,-420,-279)),0,2,48⟩
/-- Rotation entry 826 in the panel certificates modulo 73. -/
noncomputable def e73x826 : Entry := ⟨((180,-855,-660),(972,420,-279),(471,-540,828)),0,2,64⟩
/-- Rotation entry 827 in the panel certificates modulo 73. -/
noncomputable def e73x827 : Entry := ⟨((15,-180,1080),(-972,495,96),(-504,-960,-153)),0,3,8⟩
/-- Rotation entry 828 in the panel certificates modulo 73. -/
noncomputable def e73x828 : Entry := ⟨((-873,-660,-36),(180,-180,-1065),(636,-855,252)),0,3,11⟩
/-- Rotation entry 829 in the panel certificates modulo 73. -/
noncomputable def e73x829 : Entry := ⟨((-540,-855,420),(-471,-180,-972),(-828,660,279)),0,3,24⟩
/-- Rotation entry 830 in the panel certificates modulo 73. -/
noncomputable def e73x830 : Entry := ⟨((-360,-945,-420),(231,360,-1008),(1008,-420,81)),0,3,27⟩
/-- Rotation entry 831 in the panel certificates modulo 73. -/
noncomputable def e73x831 : Entry := ⟨((720,-495,-660),(-792,-660,-369),(231,-720,792)),0,3,54⟩
/-- Rotation entry 832 in the panel certificates modulo 73. -/
noncomputable def e73x832 : Entry := ⟨((-252,-1065,36),(-855,180,-660),(636,-180,-873)),0,3,56⟩
/-- Rotation entry 833 in the panel certificates modulo 73. -/
noncomputable def e73x833 : Entry := ⟨((-441,-960,288),(-960,495,180),(-288,-180,-1041)),0,3,63⟩
/-- Rotation entry 834 in the panel certificates modulo 73. -/
noncomputable def e73x834 : Entry := ⟨((960,-180,495),(-504,-15,972),(-153,-1080,-96)),0,3,64⟩
/-- Rotation entry 835 in the panel certificates modulo 73. -/
noncomputable def e73x835 : Entry := ⟨((744,180,783),(-135,1080,-120),(-792,-15,756)),0,3,71⟩
/-- Rotation entry 836 in the panel certificates modulo 73. -/
noncomputable def e73x836 : Entry := ⟨((-120,-1080,135),(783,-180,-744),(-756,-15,-792)),0,3,72⟩
/-- Rotation entry 837 in the panel certificates modulo 73. -/
noncomputable def e73x837 : Entry := ⟨((1080,135,120),(-177,936,540),(-36,-552,945)),0,4,73⟩
/-- Rotation entry 838 in the panel certificates modulo 73. -/
noncomputable def e73x838 : Entry := ⟨((945,120,540),(540,-432,-849),(-120,-999,432)),0,6,26⟩
/-- Rotation entry 839 in the panel certificates modulo 73. -/
noncomputable def e73x839 : Entry := ⟨((-660,-828,279),(-855,540,-420),(180,-471,-972)),0,6,40⟩
/-- Rotation entry 840 in the panel certificates modulo 73. -/
noncomputable def e73x840 : Entry := ⟨((-15,-792,756),(180,744,783),(-1080,135,120)),0,6,72⟩
/-- Rotation entry 841 in the panel certificates modulo 73. -/
noncomputable def e73x841 : Entry := ⟨((15,-792,756),(-180,744,783),(-1080,-135,-120)),0,6,73⟩
/-- Rotation entry 842 in the panel certificates modulo 73. -/
noncomputable def e73x842 : Entry := ⟨((659,-670,562),(838,685,-166),(-250,530,925)),2,2,27⟩
/-- Rotation entry 843 in the panel certificates modulo 73. -/
noncomputable def e73x843 : Entry := ⟨((-530,-835,470),(-499,-218,-950),(818,-674,-275)),4,4,15⟩
/-- Rotation entry 844 in the panel certificates modulo 73. -/
noncomputable def e73x844 : Entry := ⟨((670,-230,835),(355,-890,-530),(-790,-595,470)),1,0,19⟩
/-- Rotation entry 845 in the panel certificates modulo 73. -/
noncomputable def e73x845 : Entry := ⟨((-910,-595,-130),(70,130,-1085),(605,-910,-70)),1,0,61⟩
/-- Rotation entry 846 in the panel certificates modulo 73. -/
noncomputable def e73x846 : Entry := ⟨((685,-530,670),(770,755,-190),(370,-590,-845)),1,0,63⟩
/-- Rotation entry 847 in the panel certificates modulo 73. -/
noncomputable def e73x847 : Entry := ⟨((-110,-1070,205),(1030,-35,370),(355,-230,-1010)),1,0,65⟩
/-- Rotation entry 848 in the panel certificates modulo 73. -/
noncomputable def e73x848 : Entry := ⟨((-595,-650,650),(650,250,845),(-650,845,250)),3,0,14⟩
/-- Rotation entry 849 in the panel certificates modulo 73. -/
noncomputable def e73x849 : Entry := ⟨((530,-125,950),(925,350,-470),(250,-1030,-275)),3,0,63⟩
/-- Rotation entry 850 in the panel certificates modulo 73. -/
noncomputable def e73x850 : Entry := ⟨((-1080,135,120),(177,936,540),(36,-552,945)),0,1,72⟩
/-- Rotation entry 851 in the panel certificates modulo 73. -/
noncomputable def e73x851 : Entry := ⟨((873,-660,-36),(-180,-180,-1065),(-636,-855,252)),0,2,6⟩
/-- Rotation entry 852 in the panel certificates modulo 73. -/
noncomputable def e73x852 : Entry := ⟨((-15,-180,1080),(972,495,96),(504,-960,-153)),0,2,9⟩
/-- Rotation entry 853 in the panel certificates modulo 73. -/
noncomputable def e73x853 : Entry := ⟨((540,-855,420),(471,-180,-972),(828,660,279)),0,2,29⟩
/-- Rotation entry 854 in the panel certificates modulo 73. -/
noncomputable def e73x854 : Entry := ⟨((-720,-495,-660),(792,-660,-369),(-231,-720,792)),0,2,51⟩
/-- Rotation entry 855 in the panel certificates modulo 73. -/
noncomputable def e73x855 : Entry := ⟨((252,-1065,36),(855,180,-660),(-636,-180,-873)),0,2,61⟩
/-- Rotation entry 856 in the panel certificates modulo 73. -/
noncomputable def e73x856 : Entry := ⟨((-960,-180,495),(504,-15,972),(153,-1080,-96)),0,2,65⟩
/-- Rotation entry 857 in the panel certificates modulo 73. -/
noncomputable def e73x857 : Entry := ⟨((441,-960,288),(960,495,180),(288,-180,-1041)),0,2,66⟩
/-- Rotation entry 858 in the panel certificates modulo 73. -/
noncomputable def e73x858 : Entry := ⟨((120,-1080,135),(-783,-180,-744),(756,-15,-792)),0,2,73⟩
/-- Rotation entry 859 in the panel certificates modulo 73. -/
noncomputable def e73x859 : Entry := ⟨((-744,180,783),(135,1080,-120),(792,-15,756)),0,2,74⟩
/-- Rotation entry 860 in the panel certificates modulo 73. -/
noncomputable def e73x860 : Entry := ⟨((-1008,-360,-231),(-420,945,360),(-81,-420,1008)),0,3,41⟩
/-- Rotation entry 861 in the panel certificates modulo 73. -/
noncomputable def e73x861 : Entry := ⟨((180,-855,660),(471,-540,-828),(-972,-420,-279)),0,3,45⟩
/-- Rotation entry 862 in the panel certificates modulo 73. -/
noncomputable def e73x862 : Entry := ⟨((-180,-855,-660),(-972,420,-279),(-471,-540,828)),0,3,65⟩
/-- Rotation entry 863 in the panel certificates modulo 73. -/
noncomputable def e73x863 : Entry := ⟨((-945,120,540),(-540,-432,-849),(120,-999,432)),0,6,27⟩
/-- Rotation entry 864 in the panel certificates modulo 73. -/
noncomputable def e73x864 : Entry := ⟨((660,-828,279),(855,540,-420),(-180,-471,-972)),0,6,41⟩
/-- Rotation entry 865 in the panel certificates modulo 73. -/
noncomputable def e73x865 : Entry := ⟨((-15,-792,756),(180,744,783),(1080,-135,-120)),0,6,72⟩
/-- Rotation entry 866 in the panel certificates modulo 73. -/
noncomputable def e73x866 : Entry := ⟨((15,-792,756),(-180,744,783),(1080,135,120)),0,6,73⟩
/-- Rotation entry 867 in the panel certificates modulo 73. -/
noncomputable def e73x867 : Entry := ⟨((530,-835,470),(499,-218,-950),(-818,-674,-275)),1,1,14⟩
/-- Rotation entry 868 in the panel certificates modulo 73. -/
noncomputable def e73x868 : Entry := ⟨((-659,-670,562),(-838,685,-166),(250,530,925)),3,3,26⟩
/-- Rotation entry 869 in the panel certificates modulo 73. -/
noncomputable def e73x869 : Entry := ⟨((-554,-205,922),(845,370,590),(422,-1010,29)),3,3,61⟩
/-- Rotation entry 870 in the panel certificates modulo 73. -/
noncomputable def e73x870 : Entry := ⟨((670,-835,-230),(790,470,595),(355,530,-890)),3,0,21⟩
/-- Rotation entry 871 in the panel certificates modulo 73. -/
noncomputable def e73x871 : Entry := ⟨((-540,120,945),(-936,135,-552),(-177,-1080,36)),0,3,19⟩
/-- Rotation entry 872 in the panel certificates modulo 73. -/
noncomputable def e73x872 : Entry := ⟨((-792,-744,-135),(15,180,-1080),(-756,783,120)),0,4,9⟩
/-- Rotation entry 873 in the panel certificates modulo 73. -/
noncomputable def e73x873 : Entry := ⟨((744,-792,-135),(180,-15,1080),(-783,-756,120)),0,4,13⟩
/-- Rotation entry 874 in the panel certificates modulo 73. -/
noncomputable def e73x874 : Entry := ⟨((-903,-504,-360),(-360,945,-420),(504,-228,-945)),0,1,36⟩
/-- Rotation entry 875 in the panel certificates modulo 73. -/
noncomputable def e73x875 : Entry := ⟨((972,-279,420),(-180,660,855),(-471,-828,540)),0,1,49⟩
/-- Rotation entry 876 in the panel certificates modulo 73. -/
noncomputable def e73x876 : Entry := ⟨((-783,-744,-180),(-756,792,15),(120,135,-1080)),0,1,70⟩
/-- Rotation entry 877 in the panel certificates modulo 73. -/
noncomputable def e73x877 : Entry := ⟨((552,36,945),(-936,177,540),(-135,-1080,120)),0,1,74⟩
/-- Rotation entry 878 in the panel certificates modulo 73. -/
noncomputable def e73x878 : Entry := ⟨((177,-540,-936),(1080,120,135),(36,-945,552)),0,3,70⟩
/-- Rotation entry 879 in the panel certificates modulo 73. -/
noncomputable def e73x879 : Entry := ⟨((432,-576,825),(876,657,0),(495,-660,-720)),0,4,48⟩
/-- Rotation entry 880 in the panel certificates modulo 73. -/
noncomputable def e73x880 : Entry := ⟨((-960,-495,180),(-504,972,-15),(153,96,1080)),0,4,49⟩
/-- Rotation entry 881 in the panel certificates modulo 73. -/
noncomputable def e73x881 : Entry := ⟨((783,-744,180),(756,792,-15),(120,-135,-1080)),0,4,74⟩
/-- Rotation entry 882 in the panel certificates modulo 73. -/
noncomputable def e73x882 : Entry := ⟨((-720,0,825),(660,-657,576),(-495,-876,-432)),0,6,2⟩
/-- Rotation entry 883 in the panel certificates modulo 73. -/
noncomputable def e73x883 : Entry := ⟨((-660,-792,-369),(720,-231,-792),(-495,720,-660)),0,6,49⟩
/-- Rotation entry 884 in the panel certificates modulo 73. -/
noncomputable def e73x884 : Entry := ⟨((-370,-590,845),(770,-755,-190),(-685,-530,-670)),3,0,49⟩
/-- Rotation entry 885 in the panel certificates modulo 73. -/
noncomputable def e73x885 : Entry := ⟨((470,-835,530),(790,670,355),(-595,230,890)),1,0,12⟩
/-- Rotation entry 886 in the panel certificates modulo 73. -/
noncomputable def e73x886 : Entry := ⟨((-540,-120,-945),(849,432,-540),(432,-999,-120)),0,1,22⟩
/-- Rotation entry 887 in the panel certificates modulo 73. -/
noncomputable def e73x887 : Entry := ⟨((-96,-153,1080),(-972,504,-15),(-495,-960,-180)),0,1,43⟩
/-- Rotation entry 888 in the panel certificates modulo 73. -/
noncomputable def e73x888 : Entry := ⟨((-252,-36,-1065),(-855,660,180),(-636,-873,180)),0,1,57⟩
/-- Rotation entry 889 in the panel certificates modulo 73. -/
noncomputable def e73x889 : Entry := ⟨((-1080,15,180),(135,792,744),(-120,756,-783)),0,6,6⟩
/-- Rotation entry 890 in the panel certificates modulo 73. -/
noncomputable def e73x890 : Entry := ⟨((-650,650,595),(-845,-250,-650),(-250,-845,650)),3,0,12⟩
/-- Rotation entry 891 in the panel certificates modulo 73. -/
noncomputable def e73x891 : Entry := ⟨((530,-125,950),(-250,1030,275),(-925,-350,470)),3,0,63⟩
/-- Rotation entry 892 in the panel certificates modulo 73. -/
noncomputable def e73x892 : Entry := ⟨((-945,540,120),(-36,177,-1080),(-552,-936,-135)),0,1,37⟩
/-- Rotation entry 893 in the panel certificates modulo 73. -/
noncomputable def e73x893 : Entry := ⟨((-180,660,855),(972,-279,420),(-471,-828,540)),0,1,49⟩
/-- Rotation entry 894 in the panel certificates modulo 73. -/
noncomputable def e73x894 : Entry := ⟨((-898,-614,125),(-590,755,-530),(-211,502,950)),3,1,74⟩
/-- Rotation entry 895 in the panel certificates modulo 73. -/
noncomputable def e73x895 : Entry := ⟨((0,1095,0),(-876,0,-657),(-657,0,876)),0,3,0⟩
/-- Rotation entry 896 in the panel certificates modulo 73. -/
noncomputable def e73x896 : Entry := ⟨((365,730,730),(-146,803,-730),(1022,-146,-365)),4,4,0⟩
/-- Rotation entry 897 in the panel certificates modulo 73. -/
noncomputable def e73x897 : Entry := ⟨((0,825,720),(-1095,0,0),(0,720,-825)),0,0,17⟩
/-- Rotation entry 898 in the panel certificates modulo 73. -/
noncomputable def e73x898 : Entry := ⟨((1030,-365,70),(310,730,-755),(205,730,790)),1,0,3⟩
/-- Rotation entry 899 in the panel certificates modulo 73. -/
noncomputable def e73x899 : Entry := ⟨((-115,770,770),(770,605,-490),(-770,490,-605)),1,0,13⟩
/-- Rotation entry 900 in the panel certificates modulo 73. -/
noncomputable def e73x900 : Entry := ⟨((-365,730,730),(70,790,-755),(1030,205,310)),1,0,20⟩
/-- Rotation entry 901 in the panel certificates modulo 73. -/
noncomputable def e73x901 : Entry := ⟨((-1030,350,125),(-250,-925,530),(275,470,950)),1,0,30⟩
/-- Rotation entry 902 in the panel certificates modulo 73. -/
noncomputable def e73x902 : Entry := ⟨((-370,845,590),(-685,-670,530),(-770,190,-755)),1,0,45⟩
/-- Rotation entry 903 in the panel certificates modulo 73. -/
noncomputable def e73x903 : Entry := ⟨((125,950,530),(350,470,-925),(-1030,275,-250)),1,0,47⟩
/-- Rotation entry 904 in the panel certificates modulo 73. -/
noncomputable def e73x904 : Entry := ⟨((96,972,495),(-153,504,-960),(-1080,15,180)),0,4,6⟩
/-- Rotation entry 905 in the panel certificates modulo 73. -/
noncomputable def e73x905 : Entry := ⟨((504,903,360),(-228,504,-945),(945,-360,-420)),0,4,25⟩
/-- Rotation entry 906 in the panel certificates modulo 73. -/
noncomputable def e73x906 : Entry := ⟨((432,849,-540),(999,-432,120),(120,540,945)),0,4,29⟩
/-- Rotation entry 907 in the panel certificates modulo 73. -/
noncomputable def e73x907 : Entry := ⟨((420,540,855),(972,-471,-180),(-279,-828,660)),0,4,36⟩
/-- Rotation entry 908 in the panel certificates modulo 73. -/
noncomputable def e73x908 : Entry := ⟨((-576,-432,825),(-657,876,0),(660,495,720)),0,4,59⟩
/-- Rotation entry 909 in the panel certificates modulo 73. -/
noncomputable def e73x909 : Entry := ⟨((180,960,495),(-1041,288,-180),(-288,-441,960)),0,4,61⟩
/-- Rotation entry 910 in the panel certificates modulo 73. -/
noncomputable def e73x910 : Entry := ⟨((-365,70,1030),(-730,755,-310),(730,790,205)),1,0,17⟩
/-- Rotation entry 911 in the panel certificates modulo 73. -/
noncomputable def e73x911 : Entry := ⟨((825,-720,0),(576,660,-657),(432,495,876)),0,2,4⟩
/-- Rotation entry 912 in the panel certificates modulo 73. -/
noncomputable def e73x912 : Entry := ⟨((-783,120,756),(-744,135,-792),(180,1080,15)),0,2,14⟩
/-- Rotation entry 913 in the panel certificates modulo 73. -/
noncomputable def e73x913 : Entry := ⟨((999,120,432),(-432,540,849),(-120,-945,540)),0,2,25⟩
/-- Rotation entry 914 in the panel certificates modulo 73. -/
noncomputable def e73x914 : Entry := ⟨((-471,180,972),(-828,-660,-279),(-540,855,-420)),0,2,29⟩
/-- Rotation entry 915 in the panel certificates modulo 73. -/
noncomputable def e73x915 : Entry := ⟨((720,495,660),(792,-660,-369),(-231,-720,792)),0,2,51⟩
/-- Rotation entry 916 in the panel certificates modulo 73. -/
noncomputable def e73x916 : Entry := ⟨((-650,-250,845),(-595,-650,-650),(650,-845,250)),4,0,13⟩
/-- Rotation entry 917 in the panel certificates modulo 73. -/
noncomputable def e73x917 : Entry := ⟨((250,-925,530),(1030,350,125),(275,-470,-950)),4,0,23⟩
/-- Rotation entry 918 in the panel certificates modulo 73. -/
noncomputable def e73x918 : Entry := ⟨((-730,-365,730),(-790,70,-755),(205,-1030,-310)),4,0,32⟩
/-- Rotation entry 919 in the panel certificates modulo 73. -/
noncomputable def e73x919 : Entry := ⟨((-770,-190,755),(370,845,590),(685,-670,530)),4,0,48⟩
/-- Rotation entry 920 in the panel certificates modulo 73. -/
noncomputable def e73x920 : Entry := ⟨((-670,-530,685),(-845,590,-370),(190,755,770)),4,0,60⟩
/-- Rotation entry 921 in the panel certificates modulo 73. -/
noncomputable def e73x921 : Entry := ⟨((-850,-350,595),(350,595,850),(595,-850,350)),4,0,68⟩
/-- Rotation entry 922 in the panel certificates modulo 73. -/
noncomputable def e73x922 : Entry := ⟨((-540,420,855),(684,855,12),(663,-540,684)),0,2,28⟩
/-- Rotation entry 923 in the panel certificates modulo 73. -/
noncomputable def e73x923 : Entry := ⟨((-504,360,903),(945,420,360),(228,-945,504)),0,2,31⟩
/-- Rotation entry 924 in the panel certificates modulo 73. -/
noncomputable def e73x924 : Entry := ⟨((783,120,756),(744,135,-792),(-180,1080,15)),0,3,15⟩
/-- Rotation entry 925 in the panel certificates modulo 73. -/
noncomputable def e73x925 : Entry := ⟨((-58,-230,1069),(845,670,190),(-694,835,142)),4,3,72⟩
/-- Rotation entry 926 in the panel certificates modulo 73. -/
noncomputable def e73x926 : Entry := ⟨((0,1095,0),(876,0,-657),(657,0,876)),0,2,0⟩
/-- Rotation entry 927 in the panel certificates modulo 73. -/
noncomputable def e73x927 : Entry := ⟨((-365,730,730),(146,803,-730),(-1022,-146,-365)),1,1,0⟩
/-- Rotation entry 928 in the panel certificates modulo 73. -/
noncomputable def e73x928 : Entry := ⟨((-1030,-365,70),(-310,730,-755),(-205,730,790)),4,0,2⟩
/-- Rotation entry 929 in the panel certificates modulo 73. -/
noncomputable def e73x929 : Entry := ⟨((115,770,770),(-770,605,-490),(770,490,-605)),4,0,16⟩
/-- Rotation entry 930 in the panel certificates modulo 73. -/
noncomputable def e73x930 : Entry := ⟨((365,730,730),(-70,790,-755),(-1030,205,310)),4,0,21⟩
/-- Rotation entry 931 in the panel certificates modulo 73. -/
noncomputable def e73x931 : Entry := ⟨((1030,350,125),(250,-925,530),(-275,470,950)),4,0,23⟩
/-- Rotation entry 932 in the panel certificates modulo 73. -/
noncomputable def e73x932 : Entry := ⟨((-125,950,530),(-350,470,-925),(1030,275,-250)),4,0,46⟩
/-- Rotation entry 933 in the panel certificates modulo 73. -/
noncomputable def e73x933 : Entry := ⟨((370,845,590),(685,-670,530),(770,190,-755)),4,0,48⟩
/-- Rotation entry 934 in the panel certificates modulo 73. -/
noncomputable def e73x934 : Entry := ⟨((-96,972,495),(153,504,-960),(1080,15,180)),0,1,11⟩
/-- Rotation entry 935 in the panel certificates modulo 73. -/
noncomputable def e73x935 : Entry := ⟨((-432,849,-540),(-999,-432,120),(-120,540,945)),0,1,24⟩
/-- Rotation entry 936 in the panel certificates modulo 73. -/
noncomputable def e73x936 : Entry := ⟨((-504,903,360),(228,504,-945),(-945,-360,-420)),0,1,28⟩
/-- Rotation entry 937 in the panel certificates modulo 73. -/
noncomputable def e73x937 : Entry := ⟨((-420,540,855),(-972,-471,-180),(279,-828,660)),0,1,33⟩
/-- Rotation entry 938 in the panel certificates modulo 73. -/
noncomputable def e73x938 : Entry := ⟨((-180,960,495),(1041,288,-180),(288,-441,960)),0,1,56⟩
/-- Rotation entry 939 in the panel certificates modulo 73. -/
noncomputable def e73x939 : Entry := ⟨((576,-432,825),(657,876,0),(-660,495,720)),0,1,58⟩
/-- Rotation entry 940 in the panel certificates modulo 73. -/
noncomputable def e73x940 : Entry := ⟨((365,70,1030),(730,755,-310),(-730,790,205)),4,0,17⟩
/-- Rotation entry 941 in the panel certificates modulo 73. -/
noncomputable def e73x941 : Entry := ⟨((36,660,873),(-252,855,-636),(1065,180,-180)),0,2,15⟩
/-- Rotation entry 942 in the panel certificates modulo 73. -/
noncomputable def e73x942 : Entry := ⟨((650,-250,845),(595,-650,-650),(-650,-845,250)),1,0,16⟩
/-- Rotation entry 943 in the panel certificates modulo 73. -/
noncomputable def e73x943 : Entry := ⟨((-250,-925,530),(-1030,350,125),(-275,-470,-950)),1,0,30⟩
/-- Rotation entry 944 in the panel certificates modulo 73. -/
noncomputable def e73x944 : Entry := ⟨((730,-365,730),(790,70,-755),(-205,-1030,-310)),1,0,37⟩
/-- Rotation entry 945 in the panel certificates modulo 73. -/
noncomputable def e73x945 : Entry := ⟨((770,-190,755),(-370,845,590),(-685,-670,530)),1,0,45⟩
/-- Rotation entry 946 in the panel certificates modulo 73. -/
noncomputable def e73x946 : Entry := ⟨((670,-530,685),(845,590,-370),(-190,755,770)),1,0,57⟩
/-- Rotation entry 947 in the panel certificates modulo 73. -/
noncomputable def e73x947 : Entry := ⟨((850,-350,595),(-350,595,850),(-595,-850,350)),1,0,69⟩
/-- Rotation entry 948 in the panel certificates modulo 73. -/
noncomputable def e73x948 : Entry := ⟨((-252,-855,-636),(1065,-180,-180),(36,-660,873)),0,2,13⟩
/-- Rotation entry 949 in the panel certificates modulo 73. -/
noncomputable def e73x949 : Entry := ⟨((279,-420,972),(828,-540,-471),(660,855,180)),0,2,53⟩
/-- Rotation entry 950 in the panel certificates modulo 73. -/
noncomputable def e73x950 : Entry := ⟨((-660,-495,720),(369,660,792),(-792,720,-231)),0,2,56⟩
/-- Rotation entry 951 in the panel certificates modulo 73. -/
noncomputable def e73x951 : Entry := ⟨((540,420,855),(-684,855,12),(-663,-540,684)),0,3,25⟩
/-- Rotation entry 952 in the panel certificates modulo 73. -/
noncomputable def e73x952 : Entry := ⟨((504,360,903),(-945,420,360),(-228,-945,504)),0,3,38⟩
/-- Rotation entry 953 in the panel certificates modulo 73. -/
noncomputable def e73x953 : Entry := ⟨((58,-230,1069),(-845,670,190),(694,835,142)),1,2,73⟩
/-- Rotation entry 954 in the panel certificates modulo 73. -/
noncomputable def e73x954 : Entry := ⟨((0,1095,0),(0,0,1095),(1095,0,0)),0,0,0⟩
/-- Rotation entry 955 in the panel certificates modulo 73. -/
noncomputable def e73x955 : Entry := ⟨((0,0,1095),(0,1095,0),(1095,0,0)),0,0,0⟩
/-- Rotation entry 956 in the panel certificates modulo 73. -/
noncomputable def e73x956 : Entry := ⟨((365,-730,-730),(-730,365,-730),(-730,-730,365)),1,0,0⟩
/-- Rotation entry 957 in the panel certificates modulo 73. -/
noncomputable def e73x957 : Entry := ⟨((730,730,365),(-730,365,730),(365,-730,730)),2,0,0⟩
/-- Rotation entry 958 in the panel certificates modulo 73. -/
noncomputable def e73x958 : Entry := ⟨((730,365,730),(-730,730,365),(365,730,-730)),3,0,0⟩
/-- Rotation entry 959 in the panel certificates modulo 73. -/
noncomputable def e73x959 : Entry := ⟨((730,365,-730),(-365,-730,-730),(-730,730,-365)),4,0,0⟩
/-- Rotation entry 960 in the panel certificates modulo 73. -/
noncomputable def e73x960 : Entry := ⟨((0,0,-1095),(657,876,0),(876,-657,0)),0,1,0⟩
/-- Rotation entry 961 in the panel certificates modulo 73. -/
noncomputable def e73x961 : Entry := ⟨((0,-1095,0),(657,0,876),(876,0,-657)),0,2,0⟩
/-- Rotation entry 962 in the panel certificates modulo 73. -/
noncomputable def e73x962 : Entry := ⟨((1095,0,0),(0,-876,657),(0,-657,-876)),0,5,0⟩
/-- Rotation entry 963 in the panel certificates modulo 73. -/
noncomputable def e73x963 : Entry := ⟨((1095,0,0),(0,657,-876),(0,-876,-657)),0,6,0⟩
/-- Rotation entry 964 in the panel certificates modulo 73. -/
noncomputable def e73x964 : Entry := ⟨((365,-730,730),(-1022,-365,146),(146,-730,-803)),2,3,0⟩
/-- Rotation entry 965 in the panel certificates modulo 73. -/
noncomputable def e73x965 : Entry := ⟨((365,730,-730),(-1022,146,-365),(146,-803,-730)),3,4,0⟩
/-- Rotation entry 966 in the panel certificates modulo 73. -/
noncomputable def e73x966 : Entry := ⟨((146,730,-803),(365,730,730),(1022,-365,-146)),4,3,0⟩
/-- Rotation entry 967 in the panel certificates modulo 73. -/
noncomputable def e73x967 : Entry := ⟨((146,-803,730),(365,730,730),(1022,-146,-365)),4,4,0⟩
/-- Rotation entry 968 in the panel certificates modulo 73. -/
noncomputable def e73x968 : Entry := ⟨((825,0,-720),(0,1095,0),(720,0,825)),0,0,3⟩
/-- Rotation entry 969 in the panel certificates modulo 73. -/
noncomputable def e73x969 : Entry := ⟨((825,-720,0),(0,0,1095),(720,825,0)),0,0,4⟩
/-- Rotation entry 970 in the panel certificates modulo 73. -/
noncomputable def e73x970 : Entry := ⟨((180,180,-1065),(-15,1080,180),(1080,-15,180)),0,0,5⟩
/-- Rotation entry 971 in the panel certificates modulo 73. -/
noncomputable def e73x971 : Entry := ⟨((1080,-15,-180),(-15,1080,-180),(-180,-180,-1065)),0,0,6⟩
/-- Rotation entry 972 in the panel certificates modulo 73. -/
noncomputable def e73x972 : Entry := ⟨((180,-1065,180),(-15,180,1080),(1080,180,-15)),0,0,7⟩
/-- Rotation entry 973 in the panel certificates modulo 73. -/
noncomputable def e73x973 : Entry := ⟨((180,-1065,-180),(-1080,-180,-15),(-15,180,-1080)),0,0,8⟩
/-- Rotation entry 974 in the panel certificates modulo 73. -/
noncomputable def e73x974 : Entry := ⟨((1080,-180,-15),(-15,-180,1080),(-180,-1065,-180)),0,0,9⟩
/-- Rotation entry 975 in the panel certificates modulo 73. -/
noncomputable def e73x975 : Entry := ⟨((-180,-1065,180),(15,180,1080),(1080,-180,15)),0,0,10⟩
/-- Rotation entry 976 in the panel certificates modulo 73. -/
noncomputable def e73x976 : Entry := ⟨((180,-180,-1065),(-1080,-15,-180),(-15,-1080,180)),0,0,11⟩
/-- Rotation entry 977 in the panel certificates modulo 73. -/
noncomputable def e73x977 : Entry := ⟨((-180,180,-1065),(15,1080,180),(1080,15,-180)),0,0,12⟩
/-- Rotation entry 978 in the panel certificates modulo 73. -/
noncomputable def e73x978 : Entry := ⟨((1065,-180,-180),(180,-15,1080),(180,1080,-15)),0,0,13⟩
/-- Rotation entry 979 in the panel certificates modulo 73. -/
noncomputable def e73x979 : Entry := ⟨((0,-825,-720),(0,-720,825),(1095,0,0)),0,0,17⟩
/-- Rotation entry 980 in the panel certificates modulo 73. -/
noncomputable def e73x980 : Entry := ⟨((0,-720,-825),(0,825,-720),(1095,0,0)),0,0,18⟩
/-- Rotation entry 981 in the panel certificates modulo 73. -/
noncomputable def e73x981 : Entry := ⟨((855,540,420),(-540,120,945),(420,-945,360)),0,0,19⟩
/-- Rotation entry 982 in the panel certificates modulo 73. -/
noncomputable def e73x982 : Entry := ⟨((855,420,-540),(-540,945,-120),(-420,-360,-945)),0,0,20⟩
/-- Rotation entry 983 in the panel certificates modulo 73. -/
noncomputable def e73x983 : Entry := ⟨((360,420,-945),(420,855,540),(945,-540,120)),0,0,23⟩
/-- Rotation entry 984 in the panel certificates modulo 73. -/
noncomputable def e73x984 : Entry := ⟨((945,-420,360),(540,855,-420),(120,-540,-945)),0,0,24⟩
/-- Rotation entry 985 in the panel certificates modulo 73. -/
noncomputable def e73x985 : Entry := ⟨((-120,-945,540),(540,420,855),(945,-360,-420)),0,0,25⟩
/-- Rotation entry 986 in the panel certificates modulo 73. -/
noncomputable def e73x986 : Entry := ⟨((945,120,540),(-360,945,420),(-420,-540,855)),0,0,26⟩
/-- Rotation entry 987 in the panel certificates modulo 73. -/
noncomputable def e73x987 : Entry := ⟨((945,-120,-540),(360,945,420),(420,-540,855)),0,0,27⟩
/-- Rotation entry 988 in the panel certificates modulo 73. -/
noncomputable def e73x988 : Entry := ⟨((120,-945,540),(945,360,420),(540,-420,-855)),0,0,28⟩
/-- Rotation entry 989 in the panel certificates modulo 73. -/
noncomputable def e73x989 : Entry := ⟨((120,540,-945),(945,420,360),(540,-855,-420)),0,0,31⟩
/-- Rotation entry 990 in the panel certificates modulo 73. -/
noncomputable def e73x990 : Entry := ⟨((945,540,120),(-360,420,945),(-420,855,-540)),0,0,32⟩
/-- Rotation entry 991 in the panel certificates modulo 73. -/
noncomputable def e73x991 : Entry := ⟨((945,360,-420),(540,-420,855),(120,-945,-540)),0,0,34⟩
/-- Rotation entry 992 in the panel certificates modulo 73. -/
noncomputable def e73x992 : Entry := ⟨((360,-945,420),(420,540,855),(945,120,-540)),0,0,36⟩
/-- Rotation entry 993 in the panel certificates modulo 73. -/
noncomputable def e73x993 : Entry := ⟨((945,-540,-120),(360,420,945),(420,855,-540)),0,0,37⟩
/-- Rotation entry 994 in the panel certificates modulo 73. -/
noncomputable def e73x994 : Entry := ⟨((-120,540,-945),(540,855,420),(945,-420,-360)),0,0,38⟩
/-- Rotation entry 995 in the panel certificates modulo 73. -/
noncomputable def e73x995 : Entry := ⟨((855,-540,420),(-540,-120,945),(-420,-945,-360)),0,0,40⟩
/-- Rotation entry 996 in the panel certificates modulo 73. -/
noncomputable def e73x996 : Entry := ⟨((855,420,540),(-540,945,120),(420,360,-945)),0,0,42⟩
/-- Rotation entry 997 in the panel certificates modulo 73. -/
noncomputable def e73x997 : Entry := ⟨((720,-495,660),(-660,180,855),(495,960,180)),0,0,43⟩
/-- Rotation entry 998 in the panel certificates modulo 73. -/
noncomputable def e73x998 : Entry := ⟨((495,720,-660),(-960,495,-180),(-180,-660,-855)),0,0,44⟩
/-- Rotation entry 999 in the panel certificates modulo 73. -/
noncomputable def e73x999 : Entry := ⟨((960,-180,-495),(495,660,720),(-180,855,-660)),0,0,45⟩
/-- Rotation entry 1000 in the panel certificates modulo 73. -/
noncomputable def e73x1000 : Entry := ⟨((495,180,-960),(-720,-660,-495),(-660,855,-180)),0,0,46⟩
/-- Rotation entry 1001 in the panel certificates modulo 73. -/
noncomputable def e73x1001 : Entry := ⟨((720,-660,-495),(-495,180,-960),(-660,-855,180)),0,0,47⟩
/-- Rotation entry 1002 in the panel certificates modulo 73. -/
noncomputable def e73x1002 : Entry := ⟨((960,180,495),(180,855,-660),(495,-660,-720)),0,0,48⟩
/-- Rotation entry 1003 in the panel certificates modulo 73. -/
noncomputable def e73x1003 : Entry := ⟨((960,495,-180),(-495,720,-660),(-180,660,855)),0,0,49⟩
/-- Rotation entry 1004 in the panel certificates modulo 73. -/
noncomputable def e73x1004 : Entry := ⟨((660,180,855),(-720,-495,660),(495,-960,-180)),0,0,50⟩
/-- Rotation entry 1005 in the panel certificates modulo 73. -/
noncomputable def e73x1005 : Entry := ⟨((495,-960,180),(-720,-495,-660),(-660,-180,855)),0,0,51⟩
/-- Rotation entry 1006 in the panel certificates modulo 73. -/
noncomputable def e73x1006 : Entry := ⟨((720,660,-495),(-660,855,180),(495,180,960)),0,0,52⟩
/-- Rotation entry 1007 in the panel certificates modulo 73. -/
noncomputable def e73x1007 : Entry := ⟨((660,855,180),(-720,660,-495),(495,-180,-960)),0,0,53⟩
/-- Rotation entry 1008 in the panel certificates modulo 73. -/
noncomputable def e73x1008 : Entry := ⟨((720,-495,-660),(-495,-960,180),(-660,180,-855)),0,0,54⟩
/-- Rotation entry 1009 in the panel certificates modulo 73. -/
noncomputable def e73x1009 : Entry := ⟨((855,-660,180),(-180,-495,-960),(-660,-720,495)),0,0,55⟩
/-- Rotation entry 1010 in the panel certificates modulo 73. -/
noncomputable def e73x1010 : Entry := ⟨((855,-180,660),(-660,-495,720),(180,-960,-495)),0,0,56⟩
/-- Rotation entry 1011 in the panel certificates modulo 73. -/
noncomputable def e73x1011 : Entry := ⟨((855,180,660),(-180,-960,495),(660,-495,-720)),0,0,58⟩
/-- Rotation entry 1012 in the panel certificates modulo 73. -/
noncomputable def e73x1012 : Entry := ⟨((855,660,180),(-180,495,-960),(660,-720,-495)),0,0,60⟩
/-- Rotation entry 1013 in the panel certificates modulo 73. -/
noncomputable def e73x1013 : Entry := ⟨((855,180,-660),(-180,-960,-495),(-660,495,-720)),0,0,61⟩
/-- Rotation entry 1014 in the panel certificates modulo 73. -/
noncomputable def e73x1014 : Entry := ⟨((855,660,-180),(-660,720,-495),(180,-495,-960)),0,0,62⟩
/-- Rotation entry 1015 in the panel certificates modulo 73. -/
noncomputable def e73x1015 : Entry := ⟨((960,-495,-180),(495,720,660),(-180,-660,855)),0,0,63⟩
/-- Rotation entry 1016 in the panel certificates modulo 73. -/
noncomputable def e73x1016 : Entry := ⟨((960,-180,495),(-495,-660,720),(-180,855,660)),0,0,64⟩
/-- Rotation entry 1017 in the panel certificates modulo 73. -/
noncomputable def e73x1017 : Entry := ⟨((495,-660,720),(-960,-180,495),(-180,-855,-660)),0,0,65⟩
/-- Rotation entry 1018 in the panel certificates modulo 73. -/
noncomputable def e73x1018 : Entry := ⟨((960,495,180),(180,-660,855),(495,-720,-660)),0,0,66⟩
/-- Rotation entry 1019 in the panel certificates modulo 73. -/
noncomputable def e73x1019 : Entry := ⟨((1080,-135,120),(120,1080,135),(135,120,-1080)),0,0,68⟩
/-- Rotation entry 1020 in the panel certificates modulo 73. -/
noncomputable def e73x1020 : Entry := ⟨((1080,120,135),(-120,-135,1080),(-135,1080,120)),0,0,70⟩
/-- Rotation entry 1021 in the panel certificates modulo 73. -/
noncomputable def e73x1021 : Entry := ⟨((1080,120,-135),(120,135,1080),(135,-1080,120)),0,0,71⟩
/-- Rotation entry 1022 in the panel certificates modulo 73. -/
noncomputable def e73x1022 : Entry := ⟨((1080,135,120),(-120,1080,-135),(-135,120,1080)),0,0,73⟩
/-- Rotation entry 1023 in the panel certificates modulo 73. -/
noncomputable def e73x1023 : Entry := ⟨((790,205,-730),(-755,310,-730),(70,1030,365)),2,0,1⟩
/-- Rotation entry 1024 in the panel certificates modulo 73. -/
noncomputable def e73x1024 : Entry := ⟨((890,-595,-230),(-355,-790,670),(530,470,835)),2,0,16⟩
/-- Rotation entry 1025 in the panel certificates modulo 73. -/
noncomputable def e73x1025 : Entry := ⟨((-110,355,-1030),(-205,1010,370),(1070,230,-35)),2,0,21⟩
/-- Rotation entry 1026 in the panel certificates modulo 73. -/
noncomputable def e73x1026 : Entry := ⟨((1010,-205,370),(230,1070,-35),(-355,110,1030)),2,0,30⟩
/-- Rotation entry 1027 in the panel certificates modulo 73. -/
noncomputable def e73x1027 : Entry := ⟨((205,310,-1030),(730,730,365),(790,-755,-70)),2,0,33⟩
/-- Rotation entry 1028 in the panel certificates modulo 73. -/
noncomputable def e73x1028 : Entry := ⟨((350,-1030,-125),(-925,-250,-530),(470,275,-950)),2,0,39⟩
/-- Rotation entry 1029 in the panel certificates modulo 73. -/
noncomputable def e73x1029 : Entry := ⟨((355,-890,530),(-670,230,835),(790,595,470)),2,0,41⟩
/-- Rotation entry 1030 in the panel certificates modulo 73. -/
noncomputable def e73x1030 : Entry := ⟨((910,130,-595),(605,-70,910),(-70,1085,130)),2,0,57⟩
/-- Rotation entry 1031 in the panel certificates modulo 73. -/
noncomputable def e73x1031 : Entry := ⟨((595,-350,-850),(-350,850,-595),(850,595,350)),2,0,67⟩
/-- Rotation entry 1032 in the panel certificates modulo 73. -/
noncomputable def e73x1032 : Entry := ⟨((845,-670,190),(-370,-685,-770),(590,530,-755)),2,0,69⟩
/-- Rotation entry 1033 in the panel certificates modulo 73. -/
noncomputable def e73x1033 : Entry := ⟨((755,590,-530),(770,-370,685),(190,-845,-670)),2,0,72⟩
/-- Rotation entry 1034 in the panel certificates modulo 73. -/
noncomputable def e73x1034 : Entry := ⟨((530,590,-755),(-670,845,190),(685,370,770)),2,0,74⟩
/-- Rotation entry 1035 in the panel certificates modulo 73. -/
noncomputable def e73x1035 : Entry := ⟨((790,-730,205),(-755,-730,310),(70,365,1030)),3,0,2⟩
/-- Rotation entry 1036 in the panel certificates modulo 73. -/
noncomputable def e73x1036 : Entry := ⟨((890,-230,-595),(-355,670,-790),(530,835,470)),3,0,16⟩
/-- Rotation entry 1037 in the panel certificates modulo 73. -/
noncomputable def e73x1037 : Entry := ⟨((355,530,-890),(-670,835,230),(790,470,595)),3,0,21⟩
/-- Rotation entry 1038 in the panel certificates modulo 73. -/
noncomputable def e73x1038 : Entry := ⟨((350,-125,-1030),(-925,-530,-250),(470,-950,275)),3,0,22⟩
/-- Rotation entry 1039 in the panel certificates modulo 73. -/
noncomputable def e73x1039 : Entry := ⟨((205,-1030,310),(730,365,730),(790,-70,-755)),3,0,30⟩
/-- Rotation entry 1040 in the panel certificates modulo 73. -/
noncomputable def e73x1040 : Entry := ⟨((1010,370,-205),(230,-35,1070),(-355,1030,110)),3,0,33⟩
/-- Rotation entry 1041 in the panel certificates modulo 73. -/
noncomputable def e73x1041 : Entry := ⟨((1070,-35,230),(110,1030,-355),(-205,370,1010)),3,0,41⟩
/-- Rotation entry 1042 in the panel certificates modulo 73. -/
noncomputable def e73x1042 : Entry := ⟨((910,-595,130),(605,910,-70),(-70,130,1085)),3,0,59⟩
/-- Rotation entry 1043 in the panel certificates modulo 73. -/
noncomputable def e73x1043 : Entry := ⟨((755,-530,590),(770,685,-370),(190,-670,-845)),3,0,67⟩
/-- Rotation entry 1044 in the panel certificates modulo 73. -/
noncomputable def e73x1044 : Entry := ⟨((530,-755,590),(-670,190,845),(685,770,370)),3,0,69⟩
/-- Rotation entry 1045 in the panel certificates modulo 73. -/
noncomputable def e73x1045 : Entry := ⟨((595,-850,-350),(-350,-595,850),(850,350,595)),3,0,72⟩
/-- Rotation entry 1046 in the panel certificates modulo 73. -/
noncomputable def e73x1046 : Entry := ⟨((845,190,-670),(-370,-770,-685),(590,-755,530)),3,0,74⟩
/-- Rotation entry 1047 in the panel certificates modulo 73. -/
noncomputable def e73x1047 : Entry := ⟨((825,720,0),(-432,495,876),(-576,660,-657)),0,3,1⟩
/-- Rotation entry 1048 in the panel certificates modulo 73. -/
noncomputable def e73x1048 : Entry := ⟨((1065,-180,180),(-252,-855,636),(36,-660,-873)),0,3,14⟩
/-- Rotation entry 1049 in the panel certificates modulo 73. -/
noncomputable def e73x1049 : Entry := ⟨((180,-1080,-15),(783,120,756),(744,135,-792)),0,3,15⟩
/-- Rotation entry 1050 in the panel certificates modulo 73. -/
noncomputable def e73x1050 : Entry := ⟨((945,420,-360),(-504,360,-903),(228,-945,-504)),0,3,29⟩
/-- Rotation entry 1051 in the panel certificates modulo 73. -/
noncomputable def e73x1051 : Entry := ⟨((-120,-945,-540),(432,-540,849),(999,120,-432)),0,3,35⟩
/-- Rotation entry 1052 in the panel certificates modulo 73. -/
noncomputable def e73x1052 : Entry := ⟨((657,0,-876),(-576,825,-432),(-660,-720,-495)),0,3,57⟩
/-- Rotation entry 1053 in the panel certificates modulo 73. -/
noncomputable def e73x1053 : Entry := ⟨((825,0,720),(-432,876,495),(-576,-657,660)),0,4,2⟩
/-- Rotation entry 1054 in the panel certificates modulo 73. -/
noncomputable def e73x1054 : Entry := ⟨((180,-15,-1080),(783,756,120),(744,-792,135)),0,4,14⟩
/-- Rotation entry 1055 in the panel certificates modulo 73. -/
noncomputable def e73x1055 : Entry := ⟨((1065,180,-180),(-252,636,-855),(36,-873,-660)),0,4,15⟩
/-- Rotation entry 1056 in the panel certificates modulo 73. -/
noncomputable def e73x1056 : Entry := ⟨((-120,-540,-945),(432,849,-540),(999,-432,120)),0,4,29⟩
/-- Rotation entry 1057 in the panel certificates modulo 73. -/
noncomputable def e73x1057 : Entry := ⟨((945,-360,420),(-504,-903,360),(228,-504,-945)),0,4,35⟩
/-- Rotation entry 1058 in the panel certificates modulo 73. -/
noncomputable def e73x1058 : Entry := ⟨((657,-876,0),(-576,-432,825),(-660,-495,-720)),0,4,59⟩
/-- Rotation entry 1059 in the panel certificates modulo 73. -/
noncomputable def e73x1059 : Entry := ⟨((730,-730,365),(-365,-730,-730),(-730,-365,730)),4,0,0⟩
/-- Rotation entry 1060 in the panel certificates modulo 73. -/
noncomputable def e73x1060 : Entry := ⟨((0,-1095,0),(-657,0,876),(-876,0,-657)),0,3,0⟩
/-- Rotation entry 1061 in the panel certificates modulo 73. -/
noncomputable def e73x1061 : Entry := ⟨((0,0,-1095),(-657,876,0),(-876,-657,0)),0,4,0⟩
/-- Rotation entry 1062 in the panel certificates modulo 73. -/
noncomputable def e73x1062 : Entry := ⟨((-365,-730,-730),(730,-730,365),(730,365,-730)),4,0,0⟩
/-- Rotation entry 1063 in the panel certificates modulo 73. -/
noncomputable def e73x1063 : Entry := ⟨((876,657,0),(657,-876,0),(0,0,-1095)),0,4,0⟩
/-- Rotation entry 1064 in the panel certificates modulo 73. -/
noncomputable def e73x1064 : Entry := ⟨((180,180,-1065),(-15,1080,180),(-1080,15,-180)),0,0,5⟩
/-- Rotation entry 1065 in the panel certificates modulo 73. -/
noncomputable def e73x1065 : Entry := ⟨((0,825,-720),(0,-720,-825),(1095,0,0)),0,0,18⟩
/-- Rotation entry 1066 in the panel certificates modulo 73. -/
noncomputable def e73x1066 : Entry := ⟨((945,360,-420),(540,-420,855),(-120,945,540)),0,0,34⟩
/-- Rotation entry 1067 in the panel certificates modulo 73. -/
noncomputable def e73x1067 : Entry := ⟨((-120,540,-945),(-945,420,360),(-540,-855,-420)),0,0,38⟩
/-- Rotation entry 1068 in the panel certificates modulo 73. -/
noncomputable def e73x1068 : Entry := ⟨((495,180,-960),(720,660,495),(-660,855,-180)),0,0,46⟩
/-- Rotation entry 1069 in the panel certificates modulo 73. -/
noncomputable def e73x1069 : Entry := ⟨((720,495,-660),(660,180,855),(-495,960,180)),0,0,50⟩
/-- Rotation entry 1070 in the panel certificates modulo 73. -/
noncomputable def e73x1070 : Entry := ⟨((720,495,660),(495,-960,180),(660,180,-855)),0,0,51⟩
/-- Rotation entry 1071 in the panel certificates modulo 73. -/
noncomputable def e73x1071 : Entry := ⟨((-180,-495,-960),(855,-660,180),(660,720,-495)),0,0,55⟩
/-- Rotation entry 1072 in the panel certificates modulo 73. -/
noncomputable def e73x1072 : Entry := ⟨((855,-660,-180),(660,720,495),(180,495,-960)),0,0,57⟩
/-- Rotation entry 1073 in the panel certificates modulo 73. -/
noncomputable def e73x1073 : Entry := ⟨((855,-180,-660),(660,495,720),(180,-960,495)),0,0,59⟩
/-- Rotation entry 1074 in the panel certificates modulo 73. -/
noncomputable def e73x1074 : Entry := ⟨((960,180,-495),(180,855,660),(-495,660,-720)),0,0,65⟩
/-- Rotation entry 1075 in the panel certificates modulo 73. -/
noncomputable def e73x1075 : Entry := ⟨((135,120,-1080),(-1080,135,-120),(120,1080,135)),0,0,68⟩
/-- Rotation entry 1076 in the panel certificates modulo 73. -/
noncomputable def e73x1076 : Entry := ⟨((1080,120,135),(135,-1080,-120),(120,135,-1080)),0,0,70⟩
/-- Rotation entry 1077 in the panel certificates modulo 73. -/
noncomputable def e73x1077 : Entry := ⟨((-135,-120,-1080),(-1080,135,120),(120,1080,-135)),0,0,72⟩
/-- Rotation entry 1078 in the panel certificates modulo 73. -/
noncomputable def e73x1078 : Entry := ⟨((1080,-120,135),(-135,-1080,120),(120,-135,-1080)),0,0,74⟩
/-- Rotation entry 1079 in the panel certificates modulo 73. -/
noncomputable def e73x1079 : Entry := ⟨((205,730,-790),(-1030,365,70),(-310,-730,-755)),2,0,2⟩
/-- Rotation entry 1080 in the panel certificates modulo 73. -/
noncomputable def e73x1080 : Entry := ⟨((650,-595,-650),(-250,650,-845),(-845,-650,-250)),2,0,10⟩
/-- Rotation entry 1081 in the panel certificates modulo 73. -/
noncomputable def e73x1081 : Entry := ⟨((35,230,-1070),(-370,1010,205),(-1030,-355,-110)),2,0,25⟩
/-- Rotation entry 1082 in the panel certificates modulo 73. -/
noncomputable def e73x1082 : Entry := ⟨((230,1070,-35),(-1010,205,-370),(355,-110,-1030)),2,0,30⟩
/-- Rotation entry 1083 in the panel certificates modulo 73. -/
noncomputable def e73x1083 : Entry := ⟨((790,595,470),(355,-890,530),(670,-230,-835)),2,0,41⟩
/-- Rotation entry 1084 in the panel certificates modulo 73. -/
noncomputable def e73x1084 : Entry := ⟨((670,-355,790),(-835,-530,470),(230,-890,-595)),3,0,10⟩
/-- Rotation entry 1085 in the panel certificates modulo 73. -/
noncomputable def e73x1085 : Entry := ⟨((950,-275,470),(-530,-250,925),(125,1030,350)),3,0,25⟩
/-- Rotation entry 1086 in the panel certificates modulo 73. -/
noncomputable def e73x1086 : Entry := ⟨((-35,230,-1070),(370,1010,205),(1030,-355,-110)),3,0,28⟩
/-- Rotation entry 1087 in the panel certificates modulo 73. -/
noncomputable def e73x1087 : Entry := ⟨((1030,-205,310),(70,-790,-755),(365,730,-730)),3,0,39⟩
/-- Rotation entry 1088 in the panel certificates modulo 73. -/
noncomputable def e73x1088 : Entry := ⟨((1008,-360,231),(-81,420,1008),(-420,-945,360)),0,3,22⟩
/-- Rotation entry 1089 in the panel certificates modulo 73. -/
noncomputable def e73x1089 : Entry := ⟨((999,-120,-432),(432,540,849),(120,-945,540)),0,3,28⟩
/-- Rotation entry 1090 in the panel certificates modulo 73. -/
noncomputable def e73x1090 : Entry := ⟨((657,0,-876),(876,0,657),(0,1095,0)),0,3,0⟩
/-- Rotation entry 1091 in the panel certificates modulo 73. -/
noncomputable def e73x1091 : Entry := ⟨((0,657,-876),(-1095,0,0),(0,876,657)),0,6,0⟩
/-- Rotation entry 1092 in the panel certificates modulo 73. -/
noncomputable def e73x1092 : Entry := ⟨((420,-945,360),(855,540,420),(540,-120,-945)),0,0,19⟩
/-- Rotation entry 1093 in the panel certificates modulo 73. -/
noncomputable def e73x1093 : Entry := ⟨((-495,180,-960),(-720,660,495),(660,855,-180)),0,0,47⟩
/-- Rotation entry 1094 in the panel certificates modulo 73. -/
noncomputable def e73x1094 : Entry := ⟨((-530,-890,-355),(-470,595,-790),(835,-230,-670)),2,0,26⟩
/-- Rotation entry 1095 in the panel certificates modulo 73. -/
noncomputable def e73x1095 : Entry := ⟨((125,530,-950),(-1030,-250,-275),(350,-925,-470)),2,0,43⟩
/-- Rotation entry 1096 in the panel certificates modulo 73. -/
noncomputable def e73x1096 : Entry := ⟨((-370,845,-590),(-685,-670,-530),(770,-190,-755)),2,0,64⟩
/-- Rotation entry 1097 in the panel certificates modulo 73. -/
noncomputable def e73x1097 : Entry := ⟨((850,595,350),(-350,850,-595),(595,-350,-850)),2,0,67⟩
/-- Rotation entry 1098 in the panel certificates modulo 73. -/
noncomputable def e73x1098 : Entry := ⟨((190,770,-755),(-845,-370,-590),(670,-685,-530)),3,0,61⟩
/-- Rotation entry 1099 in the panel certificates modulo 73. -/
noncomputable def e73x1099 : Entry := ⟨((595,-910,130),(-130,70,1085),(910,605,70)),3,0,64⟩
/-- Rotation entry 1100 in the panel certificates modulo 73. -/
noncomputable def e73x1100 : Entry := ⟨((-15,-180,-1080),(504,-960,153),(972,495,-96)),0,3,10⟩
/-- Rotation entry 1101 in the panel certificates modulo 73. -/
noncomputable def e73x1101 : Entry := ⟨((1065,180,180),(-36,-660,873),(252,-855,-636)),0,3,16⟩
/-- Rotation entry 1102 in the panel certificates modulo 73. -/
noncomputable def e73x1102 : Entry := ⟨((945,120,540),(-36,1080,-177),(552,-135,-936)),0,3,26⟩
/-- Rotation entry 1103 in the panel certificates modulo 73. -/
noncomputable def e73x1103 : Entry := ⟨((420,-945,-360),(1008,360,231),(81,420,-1008)),0,3,41⟩
/-- Rotation entry 1104 in the panel certificates modulo 73. -/
noncomputable def e73x1104 : Entry := ⟨((-36,1065,-252),(873,180,636),(660,-180,-855)),0,3,43⟩
/-- Rotation entry 1105 in the panel certificates modulo 73. -/
noncomputable def e73x1105 : Entry := ⟨((-135,-1080,-120),(-744,180,-783),(792,-15,-756)),0,3,67⟩
/-- Rotation entry 1106 in the panel certificates modulo 73. -/
noncomputable def e73x1106 : Entry := ⟨((660,720,-495),(-855,660,-180),(180,495,960)),0,0,55⟩
/-- Rotation entry 1107 in the panel certificates modulo 73. -/
noncomputable def e73x1107 : Entry := ⟨((1010,-355,-230),(205,-110,1070),(-370,-1030,-35)),2,0,51⟩
/-- Rotation entry 1108 in the panel certificates modulo 73. -/
noncomputable def e73x1108 : Entry := ⟨((275,-950,470),(-250,-530,-925),(1030,125,-350)),3,0,26⟩
/-- Rotation entry 1109 in the panel certificates modulo 73. -/
noncomputable def e73x1109 : Entry := ⟨((1030,-250,-275),(350,925,470),(-125,530,-950)),3,0,50⟩
/-- Rotation entry 1110 in the panel certificates modulo 73. -/
noncomputable def e73x1110 : Entry := ⟨((1085,130,-70),(130,-595,910),(70,-910,-605)),3,0,51⟩
/-- Rotation entry 1111 in the panel certificates modulo 73. -/
noncomputable def e73x1111 : Entry := ⟨((903,-360,-504),(504,945,228),(-360,420,-945)),0,3,30⟩
/-- Rotation entry 1112 in the panel certificates modulo 73. -/
noncomputable def e73x1112 : Entry := ⟨((855,-420,-540),(684,540,663),(12,-855,684)),0,3,39⟩
/-- Rotation entry 1113 in the panel certificates modulo 73. -/
noncomputable def e73x1113 : Entry := ⟨((-231,-720,-792),(792,-660,369),(720,495,-660)),0,3,50⟩
/-- Rotation entry 1114 in the panel certificates modulo 73. -/
noncomputable def e73x1114 : Entry := ⟨((-365,-730,-730),(730,365,-730),(730,-730,365)),4,0,0⟩
/-- Rotation entry 1115 in the panel certificates modulo 73. -/
noncomputable def e73x1115 : Entry := ⟨((180,-1065,180),(-15,180,1080),(-1080,-180,15)),0,0,7⟩
/-- Rotation entry 1116 in the panel certificates modulo 73. -/
noncomputable def e73x1116 : Entry := ⟨((945,-420,360),(540,855,-420),(-120,540,945)),0,0,24⟩
/-- Rotation entry 1117 in the panel certificates modulo 73. -/
noncomputable def e73x1117 : Entry := ⟨((-120,-945,540),(-945,360,420),(-540,-420,-855)),0,0,25⟩
/-- Rotation entry 1118 in the panel certificates modulo 73. -/
noncomputable def e73x1118 : Entry := ⟨((960,-495,180),(180,660,855),(-495,-720,660)),0,0,44⟩
/-- Rotation entry 1119 in the panel certificates modulo 73. -/
noncomputable def e73x1119 : Entry := ⟨((720,660,495),(495,180,-960),(660,-855,180)),0,0,46⟩
/-- Rotation entry 1120 in the panel certificates modulo 73. -/
noncomputable def e73x1120 : Entry := ⟨((660,180,855),(720,495,-660),(495,-960,-180)),0,0,50⟩
/-- Rotation entry 1121 in the panel certificates modulo 73. -/
noncomputable def e73x1121 : Entry := ⟨((720,-660,495),(660,855,180),(-495,180,960)),0,0,53⟩
/-- Rotation entry 1122 in the panel certificates modulo 73. -/
noncomputable def e73x1122 : Entry := ⟨((660,-495,720),(-855,-180,660),(180,960,495)),0,0,61⟩
/-- Rotation entry 1123 in the panel certificates modulo 73. -/
noncomputable def e73x1123 : Entry := ⟨((-135,-1080,-120),(-1080,120,135),(120,-135,1080)),0,0,67⟩
/-- Rotation entry 1124 in the panel certificates modulo 73. -/
noncomputable def e73x1124 : Entry := ⟨((1080,135,-120),(-135,120,-1080),(120,-1080,-135)),0,0,69⟩
/-- Rotation entry 1125 in the panel certificates modulo 73. -/
noncomputable def e73x1125 : Entry := ⟨((135,-1080,120),(-1080,-120,135),(120,135,1080)),0,0,71⟩
/-- Rotation entry 1126 in the panel certificates modulo 73. -/
noncomputable def e73x1126 : Entry := ⟨((1080,135,120),(135,-120,-1080),(120,-1080,135)),0,0,73⟩
/-- Rotation entry 1127 in the panel certificates modulo 73. -/
noncomputable def e73x1127 : Entry := ⟨((670,790,-355),(-835,470,-530),(230,-595,-890)),2,0,12⟩
/-- Rotation entry 1128 in the panel certificates modulo 73. -/
noncomputable def e73x1128 : Entry := ⟨((1070,230,-35),(110,-355,1030),(-205,1010,370)),2,0,21⟩
/-- Rotation entry 1129 in the panel certificates modulo 73. -/
noncomputable def e73x1129 : Entry := ⟨((70,-755,-790),(1030,310,-205),(365,-730,730)),2,0,22⟩
/-- Rotation entry 1130 in the panel certificates modulo 73. -/
noncomputable def e73x1130 : Entry := ⟨((-35,-1070,230),(370,205,1010),(1030,-110,-355)),2,0,31⟩
/-- Rotation entry 1131 in the panel certificates modulo 73. -/
noncomputable def e73x1131 : Entry := ⟨((530,-925,250),(125,350,1030),(950,470,-275)),2,0,38⟩
/-- Rotation entry 1132 in the panel certificates modulo 73. -/
noncomputable def e73x1132 : Entry := ⟨((205,-790,730),(-1030,70,365),(-310,-755,-730)),3,0,1⟩
/-- Rotation entry 1133 in the panel certificates modulo 73. -/
noncomputable def e73x1133 : Entry := ⟨((-250,-845,650),(845,250,650),(650,-650,-595)),3,0,12⟩
/-- Rotation entry 1134 in the panel certificates modulo 73. -/
noncomputable def e73x1134 : Entry := ⟨((790,470,595),(355,530,-890),(670,-835,-230)),3,0,21⟩
/-- Rotation entry 1135 in the panel certificates modulo 73. -/
noncomputable def e73x1135 : Entry := ⟨((230,-35,1070),(-1010,-370,205),(355,-1030,-110)),3,0,33⟩
/-- Rotation entry 1136 in the panel certificates modulo 73. -/
noncomputable def e73x1136 : Entry := ⟨((35,-1070,230),(-370,205,1010),(-1030,-110,-355)),3,0,38⟩
/-- Rotation entry 1137 in the panel certificates modulo 73. -/
noncomputable def e73x1137 : Entry := ⟨((999,-432,-120),(432,849,540),(120,540,-945)),0,4,31⟩
/-- Rotation entry 1138 in the panel certificates modulo 73. -/
noncomputable def e73x1138 : Entry := ⟨((657,-876,0),(876,657,0),(0,0,1095)),0,4,0⟩
/-- Rotation entry 1139 in the panel certificates modulo 73. -/
noncomputable def e73x1139 : Entry := ⟨((275,470,-950),(-250,-925,-530),(1030,-350,125)),2,0,32⟩
/-- Rotation entry 1140 in the panel certificates modulo 73. -/
noncomputable def e73x1140 : Entry := ⟨((1085,-70,130),(130,910,-595),(70,-605,-910)),2,0,46⟩
/-- Rotation entry 1141 in the panel certificates modulo 73. -/
noncomputable def e73x1141 : Entry := ⟨((1030,-275,-250),(350,470,925),(-125,-950,530)),2,0,53⟩
/-- Rotation entry 1142 in the panel certificates modulo 73. -/
noncomputable def e73x1142 : Entry := ⟨((190,-755,770),(-845,-590,-370),(670,-530,-685)),2,0,55⟩
/-- Rotation entry 1143 in the panel certificates modulo 73. -/
noncomputable def e73x1143 : Entry := ⟨((-530,-355,-890),(-470,-790,595),(835,-670,-230)),3,0,32⟩
/-- Rotation entry 1144 in the panel certificates modulo 73. -/
noncomputable def e73x1144 : Entry := ⟨((1010,-230,-355),(205,1070,-110),(-370,-35,-1030)),3,0,46⟩
/-- Rotation entry 1145 in the panel certificates modulo 73. -/
noncomputable def e73x1145 : Entry := ⟨((855,-540,-420),(684,663,540),(12,684,-855)),0,4,22⟩
/-- Rotation entry 1146 in the panel certificates modulo 73. -/
noncomputable def e73x1146 : Entry := ⟨((903,-504,-360),(504,228,945),(-360,-945,420)),0,4,33⟩
/-- Rotation entry 1147 in the panel certificates modulo 73. -/
noncomputable def e73x1147 : Entry := ⟨((1008,231,-360),(-81,1008,420),(-420,360,-945)),0,4,39⟩
/-- Rotation entry 1148 in the panel certificates modulo 73. -/
noncomputable def e73x1148 : Entry := ⟨((-231,-792,-720),(792,369,-660),(720,-660,495)),0,4,53⟩
/-- Rotation entry 1149 in the panel certificates modulo 73. -/
noncomputable def e73x1149 : Entry := ⟨((0,-876,657),(-1095,0,0),(0,657,876)),0,5,0⟩
/-- Rotation entry 1150 in the panel certificates modulo 73. -/
noncomputable def e73x1150 : Entry := ⟨((420,360,-945),(855,420,540),(540,-945,-120)),0,0,42⟩
/-- Rotation entry 1151 in the panel certificates modulo 73. -/
noncomputable def e73x1151 : Entry := ⟨((-495,-960,180),(-720,495,660),(660,-180,855)),0,0,54⟩
/-- Rotation entry 1152 in the panel certificates modulo 73. -/
noncomputable def e73x1152 : Entry := ⟨((595,130,-910),(-130,1085,70),(910,70,605)),2,0,49⟩
/-- Rotation entry 1153 in the panel certificates modulo 73. -/
noncomputable def e73x1153 : Entry := ⟨((-370,-590,845),(-685,-530,-670),(770,-755,-190)),3,0,49⟩
/-- Rotation entry 1154 in the panel certificates modulo 73. -/
noncomputable def e73x1154 : Entry := ⟨((125,-950,530),(-1030,-275,-250),(350,-470,-925)),3,0,52⟩
/-- Rotation entry 1155 in the panel certificates modulo 73. -/
noncomputable def e73x1155 : Entry := ⟨((850,350,595),(-350,-595,850),(595,-850,-350)),3,0,72⟩
/-- Rotation entry 1156 in the panel certificates modulo 73. -/
noncomputable def e73x1156 : Entry := ⟨((-15,-1080,-180),(504,153,-960),(972,-96,495)),0,4,12⟩
/-- Rotation entry 1157 in the panel certificates modulo 73. -/
noncomputable def e73x1157 : Entry := ⟨((1065,180,180),(-36,873,-660),(252,-636,-855)),0,4,16⟩
/-- Rotation entry 1158 in the panel certificates modulo 73. -/
noncomputable def e73x1158 : Entry := ⟨((420,-360,-945),(1008,231,360),(81,-1008,420)),0,4,21⟩
/-- Rotation entry 1159 in the panel certificates modulo 73. -/
noncomputable def e73x1159 : Entry := ⟨((945,540,120),(-36,-177,1080),(552,-936,-135)),0,4,32⟩
/-- Rotation entry 1160 in the panel certificates modulo 73. -/
noncomputable def e73x1160 : Entry := ⟨((-36,-252,1065),(873,636,180),(660,-855,-180)),0,4,52⟩
/-- Rotation entry 1161 in the panel certificates modulo 73. -/
noncomputable def e73x1161 : Entry := ⟨((-135,-120,-1080),(-744,-783,180),(792,-756,-15)),0,4,72⟩
/-- Rotation entry 1162 in the panel certificates modulo 73. -/
noncomputable def e73x1162 : Entry := ⟨((0,1095,0),(0,0,1095),(-1095,0,0)),0,0,0⟩
/-- Rotation entry 1163 in the panel certificates modulo 73. -/
noncomputable def e73x1163 : Entry := ⟨((0,0,1095),(0,1095,0),(-1095,0,0)),0,0,0⟩
/-- Rotation entry 1164 in the panel certificates modulo 73. -/
noncomputable def e73x1164 : Entry := ⟨((-730,365,-730),(365,-730,-730),(730,730,-365)),1,0,0⟩
/-- Rotation entry 1165 in the panel certificates modulo 73. -/
noncomputable def e73x1165 : Entry := ⟨((-730,365,730),(730,730,365),(365,-730,730)),2,0,0⟩
/-- Rotation entry 1166 in the panel certificates modulo 73. -/
noncomputable def e73x1166 : Entry := ⟨((-730,730,365),(730,365,730),(365,730,-730)),3,0,0⟩
/-- Rotation entry 1167 in the panel certificates modulo 73. -/
noncomputable def e73x1167 : Entry := ⟨((-1095,0,0),(0,-876,657),(0,-657,-876)),0,5,0⟩
/-- Rotation entry 1168 in the panel certificates modulo 73. -/
noncomputable def e73x1168 : Entry := ⟨((-1095,0,0),(0,657,-876),(0,-876,-657)),0,6,0⟩
/-- Rotation entry 1169 in the panel certificates modulo 73. -/
noncomputable def e73x1169 : Entry := ⟨((-146,-803,730),(-365,730,730),(-1022,-146,-365)),1,1,0⟩
/-- Rotation entry 1170 in the panel certificates modulo 73. -/
noncomputable def e73x1170 : Entry := ⟨((-146,730,-803),(-365,730,730),(-1022,-365,-146)),1,2,0⟩
/-- Rotation entry 1171 in the panel certificates modulo 73. -/
noncomputable def e73x1171 : Entry := ⟨((-365,730,-730),(1022,146,-365),(-146,-803,-730)),2,1,0⟩
/-- Rotation entry 1172 in the panel certificates modulo 73. -/
noncomputable def e73x1172 : Entry := ⟨((-365,-730,730),(1022,-365,146),(-146,-730,-803)),3,2,0⟩
/-- Rotation entry 1173 in the panel certificates modulo 73. -/
noncomputable def e73x1173 : Entry := ⟨((-825,-720,0),(0,0,1095),(-720,825,0)),0,0,1⟩
/-- Rotation entry 1174 in the panel certificates modulo 73. -/
noncomputable def e73x1174 : Entry := ⟨((-825,0,-720),(0,1095,0),(-720,0,825)),0,0,2⟩
/-- Rotation entry 1175 in the panel certificates modulo 73. -/
noncomputable def e73x1175 : Entry := ⟨((-180,-180,-1065),(1080,-15,-180),(15,-1080,180)),0,0,6⟩
/-- Rotation entry 1176 in the panel certificates modulo 73. -/
noncomputable def e73x1176 : Entry := ⟨((-1080,-180,-15),(15,-180,1080),(180,-1065,-180)),0,0,8⟩
/-- Rotation entry 1177 in the panel certificates modulo 73. -/
noncomputable def e73x1177 : Entry := ⟨((-180,-1065,-180),(1080,-180,-15),(15,180,-1080)),0,0,9⟩
/-- Rotation entry 1178 in the panel certificates modulo 73. -/
noncomputable def e73x1178 : Entry := ⟨((-180,-1065,180),(15,180,1080),(-1080,180,-15)),0,0,10⟩
/-- Rotation entry 1179 in the panel certificates modulo 73. -/
noncomputable def e73x1179 : Entry := ⟨((-1080,-15,-180),(15,1080,-180),(180,-180,-1065)),0,0,11⟩
/-- Rotation entry 1180 in the panel certificates modulo 73. -/
noncomputable def e73x1180 : Entry := ⟨((-180,180,-1065),(15,1080,180),(-1080,-15,180)),0,0,12⟩
/-- Rotation entry 1181 in the panel certificates modulo 73. -/
noncomputable def e73x1181 : Entry := ⟨((-1065,-180,-180),(-180,-15,1080),(-180,1080,-15)),0,0,16⟩
/-- Rotation entry 1182 in the panel certificates modulo 73. -/
noncomputable def e73x1182 : Entry := ⟨((0,-825,-720),(0,-720,825),(-1095,0,0)),0,0,17⟩
/-- Rotation entry 1183 in the panel certificates modulo 73. -/
noncomputable def e73x1183 : Entry := ⟨((0,-720,-825),(0,825,-720),(-1095,0,0)),0,0,18⟩
/-- Rotation entry 1184 in the panel certificates modulo 73. -/
noncomputable def e73x1184 : Entry := ⟨((-855,420,-540),(540,945,-120),(420,-360,-945)),0,0,21⟩
/-- Rotation entry 1185 in the panel certificates modulo 73. -/
noncomputable def e73x1185 : Entry := ⟨((-855,540,420),(540,120,945),(-420,-945,360)),0,0,22⟩
/-- Rotation entry 1186 in the panel certificates modulo 73. -/
noncomputable def e73x1186 : Entry := ⟨((-945,-120,-540),(-360,945,420),(-420,-540,855)),0,0,26⟩
/-- Rotation entry 1187 in the panel certificates modulo 73. -/
noncomputable def e73x1187 : Entry := ⟨((-945,120,540),(360,945,420),(420,-540,855)),0,0,27⟩
/-- Rotation entry 1188 in the panel certificates modulo 73. -/
noncomputable def e73x1188 : Entry := ⟨((120,-945,540),(-540,420,855),(-945,-360,-420)),0,0,28⟩
/-- Rotation entry 1189 in the panel certificates modulo 73. -/
noncomputable def e73x1189 : Entry := ⟨((-945,-420,360),(-540,855,-420),(-120,-540,-945)),0,0,29⟩
/-- Rotation entry 1190 in the panel certificates modulo 73. -/
noncomputable def e73x1190 : Entry := ⟨((-360,420,-945),(-420,855,540),(-945,-540,120)),0,0,30⟩
/-- Rotation entry 1191 in the panel certificates modulo 73. -/
noncomputable def e73x1191 : Entry := ⟨((120,540,-945),(-540,855,420),(-945,-420,-360)),0,0,31⟩
/-- Rotation entry 1192 in the panel certificates modulo 73. -/
noncomputable def e73x1192 : Entry := ⟨((-945,-540,-120),(-360,420,945),(-420,855,-540)),0,0,32⟩
/-- Rotation entry 1193 in the panel certificates modulo 73. -/
noncomputable def e73x1193 : Entry := ⟨((-360,-945,420),(-420,540,855),(-945,120,-540)),0,0,33⟩
/-- Rotation entry 1194 in the panel certificates modulo 73. -/
noncomputable def e73x1194 : Entry := ⟨((-945,360,-420),(-540,-420,855),(-120,-945,-540)),0,0,35⟩
/-- Rotation entry 1195 in the panel certificates modulo 73. -/
noncomputable def e73x1195 : Entry := ⟨((-945,540,120),(360,420,945),(420,855,-540)),0,0,37⟩
/-- Rotation entry 1196 in the panel certificates modulo 73. -/
noncomputable def e73x1196 : Entry := ⟨((-855,420,540),(540,945,120),(-420,360,-945)),0,0,39⟩
/-- Rotation entry 1197 in the panel certificates modulo 73. -/
noncomputable def e73x1197 : Entry := ⟨((-855,-540,420),(540,-120,945),(420,-945,-360)),0,0,41⟩
/-- Rotation entry 1198 in the panel certificates modulo 73. -/
noncomputable def e73x1198 : Entry := ⟨((-660,180,855),(720,-495,660),(-495,-960,-180)),0,0,43⟩
/-- Rotation entry 1199 in the panel certificates modulo 73. -/
noncomputable def e73x1199 : Entry := ⟨((-960,495,-180),(495,720,-660),(180,660,855)),0,0,44⟩
/-- Rotation entry 1200 in the panel certificates modulo 73. -/
noncomputable def e73x1200 : Entry := ⟨((-960,180,495),(-180,855,-660),(-495,-660,-720)),0,0,45⟩
/-- Rotation entry 1201 in the panel certificates modulo 73. -/
noncomputable def e73x1201 : Entry := ⟨((-720,-660,-495),(495,180,-960),(660,-855,180)),0,0,46⟩
/-- Rotation entry 1202 in the panel certificates modulo 73. -/
noncomputable def e73x1202 : Entry := ⟨((-495,180,-960),(720,-660,-495),(660,855,-180)),0,0,47⟩
/-- Rotation entry 1203 in the panel certificates modulo 73. -/
noncomputable def e73x1203 : Entry := ⟨((-960,-180,-495),(-495,660,720),(180,855,-660)),0,0,48⟩
/-- Rotation entry 1204 in the panel certificates modulo 73. -/
noncomputable def e73x1204 : Entry := ⟨((-495,720,-660),(960,495,-180),(180,-660,-855)),0,0,49⟩
/-- Rotation entry 1205 in the panel certificates modulo 73. -/
noncomputable def e73x1205 : Entry := ⟨((-720,-495,660),(660,180,855),(-495,960,180)),0,0,50⟩
/-- Rotation entry 1206 in the panel certificates modulo 73. -/
noncomputable def e73x1206 : Entry := ⟨((-720,-495,-660),(495,-960,180),(660,180,-855)),0,0,51⟩
/-- Rotation entry 1207 in the panel certificates modulo 73. -/
noncomputable def e73x1207 : Entry := ⟨((-660,855,180),(720,660,-495),(-495,-180,-960)),0,0,52⟩
/-- Rotation entry 1208 in the panel certificates modulo 73. -/
noncomputable def e73x1208 : Entry := ⟨((-720,660,-495),(660,855,180),(-495,180,960)),0,0,53⟩
/-- Rotation entry 1209 in the panel certificates modulo 73. -/
noncomputable def e73x1209 : Entry := ⟨((-495,-960,180),(720,-495,-660),(660,-180,855)),0,0,54⟩
/-- Rotation entry 1210 in the panel certificates modulo 73. -/
noncomputable def e73x1210 : Entry := ⟨((-855,660,-180),(660,720,-495),(-180,-495,-960)),0,0,55⟩
/-- Rotation entry 1211 in the panel certificates modulo 73. -/
noncomputable def e73x1211 : Entry := ⟨((-855,180,-660),(180,-960,-495),(660,495,-720)),0,0,56⟩
/-- Rotation entry 1212 in the panel certificates modulo 73. -/
noncomputable def e73x1212 : Entry := ⟨((-855,660,180),(180,495,-960),(-660,-720,-495)),0,0,57⟩
/-- Rotation entry 1213 in the panel certificates modulo 73. -/
noncomputable def e73x1213 : Entry := ⟨((-855,180,660),(180,-960,495),(-660,-495,-720)),0,0,59⟩
/-- Rotation entry 1214 in the panel certificates modulo 73. -/
noncomputable def e73x1214 : Entry := ⟨((-855,-180,660),(660,-495,720),(-180,-960,-495)),0,0,61⟩
/-- Rotation entry 1215 in the panel certificates modulo 73. -/
noncomputable def e73x1215 : Entry := ⟨((-855,-660,180),(180,-495,-960),(660,-720,495)),0,0,62⟩
/-- Rotation entry 1216 in the panel certificates modulo 73. -/
noncomputable def e73x1216 : Entry := ⟨((-960,495,180),(-180,-660,855),(-495,-720,-660)),0,0,63⟩
/-- Rotation entry 1217 in the panel certificates modulo 73. -/
noncomputable def e73x1217 : Entry := ⟨((-495,-660,720),(960,-180,495),(180,-855,-660)),0,0,64⟩
/-- Rotation entry 1218 in the panel certificates modulo 73. -/
noncomputable def e73x1218 : Entry := ⟨((-960,-180,495),(495,-660,720),(180,855,660)),0,0,65⟩
/-- Rotation entry 1219 in the panel certificates modulo 73. -/
noncomputable def e73x1219 : Entry := ⟨((-960,-495,-180),(-495,720,660),(180,-660,855)),0,0,66⟩
/-- Rotation entry 1220 in the panel certificates modulo 73. -/
noncomputable def e73x1220 : Entry := ⟨((-1080,120,135),(120,-135,1080),(135,1080,120)),0,0,67⟩
/-- Rotation entry 1221 in the panel certificates modulo 73. -/
noncomputable def e73x1221 : Entry := ⟨((-1080,-135,120),(-120,1080,135),(-135,120,-1080)),0,0,69⟩
/-- Rotation entry 1222 in the panel certificates modulo 73. -/
noncomputable def e73x1222 : Entry := ⟨((-1080,135,120),(120,1080,-135),(135,120,1080)),0,0,72⟩
/-- Rotation entry 1223 in the panel certificates modulo 73. -/
noncomputable def e73x1223 : Entry := ⟨((-1080,120,-135),(-120,135,1080),(-135,-1080,120)),0,0,74⟩
/-- Rotation entry 1224 in the panel certificates modulo 73. -/
noncomputable def e73x1224 : Entry := ⟨((-790,-730,205),(755,-730,310),(-70,365,1030)),2,0,3⟩
/-- Rotation entry 1225 in the panel certificates modulo 73. -/
noncomputable def e73x1225 : Entry := ⟨((-890,-230,-595),(355,670,-790),(-530,835,470)),2,0,13⟩
/-- Rotation entry 1226 in the panel certificates modulo 73. -/
noncomputable def e73x1226 : Entry := ⟨((-350,-125,-1030),(925,-530,-250),(-470,-950,275)),2,0,19⟩
/-- Rotation entry 1227 in the panel certificates modulo 73. -/
noncomputable def e73x1227 : Entry := ⟨((-355,530,-890),(670,835,230),(-790,470,595)),2,0,20⟩
/-- Rotation entry 1228 in the panel certificates modulo 73. -/
noncomputable def e73x1228 : Entry := ⟨((-205,-1030,310),(-730,365,730),(-790,-70,-755)),2,0,23⟩
/-- Rotation entry 1229 in the panel certificates modulo 73. -/
noncomputable def e73x1229 : Entry := ⟨((-1010,370,-205),(-230,-35,1070),(355,1030,110)),2,0,36⟩
/-- Rotation entry 1230 in the panel certificates modulo 73. -/
noncomputable def e73x1230 : Entry := ⟨((-1070,-35,230),(-110,1030,-355),(205,370,1010)),2,0,40⟩
/-- Rotation entry 1231 in the panel certificates modulo 73. -/
noncomputable def e73x1231 : Entry := ⟨((-910,-595,130),(-605,910,-70),(70,130,1085)),2,0,58⟩
/-- Rotation entry 1232 in the panel certificates modulo 73. -/
noncomputable def e73x1232 : Entry := ⟨((-530,-755,590),(670,190,845),(-685,770,370)),2,0,68⟩
/-- Rotation entry 1233 in the panel certificates modulo 73. -/
noncomputable def e73x1233 : Entry := ⟨((-755,-530,590),(-770,685,-370),(-190,-670,-845)),2,0,70⟩
/-- Rotation entry 1234 in the panel certificates modulo 73. -/
noncomputable def e73x1234 : Entry := ⟨((-845,190,-670),(370,-770,-685),(-590,-755,530)),2,0,71⟩
/-- Rotation entry 1235 in the panel certificates modulo 73. -/
noncomputable def e73x1235 : Entry := ⟨((-595,-850,-350),(350,-595,850),(-850,350,595)),2,0,73⟩
/-- Rotation entry 1236 in the panel certificates modulo 73. -/
noncomputable def e73x1236 : Entry := ⟨((-790,205,-730),(755,310,-730),(-70,1030,365)),3,0,4⟩
/-- Rotation entry 1237 in the panel certificates modulo 73. -/
noncomputable def e73x1237 : Entry := ⟨((-890,-595,-230),(355,-790,670),(-530,470,835)),3,0,13⟩
/-- Rotation entry 1238 in the panel certificates modulo 73. -/
noncomputable def e73x1238 : Entry := ⟨((110,355,-1030),(205,1010,370),(-1070,230,-35)),3,0,20⟩
/-- Rotation entry 1239 in the panel certificates modulo 73. -/
noncomputable def e73x1239 : Entry := ⟨((-1010,-205,370),(-230,1070,-35),(355,110,1030)),3,0,23⟩
/-- Rotation entry 1240 in the panel certificates modulo 73. -/
noncomputable def e73x1240 : Entry := ⟨((-205,310,-1030),(-730,730,365),(-790,-755,-70)),3,0,36⟩
/-- Rotation entry 1241 in the panel certificates modulo 73. -/
noncomputable def e73x1241 : Entry := ⟨((-355,-890,530),(670,230,835),(-790,595,470)),3,0,40⟩
/-- Rotation entry 1242 in the panel certificates modulo 73. -/
noncomputable def e73x1242 : Entry := ⟨((-350,-1030,-125),(925,-250,-530),(-470,275,-950)),3,0,42⟩
/-- Rotation entry 1243 in the panel certificates modulo 73. -/
noncomputable def e73x1243 : Entry := ⟨((-910,130,-595),(-605,-70,910),(70,1085,130)),3,0,60⟩
/-- Rotation entry 1244 in the panel certificates modulo 73. -/
noncomputable def e73x1244 : Entry := ⟨((-845,-670,190),(370,-685,-770),(-590,530,-755)),3,0,68⟩
/-- Rotation entry 1245 in the panel certificates modulo 73. -/
noncomputable def e73x1245 : Entry := ⟨((-595,-350,-850),(350,850,-595),(-850,595,350)),3,0,70⟩
/-- Rotation entry 1246 in the panel certificates modulo 73. -/
noncomputable def e73x1246 : Entry := ⟨((-530,590,-755),(670,845,190),(-685,370,770)),3,0,71⟩
/-- Rotation entry 1247 in the panel certificates modulo 73. -/
noncomputable def e73x1247 : Entry := ⟨((-755,590,-530),(-770,-370,685),(-190,-845,-670)),3,0,73⟩
/-- Rotation entry 1248 in the panel certificates modulo 73. -/
noncomputable def e73x1248 : Entry := ⟨((-825,0,720),(432,876,495),(576,-657,660)),0,1,3⟩
/-- Rotation entry 1249 in the panel certificates modulo 73. -/
noncomputable def e73x1249 : Entry := ⟨((-1065,180,-180),(252,636,-855),(-36,-873,-660)),0,1,14⟩
/-- Rotation entry 1250 in the panel certificates modulo 73. -/
noncomputable def e73x1250 : Entry := ⟨((-180,-15,-1080),(-783,756,120),(-744,-792,135)),0,1,15⟩
/-- Rotation entry 1251 in the panel certificates modulo 73. -/
noncomputable def e73x1251 : Entry := ⟨((120,-540,-945),(-432,849,-540),(-999,-432,120)),0,1,24⟩
/-- Rotation entry 1252 in the panel certificates modulo 73. -/
noncomputable def e73x1252 : Entry := ⟨((-945,-360,420),(504,-903,360),(-228,-504,-945)),0,1,34⟩
/-- Rotation entry 1253 in the panel certificates modulo 73. -/
noncomputable def e73x1253 : Entry := ⟨((-657,-876,0),(576,-432,825),(660,-495,-720)),0,1,58⟩
/-- Rotation entry 1254 in the panel certificates modulo 73. -/
noncomputable def e73x1254 : Entry := ⟨((-825,720,0),(432,495,876),(576,660,-657)),0,2,4⟩
/-- Rotation entry 1255 in the panel certificates modulo 73. -/
noncomputable def e73x1255 : Entry := ⟨((-180,-1080,-15),(-783,120,756),(-744,135,-792)),0,2,14⟩
/-- Rotation entry 1256 in the panel certificates modulo 73. -/
noncomputable def e73x1256 : Entry := ⟨((-1065,-180,180),(252,-855,636),(-36,-660,-873)),0,2,15⟩
/-- Rotation entry 1257 in the panel certificates modulo 73. -/
noncomputable def e73x1257 : Entry := ⟨((-945,420,-360),(504,360,-903),(-228,-945,-504)),0,2,24⟩
/-- Rotation entry 1258 in the panel certificates modulo 73. -/
noncomputable def e73x1258 : Entry := ⟨((120,-945,-540),(-432,-540,849),(-999,120,-432)),0,2,34⟩
/-- Rotation entry 1259 in the panel certificates modulo 73. -/
noncomputable def e73x1259 : Entry := ⟨((-657,0,-876),(576,825,-432),(660,-720,-495)),0,2,60⟩
/-- Rotation entry 1260 in the panel certificates modulo 73. -/
noncomputable def e73x1260 : Entry := ⟨((-730,365,730),(730,730,365),(-365,730,-730)),2,0,0⟩
/-- Rotation entry 1261 in the panel certificates modulo 73. -/
noncomputable def e73x1261 : Entry := ⟨((-730,-730,365),(365,-730,-730),(730,-365,730)),1,0,0⟩
/-- Rotation entry 1262 in the panel certificates modulo 73. -/
noncomputable def e73x1262 : Entry := ⟨((-730,730,365),(730,365,730),(-365,-730,730)),3,0,0⟩
/-- Rotation entry 1263 in the panel certificates modulo 73. -/
noncomputable def e73x1263 : Entry := ⟨((365,-730,-730),(-730,-730,365),(-730,365,-730)),1,0,0⟩
/-- Rotation entry 1264 in the panel certificates modulo 73. -/
noncomputable def e73x1264 : Entry := ⟨((-876,657,0),(-657,-876,0),(0,0,-1095)),0,1,0⟩
/-- Rotation entry 1265 in the panel certificates modulo 73. -/
noncomputable def e73x1265 : Entry := ⟨((0,825,-720),(0,-720,-825),(-1095,0,0)),0,0,18⟩
/-- Rotation entry 1266 in the panel certificates modulo 73. -/
noncomputable def e73x1266 : Entry := ⟨((-945,360,-420),(-540,-420,855),(120,945,540)),0,0,35⟩
/-- Rotation entry 1267 in the panel certificates modulo 73. -/
noncomputable def e73x1267 : Entry := ⟨((-720,495,-660),(-660,180,855),(495,960,180)),0,0,43⟩
/-- Rotation entry 1268 in the panel certificates modulo 73. -/
noncomputable def e73x1268 : Entry := ⟨((-720,495,660),(-495,-960,180),(-660,180,-855)),0,0,54⟩
/-- Rotation entry 1269 in the panel certificates modulo 73. -/
noncomputable def e73x1269 : Entry := ⟨((-855,-180,-660),(-660,495,720),(-180,-960,495)),0,0,58⟩
/-- Rotation entry 1270 in the panel certificates modulo 73. -/
noncomputable def e73x1270 : Entry := ⟨((-855,-660,-180),(-660,720,495),(-180,495,-960)),0,0,60⟩
/-- Rotation entry 1271 in the panel certificates modulo 73. -/
noncomputable def e73x1271 : Entry := ⟨((180,-495,-960),(-855,-660,180),(-660,720,-495)),0,0,62⟩
/-- Rotation entry 1272 in the panel certificates modulo 73. -/
noncomputable def e73x1272 : Entry := ⟨((-960,180,-495),(-180,855,660),(495,660,-720)),0,0,64⟩
/-- Rotation entry 1273 in the panel certificates modulo 73. -/
noncomputable def e73x1273 : Entry := ⟨((-1080,120,135),(-135,-1080,-120),(-120,135,-1080)),0,0,67⟩
/-- Rotation entry 1274 in the panel certificates modulo 73. -/
noncomputable def e73x1274 : Entry := ⟨((-135,120,-1080),(1080,135,-120),(-120,1080,135)),0,0,69⟩
/-- Rotation entry 1275 in the panel certificates modulo 73. -/
noncomputable def e73x1275 : Entry := ⟨((-1080,-120,135),(135,-1080,120),(-120,-135,-1080)),0,0,71⟩
/-- Rotation entry 1276 in the panel certificates modulo 73. -/
noncomputable def e73x1276 : Entry := ⟨((135,-120,-1080),(1080,135,120),(-120,1080,-135)),0,0,73⟩
/-- Rotation entry 1277 in the panel certificates modulo 73. -/
noncomputable def e73x1277 : Entry := ⟨((-670,-355,790),(835,-530,470),(-230,-890,-595)),2,0,7⟩
/-- Rotation entry 1278 in the panel certificates modulo 73. -/
noncomputable def e73x1278 : Entry := ⟨((-950,-275,470),(530,-250,925),(-125,1030,350)),2,0,28⟩
/-- Rotation entry 1279 in the panel certificates modulo 73. -/
noncomputable def e73x1279 : Entry := ⟨((-1030,-205,310),(-70,-790,-755),(-365,730,-730)),2,0,42⟩
/-- Rotation entry 1280 in the panel certificates modulo 73. -/
noncomputable def e73x1280 : Entry := ⟨((-205,730,-790),(1030,365,70),(310,-730,-755)),3,0,3⟩
/-- Rotation entry 1281 in the panel certificates modulo 73. -/
noncomputable def e73x1281 : Entry := ⟨((-650,-595,-650),(250,650,-845),(845,-650,-250)),3,0,7⟩
/-- Rotation entry 1282 in the panel certificates modulo 73. -/
noncomputable def e73x1282 : Entry := ⟨((-230,1070,-35),(1010,205,-370),(-355,-110,-1030)),3,0,23⟩
/-- Rotation entry 1283 in the panel certificates modulo 73. -/
noncomputable def e73x1283 : Entry := ⟨((-790,595,470),(-355,-890,530),(-670,-230,-835)),3,0,40⟩
/-- Rotation entry 1284 in the panel certificates modulo 73. -/
noncomputable def e73x1284 : Entry := ⟨((-1008,-360,231),(81,420,1008),(420,-945,360)),0,2,19⟩
/-- Rotation entry 1285 in the panel certificates modulo 73. -/
noncomputable def e73x1285 : Entry := ⟨((-999,-120,-432),(-432,540,849),(-120,-945,540)),0,2,25⟩
/-- Rotation entry 1286 in the panel certificates modulo 73. -/
noncomputable def e73x1286 : Entry := ⟨((-657,0,-876),(-876,0,657),(0,1095,0)),0,2,0⟩
/-- Rotation entry 1287 in the panel certificates modulo 73. -/
noncomputable def e73x1287 : Entry := ⟨((0,657,-876),(1095,0,0),(0,876,657)),0,6,0⟩
/-- Rotation entry 1288 in the panel certificates modulo 73. -/
noncomputable def e73x1288 : Entry := ⟨((-420,-945,360),(-855,540,420),(-540,-120,-945)),0,0,22⟩
/-- Rotation entry 1289 in the panel certificates modulo 73. -/
noncomputable def e73x1289 : Entry := ⟨((-190,770,-755),(845,-370,-590),(-670,-685,-530)),2,0,56⟩
/-- Rotation entry 1290 in the panel certificates modulo 73. -/
noncomputable def e73x1290 : Entry := ⟨((-595,-910,130),(130,70,1085),(-910,605,70)),2,0,65⟩
/-- Rotation entry 1291 in the panel certificates modulo 73. -/
noncomputable def e73x1291 : Entry := ⟨((530,-890,-355),(470,595,-790),(-835,-230,-670)),3,0,27⟩
/-- Rotation entry 1292 in the panel certificates modulo 73. -/
noncomputable def e73x1292 : Entry := ⟨((-125,530,-950),(1030,-250,-275),(-350,-925,-470)),3,0,50⟩
/-- Rotation entry 1293 in the panel certificates modulo 73. -/
noncomputable def e73x1293 : Entry := ⟨((370,845,-590),(685,-670,-530),(-770,-190,-755)),3,0,65⟩
/-- Rotation entry 1294 in the panel certificates modulo 73. -/
noncomputable def e73x1294 : Entry := ⟨((-850,595,350),(350,850,-595),(-595,-350,-850)),3,0,70⟩
/-- Rotation entry 1295 in the panel certificates modulo 73. -/
noncomputable def e73x1295 : Entry := ⟨((15,-180,-1080),(-504,-960,153),(-972,495,-96)),0,2,7⟩
/-- Rotation entry 1296 in the panel certificates modulo 73. -/
noncomputable def e73x1296 : Entry := ⟨((-1065,180,180),(36,-660,873),(-252,-855,-636)),0,2,13⟩
/-- Rotation entry 1297 in the panel certificates modulo 73. -/
noncomputable def e73x1297 : Entry := ⟨((-945,120,540),(36,1080,-177),(-552,-135,-936)),0,2,27⟩
/-- Rotation entry 1298 in the panel certificates modulo 73. -/
noncomputable def e73x1298 : Entry := ⟨((-420,-945,-360),(-1008,360,231),(-81,420,-1008)),0,2,40⟩
/-- Rotation entry 1299 in the panel certificates modulo 73. -/
noncomputable def e73x1299 : Entry := ⟨((36,1065,-252),(-873,180,636),(-660,-180,-855)),0,2,50⟩
/-- Rotation entry 1300 in the panel certificates modulo 73. -/
noncomputable def e73x1300 : Entry := ⟨((-783,180,-744),(756,15,-792),(120,1080,135)),0,2,68⟩
/-- Rotation entry 1301 in the panel certificates modulo 73. -/
noncomputable def e73x1301 : Entry := ⟨((-660,720,-495),(855,660,-180),(-180,495,960)),0,0,62⟩
/-- Rotation entry 1302 in the panel certificates modulo 73. -/
noncomputable def e73x1302 : Entry := ⟨((-275,-950,470),(250,-530,-925),(-1030,125,-350)),2,0,27⟩
/-- Rotation entry 1303 in the panel certificates modulo 73. -/
noncomputable def e73x1303 : Entry := ⟨((-1030,-250,-275),(-350,925,470),(125,530,-950)),2,0,43⟩
/-- Rotation entry 1304 in the panel certificates modulo 73. -/
noncomputable def e73x1304 : Entry := ⟨((-1085,130,-70),(-130,-595,910),(-70,-910,-605)),2,0,54⟩
/-- Rotation entry 1305 in the panel certificates modulo 73. -/
noncomputable def e73x1305 : Entry := ⟨((-1010,-355,-230),(-205,-110,1070),(370,-1030,-35)),3,0,54⟩
/-- Rotation entry 1306 in the panel certificates modulo 73. -/
noncomputable def e73x1306 : Entry := ⟨((-903,-360,-504),(-504,945,228),(360,420,-945)),0,2,23⟩
/-- Rotation entry 1307 in the panel certificates modulo 73. -/
noncomputable def e73x1307 : Entry := ⟨((-855,-420,-540),(-684,540,663),(-12,-855,684)),0,2,42⟩
/-- Rotation entry 1308 in the panel certificates modulo 73. -/
noncomputable def e73x1308 : Entry := ⟨((231,-720,-792),(-792,-660,369),(-720,495,-660)),0,2,43⟩
/-- Rotation entry 1309 in the panel certificates modulo 73. -/
noncomputable def e73x1309 : Entry := ⟨((-945,-420,360),(-540,855,-420),(120,540,945)),0,0,29⟩
/-- Rotation entry 1310 in the panel certificates modulo 73. -/
noncomputable def e73x1310 : Entry := ⟨((-660,180,855),(-720,495,-660),(-495,-960,-180)),0,0,43⟩
/-- Rotation entry 1311 in the panel certificates modulo 73. -/
noncomputable def e73x1311 : Entry := ⟨((-720,660,495),(-495,180,-960),(-660,-855,180)),0,0,47⟩
/-- Rotation entry 1312 in the panel certificates modulo 73. -/
noncomputable def e73x1312 : Entry := ⟨((-960,-495,180),(-180,660,855),(495,-720,660)),0,0,49⟩
/-- Rotation entry 1313 in the panel certificates modulo 73. -/
noncomputable def e73x1313 : Entry := ⟨((-720,-660,495),(-660,855,180),(495,180,960)),0,0,52⟩
/-- Rotation entry 1314 in the panel certificates modulo 73. -/
noncomputable def e73x1314 : Entry := ⟨((-660,-495,720),(855,-180,660),(-180,960,495)),0,0,56⟩
/-- Rotation entry 1315 in the panel certificates modulo 73. -/
noncomputable def e73x1315 : Entry := ⟨((-1080,135,-120),(135,120,-1080),(-120,-1080,-135)),0,0,68⟩
/-- Rotation entry 1316 in the panel certificates modulo 73. -/
noncomputable def e73x1316 : Entry := ⟨((135,-1080,-120),(1080,120,135),(-120,-135,1080)),0,0,70⟩
/-- Rotation entry 1317 in the panel certificates modulo 73. -/
noncomputable def e73x1317 : Entry := ⟨((-1080,135,120),(-135,-120,-1080),(-120,-1080,135)),0,0,72⟩
/-- Rotation entry 1318 in the panel certificates modulo 73. -/
noncomputable def e73x1318 : Entry := ⟨((-135,-1080,120),(1080,-120,135),(-120,135,1080)),0,0,74⟩
/-- Rotation entry 1319 in the panel certificates modulo 73. -/
noncomputable def e73x1319 : Entry := ⟨((-205,-790,730),(1030,70,365),(310,-755,-730)),2,0,4⟩
/-- Rotation entry 1320 in the panel certificates modulo 73. -/
noncomputable def e73x1320 : Entry := ⟨((250,-845,650),(-845,250,650),(-650,-650,-595)),2,0,5⟩
/-- Rotation entry 1321 in the panel certificates modulo 73. -/
noncomputable def e73x1321 : Entry := ⟨((-790,470,595),(-355,530,-890),(-670,-835,-230)),2,0,20⟩
/-- Rotation entry 1322 in the panel certificates modulo 73. -/
noncomputable def e73x1322 : Entry := ⟨((-230,-35,1070),(1010,-370,205),(-355,-1030,-110)),2,0,36⟩
/-- Rotation entry 1323 in the panel certificates modulo 73. -/
noncomputable def e73x1323 : Entry := ⟨((-670,790,-355),(835,470,-530),(-230,-595,-890)),3,0,5⟩
/-- Rotation entry 1324 in the panel certificates modulo 73. -/
noncomputable def e73x1324 : Entry := ⟨((-70,-755,-790),(-1030,310,-205),(-365,-730,730)),3,0,19⟩
/-- Rotation entry 1325 in the panel certificates modulo 73. -/
noncomputable def e73x1325 : Entry := ⟨((-1070,230,-35),(-110,-355,1030),(205,1010,370)),3,0,20⟩
/-- Rotation entry 1326 in the panel certificates modulo 73. -/
noncomputable def e73x1326 : Entry := ⟨((-530,-925,250),(-125,350,1030),(-950,470,-275)),3,0,31⟩
/-- Rotation entry 1327 in the panel certificates modulo 73. -/
noncomputable def e73x1327 : Entry := ⟨((-999,-432,-120),(-432,849,540),(-120,540,-945)),0,1,38⟩
/-- Rotation entry 1328 in the panel certificates modulo 73. -/
noncomputable def e73x1328 : Entry := ⟨((-657,-876,0),(-876,657,0),(0,0,1095)),0,1,0⟩
/-- Rotation entry 1329 in the panel certificates modulo 73. -/
noncomputable def e73x1329 : Entry := ⟨((530,-355,-890),(470,-790,595),(-835,-670,-230)),2,0,37⟩
/-- Rotation entry 1330 in the panel certificates modulo 73. -/
noncomputable def e73x1330 : Entry := ⟨((-1010,-230,-355),(-205,1070,-110),(370,-35,-1030)),2,0,47⟩
/-- Rotation entry 1331 in the panel certificates modulo 73. -/
noncomputable def e73x1331 : Entry := ⟨((-275,470,-950),(250,-925,-530),(-1030,-350,125)),3,0,37⟩
/-- Rotation entry 1332 in the panel certificates modulo 73. -/
noncomputable def e73x1332 : Entry := ⟨((-1085,-70,130),(-130,910,-595),(-70,-605,-910)),3,0,47⟩
/-- Rotation entry 1333 in the panel certificates modulo 73. -/
noncomputable def e73x1333 : Entry := ⟨((-1030,-275,-250),(-350,470,925),(125,-950,530)),3,0,52⟩
/-- Rotation entry 1334 in the panel certificates modulo 73. -/
noncomputable def e73x1334 : Entry := ⟨((-190,-755,770),(845,-590,-370),(-670,-530,-685)),3,0,62⟩
/-- Rotation entry 1335 in the panel certificates modulo 73. -/
noncomputable def e73x1335 : Entry := ⟨((-855,-540,-420),(-684,663,540),(-12,684,-855)),0,1,19⟩
/-- Rotation entry 1336 in the panel certificates modulo 73. -/
noncomputable def e73x1336 : Entry := ⟨((-903,-504,-360),(-504,228,945),(360,-945,420)),0,1,36⟩
/-- Rotation entry 1337 in the panel certificates modulo 73. -/
noncomputable def e73x1337 : Entry := ⟨((-1008,231,-360),(81,1008,420),(420,360,-945)),0,1,42⟩
/-- Rotation entry 1338 in the panel certificates modulo 73. -/
noncomputable def e73x1338 : Entry := ⟨((231,-792,-720),(-792,369,-660),(-720,-660,495)),0,1,52⟩
/-- Rotation entry 1339 in the panel certificates modulo 73. -/
noncomputable def e73x1339 : Entry := ⟨((0,-876,657),(1095,0,0),(0,657,876)),0,5,0⟩
/-- Rotation entry 1340 in the panel certificates modulo 73. -/
noncomputable def e73x1340 : Entry := ⟨((-420,360,-945),(-855,420,540),(-540,-945,-120)),0,0,39⟩
/-- Rotation entry 1341 in the panel certificates modulo 73. -/
noncomputable def e73x1341 : Entry := ⟨((495,-960,180),(720,495,660),(-660,-180,855)),0,0,51⟩
/-- Rotation entry 1342 in the panel certificates modulo 73. -/
noncomputable def e73x1342 : Entry := ⟨((370,-590,845),(685,-530,-670),(-770,-755,-190)),2,0,44⟩
/-- Rotation entry 1343 in the panel certificates modulo 73. -/
noncomputable def e73x1343 : Entry := ⟨((-125,-950,530),(1030,-275,-250),(-350,-470,-925)),2,0,53⟩
/-- Rotation entry 1344 in the panel certificates modulo 73. -/
noncomputable def e73x1344 : Entry := ⟨((-850,350,595),(350,-595,850),(-595,-850,-350)),2,0,73⟩
/-- Rotation entry 1345 in the panel certificates modulo 73. -/
noncomputable def e73x1345 : Entry := ⟨((-595,130,-910),(130,1085,70),(-910,70,605)),3,0,44⟩
/-- Rotation entry 1346 in the panel certificates modulo 73. -/
noncomputable def e73x1346 : Entry := ⟨((15,-1080,-180),(-504,153,-960),(-972,-96,495)),0,1,5⟩
/-- Rotation entry 1347 in the panel certificates modulo 73. -/
noncomputable def e73x1347 : Entry := ⟨((-1065,180,180),(36,873,-660),(-252,-636,-855)),0,1,13⟩
/-- Rotation entry 1348 in the panel certificates modulo 73. -/
noncomputable def e73x1348 : Entry := ⟨((-420,-360,-945),(-1008,231,360),(-81,-1008,420)),0,1,20⟩
/-- Rotation entry 1349 in the panel certificates modulo 73. -/
noncomputable def e73x1349 : Entry := ⟨((-945,540,120),(36,-177,1080),(-552,-936,-135)),0,1,37⟩
/-- Rotation entry 1350 in the panel certificates modulo 73. -/
noncomputable def e73x1350 : Entry := ⟨((36,-252,1065),(-873,636,180),(-660,-855,-180)),0,1,53⟩
/-- Rotation entry 1351 in the panel certificates modulo 73. -/
noncomputable def e73x1351 : Entry := ⟨((-783,-744,180),(756,-792,15),(120,135,1080)),0,1,71⟩
/-- Rotation entry 1352 in the panel certificates modulo 73. -/
noncomputable def e73x1352 : Entry := ⟨((657,876,0),(0,0,-1095),(-876,657,0)),0,1,0⟩
/-- Rotation entry 1353 in the panel certificates modulo 73. -/
noncomputable def e73x1353 : Entry := ⟨((657,0,876),(0,-1095,0),(-876,0,657)),0,2,0⟩
/-- Rotation entry 1354 in the panel certificates modulo 73. -/
noncomputable def e73x1354 : Entry := ⟨((876,0,657),(657,0,-876),(0,-1095,0)),0,3,0⟩
/-- Rotation entry 1355 in the panel certificates modulo 73. -/
noncomputable def e73x1355 : Entry := ⟨((-657,876,0),(0,0,-1095),(876,657,0)),0,4,0⟩
/-- Rotation entry 1356 in the panel certificates modulo 73. -/
noncomputable def e73x1356 : Entry := ⟨((365,-146,1022),(730,-730,-365),(730,803,-146)),3,5,0⟩
/-- Rotation entry 1357 in the panel certificates modulo 73. -/
noncomputable def e73x1357 : Entry := ⟨((730,146,803),(365,-1022,-146),(730,365,-730)),4,5,0⟩
/-- Rotation entry 1358 in the panel certificates modulo 73. -/
noncomputable def e73x1358 : Entry := ⟨((0,0,1095),(-825,-720,0),(-720,825,0)),0,0,1⟩
/-- Rotation entry 1359 in the panel certificates modulo 73. -/
noncomputable def e73x1359 : Entry := ⟨((0,1095,0),(-825,0,-720),(-720,0,825)),0,0,2⟩
/-- Rotation entry 1360 in the panel certificates modulo 73. -/
noncomputable def e73x1360 : Entry := ⟨((0,1095,0),(825,0,-720),(720,0,825)),0,0,3⟩
/-- Rotation entry 1361 in the panel certificates modulo 73. -/
noncomputable def e73x1361 : Entry := ⟨((0,0,1095),(825,-720,0),(720,825,0)),0,0,4⟩
/-- Rotation entry 1362 in the panel certificates modulo 73. -/
noncomputable def e73x1362 : Entry := ⟨((-15,1080,180),(180,180,-1065),(-1080,15,-180)),0,0,5⟩
/-- Rotation entry 1363 in the panel certificates modulo 73. -/
noncomputable def e73x1363 : Entry := ⟨((-15,1080,-180),(1080,-15,-180),(180,180,1065)),0,0,6⟩
/-- Rotation entry 1364 in the panel certificates modulo 73. -/
noncomputable def e73x1364 : Entry := ⟨((-15,180,1080),(180,-1065,180),(-1080,-180,15)),0,0,7⟩
/-- Rotation entry 1365 in the panel certificates modulo 73. -/
noncomputable def e73x1365 : Entry := ⟨((15,-180,1080),(-1080,-180,-15),(-180,1065,180)),0,0,8⟩
/-- Rotation entry 1366 in the panel certificates modulo 73. -/
noncomputable def e73x1366 : Entry := ⟨((-15,-180,1080),(1080,-180,-15),(180,1065,180)),0,0,9⟩
/-- Rotation entry 1367 in the panel certificates modulo 73. -/
noncomputable def e73x1367 : Entry := ⟨((15,180,1080),(-180,-1065,180),(1080,-180,15)),0,0,10⟩
/-- Rotation entry 1368 in the panel certificates modulo 73. -/
noncomputable def e73x1368 : Entry := ⟨((15,1080,-180),(-1080,-15,-180),(-180,180,1065)),0,0,11⟩
/-- Rotation entry 1369 in the panel certificates modulo 73. -/
noncomputable def e73x1369 : Entry := ⟨((15,1080,180),(-180,180,-1065),(1080,15,-180)),0,0,12⟩
/-- Rotation entry 1370 in the panel certificates modulo 73. -/
noncomputable def e73x1370 : Entry := ⟨((-180,1080,-15),(-1065,-180,-180),(180,15,-1080)),0,0,16⟩
/-- Rotation entry 1371 in the panel certificates modulo 73. -/
noncomputable def e73x1371 : Entry := ⟨((855,540,420),(420,-945,360),(-540,120,945)),0,0,19⟩
/-- Rotation entry 1372 in the panel certificates modulo 73. -/
noncomputable def e73x1372 : Entry := ⟨((-540,945,-120),(855,420,-540),(420,360,945)),0,0,20⟩
/-- Rotation entry 1373 in the panel certificates modulo 73. -/
noncomputable def e73x1373 : Entry := ⟨((540,945,-120),(-855,420,-540),(-420,360,945)),0,0,21⟩
/-- Rotation entry 1374 in the panel certificates modulo 73. -/
noncomputable def e73x1374 : Entry := ⟨((-855,540,420),(-420,-945,360),(540,120,945)),0,0,22⟩
/-- Rotation entry 1375 in the panel certificates modulo 73. -/
noncomputable def e73x1375 : Entry := ⟨((420,855,540),(360,420,-945),(-945,540,-120)),0,0,23⟩
/-- Rotation entry 1376 in the panel certificates modulo 73. -/
noncomputable def e73x1376 : Entry := ⟨((540,855,-420),(945,-420,360),(-120,540,945)),0,0,24⟩
/-- Rotation entry 1377 in the panel certificates modulo 73. -/
noncomputable def e73x1377 : Entry := ⟨((-945,360,420),(-120,-945,540),(540,420,855)),0,0,25⟩
/-- Rotation entry 1378 in the panel certificates modulo 73. -/
noncomputable def e73x1378 : Entry := ⟨((-360,945,420),(-945,-120,-540),(420,540,-855)),0,0,26⟩
/-- Rotation entry 1379 in the panel certificates modulo 73. -/
noncomputable def e73x1379 : Entry := ⟨((360,945,420),(945,-120,-540),(-420,540,-855)),0,0,27⟩
/-- Rotation entry 1380 in the panel certificates modulo 73. -/
noncomputable def e73x1380 : Entry := ⟨((945,360,420),(120,-945,540),(-540,420,855)),0,0,28⟩
/-- Rotation entry 1381 in the panel certificates modulo 73. -/
noncomputable def e73x1381 : Entry := ⟨((-540,855,-420),(-945,-420,360),(120,540,945)),0,0,29⟩
/-- Rotation entry 1382 in the panel certificates modulo 73. -/
noncomputable def e73x1382 : Entry := ⟨((-420,855,540),(-360,420,-945),(945,540,-120)),0,0,30⟩
/-- Rotation entry 1383 in the panel certificates modulo 73. -/
noncomputable def e73x1383 : Entry := ⟨((945,420,360),(120,540,-945),(-540,855,420)),0,0,31⟩
/-- Rotation entry 1384 in the panel certificates modulo 73. -/
noncomputable def e73x1384 : Entry := ⟨((-360,420,945),(-945,-540,-120),(420,-855,540)),0,0,32⟩
/-- Rotation entry 1385 in the panel certificates modulo 73. -/
noncomputable def e73x1385 : Entry := ⟨((-420,540,855),(-360,-945,420),(945,-120,540)),0,0,33⟩
/-- Rotation entry 1386 in the panel certificates modulo 73. -/
noncomputable def e73x1386 : Entry := ⟨((420,540,855),(360,-945,420),(-945,-120,540)),0,0,36⟩
/-- Rotation entry 1387 in the panel certificates modulo 73. -/
noncomputable def e73x1387 : Entry := ⟨((360,420,945),(945,-540,-120),(-420,-855,540)),0,0,37⟩
/-- Rotation entry 1388 in the panel certificates modulo 73. -/
noncomputable def e73x1388 : Entry := ⟨((-945,420,360),(-120,540,-945),(540,855,420)),0,0,38⟩
/-- Rotation entry 1389 in the panel certificates modulo 73. -/
noncomputable def e73x1389 : Entry := ⟨((-855,420,540),(-420,360,-945),(540,945,120)),0,0,39⟩
/-- Rotation entry 1390 in the panel certificates modulo 73. -/
noncomputable def e73x1390 : Entry := ⟨((-540,-120,945),(855,-540,420),(420,945,360)),0,0,40⟩
/-- Rotation entry 1391 in the panel certificates modulo 73. -/
noncomputable def e73x1391 : Entry := ⟨((540,-120,945),(-855,-540,420),(-420,945,360)),0,0,41⟩
/-- Rotation entry 1392 in the panel certificates modulo 73. -/
noncomputable def e73x1392 : Entry := ⟨((855,420,540),(420,360,-945),(-540,945,120)),0,0,42⟩
/-- Rotation entry 1393 in the panel certificates modulo 73. -/
noncomputable def e73x1393 : Entry := ⟨((180,660,855),(960,-495,180),(495,720,-660)),0,0,44⟩
/-- Rotation entry 1394 in the panel certificates modulo 73. -/
noncomputable def e73x1394 : Entry := ⟨((495,660,720),(960,-180,-495),(180,-855,660)),0,0,45⟩
/-- Rotation entry 1395 in the panel certificates modulo 73. -/
noncomputable def e73x1395 : Entry := ⟨((-495,660,720),(-960,-180,-495),(-180,-855,660)),0,0,48⟩
/-- Rotation entry 1396 in the panel certificates modulo 73. -/
noncomputable def e73x1396 : Entry := ⟨((-660,855,180),(-720,-660,495),(-495,-180,-960)),0,0,52⟩
/-- Rotation entry 1397 in the panel certificates modulo 73. -/
noncomputable def e73x1397 : Entry := ⟨((180,495,-960),(-855,660,180),(660,720,495)),0,0,57⟩
/-- Rotation entry 1398 in the panel certificates modulo 73. -/
noncomputable def e73x1398 : Entry := ⟨((660,495,720),(855,-180,-660),(-180,960,-495)),0,0,59⟩
/-- Rotation entry 1399 in the panel certificates modulo 73. -/
noncomputable def e73x1399 : Entry := ⟨((495,720,660),(960,-495,-180),(180,660,-855)),0,0,63⟩
/-- Rotation entry 1400 in the panel certificates modulo 73. -/
noncomputable def e73x1400 : Entry := ⟨((-180,855,660),(-960,180,-495),(-495,-660,720)),0,0,64⟩
/-- Rotation entry 1401 in the panel certificates modulo 73. -/
noncomputable def e73x1401 : Entry := ⟨((-495,720,660),(-960,-495,-180),(-180,660,-855)),0,0,66⟩
/-- Rotation entry 1402 in the panel certificates modulo 73. -/
noncomputable def e73x1402 : Entry := ⟨((120,135,1080),(1080,120,-135),(-135,1080,-120)),0,0,71⟩
/-- Rotation entry 1403 in the panel certificates modulo 73. -/
noncomputable def e73x1403 : Entry := ⟨((120,1080,-135),(-1080,135,120),(-135,-120,-1080)),0,0,72⟩
/-- Rotation entry 1404 in the panel certificates modulo 73. -/
noncomputable def e73x1404 : Entry := ⟨((-120,135,1080),(-1080,120,-135),(135,1080,-120)),0,0,74⟩
/-- Rotation entry 1405 in the panel certificates modulo 73. -/
noncomputable def e73x1405 : Entry := ⟨((890,230,-595),(-355,-670,-790),(-530,835,-470)),1,0,14⟩
/-- Rotation entry 1406 in the panel certificates modulo 73. -/
noncomputable def e73x1406 : Entry := ⟨((1030,355,-110),(-35,-230,-1070),(370,-1010,205)),1,0,35⟩
/-- Rotation entry 1407 in the panel certificates modulo 73. -/
noncomputable def e73x1407 : Entry := ⟨((-350,925,-470),(1030,250,-275),(125,530,950)),1,0,54⟩
/-- Rotation entry 1408 in the panel certificates modulo 73. -/
noncomputable def e73x1408 : Entry := ⟨((-275,250,1030),(470,-925,350),(950,530,125)),1,0,56⟩
/-- Rotation entry 1409 in the panel certificates modulo 73. -/
noncomputable def e73x1409 : Entry := ⟨((-355,230,1010),(-110,-1070,205),(1030,-35,370)),1,0,65⟩
/-- Rotation entry 1410 in the panel certificates modulo 73. -/
noncomputable def e73x1410 : Entry := ⟨((-190,845,-670),(-755,-590,-530),(-770,370,685)),1,0,68⟩
/-- Rotation entry 1411 in the panel certificates modulo 73. -/
noncomputable def e73x1411 : Entry := ⟨((-365,1030,-70),(730,205,-790),(730,310,755)),2,0,17⟩
/-- Rotation entry 1412 in the panel certificates modulo 73. -/
noncomputable def e73x1412 : Entry := ⟨((-595,470,790),(-890,-530,-355),(-230,835,-670)),2,0,35⟩
/-- Rotation entry 1413 in the panel certificates modulo 73. -/
noncomputable def e73x1413 : Entry := ⟨((-205,1070,-110),(-1010,-230,-355),(-370,35,1030)),2,0,47⟩
/-- Rotation entry 1414 in the panel certificates modulo 73. -/
noncomputable def e73x1414 : Entry := ⟨((70,910,605),(130,595,-910),(-1085,130,-70)),2,0,54⟩
/-- Rotation entry 1415 in the panel certificates modulo 73. -/
noncomputable def e73x1415 : Entry := ⟨((670,685,530),(190,-770,755),(-845,370,590)),2,0,56⟩
/-- Rotation entry 1416 in the panel certificates modulo 73. -/
noncomputable def e73x1416 : Entry := ⟨((130,70,1085),(-595,-910,130),(910,-605,-70)),2,0,65⟩
/-- Rotation entry 1417 in the panel certificates modulo 73. -/
noncomputable def e73x1417 : Entry := ⟨((670,190,845),(-530,-755,590),(685,-770,-370)),2,0,68⟩
/-- Rotation entry 1418 in the panel certificates modulo 73. -/
noncomputable def e73x1418 : Entry := ⟨((495,-96,972),(-180,-1080,-15),(-960,153,504)),0,5,14⟩
/-- Rotation entry 1419 in the panel certificates modulo 73. -/
noncomputable def e73x1419 : Entry := ⟨((-495,-96,972),(180,-1080,-15),(960,153,504)),0,5,15⟩
/-- Rotation entry 1420 in the panel certificates modulo 73. -/
noncomputable def e73x1420 : Entry := ⟨((1095,0,0),(0,81,-1092),(0,1092,81)),0,5,17⟩
/-- Rotation entry 1421 in the panel certificates modulo 73. -/
noncomputable def e73x1421 : Entry := ⟨((495,-180,960),(180,-1041,-288),(-960,-288,441)),0,5,47⟩
/-- Rotation entry 1422 in the panel certificates modulo 73. -/
noncomputable def e73x1422 : Entry := ⟨((-657,0,876),(0,-1095,0),(876,0,657)),0,3,0⟩
/-- Rotation entry 1423 in the panel certificates modulo 73. -/
noncomputable def e73x1423 : Entry := ⟨((-180,-15,1080),(-1065,-180,-180),(180,-1080,15)),0,0,16⟩
/-- Rotation entry 1424 in the panel certificates modulo 73. -/
noncomputable def e73x1424 : Entry := ⟨((-770,370,685),(-755,-590,-530),(-190,845,-670)),1,0,68⟩
/-- Rotation entry 1425 in the panel certificates modulo 73. -/
noncomputable def e73x1425 : Entry := ⟨((-130,-595,910),(-1085,130,-70),(70,910,605)),2,0,54⟩
/-- Rotation entry 1426 in the panel certificates modulo 73. -/
noncomputable def e73x1426 : Entry := ⟨((365,1022,-146),(730,-365,-730),(730,-146,803)),2,6,0⟩
/-- Rotation entry 1427 in the panel certificates modulo 73. -/
noncomputable def e73x1427 : Entry := ⟨((-365,1022,-146),(-730,-365,-730),(-730,-146,803)),3,6,0⟩
/-- Rotation entry 1428 in the panel certificates modulo 73. -/
noncomputable def e73x1428 : Entry := ⟨((730,803,146),(365,-146,-1022),(730,-730,365)),4,6,0⟩
/-- Rotation entry 1429 in the panel certificates modulo 73. -/
noncomputable def e73x1429 : Entry := ⟨((180,1080,-15),(1065,-180,-180),(-180,15,-1080)),0,0,13⟩
/-- Rotation entry 1430 in the panel certificates modulo 73. -/
noncomputable def e73x1430 : Entry := ⟨((-540,-420,855),(-945,360,-420),(120,945,540)),0,0,35⟩
/-- Rotation entry 1431 in the panel certificates modulo 73. -/
noncomputable def e73x1431 : Entry := ⟨((660,720,495),(855,-660,-180),(-180,-495,960)),0,0,57⟩
/-- Rotation entry 1432 in the panel certificates modulo 73. -/
noncomputable def e73x1432 : Entry := ⟨((-355,1010,230),(-110,205,-1070),(1030,370,-35)),1,0,44⟩
/-- Rotation entry 1433 in the panel certificates modulo 73. -/
noncomputable def e73x1433 : Entry := ⟨((-350,-470,925),(1030,-275,250),(125,950,530)),1,0,47⟩
/-- Rotation entry 1434 in the panel certificates modulo 73. -/
noncomputable def e73x1434 : Entry := ⟨((-275,1030,250),(470,350,-925),(950,125,530)),1,0,62⟩
/-- Rotation entry 1435 in the panel certificates modulo 73. -/
noncomputable def e73x1435 : Entry := ⟨((365,-70,1030),(-730,-790,205),(-730,755,310)),2,0,18⟩
/-- Rotation entry 1436 in the panel certificates modulo 73. -/
noncomputable def e73x1436 : Entry := ⟨((770,755,190),(370,-590,845),(685,-530,-670)),2,0,44⟩
/-- Rotation entry 1437 in the panel certificates modulo 73. -/
noncomputable def e73x1437 : Entry := ⟨((230,1010,355),(-35,370,-1030),(1070,-205,-110)),2,0,62⟩
/-- Rotation entry 1438 in the panel certificates modulo 73. -/
noncomputable def e73x1438 : Entry := ⟨((0,1071,228),(-1095,0,0),(0,228,-1071)),0,5,18⟩
/-- Rotation entry 1439 in the panel certificates modulo 73. -/
noncomputable def e73x1439 : Entry := ⟨((180,783,744),(15,-756,792),(-1080,120,135)),0,5,67⟩
/-- Rotation entry 1440 in the panel certificates modulo 73. -/
noncomputable def e73x1440 : Entry := ⟨((-495,972,-96),(180,-15,-1080),(960,504,153)),0,6,14⟩
/-- Rotation entry 1441 in the panel certificates modulo 73. -/
noncomputable def e73x1441 : Entry := ⟨((495,972,-96),(-180,-15,-1080),(-960,504,153)),0,6,15⟩
/-- Rotation entry 1442 in the panel certificates modulo 73. -/
noncomputable def e73x1442 : Entry := ⟨((0,228,1071),(-1095,0,0),(0,-1071,228)),0,6,17⟩
/-- Rotation entry 1443 in the panel certificates modulo 73. -/
noncomputable def e73x1443 : Entry := ⟨((1095,0,0),(0,-1092,81),(0,81,1092)),0,6,18⟩
/-- Rotation entry 1444 in the panel certificates modulo 73. -/
noncomputable def e73x1444 : Entry := ⟨((945,552,-36),(-540,936,177),(120,-135,1080)),0,6,67⟩
/-- Rotation entry 1445 in the panel certificates modulo 73. -/
noncomputable def e73x1445 : Entry := ⟨((730,730,-365),(803,-730,146),(146,365,1022)),1,3,0⟩
/-- Rotation entry 1446 in the panel certificates modulo 73. -/
noncomputable def e73x1446 : Entry := ⟨((803,730,146),(730,-730,-365),(146,-365,1022)),3,3,0⟩
/-- Rotation entry 1447 in the panel certificates modulo 73. -/
noncomputable def e73x1447 : Entry := ⟨((180,1080,15),(-180,15,1080),(-1065,180,-180)),0,0,14⟩
/-- Rotation entry 1448 in the panel certificates modulo 73. -/
noncomputable def e73x1448 : Entry := ⟨((855,420,-540),(540,-945,120),(-420,-360,-945)),0,0,20⟩
/-- Rotation entry 1449 in the panel certificates modulo 73. -/
noncomputable def e73x1449 : Entry := ⟨((-120,1080,135),(-1080,-135,120),(135,-120,1080)),0,0,69⟩
/-- Rotation entry 1450 in the panel certificates modulo 73. -/
noncomputable def e73x1450 : Entry := ⟨((530,755,-590),(670,190,845),(-685,770,370)),2,0,68⟩
/-- Rotation entry 1451 in the panel certificates modulo 73. -/
noncomputable def e73x1451 : Entry := ⟨((783,120,756),(180,-1080,-15),(-744,-135,792)),0,3,15⟩
/-- Rotation entry 1452 in the panel certificates modulo 73. -/
noncomputable def e73x1452 : Entry := ⟨((180,855,660),(960,180,-495),(495,-660,720)),0,0,65⟩
/-- Rotation entry 1453 in the panel certificates modulo 73. -/
noncomputable def e73x1453 : Entry := ⟨((-730,365,-730),(-730,146,803),(365,1022,146)),1,5,0⟩
/-- Rotation entry 1454 in the panel certificates modulo 73. -/
noncomputable def e73x1454 : Entry := ⟨((-936,540,-177),(-135,120,1080),(552,945,-36)),0,3,73⟩
/-- Rotation entry 1455 in the panel certificates modulo 73. -/
noncomputable def e73x1455 : Entry := ⟨((-365,-146,1022),(-730,-730,-365),(-730,803,-146)),2,5,0⟩
/-- Rotation entry 1456 in the panel certificates modulo 73. -/
noncomputable def e73x1456 : Entry := ⟨((730,365,-730),(730,146,803),(-365,1022,146)),4,5,0⟩
/-- Rotation entry 1457 in the panel certificates modulo 73. -/
noncomputable def e73x1457 : Entry := ⟨((360,420,-945),(945,-540,120),(420,855,540)),0,0,23⟩
/-- Rotation entry 1458 in the panel certificates modulo 73. -/
noncomputable def e73x1458 : Entry := ⟨((-120,1080,-135),(1080,135,120),(135,-120,-1080)),0,0,73⟩
/-- Rotation entry 1459 in the panel certificates modulo 73. -/
noncomputable def e73x1459 : Entry := ⟨((-803,730,146),(-730,-730,-365),(-146,-365,1022)),2,2,0⟩
/-- Rotation entry 1460 in the panel certificates modulo 73. -/
noncomputable def e73x1460 : Entry := ⟨((-730,730,-365),(-803,-730,146),(-146,365,1022)),4,2,0⟩
/-- Rotation entry 1461 in the panel certificates modulo 73. -/
noncomputable def e73x1461 : Entry := ⟨((660,855,180),(720,-660,495),(495,-180,-960)),0,0,53⟩
/-- Rotation entry 1462 in the panel certificates modulo 73. -/
noncomputable def e73x1462 : Entry := ⟨((-660,495,720),(-855,-180,-660),(180,960,-495)),0,0,58⟩
/-- Rotation entry 1463 in the panel certificates modulo 73. -/
noncomputable def e73x1463 : Entry := ⟨((-660,720,495),(-855,-660,-180),(180,-495,960)),0,0,60⟩
/-- Rotation entry 1464 in the panel certificates modulo 73. -/
noncomputable def e73x1464 : Entry := ⟨((530,470,-835),(-355,-790,-670),(-890,595,-230)),1,0,15⟩
/-- Rotation entry 1465 in the panel certificates modulo 73. -/
noncomputable def e73x1465 : Entry := ⟨((910,595,130),(70,130,-1085),(605,-910,-70)),1,0,61⟩
/-- Rotation entry 1466 in the panel certificates modulo 73. -/
noncomputable def e73x1466 : Entry := ⟨((-230,355,1010),(35,-1030,370),(-1070,-110,-205)),2,0,61⟩
/-- Rotation entry 1467 in the panel certificates modulo 73. -/
noncomputable def e73x1467 : Entry := ⟨((365,1030,-70),(-730,205,-790),(-730,310,755)),3,0,17⟩
/-- Rotation entry 1468 in the panel certificates modulo 73. -/
noncomputable def e73x1468 : Entry := ⟨((230,355,1010),(-35,-1030,370),(1070,-110,-205)),3,0,56⟩
/-- Rotation entry 1469 in the panel certificates modulo 73. -/
noncomputable def e73x1469 : Entry := ⟨((-670,685,530),(-190,-770,755),(845,370,590)),3,0,61⟩
/-- Rotation entry 1470 in the panel certificates modulo 73. -/
noncomputable def e73x1470 : Entry := ⟨((275,250,1030),(-470,-925,350),(-950,530,125)),4,0,61⟩
/-- Rotation entry 1471 in the panel certificates modulo 73. -/
noncomputable def e73x1471 : Entry := ⟨((657,660,576),(876,-495,-432),(0,-720,825)),0,2,17⟩
/-- Rotation entry 1472 in the panel certificates modulo 73. -/
noncomputable def e73x1472 : Entry := ⟨((-657,660,576),(-876,-495,-432),(0,-720,825)),0,3,17⟩
/-- Rotation entry 1473 in the panel certificates modulo 73. -/
noncomputable def e73x1473 : Entry := ⟨((877,590,286),(650,-845,-250),(-86,-370,1027)),3,2,14⟩
/-- Rotation entry 1474 in the panel certificates modulo 73. -/
noncomputable def e73x1474 : Entry := ⟨((-818,275,674),(-499,-950,-218),(-530,470,-835)),4,3,14⟩
/-- Rotation entry 1475 in the panel certificates modulo 73. -/
noncomputable def e73x1475 : Entry := ⟨((120,1080,135),(1080,-135,120),(-135,-120,1080)),0,0,68⟩
/-- Rotation entry 1476 in the panel certificates modulo 73. -/
noncomputable def e73x1476 : Entry := ⟨((-730,146,803),(-365,-1022,-146),(-730,365,-730)),1,5,0⟩
/-- Rotation entry 1477 in the panel certificates modulo 73. -/
noncomputable def e73x1477 : Entry := ⟨((-360,945,420),(945,120,540),(420,540,-855)),0,0,26⟩
/-- Rotation entry 1478 in the panel certificates modulo 73. -/
noncomputable def e73x1478 : Entry := ⟨((-360,420,945),(945,540,120),(420,-855,540)),0,0,32⟩
/-- Rotation entry 1479 in the panel certificates modulo 73. -/
noncomputable def e73x1479 : Entry := ⟨((-180,660,855),(-960,-495,180),(-495,720,-660)),0,0,49⟩
/-- Rotation entry 1480 in the panel certificates modulo 73. -/
noncomputable def e73x1480 : Entry := ⟨((595,470,790),(890,-530,-355),(230,835,-670)),3,0,34⟩
/-- Rotation entry 1481 in the panel certificates modulo 73. -/
noncomputable def e73x1481 : Entry := ⟨((-230,1010,355),(35,370,-1030),(-1070,-205,-110)),3,0,55⟩
/-- Rotation entry 1482 in the panel certificates modulo 73. -/
noncomputable def e73x1482 : Entry := ⟨((-130,70,1085),(595,-910,130),(-910,-605,-70)),3,0,64⟩
/-- Rotation entry 1483 in the panel certificates modulo 73. -/
noncomputable def e73x1483 : Entry := ⟨((-670,190,845),(530,-755,590),(-685,-770,-370)),3,0,69⟩
/-- Rotation entry 1484 in the panel certificates modulo 73. -/
noncomputable def e73x1484 : Entry := ⟨((-1030,355,-110),(35,-230,-1070),(-370,-1010,205)),4,0,34⟩
/-- Rotation entry 1485 in the panel certificates modulo 73. -/
noncomputable def e73x1485 : Entry := ⟨((275,1030,250),(-470,350,-925),(-950,125,530)),4,0,55⟩
/-- Rotation entry 1486 in the panel certificates modulo 73. -/
noncomputable def e73x1486 : Entry := ⟨((355,230,1010),(110,-1070,205),(-1030,-35,370)),4,0,64⟩
/-- Rotation entry 1487 in the panel certificates modulo 73. -/
noncomputable def e73x1487 : Entry := ⟨((190,845,-670),(755,-590,-530),(770,370,685)),4,0,69⟩
/-- Rotation entry 1488 in the panel certificates modulo 73. -/
noncomputable def e73x1488 : Entry := ⟨((-1095,0,0),(0,81,-1092),(0,1092,81)),0,5,17⟩
/-- Rotation entry 1489 in the panel certificates modulo 73. -/
noncomputable def e73x1489 : Entry := ⟨((180,-15,1080),(1065,-180,-180),(-180,-1080,15)),0,0,13⟩
/-- Rotation entry 1490 in the panel certificates modulo 73. -/
noncomputable def e73x1490 : Entry := ⟨((540,-420,855),(945,360,-420),(-120,945,540)),0,0,34⟩
/-- Rotation entry 1491 in the panel certificates modulo 73. -/
noncomputable def e73x1491 : Entry := ⟨((-180,495,-960),(855,660,180),(-660,720,495)),0,0,60⟩
/-- Rotation entry 1492 in the panel certificates modulo 73. -/
noncomputable def e73x1492 : Entry := ⟨((-530,470,-835),(355,-790,-670),(890,595,-230)),4,0,14⟩
/-- Rotation entry 1493 in the panel certificates modulo 73. -/
noncomputable def e73x1493 : Entry := ⟨((-910,595,130),(-70,130,-1085),(-605,-910,-70)),4,0,56⟩
/-- Rotation entry 1494 in the panel certificates modulo 73. -/
noncomputable def e73x1494 : Entry := ⟨((-783,120,756),(-180,-1080,-15),(744,-135,792)),0,2,14⟩
/-- Rotation entry 1495 in the panel certificates modulo 73. -/
noncomputable def e73x1495 : Entry := ⟨((818,275,674),(499,-950,-218),(530,470,-835)),1,2,15⟩
/-- Rotation entry 1496 in the panel certificates modulo 73. -/
noncomputable def e73x1496 : Entry := ⟨((-547,-70,946),(-770,-605,-490),(-554,910,-253)),2,3,14⟩
/-- Rotation entry 1497 in the panel certificates modulo 73. -/
noncomputable def e73x1497 : Entry := ⟨((-360,420,-945),(-945,-540,120),(-420,855,540)),0,0,30⟩
/-- Rotation entry 1498 in the panel certificates modulo 73. -/
noncomputable def e73x1498 : Entry := ⟨((-530,755,-590),(-670,190,845),(685,770,370)),3,0,69⟩
/-- Rotation entry 1499 in the panel certificates modulo 73. -/
noncomputable def e73x1499 : Entry := ⟨((936,540,-177),(135,120,1080),(-552,945,-36)),0,2,72⟩
/-- Rotation entry 1500 in the panel certificates modulo 73. -/
noncomputable def e73x1500 : Entry := ⟨((-855,420,-540),(-540,-945,120),(420,-360,-945)),0,0,21⟩
/-- Rotation entry 1501 in the panel certificates modulo 73. -/
noncomputable def e73x1501 : Entry := ⟨((-890,230,-595),(355,-670,-790),(530,835,-470)),4,0,15⟩
/-- Rotation entry 1502 in the panel certificates modulo 73. -/
noncomputable def e73x1502 : Entry := ⟨((-180,1080,15),(180,15,1080),(1065,180,-180)),0,0,15⟩
/-- Rotation entry 1503 in the panel certificates modulo 73. -/
noncomputable def e73x1503 : Entry := ⟨((-495,-180,960),(-180,-1041,-288),(960,-288,441)),0,5,46⟩
/-- Rotation entry 1504 in the panel certificates modulo 73. -/
noncomputable def e73x1504 : Entry := ⟨((-730,803,146),(-365,-146,-1022),(-730,-730,365)),1,6,0⟩
/-- Rotation entry 1505 in the panel certificates modulo 73. -/
noncomputable def e73x1505 : Entry := ⟨((-365,-70,1030),(730,-790,205),(730,755,310)),3,0,18⟩
/-- Rotation entry 1506 in the panel certificates modulo 73. -/
noncomputable def e73x1506 : Entry := ⟨((205,1070,-110),(1010,-230,-355),(370,35,1030)),3,0,46⟩
/-- Rotation entry 1507 in the panel certificates modulo 73. -/
noncomputable def e73x1507 : Entry := ⟨((-770,755,190),(-370,-590,845),(-685,-530,-670)),3,0,49⟩
/-- Rotation entry 1508 in the panel certificates modulo 73. -/
noncomputable def e73x1508 : Entry := ⟨((130,-595,910),(1085,130,-70),(-70,910,605)),3,0,51⟩
/-- Rotation entry 1509 in the panel certificates modulo 73. -/
noncomputable def e73x1509 : Entry := ⟨((350,-470,925),(-1030,-275,250),(-125,950,530)),4,0,46⟩
/-- Rotation entry 1510 in the panel certificates modulo 73. -/
noncomputable def e73x1510 : Entry := ⟨((355,1010,230),(110,205,-1070),(-1030,370,-35)),4,0,49⟩
/-- Rotation entry 1511 in the panel certificates modulo 73. -/
noncomputable def e73x1511 : Entry := ⟨((350,925,-470),(-1030,250,-275),(-125,530,950)),4,0,51⟩
/-- Rotation entry 1512 in the panel certificates modulo 73. -/
noncomputable def e73x1512 : Entry := ⟨((0,1071,228),(1095,0,0),(0,228,-1071)),0,5,18⟩
/-- Rotation entry 1513 in the panel certificates modulo 73. -/
noncomputable def e73x1513 : Entry := ⟨((-15,792,756),(1080,135,-120),(-180,744,-783)),0,5,69⟩
/-- Rotation entry 1514 in the panel certificates modulo 73. -/
noncomputable def e73x1514 : Entry := ⟨((0,228,1071),(1095,0,0),(0,-1071,228)),0,6,17⟩
/-- Rotation entry 1515 in the panel certificates modulo 73. -/
noncomputable def e73x1515 : Entry := ⟨((-1095,0,0),(0,-1092,81),(0,81,1092)),0,6,18⟩
/-- Rotation entry 1516 in the panel certificates modulo 73. -/
noncomputable def e73x1516 : Entry := ⟨((-945,552,-36),(540,936,177),(-120,-135,1080)),0,6,70⟩
/-- Rotation entry 1517 in the panel certificates modulo 73. -/
noncomputable def e73x1517 : Entry := ⟨((770,370,685),(755,-590,-530),(190,845,-670)),4,0,69⟩
/-- Rotation entry 1518 in the panel certificates modulo 73. -/
noncomputable def e73x1518 : Entry := ⟨((-876,0,657),(-657,0,-876),(0,-1095,0)),0,2,0⟩
/-- Rotation entry 1519 in the panel certificates modulo 73. -/
noncomputable def e73x1519 : Entry := ⟨((-70,910,605),(-130,595,-910),(1085,130,-70)),3,0,51⟩
/-- Rotation entry 1520 in the panel certificates modulo 73. -/
noncomputable def e73x1520 : Entry := ⟨((1022,146,-365),(-365,730,-730),(146,803,730)),2,1,0⟩
/-- Rotation entry 1521 in the panel certificates modulo 73. -/
noncomputable def e73x1521 : Entry := ⟨((803,-146,-730),(-146,1022,-365),(730,365,730)),3,1,0⟩
/-- Rotation entry 1522 in the panel certificates modulo 73. -/
noncomputable def e73x1522 : Entry := ⟨((1022,-365,146),(365,730,-730),(146,730,803)),3,2,0⟩
/-- Rotation entry 1523 in the panel certificates modulo 73. -/
noncomputable def e73x1523 : Entry := ⟨((-825,-720,0),(0,0,1095),(720,-825,0)),0,0,1⟩
/-- Rotation entry 1524 in the panel certificates modulo 73. -/
noncomputable def e73x1524 : Entry := ⟨((1065,-180,-180),(180,1080,-15),(180,-15,1080)),0,0,13⟩
/-- Rotation entry 1525 in the panel certificates modulo 73. -/
noncomputable def e73x1525 : Entry := ⟨((945,-540,120),(360,420,-945),(-420,-855,-540)),0,0,23⟩
/-- Rotation entry 1526 in the panel certificates modulo 73. -/
noncomputable def e73x1526 : Entry := ⟨((-360,-945,420),(-945,120,-540),(-420,540,855)),0,0,33⟩
/-- Rotation entry 1527 in the panel certificates modulo 73. -/
noncomputable def e73x1527 : Entry := ⟨((540,-420,855),(945,360,-420),(120,-945,-540)),0,0,34⟩
/-- Rotation entry 1528 in the panel certificates modulo 73. -/
noncomputable def e73x1528 : Entry := ⟨((-355,-790,670),(-890,595,230),(-530,-470,-835)),2,0,16⟩
/-- Rotation entry 1529 in the panel certificates modulo 73. -/
noncomputable def e73x1529 : Entry := ⟨((110,-355,1030),(1070,230,-35),(205,-1010,-370)),2,0,21⟩
/-- Rotation entry 1530 in the panel certificates modulo 73. -/
noncomputable def e73x1530 : Entry := ⟨((-275,-470,950),(-1030,350,-125),(-250,-925,-530)),2,0,32⟩
/-- Rotation entry 1531 in the panel certificates modulo 73. -/
noncomputable def e73x1531 : Entry := ⟨((355,-890,530),(790,595,470),(-670,230,835)),2,0,41⟩
/-- Rotation entry 1532 in the panel certificates modulo 73. -/
noncomputable def e73x1532 : Entry := ⟨((-70,-790,-755),(-1030,-205,310),(365,-730,730)),2,0,42⟩
/-- Rotation entry 1533 in the panel certificates modulo 73. -/
noncomputable def e73x1533 : Entry := ⟨((925,-470,350),(530,950,-125),(250,-275,-1030)),2,0,45⟩
/-- Rotation entry 1534 in the panel certificates modulo 73. -/
noncomputable def e73x1534 : Entry := ⟨((130,-1085,-70),(595,130,-910),(-910,-70,-605)),2,0,49⟩
/-- Rotation entry 1535 in the panel certificates modulo 73. -/
noncomputable def e73x1535 : Entry := ⟨((770,-685,370),(190,670,845),(755,530,-590)),2,0,70⟩
/-- Rotation entry 1536 in the panel certificates modulo 73. -/
noncomputable def e73x1536 : Entry := ⟨((770,-370,685),(755,590,-530),(-190,845,670)),2,0,72⟩
/-- Rotation entry 1537 in the panel certificates modulo 73. -/
noncomputable def e73x1537 : Entry := ⟨((0,-1095,0),(-1092,0,-81),(-81,0,1092)),0,2,2⟩
/-- Rotation entry 1538 in the panel certificates modulo 73. -/
noncomputable def e73x1538 : Entry := ⟨((636,-855,-252),(873,660,-36),(-180,180,-1065)),0,2,12⟩
/-- Rotation entry 1539 in the panel certificates modulo 73. -/
noncomputable def e73x1539 : Entry := ⟨((744,-135,792),(783,-120,-756),(-180,-1080,-15)),0,2,14⟩
/-- Rotation entry 1540 in the panel certificates modulo 73. -/
noncomputable def e73x1540 : Entry := ⟨((252,-855,636),(-1065,-180,180),(36,660,873)),0,2,15⟩
/-- Rotation entry 1541 in the panel certificates modulo 73. -/
noncomputable def e73x1541 : Entry := ⟨((540,-945,120),(432,120,-999),(-849,-540,-432)),0,2,20⟩
/-- Rotation entry 1542 in the panel certificates modulo 73. -/
noncomputable def e73x1542 : Entry := ⟨((540,-855,420),(-828,-660,-279),(471,-180,-972)),0,2,29⟩
/-- Rotation entry 1543 in the panel certificates modulo 73. -/
noncomputable def e73x1543 : Entry := ⟨((684,-855,12),(-663,-540,-684),(-540,-420,855)),0,2,35⟩
/-- Rotation entry 1544 in the panel certificates modulo 73. -/
noncomputable def e73x1544 : Entry := ⟨((495,180,960),(-972,-15,504),(96,-1080,153)),0,2,52⟩
/-- Rotation entry 1545 in the panel certificates modulo 73. -/
noncomputable def e73x1545 : Entry := ⟨((1041,-180,288),(-180,495,960),(288,960,-441)),0,2,62⟩
/-- Rotation entry 1546 in the panel certificates modulo 73. -/
noncomputable def e73x1546 : Entry := ⟨((180,-855,-660),(-471,540,-828),(972,420,-279)),0,2,64⟩
/-- Rotation entry 1547 in the panel certificates modulo 73. -/
noncomputable def e73x1547 : Entry := ⟨((744,-180,-783),(-792,15,-756),(135,1080,-120)),0,2,74⟩
/-- Rotation entry 1548 in the panel certificates modulo 73. -/
noncomputable def e73x1548 : Entry := ⟨((803,-730,-146),(-146,-365,1022),(730,730,365)),2,2,0⟩
/-- Rotation entry 1549 in the panel certificates modulo 73. -/
noncomputable def e73x1549 : Entry := ⟨((540,-945,120),(855,420,-540),(420,360,945)),0,0,20⟩
/-- Rotation entry 1550 in the panel certificates modulo 73. -/
noncomputable def e73x1550 : Entry := ⟨((-540,-945,120),(-855,420,-540),(-420,360,945)),0,0,21⟩
/-- Rotation entry 1551 in the panel certificates modulo 73. -/
noncomputable def e73x1551 : Entry := ⟨((-945,-540,120),(-360,420,-945),(420,-855,-540)),0,0,30⟩
/-- Rotation entry 1552 in the panel certificates modulo 73. -/
noncomputable def e73x1552 : Entry := ⟨((-540,-420,855),(-945,360,-420),(-120,-945,-540)),0,0,35⟩
/-- Rotation entry 1553 in the panel certificates modulo 73. -/
noncomputable def e73x1553 : Entry := ⟨((360,-945,420),(945,120,-540),(420,540,855)),0,0,36⟩
/-- Rotation entry 1554 in the panel certificates modulo 73. -/
noncomputable def e73x1554 : Entry := ⟨((-180,-960,495),(855,180,660),(-660,495,720)),0,0,58⟩
/-- Rotation entry 1555 in the panel certificates modulo 73. -/
noncomputable def e73x1555 : Entry := ⟨((-180,-960,-495),(855,180,-660),(660,-495,720)),0,0,61⟩
/-- Rotation entry 1556 in the panel certificates modulo 73. -/
noncomputable def e73x1556 : Entry := ⟨((180,-660,855),(960,495,180),(-495,720,660)),0,0,66⟩
/-- Rotation entry 1557 in the panel certificates modulo 73. -/
noncomputable def e73x1557 : Entry := ⟨((-120,-135,1080),(1080,120,135),(135,-1080,-120)),0,0,70⟩
/-- Rotation entry 1558 in the panel certificates modulo 73. -/
noncomputable def e73x1558 : Entry := ⟨((-790,-730,205),(-70,365,1030),(755,-730,310)),2,0,3⟩
/-- Rotation entry 1559 in the panel certificates modulo 73. -/
noncomputable def e73x1559 : Entry := ⟨((-770,-770,-115),(-605,490,770),(490,-605,770)),2,0,6⟩
/-- Rotation entry 1560 in the panel certificates modulo 73. -/
noncomputable def e73x1560 : Entry := ⟨((1030,-110,-355),(35,1070,-230),(370,205,1010)),2,0,31⟩
/-- Rotation entry 1561 in the panel certificates modulo 73. -/
noncomputable def e73x1561 : Entry := ⟨((950,125,-530),(470,350,925),(275,-1030,250)),2,0,60⟩
/-- Rotation entry 1562 in the panel certificates modulo 73. -/
noncomputable def e73x1562 : Entry := ⟨((-530,-590,755),(-670,845,190),(685,370,770)),2,0,74⟩
/-- Rotation entry 1563 in the panel certificates modulo 73. -/
noncomputable def e73x1563 : Entry := ⟨((-657,-660,-576),(0,720,-825),(876,-495,-432)),0,2,17⟩
/-- Rotation entry 1564 in the panel certificates modulo 73. -/
noncomputable def e73x1564 : Entry := ⟨((365,-1022,146),(-730,-146,803),(730,365,730)),3,6,0⟩
/-- Rotation entry 1565 in the panel certificates modulo 73. -/
noncomputable def e73x1565 : Entry := ⟨((825,-720,0),(0,0,1095),(-720,-825,0)),0,0,4⟩
/-- Rotation entry 1566 in the panel certificates modulo 73. -/
noncomputable def e73x1566 : Entry := ⟨((470,-790,595),(835,670,230),(530,-355,-890)),2,0,37⟩
/-- Rotation entry 1567 in the panel certificates modulo 73. -/
noncomputable def e73x1567 : Entry := ⟨((-755,-770,-190),(-530,685,-670),(-590,370,845)),2,0,50⟩
/-- Rotation entry 1568 in the panel certificates modulo 73. -/
noncomputable def e73x1568 : Entry := ⟨((-590,-530,755),(-845,670,-190),(370,685,770)),2,0,69⟩
/-- Rotation entry 1569 in the panel certificates modulo 73. -/
noncomputable def e73x1569 : Entry := ⟨((-660,-873,-36),(-855,636,252),(-180,180,-1065)),0,6,12⟩
/-- Rotation entry 1570 in the panel certificates modulo 73. -/
noncomputable def e73x1570 : Entry := ⟨((495,-972,96),(960,504,153),(-180,15,1080)),0,6,14⟩
/-- Rotation entry 1571 in the panel certificates modulo 73. -/
noncomputable def e73x1571 : Entry := ⟨((-495,-972,96),(-960,504,153),(180,15,1080)),0,6,15⟩
/-- Rotation entry 1572 in the panel certificates modulo 73. -/
noncomputable def e73x1572 : Entry := ⟨((720,-495,660),(-825,-432,576),(0,-876,-657)),0,6,43⟩
/-- Rotation entry 1573 in the panel certificates modulo 73. -/
noncomputable def e73x1573 : Entry := ⟨((495,-660,-720),(-660,369,-792),(720,792,-231)),0,6,48⟩
/-- Rotation entry 1574 in the panel certificates modulo 73. -/
noncomputable def e73x1574 : Entry := ⟨((-120,-1080,-135),(945,-36,-552),(-540,177,-936)),0,6,68⟩
/-- Rotation entry 1575 in the panel certificates modulo 73. -/
noncomputable def e73x1575 : Entry := ⟨((-205,-730,790),(-1010,-146,-397),(370,-803,-646)),2,6,2⟩
/-- Rotation entry 1576 in the panel certificates modulo 73. -/
noncomputable def e73x1576 : Entry := ⟨((730,-638,509),(365,866,562),(730,205,-790)),2,6,17⟩
/-- Rotation entry 1577 in the panel certificates modulo 73. -/
noncomputable def e73x1577 : Entry := ⟨((-365,-1022,-146),(-730,146,803),(730,-365,730)),1,5,0⟩
/-- Rotation entry 1578 in the panel certificates modulo 73. -/
noncomputable def e73x1578 : Entry := ⟨((-730,-730,-365),(-365,-146,1022),(730,-803,146)),2,5,0⟩
/-- Rotation entry 1579 in the panel certificates modulo 73. -/
noncomputable def e73x1579 : Entry := ⟨((730,-730,-365),(365,-146,1022),(-730,-803,146)),3,5,0⟩
/-- Rotation entry 1580 in the panel certificates modulo 73. -/
noncomputable def e73x1580 : Entry := ⟨((365,-1022,-146),(730,146,803),(-730,-365,730)),4,5,0⟩
/-- Rotation entry 1581 in the panel certificates modulo 73. -/
noncomputable def e73x1581 : Entry := ⟨((-730,-730,-365),(-803,730,146),(146,365,-1022)),2,2,0⟩
/-- Rotation entry 1582 in the panel certificates modulo 73. -/
noncomputable def e73x1582 : Entry := ⟨((730,-730,-365),(803,730,146),(-146,365,-1022)),3,3,0⟩
/-- Rotation entry 1583 in the panel certificates modulo 73. -/
noncomputable def e73x1583 : Entry := ⟨((-365,-1022,146),(730,-146,803),(-730,365,730)),2,6,0⟩
/-- Rotation entry 1584 in the panel certificates modulo 73. -/
noncomputable def e73x1584 : Entry := ⟨((180,-960,-495),(-855,180,-660),(-660,-495,720)),0,0,56⟩
/-- Rotation entry 1585 in the panel certificates modulo 73. -/
noncomputable def e73x1585 : Entry := ⟨((180,-960,495),(-855,180,660),(660,495,720)),0,0,59⟩
/-- Rotation entry 1586 in the panel certificates modulo 73. -/
noncomputable def e73x1586 : Entry := ⟨((120,-135,1080),(-1080,120,135),(-135,-1080,-120)),0,0,67⟩
/-- Rotation entry 1587 in the panel certificates modulo 73. -/
noncomputable def e73x1587 : Entry := ⟨((790,-730,205),(70,365,1030),(-755,-730,310)),3,0,2⟩
/-- Rotation entry 1588 in the panel certificates modulo 73. -/
noncomputable def e73x1588 : Entry := ⟨((-470,-790,595),(-835,670,230),(-530,-355,-890)),3,0,32⟩
/-- Rotation entry 1589 in the panel certificates modulo 73. -/
noncomputable def e73x1589 : Entry := ⟨((275,-470,950),(1030,350,-125),(250,-925,-530)),3,0,37⟩
/-- Rotation entry 1590 in the panel certificates modulo 73. -/
noncomputable def e73x1590 : Entry := ⟨((70,-790,-755),(1030,-205,310),(-365,-730,730)),3,0,39⟩
/-- Rotation entry 1591 in the panel certificates modulo 73. -/
noncomputable def e73x1591 : Entry := ⟨((755,-770,-190),(530,685,-670),(590,370,845)),3,0,43⟩
/-- Rotation entry 1592 in the panel certificates modulo 73. -/
noncomputable def e73x1592 : Entry := ⟨((-925,-470,350),(-530,950,-125),(-250,-275,-1030)),3,0,48⟩
/-- Rotation entry 1593 in the panel certificates modulo 73. -/
noncomputable def e73x1593 : Entry := ⟨((590,-530,755),(845,670,-190),(-370,685,770)),3,0,68⟩
/-- Rotation entry 1594 in the panel certificates modulo 73. -/
noncomputable def e73x1594 : Entry := ⟨((530,-590,755),(670,845,190),(-685,370,770)),3,0,71⟩
/-- Rotation entry 1595 in the panel certificates modulo 73. -/
noncomputable def e73x1595 : Entry := ⟨((-770,-370,685),(-755,590,-530),(190,845,670)),3,0,73⟩
/-- Rotation entry 1596 in the panel certificates modulo 73. -/
noncomputable def e73x1596 : Entry := ⟨((660,-873,-36),(855,636,252),(180,180,-1065)),0,6,5⟩
/-- Rotation entry 1597 in the panel certificates modulo 73. -/
noncomputable def e73x1597 : Entry := ⟨((-495,-660,-720),(660,369,-792),(-720,792,-231)),0,6,45⟩
/-- Rotation entry 1598 in the panel certificates modulo 73. -/
noncomputable def e73x1598 : Entry := ⟨((-720,-495,660),(825,-432,576),(0,-876,-657)),0,6,50⟩
/-- Rotation entry 1599 in the panel certificates modulo 73. -/
noncomputable def e73x1599 : Entry := ⟨((120,-1080,-135),(-945,-36,-552),(540,177,-936)),0,6,69⟩
/-- Rotation entry 1600 in the panel certificates modulo 73. -/
noncomputable def e73x1600 : Entry := ⟨((205,-730,790),(1010,-146,-397),(-370,-803,-646)),3,6,3⟩
/-- Rotation entry 1601 in the panel certificates modulo 73. -/
noncomputable def e73x1601 : Entry := ⟨((-730,-638,509),(-365,866,562),(-730,205,-790)),3,6,17⟩
/-- Rotation entry 1602 in the panel certificates modulo 73. -/
noncomputable def e73x1602 : Entry := ⟨((-1022,-365,146),(-365,730,-730),(-146,730,803)),2,3,0⟩
/-- Rotation entry 1603 in the panel certificates modulo 73. -/
noncomputable def e73x1603 : Entry := ⟨((-1065,-180,-180),(-180,1080,-15),(-180,-15,1080)),0,0,16⟩
/-- Rotation entry 1604 in the panel certificates modulo 73. -/
noncomputable def e73x1604 : Entry := ⟨((-180,-660,855),(-960,495,180),(495,720,660)),0,0,63⟩
/-- Rotation entry 1605 in the panel certificates modulo 73. -/
noncomputable def e73x1605 : Entry := ⟨((770,-770,-115),(605,490,770),(-490,-605,770)),3,0,11⟩
/-- Rotation entry 1606 in the panel certificates modulo 73. -/
noncomputable def e73x1606 : Entry := ⟨((-1030,-110,-355),(-35,1070,-230),(-370,205,1010)),3,0,38⟩
/-- Rotation entry 1607 in the panel certificates modulo 73. -/
noncomputable def e73x1607 : Entry := ⟨((-950,125,-530),(-470,350,925),(-275,-1030,250)),3,0,57⟩
/-- Rotation entry 1608 in the panel certificates modulo 73. -/
noncomputable def e73x1608 : Entry := ⟨((0,-1095,0),(1092,0,-81),(81,0,1092)),0,3,3⟩
/-- Rotation entry 1609 in the panel certificates modulo 73. -/
noncomputable def e73x1609 : Entry := ⟨((-636,-855,-252),(-873,660,-36),(180,180,-1065)),0,3,5⟩
/-- Rotation entry 1610 in the panel certificates modulo 73. -/
noncomputable def e73x1610 : Entry := ⟨((-252,-855,636),(-1065,180,-180),(-36,660,873)),0,3,14⟩
/-- Rotation entry 1611 in the panel certificates modulo 73. -/
noncomputable def e73x1611 : Entry := ⟨((-744,-135,792),(-783,-120,-756),(180,-1080,-15)),0,3,15⟩
/-- Rotation entry 1612 in the panel certificates modulo 73. -/
noncomputable def e73x1612 : Entry := ⟨((657,-660,-576),(0,720,-825),(-876,-495,-432)),0,3,17⟩
/-- Rotation entry 1613 in the panel certificates modulo 73. -/
noncomputable def e73x1613 : Entry := ⟨((-803,-730,-146),(146,-365,1022),(-730,730,365)),3,3,0⟩
/-- Rotation entry 1614 in the panel certificates modulo 73. -/
noncomputable def e73x1614 : Entry := ⟨((-803,-146,-730),(146,1022,-365),(-730,365,730)),2,4,0⟩
/-- Rotation entry 1615 in the panel certificates modulo 73. -/
noncomputable def e73x1615 : Entry := ⟨((-1022,146,-365),(365,730,-730),(-146,803,730)),3,4,0⟩
/-- Rotation entry 1616 in the panel certificates modulo 73. -/
noncomputable def e73x1616 : Entry := ⟨((355,-790,670),(890,595,230),(530,-470,-835)),3,0,13⟩
/-- Rotation entry 1617 in the panel certificates modulo 73. -/
noncomputable def e73x1617 : Entry := ⟨((-110,-355,1030),(-1070,230,-35),(-205,-1010,-370)),3,0,20⟩
/-- Rotation entry 1618 in the panel certificates modulo 73. -/
noncomputable def e73x1618 : Entry := ⟨((-355,-890,530),(-790,595,470),(670,230,835)),3,0,40⟩
/-- Rotation entry 1619 in the panel certificates modulo 73. -/
noncomputable def e73x1619 : Entry := ⟨((-130,-1085,-70),(-595,130,-910),(910,-70,-605)),3,0,44⟩
/-- Rotation entry 1620 in the panel certificates modulo 73. -/
noncomputable def e73x1620 : Entry := ⟨((-770,-685,370),(-190,670,845),(-755,530,-590)),3,0,67⟩
/-- Rotation entry 1621 in the panel certificates modulo 73. -/
noncomputable def e73x1621 : Entry := ⟨((-252,-855,636),(1065,-180,180),(-36,660,873)),0,3,14⟩
/-- Rotation entry 1622 in the panel certificates modulo 73. -/
noncomputable def e73x1622 : Entry := ⟨((-540,-945,120),(-432,120,-999),(849,-540,-432)),0,3,21⟩
/-- Rotation entry 1623 in the panel certificates modulo 73. -/
noncomputable def e73x1623 : Entry := ⟨((-540,-855,420),(828,-660,-279),(-471,-180,-972)),0,3,24⟩
/-- Rotation entry 1624 in the panel certificates modulo 73. -/
noncomputable def e73x1624 : Entry := ⟨((-684,-855,12),(663,-540,-684),(540,-420,855)),0,3,34⟩
/-- Rotation entry 1625 in the panel certificates modulo 73. -/
noncomputable def e73x1625 : Entry := ⟨((-495,180,960),(972,-15,504),(-96,-1080,153)),0,3,53⟩
/-- Rotation entry 1626 in the panel certificates modulo 73. -/
noncomputable def e73x1626 : Entry := ⟨((-1041,-180,288),(180,495,960),(-288,960,-441)),0,3,55⟩
/-- Rotation entry 1627 in the panel certificates modulo 73. -/
noncomputable def e73x1627 : Entry := ⟨((-180,-855,-660),(471,540,-828),(-972,420,-279)),0,3,65⟩
/-- Rotation entry 1628 in the panel certificates modulo 73. -/
noncomputable def e73x1628 : Entry := ⟨((-744,-180,-783),(792,15,-756),(-135,1080,-120)),0,3,71⟩
/-- Rotation entry 1629 in the panel certificates modulo 73. -/
noncomputable def e73x1629 : Entry := ⟨((130,1085,70),(-595,130,-910),(910,-70,-605)),3,0,44⟩
/-- Rotation entry 1630 in the panel certificates modulo 73. -/
noncomputable def e73x1630 : Entry := ⟨((70,605,910),(130,-910,595),(-1085,-70,130)),3,0,47⟩
/-- Rotation entry 1631 in the panel certificates modulo 73. -/
noncomputable def e73x1631 : Entry := ⟨((-205,-110,1070),(-1010,-355,-230),(-370,1030,35)),3,0,54⟩
/-- Rotation entry 1632 in the panel certificates modulo 73. -/
noncomputable def e73x1632 : Entry := ⟨((670,530,685),(190,755,-770),(-845,590,370)),3,0,62⟩
/-- Rotation entry 1633 in the panel certificates modulo 73. -/
noncomputable def e73x1633 : Entry := ⟨((770,190,755),(370,845,-590),(685,-670,-530)),3,0,65⟩
/-- Rotation entry 1634 in the panel certificates modulo 73. -/
noncomputable def e73x1634 : Entry := ⟨((670,845,190),(-530,590,-755),(685,-370,-770)),3,0,71⟩
/-- Rotation entry 1635 in the panel certificates modulo 73. -/
noncomputable def e73x1635 : Entry := ⟨((945,-36,552),(-540,177,936),(120,1080,-135)),0,5,72⟩
/-- Rotation entry 1636 in the panel certificates modulo 73. -/
noncomputable def e73x1636 : Entry := ⟨((15,756,792),(-1080,-120,135),(180,-783,744)),0,6,71⟩
/-- Rotation entry 1637 in the panel certificates modulo 73. -/
noncomputable def e73x1637 : Entry := ⟨((0,-720,825),(0,-825,-720),(1095,0,0)),0,0,17⟩
/-- Rotation entry 1638 in the panel certificates modulo 73. -/
noncomputable def e73x1638 : Entry := ⟨((1030,-110,355),(-35,-1070,-230),(370,205,-1010)),1,0,29⟩
/-- Rotation entry 1639 in the panel certificates modulo 73. -/
noncomputable def e73x1639 : Entry := ⟨((-770,685,370),(-755,-530,-590),(-190,-670,845)),1,0,71⟩
/-- Rotation entry 1640 in the panel certificates modulo 73. -/
noncomputable def e73x1640 : Entry := ⟨((-595,790,470),(-890,-355,-530),(-230,-670,835)),3,0,29⟩
/-- Rotation entry 1641 in the panel certificates modulo 73. -/
noncomputable def e73x1641 : Entry := ⟨((890,-595,230),(-355,-790,-670),(-530,-470,835)),1,0,15⟩
/-- Rotation entry 1642 in the panel certificates modulo 73. -/
noncomputable def e73x1642 : Entry := ⟨((-190,-670,845),(-755,-530,-590),(-770,685,370)),1,0,71⟩
/-- Rotation entry 1643 in the panel certificates modulo 73. -/
noncomputable def e73x1643 : Entry := ⟨((495,960,-180),(180,-288,-1041),(-960,441,-288)),0,6,54⟩
/-- Rotation entry 1644 in the panel certificates modulo 73. -/
noncomputable def e73x1644 : Entry := ⟨((730,-365,730),(803,146,-730),(146,1022,365)),1,4,0⟩
/-- Rotation entry 1645 in the panel certificates modulo 73. -/
noncomputable def e73x1645 : Entry := ⟨((803,146,730),(730,-365,-730),(146,1022,-365)),2,4,0⟩
/-- Rotation entry 1646 in the panel certificates modulo 73. -/
noncomputable def e73x1646 : Entry := ⟨((180,15,1080),(-180,1080,15),(-1065,-180,180)),0,0,15⟩
/-- Rotation entry 1647 in the panel certificates modulo 73. -/
noncomputable def e73x1647 : Entry := ⟨((855,-540,420),(540,120,-945),(-420,-945,-360)),0,0,40⟩
/-- Rotation entry 1648 in the panel certificates modulo 73. -/
noncomputable def e73x1648 : Entry := ⟨((783,756,120),(180,-15,-1080),(-744,792,-135)),0,4,14⟩
/-- Rotation entry 1649 in the panel certificates modulo 73. -/
noncomputable def e73x1649 : Entry := ⟨((-730,-730,365),(-730,803,146),(365,146,1022)),1,6,0⟩
/-- Rotation entry 1650 in the panel certificates modulo 73. -/
noncomputable def e73x1650 : Entry := ⟨((-936,-177,540),(-135,1080,120),(552,-36,945)),0,4,70⟩
/-- Rotation entry 1651 in the panel certificates modulo 73. -/
noncomputable def e73x1651 : Entry := ⟨((-803,146,730),(-730,-365,-730),(-146,1022,-365)),3,1,0⟩
/-- Rotation entry 1652 in the panel certificates modulo 73. -/
noncomputable def e73x1652 : Entry := ⟨((-730,-365,730),(-803,146,-730),(-146,1022,365)),4,1,0⟩
/-- Rotation entry 1653 in the panel certificates modulo 73. -/
noncomputable def e73x1653 : Entry := ⟨((530,-835,470),(-355,-670,-790),(-890,-230,595)),1,0,14⟩
/-- Rotation entry 1654 in the panel certificates modulo 73. -/
noncomputable def e73x1654 : Entry := ⟨((910,130,595),(70,-1085,130),(605,-70,-910)),1,0,55⟩
/-- Rotation entry 1655 in the panel certificates modulo 73. -/
noncomputable def e73x1655 : Entry := ⟨((657,576,660),(876,-432,-495),(0,825,-720)),0,1,18⟩
/-- Rotation entry 1656 in the panel certificates modulo 73. -/
noncomputable def e73x1656 : Entry := ⟨((-657,576,660),(-876,-432,-495),(0,825,-720)),0,4,18⟩
/-- Rotation entry 1657 in the panel certificates modulo 73. -/
noncomputable def e73x1657 : Entry := ⟨((547,946,-70),(770,-490,-605),(554,-253,910)),2,1,14⟩
/-- Rotation entry 1658 in the panel certificates modulo 73. -/
noncomputable def e73x1658 : Entry := ⟨((-530,-835,470),(-818,674,275),(499,218,950)),4,4,15⟩
/-- Rotation entry 1659 in the panel certificates modulo 73. -/
noncomputable def e73x1659 : Entry := ⟨((0,-720,825),(0,-825,-720),(-1095,0,0)),0,0,17⟩
/-- Rotation entry 1660 in the panel certificates modulo 73. -/
noncomputable def e73x1660 : Entry := ⟨((595,790,470),(890,-355,-530),(230,-670,835)),2,0,24⟩
/-- Rotation entry 1661 in the panel certificates modulo 73. -/
noncomputable def e73x1661 : Entry := ⟨((-130,1085,70),(595,130,-910),(-910,-70,-605)),2,0,49⟩
/-- Rotation entry 1662 in the panel certificates modulo 73. -/
noncomputable def e73x1662 : Entry := ⟨((-670,530,685),(-190,755,-770),(845,590,370)),2,0,55⟩
/-- Rotation entry 1663 in the panel certificates modulo 73. -/
noncomputable def e73x1663 : Entry := ⟨((-670,845,190),(530,590,-755),(-685,-370,-770)),2,0,74⟩
/-- Rotation entry 1664 in the panel certificates modulo 73. -/
noncomputable def e73x1664 : Entry := ⟨((-1030,-110,355),(35,-1070,-230),(-370,205,-1010)),4,0,24⟩
/-- Rotation entry 1665 in the panel certificates modulo 73. -/
noncomputable def e73x1665 : Entry := ⟨((770,685,370),(755,-530,-590),(190,-670,845)),4,0,74⟩
/-- Rotation entry 1666 in the panel certificates modulo 73. -/
noncomputable def e73x1666 : Entry := ⟨((-530,-835,470),(355,-670,-790),(890,-230,595)),4,0,15⟩
/-- Rotation entry 1667 in the panel certificates modulo 73. -/
noncomputable def e73x1667 : Entry := ⟨((-910,130,595),(-70,-1085,130),(-605,-70,-910)),4,0,62⟩
/-- Rotation entry 1668 in the panel certificates modulo 73. -/
noncomputable def e73x1668 : Entry := ⟨((-783,756,120),(-180,-15,-1080),(744,792,-135)),0,1,15⟩
/-- Rotation entry 1669 in the panel certificates modulo 73. -/
noncomputable def e73x1669 : Entry := ⟨((530,-835,470),(818,674,275),(-499,218,950)),1,1,14⟩
/-- Rotation entry 1670 in the panel certificates modulo 73. -/
noncomputable def e73x1670 : Entry := ⟨((-877,286,590),(-650,-250,-845),(86,1027,-370)),3,4,14⟩
/-- Rotation entry 1671 in the panel certificates modulo 73. -/
noncomputable def e73x1671 : Entry := ⟨((730,-730,365),(730,803,146),(-365,146,1022)),4,6,0⟩
/-- Rotation entry 1672 in the panel certificates modulo 73. -/
noncomputable def e73x1672 : Entry := ⟨((936,-177,540),(135,1080,120),(-552,-36,945)),0,1,67⟩
/-- Rotation entry 1673 in the panel certificates modulo 73. -/
noncomputable def e73x1673 : Entry := ⟨((-890,-595,230),(355,-790,-670),(530,-470,835)),4,0,14⟩
/-- Rotation entry 1674 in the panel certificates modulo 73. -/
noncomputable def e73x1674 : Entry := ⟨((-855,-540,420),(-540,120,-945),(420,-945,-360)),0,0,41⟩
/-- Rotation entry 1675 in the panel certificates modulo 73. -/
noncomputable def e73x1675 : Entry := ⟨((-180,15,1080),(180,1080,15),(1065,-180,180)),0,0,14⟩
/-- Rotation entry 1676 in the panel certificates modulo 73. -/
noncomputable def e73x1676 : Entry := ⟨((-495,960,-180),(-180,-288,-1041),(960,441,-288)),0,6,51⟩
/-- Rotation entry 1677 in the panel certificates modulo 73. -/
noncomputable def e73x1677 : Entry := ⟨((-70,605,910),(-130,-910,595),(1085,-70,130)),2,0,46⟩
/-- Rotation entry 1678 in the panel certificates modulo 73. -/
noncomputable def e73x1678 : Entry := ⟨((205,-110,1070),(1010,-355,-230),(370,1030,35)),2,0,51⟩
/-- Rotation entry 1679 in the panel certificates modulo 73. -/
noncomputable def e73x1679 : Entry := ⟨((-770,190,755),(-370,845,-590),(-685,-670,-530)),2,0,64⟩
/-- Rotation entry 1680 in the panel certificates modulo 73. -/
noncomputable def e73x1680 : Entry := ⟨((-945,-36,552),(540,177,936),(-120,1080,-135)),0,5,73⟩
/-- Rotation entry 1681 in the panel certificates modulo 73. -/
noncomputable def e73x1681 : Entry := ⟨((-180,744,783),(-15,792,-756),(1080,135,120)),0,6,73⟩
/-- Rotation entry 1682 in the panel certificates modulo 73. -/
noncomputable def e73x1682 : Entry := ⟨((190,-670,845),(755,-530,-590),(770,685,370)),4,0,74⟩
/-- Rotation entry 1683 in the panel certificates modulo 73. -/
noncomputable def e73x1683 : Entry := ⟨((1022,146,-365),(365,-730,730),(146,803,730)),2,1,0⟩
/-- Rotation entry 1684 in the panel certificates modulo 73. -/
noncomputable def e73x1684 : Entry := ⟨((1022,-365,146),(-365,-730,730),(146,730,803)),3,2,0⟩
/-- Rotation entry 1685 in the panel certificates modulo 73. -/
noncomputable def e73x1685 : Entry := ⟨((-825,0,-720),(0,1095,0),(720,0,-825)),0,0,2⟩
/-- Rotation entry 1686 in the panel certificates modulo 73. -/
noncomputable def e73x1686 : Entry := ⟨((540,855,-420),(945,-420,360),(120,-540,-945)),0,0,24⟩
/-- Rotation entry 1687 in the panel certificates modulo 73. -/
noncomputable def e73x1687 : Entry := ⟨((945,120,-540),(360,-945,420),(-420,-540,-855)),0,0,36⟩
/-- Rotation entry 1688 in the panel certificates modulo 73. -/
noncomputable def e73x1688 : Entry := ⟨((-180,855,-660),(-960,180,495),(495,660,720)),0,0,45⟩
/-- Rotation entry 1689 in the panel certificates modulo 73. -/
noncomputable def e73x1689 : Entry := ⟨((250,650,-845),(-845,650,250),(-650,-595,-650)),3,0,7⟩
/-- Rotation entry 1690 in the panel certificates modulo 73. -/
noncomputable def e73x1690 : Entry := ⟨((-355,670,-790),(-890,230,595),(-530,-835,-470)),3,0,16⟩
/-- Rotation entry 1691 in the panel certificates modulo 73. -/
noncomputable def e73x1691 : Entry := ⟨((-70,-755,-790),(-1030,310,-205),(365,730,-730)),3,0,19⟩
/-- Rotation entry 1692 in the panel certificates modulo 73. -/
noncomputable def e73x1692 : Entry := ⟨((530,250,-925),(125,1030,350),(950,-275,470)),3,0,25⟩
/-- Rotation entry 1693 in the panel certificates modulo 73. -/
noncomputable def e73x1693 : Entry := ⟨((-275,950,-470),(-1030,-125,350),(-250,-530,-925)),3,0,26⟩
/-- Rotation entry 1694 in the panel certificates modulo 73. -/
noncomputable def e73x1694 : Entry := ⟨((110,1030,-355),(1070,-35,230),(205,-370,-1010)),3,0,41⟩
/-- Rotation entry 1695 in the panel certificates modulo 73. -/
noncomputable def e73x1695 : Entry := ⟨((925,350,-470),(530,-125,950),(250,-1030,-275)),3,0,63⟩
/-- Rotation entry 1696 in the panel certificates modulo 73. -/
noncomputable def e73x1696 : Entry := ⟨((130,-70,-1085),(595,-910,130),(-910,-605,-70)),3,0,64⟩
/-- Rotation entry 1697 in the panel certificates modulo 73. -/
noncomputable def e73x1697 : Entry := ⟨((770,685,-370),(755,-530,590),(-190,670,845)),3,0,67⟩
/-- Rotation entry 1698 in the panel certificates modulo 73. -/
noncomputable def e73x1698 : Entry := ⟨((770,370,-685),(190,845,670),(755,-590,530)),3,0,73⟩
/-- Rotation entry 1699 in the panel certificates modulo 73. -/
noncomputable def e73x1699 : Entry := ⟨((0,0,-1095),(-1092,-81,0),(-81,1092,0)),0,1,1⟩
/-- Rotation entry 1700 in the panel certificates modulo 73. -/
noncomputable def e73x1700 : Entry := ⟨((636,-252,-855),(873,-36,660),(-180,-1065,180)),0,1,10⟩
/-- Rotation entry 1701 in the panel certificates modulo 73. -/
noncomputable def e73x1701 : Entry := ⟨((252,636,-855),(-1065,180,-180),(36,873,660)),0,1,14⟩
/-- Rotation entry 1702 in the panel certificates modulo 73. -/
noncomputable def e73x1702 : Entry := ⟨((684,12,-855),(-663,-684,-540),(-540,855,-420)),0,1,29⟩
/-- Rotation entry 1703 in the panel certificates modulo 73. -/
noncomputable def e73x1703 : Entry := ⟨((540,420,-855),(-828,-279,-660),(471,-972,-180)),0,1,35⟩
/-- Rotation entry 1704 in the panel certificates modulo 73. -/
noncomputable def e73x1704 : Entry := ⟨((540,120,-945),(432,-999,120),(-849,-432,-540)),0,1,40⟩
/-- Rotation entry 1705 in the panel certificates modulo 73. -/
noncomputable def e73x1705 : Entry := ⟨((495,960,180),(-972,504,-15),(96,153,-1080)),0,1,43⟩
/-- Rotation entry 1706 in the panel certificates modulo 73. -/
noncomputable def e73x1706 : Entry := ⟨((180,-660,-855),(-471,-828,540),(972,-279,420)),0,1,49⟩
/-- Rotation entry 1707 in the panel certificates modulo 73. -/
noncomputable def e73x1707 : Entry := ⟨((1041,288,-180),(-180,960,495),(288,-441,960)),0,1,56⟩
/-- Rotation entry 1708 in the panel certificates modulo 73. -/
noncomputable def e73x1708 : Entry := ⟨((744,-783,-180),(-792,-756,15),(135,-120,1080)),0,1,69⟩
/-- Rotation entry 1709 in the panel certificates modulo 73. -/
noncomputable def e73x1709 : Entry := ⟨((-540,855,-420),(-945,-420,360),(-120,-540,-945)),0,0,29⟩
/-- Rotation entry 1710 in the panel certificates modulo 73. -/
noncomputable def e73x1710 : Entry := ⟨((-945,120,-540),(-360,-945,420),(420,-540,-855)),0,0,33⟩
/-- Rotation entry 1711 in the panel certificates modulo 73. -/
noncomputable def e73x1711 : Entry := ⟨((540,120,-945),(855,-540,420),(420,945,360)),0,0,40⟩
/-- Rotation entry 1712 in the panel certificates modulo 73. -/
noncomputable def e73x1712 : Entry := ⟨((-540,120,-945),(-855,-540,420),(-420,945,360)),0,0,41⟩
/-- Rotation entry 1713 in the panel certificates modulo 73. -/
noncomputable def e73x1713 : Entry := ⟨((180,855,-660),(960,180,495),(-495,660,720)),0,0,48⟩
/-- Rotation entry 1714 in the panel certificates modulo 73. -/
noncomputable def e73x1714 : Entry := ⟨((-790,205,-730),(-70,1030,365),(755,310,-730)),3,0,4⟩
/-- Rotation entry 1715 in the panel certificates modulo 73. -/
noncomputable def e73x1715 : Entry := ⟨((-770,-115,-770),(-605,770,490),(490,770,-605)),3,0,9⟩
/-- Rotation entry 1716 in the panel certificates modulo 73. -/
noncomputable def e73x1716 : Entry := ⟨((1030,-355,-110),(35,-230,1070),(370,1010,205)),3,0,28⟩
/-- Rotation entry 1717 in the panel certificates modulo 73. -/
noncomputable def e73x1717 : Entry := ⟨((950,-530,125),(470,925,350),(275,250,-1030)),3,0,58⟩
/-- Rotation entry 1718 in the panel certificates modulo 73. -/
noncomputable def e73x1718 : Entry := ⟨((180,1065,-180),(-636,252,855),(-873,36,-660)),0,1,10⟩
/-- Rotation entry 1719 in the panel certificates modulo 73. -/
noncomputable def e73x1719 : Entry := ⟨((252,636,-855),(1065,-180,180),(36,873,660)),0,1,14⟩
/-- Rotation entry 1720 in the panel certificates modulo 73. -/
noncomputable def e73x1720 : Entry := ⟨((-657,-576,-660),(0,-825,720),(876,-432,-495)),0,1,18⟩
/-- Rotation entry 1721 in the panel certificates modulo 73. -/
noncomputable def e73x1721 : Entry := ⟨((365,146,-1022),(-730,803,-146),(730,730,365)),2,5,0⟩
/-- Rotation entry 1722 in the panel certificates modulo 73. -/
noncomputable def e73x1722 : Entry := ⟨((825,0,-720),(0,1095,0),(-720,0,-825)),0,0,3⟩
/-- Rotation entry 1723 in the panel certificates modulo 73. -/
noncomputable def e73x1723 : Entry := ⟨((470,595,-790),(835,230,670),(530,-890,-355)),3,0,27⟩
/-- Rotation entry 1724 in the panel certificates modulo 73. -/
noncomputable def e73x1724 : Entry := ⟨((-755,-190,-770),(-530,-670,685),(-590,845,370)),3,0,53⟩
/-- Rotation entry 1725 in the panel certificates modulo 73. -/
noncomputable def e73x1725 : Entry := ⟨((-590,755,-530),(-845,-190,670),(370,770,685)),3,0,74⟩
/-- Rotation entry 1726 in the panel certificates modulo 73. -/
noncomputable def e73x1726 : Entry := ⟨((180,1065,-180),(660,36,873),(855,-252,-636)),0,5,10⟩
/-- Rotation entry 1727 in the panel certificates modulo 73. -/
noncomputable def e73x1727 : Entry := ⟨((-495,96,-972),(-960,153,504),(180,1080,15)),0,5,14⟩
/-- Rotation entry 1728 in the panel certificates modulo 73. -/
noncomputable def e73x1728 : Entry := ⟨((495,96,-972),(960,153,504),(-180,1080,15)),0,5,15⟩
/-- Rotation entry 1729 in the panel certificates modulo 73. -/
noncomputable def e73x1729 : Entry := ⟨((720,660,-495),(-825,576,-432),(0,-657,-876)),0,5,52⟩
/-- Rotation entry 1730 in the panel certificates modulo 73. -/
noncomputable def e73x1730 : Entry := ⟨((495,-720,-660),(-660,-792,369),(720,-231,792)),0,5,66⟩
/-- Rotation entry 1731 in the panel certificates modulo 73. -/
noncomputable def e73x1731 : Entry := ⟨((-120,-135,-1080),(945,-552,-36),(-540,-936,177)),0,5,71⟩
/-- Rotation entry 1732 in the panel certificates modulo 73. -/
noncomputable def e73x1732 : Entry := ⟨((-205,790,-730),(-1010,-397,-146),(370,-646,-803)),3,5,1⟩
/-- Rotation entry 1733 in the panel certificates modulo 73. -/
noncomputable def e73x1733 : Entry := ⟨((730,509,-638),(365,562,866),(730,-790,205)),3,5,18⟩
/-- Rotation entry 1734 in the panel certificates modulo 73. -/
noncomputable def e73x1734 : Entry := ⟨((730,-365,-730),(365,1022,-146),(-730,146,-803)),2,6,0⟩
/-- Rotation entry 1735 in the panel certificates modulo 73. -/
noncomputable def e73x1735 : Entry := ⟨((-730,-365,-730),(-803,146,730),(146,-1022,365)),3,1,0⟩
/-- Rotation entry 1736 in the panel certificates modulo 73. -/
noncomputable def e73x1736 : Entry := ⟨((-730,-365,-730),(-365,1022,-146),(730,146,-803)),3,6,0⟩
/-- Rotation entry 1737 in the panel certificates modulo 73. -/
noncomputable def e73x1737 : Entry := ⟨((-365,-146,-1022),(-730,803,146),(730,730,-365)),1,6,0⟩
/-- Rotation entry 1738 in the panel certificates modulo 73. -/
noncomputable def e73x1738 : Entry := ⟨((365,-146,-1022),(730,803,146),(-730,730,-365)),4,6,0⟩
/-- Rotation entry 1739 in the panel certificates modulo 73. -/
noncomputable def e73x1739 : Entry := ⟨((-365,146,-1022),(730,803,-146),(-730,730,365)),3,5,0⟩
/-- Rotation entry 1740 in the panel certificates modulo 73. -/
noncomputable def e73x1740 : Entry := ⟨((790,205,-730),(70,1030,365),(-755,310,-730)),2,0,1⟩
/-- Rotation entry 1741 in the panel certificates modulo 73. -/
noncomputable def e73x1741 : Entry := ⟨((-250,650,-845),(845,650,250),(650,-595,-650)),2,0,10⟩
/-- Rotation entry 1742 in the panel certificates modulo 73. -/
noncomputable def e73x1742 : Entry := ⟨((70,-755,-790),(1030,310,-205),(-365,730,-730)),2,0,22⟩
/-- Rotation entry 1743 in the panel certificates modulo 73. -/
noncomputable def e73x1743 : Entry := ⟨((-470,595,-790),(-835,230,670),(-530,-890,-355)),2,0,26⟩
/-- Rotation entry 1744 in the panel certificates modulo 73. -/
noncomputable def e73x1744 : Entry := ⟨((275,950,-470),(1030,-125,350),(250,-530,-925)),2,0,27⟩
/-- Rotation entry 1745 in the panel certificates modulo 73. -/
noncomputable def e73x1745 : Entry := ⟨((-530,250,-925),(-125,1030,350),(-950,-275,470)),2,0,28⟩
/-- Rotation entry 1746 in the panel certificates modulo 73. -/
noncomputable def e73x1746 : Entry := ⟨((755,-190,-770),(530,-670,685),(590,845,370)),2,0,52⟩
/-- Rotation entry 1747 in the panel certificates modulo 73. -/
noncomputable def e73x1747 : Entry := ⟨((-925,350,-470),(-530,-125,950),(-250,-1030,-275)),2,0,66⟩
/-- Rotation entry 1748 in the panel certificates modulo 73. -/
noncomputable def e73x1748 : Entry := ⟨((-770,685,-370),(-755,-530,590),(190,670,845)),2,0,70⟩
/-- Rotation entry 1749 in the panel certificates modulo 73. -/
noncomputable def e73x1749 : Entry := ⟨((590,755,-530),(845,-190,670),(-370,770,685)),2,0,71⟩
/-- Rotation entry 1750 in the panel certificates modulo 73. -/
noncomputable def e73x1750 : Entry := ⟨((-180,1065,-180),(-660,36,873),(-855,-252,-636)),0,5,7⟩
/-- Rotation entry 1751 in the panel certificates modulo 73. -/
noncomputable def e73x1751 : Entry := ⟨((-720,660,-495),(825,576,-432),(0,-657,-876)),0,5,53⟩
/-- Rotation entry 1752 in the panel certificates modulo 73. -/
noncomputable def e73x1752 : Entry := ⟨((-495,-720,-660),(660,-792,369),(-720,-231,792)),0,5,63⟩
/-- Rotation entry 1753 in the panel certificates modulo 73. -/
noncomputable def e73x1753 : Entry := ⟨((120,-135,-1080),(-945,-552,-36),(540,-936,177)),0,5,74⟩
/-- Rotation entry 1754 in the panel certificates modulo 73. -/
noncomputable def e73x1754 : Entry := ⟨((205,790,-730),(1010,-397,-146),(-370,-646,-803)),2,5,4⟩
/-- Rotation entry 1755 in the panel certificates modulo 73. -/
noncomputable def e73x1755 : Entry := ⟨((-730,509,-638),(-365,562,866),(-730,-790,205)),2,5,18⟩
/-- Rotation entry 1756 in the panel certificates modulo 73. -/
noncomputable def e73x1756 : Entry := ⟨((-1022,146,-365),(-365,-730,730),(-146,803,730)),3,4,0⟩
/-- Rotation entry 1757 in the panel certificates modulo 73. -/
noncomputable def e73x1757 : Entry := ⟨((770,-115,-770),(605,770,490),(-490,770,-605)),2,0,8⟩
/-- Rotation entry 1758 in the panel certificates modulo 73. -/
noncomputable def e73x1758 : Entry := ⟨((-1030,-355,-110),(-35,-230,1070),(-370,1010,205)),2,0,25⟩
/-- Rotation entry 1759 in the panel certificates modulo 73. -/
noncomputable def e73x1759 : Entry := ⟨((-950,-530,125),(-470,925,350),(-275,250,-1030)),2,0,59⟩
/-- Rotation entry 1760 in the panel certificates modulo 73. -/
noncomputable def e73x1760 : Entry := ⟨((0,0,-1095),(1092,-81,0),(81,1092,0)),0,4,4⟩
/-- Rotation entry 1761 in the panel certificates modulo 73. -/
noncomputable def e73x1761 : Entry := ⟨((-180,1065,-180),(636,252,855),(873,36,-660)),0,4,7⟩
/-- Rotation entry 1762 in the panel certificates modulo 73. -/
noncomputable def e73x1762 : Entry := ⟨((-252,636,-855),(1065,180,-180),(-36,873,660)),0,4,15⟩
/-- Rotation entry 1763 in the panel certificates modulo 73. -/
noncomputable def e73x1763 : Entry := ⟨((657,-576,-660),(0,-825,720),(-876,-432,-495)),0,4,18⟩
/-- Rotation entry 1764 in the panel certificates modulo 73. -/
noncomputable def e73x1764 : Entry := ⟨((-1022,-365,146),(365,-730,730),(-146,730,803)),2,3,0⟩
/-- Rotation entry 1765 in the panel certificates modulo 73. -/
noncomputable def e73x1765 : Entry := ⟨((355,670,-790),(890,230,595),(530,-835,-470)),2,0,13⟩
/-- Rotation entry 1766 in the panel certificates modulo 73. -/
noncomputable def e73x1766 : Entry := ⟨((-110,1030,-355),(-1070,-35,230),(-205,-370,-1010)),2,0,40⟩
/-- Rotation entry 1767 in the panel certificates modulo 73. -/
noncomputable def e73x1767 : Entry := ⟨((-130,-70,-1085),(-595,-910,130),(910,-605,-70)),2,0,65⟩
/-- Rotation entry 1768 in the panel certificates modulo 73. -/
noncomputable def e73x1768 : Entry := ⟨((-770,370,-685),(-190,845,670),(-755,-590,530)),2,0,72⟩
/-- Rotation entry 1769 in the panel certificates modulo 73. -/
noncomputable def e73x1769 : Entry := ⟨((-636,-252,-855),(-873,-36,660),(180,-1065,180)),0,4,7⟩
/-- Rotation entry 1770 in the panel certificates modulo 73. -/
noncomputable def e73x1770 : Entry := ⟨((-684,12,-855),(663,-684,-540),(540,855,-420)),0,4,24⟩
/-- Rotation entry 1771 in the panel certificates modulo 73. -/
noncomputable def e73x1771 : Entry := ⟨((-540,420,-855),(828,-279,-660),(-471,-972,-180)),0,4,34⟩
/-- Rotation entry 1772 in the panel certificates modulo 73. -/
noncomputable def e73x1772 : Entry := ⟨((-540,120,-945),(-432,-999,120),(849,-432,-540)),0,4,41⟩
/-- Rotation entry 1773 in the panel certificates modulo 73. -/
noncomputable def e73x1773 : Entry := ⟨((-180,-660,-855),(471,-828,540),(-972,-279,420)),0,4,44⟩
/-- Rotation entry 1774 in the panel certificates modulo 73. -/
noncomputable def e73x1774 : Entry := ⟨((-495,960,180),(972,504,-15),(-96,153,-1080)),0,4,50⟩
/-- Rotation entry 1775 in the panel certificates modulo 73. -/
noncomputable def e73x1775 : Entry := ⟨((-1041,288,-180),(180,960,495),(-288,-441,960)),0,4,61⟩
/-- Rotation entry 1776 in the panel certificates modulo 73. -/
noncomputable def e73x1776 : Entry := ⟨((-744,-783,-180),(792,-756,15),(-135,-120,1080)),0,4,68⟩
/-- Rotation entry 1777 in the panel certificates modulo 73. -/
noncomputable def e73x1777 : Entry := ⟨((730,-365,-730),(803,146,730),(-146,-1022,365)),2,4,0⟩
/-- Rotation entry 1778 in the panel certificates modulo 73. -/
noncomputable def e73x1778 : Entry := ⟨((730,-146,803),(-365,-1022,146),(730,-365,-730)),2,6,0⟩
/-- Rotation entry 1779 in the panel certificates modulo 73. -/
noncomputable def e73x1779 : Entry := ⟨((960,495,-180),(-441,960,288),(-288,180,-1041)),0,3,49⟩
/-- Rotation entry 1780 in the panel certificates modulo 73. -/
noncomputable def e73x1780 : Entry := ⟨((783,180,-744),(-756,15,-792),(-120,1080,135)),0,3,69⟩
/-- Rotation entry 1781 in the panel certificates modulo 73. -/
noncomputable def e73x1781 : Entry := ⟨((855,540,-420),(180,471,972),(-660,828,-279)),0,6,41⟩
/-- Rotation entry 1782 in the panel certificates modulo 73. -/
noncomputable def e73x1782 : Entry := ⟨((730,803,-146),(-365,146,-1022),(730,-730,-365)),3,5,0⟩
/-- Rotation entry 1783 in the panel certificates modulo 73. -/
noncomputable def e73x1783 : Entry := ⟨((960,-180,495),(-441,288,960),(-288,-1041,180)),0,4,64⟩
/-- Rotation entry 1784 in the panel certificates modulo 73. -/
noncomputable def e73x1784 : Entry := ⟨((783,-744,180),(-756,-792,15),(-120,135,1080)),0,4,74⟩
/-- Rotation entry 1785 in the panel certificates modulo 73. -/
noncomputable def e73x1785 : Entry := ⟨((855,-420,540),(180,972,471),(-660,-279,828)),0,5,21⟩
/-- Rotation entry 1786 in the panel certificates modulo 73. -/
noncomputable def e73x1786 : Entry := ⟨((-730,-146,803),(365,-1022,146),(-730,-365,-730)),3,6,0⟩
/-- Rotation entry 1787 in the panel certificates modulo 73. -/
noncomputable def e73x1787 : Entry := ⟨((-960,495,-180),(441,960,288),(288,180,-1041)),0,2,44⟩
/-- Rotation entry 1788 in the panel certificates modulo 73. -/
noncomputable def e73x1788 : Entry := ⟨((135,-1080,-120),(744,180,-783),(-792,-15,-756)),0,2,70⟩
/-- Rotation entry 1789 in the panel certificates modulo 73. -/
noncomputable def e73x1789 : Entry := ⟨((-855,540,-420),(-180,471,972),(660,828,-279)),0,6,40⟩
/-- Rotation entry 1790 in the panel certificates modulo 73. -/
noncomputable def e73x1790 : Entry := ⟨((-730,803,-146),(365,146,-1022),(-730,-730,-365)),2,5,0⟩
/-- Rotation entry 1791 in the panel certificates modulo 73. -/
noncomputable def e73x1791 : Entry := ⟨((-960,-180,495),(441,288,960),(288,-1041,180)),0,1,65⟩
/-- Rotation entry 1792 in the panel certificates modulo 73. -/
noncomputable def e73x1792 : Entry := ⟨((135,-120,-1080),(744,-783,180),(-792,-756,-15)),0,1,73⟩
/-- Rotation entry 1793 in the panel certificates modulo 73. -/
noncomputable def e73x1793 : Entry := ⟨((-855,-420,540),(-180,972,471),(660,-279,828)),0,5,20⟩
/-- Rotation entry 1794 in the panel certificates modulo 73. -/
noncomputable def e73x1794 : Entry := ⟨((540,120,945),(-855,540,420),(420,945,-360)),0,0,22⟩
/-- Rotation entry 1795 in the panel certificates modulo 73. -/
noncomputable def e73x1795 : Entry := ⟨((540,420,855),(-120,-945,540),(-945,360,420)),0,0,25⟩
/-- Rotation entry 1796 in the panel certificates modulo 73. -/
noncomputable def e73x1796 : Entry := ⟨((360,945,420),(-945,120,540),(-420,540,-855)),0,0,27⟩
/-- Rotation entry 1797 in the panel certificates modulo 73. -/
noncomputable def e73x1797 : Entry := ⟨((1030,310,205),(365,-730,-730),(70,-755,790)),1,0,40⟩
/-- Rotation entry 1798 in the panel certificates modulo 73. -/
noncomputable def e73x1798 : Entry := ⟨((-355,530,890),(-670,-835,230),(790,-470,595)),1,0,42⟩
/-- Rotation entry 1799 in the panel certificates modulo 73. -/
noncomputable def e73x1799 : Entry := ⟨((845,-370,590),(670,685,-530),(-190,770,755)),1,0,59⟩
/-- Rotation entry 1800 in the panel certificates modulo 73. -/
noncomputable def e73x1800 : Entry := ⟨((-370,590,845),(-770,-755,190),(-685,530,-670)),1,0,63⟩
/-- Rotation entry 1801 in the panel certificates modulo 73. -/
noncomputable def e73x1801 : Entry := ⟨((205,370,1010),(110,-1030,355),(1070,35,-230)),2,0,40⟩
/-- Rotation entry 1802 in the panel certificates modulo 73. -/
noncomputable def e73x1802 : Entry := ⟨((275,-250,1030),(-950,-530,125),(-470,925,350)),2,0,59⟩
/-- Rotation entry 1803 in the panel certificates modulo 73. -/
noncomputable def e73x1803 : Entry := ⟨((-355,1010,-230),(-1030,-370,-35),(-110,205,1070)),2,0,63⟩
/-- Rotation entry 1804 in the panel certificates modulo 73. -/
noncomputable def e73x1804 : Entry := ⟨((849,540,-432),(-432,-120,-999),(540,-945,-120)),0,3,42⟩
/-- Rotation entry 1805 in the panel certificates modulo 73. -/
noncomputable def e73x1805 : Entry := ⟨((960,504,-153),(-180,15,-1080),(495,-972,-96)),0,5,13⟩
/-- Rotation entry 1806 in the panel certificates modulo 73. -/
noncomputable def e73x1806 : Entry := ⟨((945,-360,420),(-360,231,1008),(420,1008,-81)),0,5,35⟩
/-- Rotation entry 1807 in the panel certificates modulo 73. -/
noncomputable def e73x1807 : Entry := ⟨((-720,495,660),(0,-876,657),(825,432,576)),0,5,54⟩
/-- Rotation entry 1808 in the panel certificates modulo 73. -/
noncomputable def e73x1808 : Entry := ⟨((15,792,756),(-1080,135,-120),(180,744,-783)),0,5,68⟩
/-- Rotation entry 1809 in the panel certificates modulo 73. -/
noncomputable def e73x1809 : Entry := ⟨((-205,1070,-110),(-370,35,1030),(-1010,-230,-355)),2,0,47⟩
/-- Rotation entry 1810 in the panel certificates modulo 73. -/
noncomputable def e73x1810 : Entry := ⟨((792,660,369),(231,-720,792),(720,-495,-660)),0,3,54⟩
/-- Rotation entry 1811 in the panel certificates modulo 73. -/
noncomputable def e73x1811 : Entry := ⟨((370,685,-770),(845,-670,-190),(590,530,755)),1,0,73⟩
/-- Rotation entry 1812 in the panel certificates modulo 73. -/
noncomputable def e73x1812 : Entry := ⟨((-972,15,504),(495,-180,960),(96,1080,153)),0,2,47⟩
/-- Rotation entry 1813 in the panel certificates modulo 73. -/
noncomputable def e73x1813 : Entry := ⟨((540,471,828),(420,-972,279),(855,180,-660)),0,5,61⟩
/-- Rotation entry 1814 in the panel certificates modulo 73. -/
noncomputable def e73x1814 : Entry := ⟨((-370,685,-770),(-845,-670,-190),(-590,530,755)),4,0,72⟩
/-- Rotation entry 1815 in the panel certificates modulo 73. -/
noncomputable def e73x1815 : Entry := ⟨((972,15,504),(-495,-180,960),(-96,1080,153)),0,3,46⟩
/-- Rotation entry 1816 in the panel certificates modulo 73. -/
noncomputable def e73x1816 : Entry := ⟨((-540,471,828),(-420,-972,279),(-855,180,-660)),0,5,56⟩
/-- Rotation entry 1817 in the panel certificates modulo 73. -/
noncomputable def e73x1817 : Entry := ⟨((205,1070,-110),(370,35,1030),(1010,-230,-355)),3,0,46⟩
/-- Rotation entry 1818 in the panel certificates modulo 73. -/
noncomputable def e73x1818 : Entry := ⟨((-230,1010,355),(-35,-370,1030),(-1070,-205,-110)),3,0,55⟩
/-- Rotation entry 1819 in the panel certificates modulo 73. -/
noncomputable def e73x1819 : Entry := ⟨((-792,660,369),(-231,-720,792),(-720,-495,-660)),0,2,51⟩
/-- Rotation entry 1820 in the panel certificates modulo 73. -/
noncomputable def e73x1820 : Entry := ⟨((-180,783,744),(-15,-756,792),(1080,120,135)),0,5,70⟩
/-- Rotation entry 1821 in the panel certificates modulo 73. -/
noncomputable def e73x1821 : Entry := ⟨((-540,120,945),(855,540,420),(-420,945,-360)),0,0,19⟩
/-- Rotation entry 1822 in the panel certificates modulo 73. -/
noncomputable def e73x1822 : Entry := ⟨((-540,420,855),(120,-945,540),(945,360,420)),0,0,28⟩
/-- Rotation entry 1823 in the panel certificates modulo 73. -/
noncomputable def e73x1823 : Entry := ⟨((-205,370,1010),(-110,-1030,355),(-1070,35,-230)),3,0,41⟩
/-- Rotation entry 1824 in the panel certificates modulo 73. -/
noncomputable def e73x1824 : Entry := ⟨((-275,-250,1030),(950,-530,125),(470,925,350)),3,0,58⟩
/-- Rotation entry 1825 in the panel certificates modulo 73. -/
noncomputable def e73x1825 : Entry := ⟨((355,1010,-230),(1030,-370,-35),(110,205,1070)),3,0,66⟩
/-- Rotation entry 1826 in the panel certificates modulo 73. -/
noncomputable def e73x1826 : Entry := ⟨((355,530,890),(670,-835,230),(-790,-470,595)),4,0,39⟩
/-- Rotation entry 1827 in the panel certificates modulo 73. -/
noncomputable def e73x1827 : Entry := ⟨((-1030,310,205),(-365,-730,-730),(-70,-755,790)),4,0,41⟩
/-- Rotation entry 1828 in the panel certificates modulo 73. -/
noncomputable def e73x1828 : Entry := ⟨((-845,-370,590),(-670,685,-530),(190,770,755)),4,0,58⟩
/-- Rotation entry 1829 in the panel certificates modulo 73. -/
noncomputable def e73x1829 : Entry := ⟨((370,590,845),(770,-755,190),(685,530,-670)),4,0,66⟩
/-- Rotation entry 1830 in the panel certificates modulo 73. -/
noncomputable def e73x1830 : Entry := ⟨((-849,540,-432),(432,-120,-999),(-540,-945,-120)),0,2,39⟩
/-- Rotation entry 1831 in the panel certificates modulo 73. -/
noncomputable def e73x1831 : Entry := ⟨((-960,504,-153),(180,15,-1080),(-495,-972,-96)),0,5,16⟩
/-- Rotation entry 1832 in the panel certificates modulo 73. -/
noncomputable def e73x1832 : Entry := ⟨((-945,-360,420),(360,231,1008),(-420,1008,-81)),0,5,34⟩
/-- Rotation entry 1833 in the panel certificates modulo 73. -/
noncomputable def e73x1833 : Entry := ⟨((720,495,660),(0,-876,657),(-825,432,576)),0,5,51⟩
/-- Rotation entry 1834 in the panel certificates modulo 73. -/
noncomputable def e73x1834 : Entry := ⟨((-365,-730,730),(-1022,146,-365),(146,-803,-730)),3,4,0⟩
/-- Rotation entry 1835 in the panel certificates modulo 73. -/
noncomputable def e73x1835 : Entry := ⟨((595,-230,890),(-470,835,530),(790,670,-355)),2,0,11⟩
/-- Rotation entry 1836 in the panel certificates modulo 73. -/
noncomputable def e73x1836 : Entry := ⟨((1010,-370,205),(-230,-35,1070),(355,1030,110)),2,0,36⟩
/-- Rotation entry 1837 in the panel certificates modulo 73. -/
noncomputable def e73x1837 : Entry := ⟨((110,-1030,355),(205,370,1010),(-1070,-35,230)),2,0,40⟩
/-- Rotation entry 1838 in the panel certificates modulo 73. -/
noncomputable def e73x1838 : Entry := ⟨((825,0,720),(432,876,-495),(576,-657,-660)),0,1,2⟩
/-- Rotation entry 1839 in the panel certificates modulo 73. -/
noncomputable def e73x1839 : Entry := ⟨((228,-1071,0),(0,0,-1095),(1071,228,0)),0,1,4⟩
/-- Rotation entry 1840 in the panel certificates modulo 73. -/
noncomputable def e73x1840 : Entry := ⟨((1080,15,-180),(153,504,960),(96,-972,495)),0,1,12⟩
/-- Rotation entry 1841 in the panel certificates modulo 73. -/
noncomputable def e73x1841 : Entry := ⟨((1065,-180,180),(252,636,-855),(-36,-873,-660)),0,1,14⟩
/-- Rotation entry 1842 in the panel certificates modulo 73. -/
noncomputable def e73x1842 : Entry := ⟨((783,-756,-120),(744,792,-135),(180,15,1080)),0,1,15⟩
/-- Rotation entry 1843 in the panel certificates modulo 73. -/
noncomputable def e73x1843 : Entry := ⟨((-657,-576,660),(0,825,720),(876,-432,495)),0,1,17⟩
/-- Rotation entry 1844 in the panel certificates modulo 73. -/
noncomputable def e73x1844 : Entry := ⟨((-663,-684,-540),(684,12,-855),(540,-855,420)),0,1,29⟩
/-- Rotation entry 1845 in the panel certificates modulo 73. -/
noncomputable def e73x1845 : Entry := ⟨((120,-540,945),(-432,849,540),(999,432,120)),0,1,38⟩
/-- Rotation entry 1846 in the panel certificates modulo 73. -/
noncomputable def e73x1846 : Entry := ⟨((231,-792,-720),(-792,369,-660),(720,660,-495)),0,1,52⟩
/-- Rotation entry 1847 in the panel certificates modulo 73. -/
noncomputable def e73x1847 : Entry := ⟨((-495,-660,720),(-432,-576,-825),(876,-657,0)),0,1,64⟩
/-- Rotation entry 1848 in the panel certificates modulo 73. -/
noncomputable def e73x1848 : Entry := ⟨((180,-660,855),(471,828,540),(972,-279,-420)),0,1,66⟩
/-- Rotation entry 1849 in the panel certificates modulo 73. -/
noncomputable def e73x1849 : Entry := ⟨((936,-177,-540),(135,1080,-120),(552,36,945)),0,1,74⟩
/-- Rotation entry 1850 in the panel certificates modulo 73. -/
noncomputable def e73x1850 : Entry := ⟨((660,-495,-720),(-792,-720,-231),(369,-660,792)),0,2,58⟩
/-- Rotation entry 1851 in the panel certificates modulo 73. -/
noncomputable def e73x1851 : Entry := ⟨((530,-685,670),(-590,370,845),(-755,-770,-190)),2,0,50⟩
/-- Rotation entry 1852 in the panel certificates modulo 73. -/
noncomputable def e73x1852 : Entry := ⟨((845,-190,670),(590,755,-530),(370,-770,-685)),2,0,71⟩
/-- Rotation entry 1853 in the panel certificates modulo 73. -/
noncomputable def e73x1853 : Entry := ⟨((972,-495,96),(504,960,-153),(15,-180,-1080)),0,2,7⟩
/-- Rotation entry 1854 in the panel certificates modulo 73. -/
noncomputable def e73x1854 : Entry := ⟨((-15,-1080,180),(-756,-120,-783),(792,-135,-744)),0,2,11⟩
/-- Rotation entry 1855 in the panel certificates modulo 73. -/
noncomputable def e73x1855 : Entry := ⟨((-252,-855,-636),(-36,660,-873),(1065,-180,-180)),0,2,13⟩
/-- Rotation entry 1856 in the panel certificates modulo 73. -/
noncomputable def e73x1856 : Entry := ⟨((972,-420,-279),(-471,-540,-828),(-180,-855,660)),0,2,48⟩
/-- Rotation entry 1857 in the panel certificates modulo 73. -/
noncomputable def e73x1857 : Entry := ⟨((657,0,876),(660,720,-495),(576,-825,-432)),0,2,55⟩
/-- Rotation entry 1858 in the panel certificates modulo 73. -/
noncomputable def e73x1858 : Entry := ⟨((360,-1008,-231),(-420,81,-1008),(-945,-420,360)),0,6,29⟩
/-- Rotation entry 1859 in the panel certificates modulo 73. -/
noncomputable def e73x1859 : Entry := ⟨((-120,-540,945),(135,936,552),(1080,-177,36)),0,6,31⟩
/-- Rotation entry 1860 in the panel certificates modulo 73. -/
noncomputable def e73x1860 : Entry := ⟨((180,-495,960),(1080,96,-153),(15,-972,-504)),0,6,60⟩
/-- Rotation entry 1861 in the panel certificates modulo 73. -/
noncomputable def e73x1861 : Entry := ⟨((120,-1080,-135),(-945,-36,-552),(-540,-177,936)),0,6,69⟩
/-- Rotation entry 1862 in the panel certificates modulo 73. -/
noncomputable def e73x1862 : Entry := ⟨((22,-1085,146),(-1030,-70,-365),(-371,130,1022)),2,2,4⟩
/-- Rotation entry 1863 in the panel certificates modulo 73. -/
noncomputable def e73x1863 : Entry := ⟨((-838,-685,166),(-250,530,925),(659,-670,562)),2,2,27⟩
/-- Rotation entry 1864 in the panel certificates modulo 73. -/
noncomputable def e73x1864 : Entry := ⟨((-22,-490,979),(-685,770,370),(854,605,322)),2,2,68⟩
/-- Rotation entry 1865 in the panel certificates modulo 73. -/
noncomputable def e73x1865 : Entry := ⟨((770,-370,685),(301,1030,218),(718,-35,-826)),2,2,72⟩
/-- Rotation entry 1866 in the panel certificates modulo 73. -/
noncomputable def e73x1866 : Entry := ⟨((-530,-685,670),(590,370,845),(755,-770,-190)),3,0,43⟩
/-- Rotation entry 1867 in the panel certificates modulo 73. -/
noncomputable def e73x1867 : Entry := ⟨((-845,-190,670),(-590,755,-530),(-370,-770,-685)),3,0,74⟩
/-- Rotation entry 1868 in the panel certificates modulo 73. -/
noncomputable def e73x1868 : Entry := ⟨((15,-1080,180),(756,-120,-783),(-792,-135,-744)),0,3,6⟩
/-- Rotation entry 1869 in the panel certificates modulo 73. -/
noncomputable def e73x1869 : Entry := ⟨((-972,-495,96),(-504,960,-153),(-15,-180,-1080)),0,3,10⟩
/-- Rotation entry 1870 in the panel certificates modulo 73. -/
noncomputable def e73x1870 : Entry := ⟨((252,-855,-636),(36,660,-873),(-1065,-180,-180)),0,3,16⟩
/-- Rotation entry 1871 in the panel certificates modulo 73. -/
noncomputable def e73x1871 : Entry := ⟨((-972,-420,-279),(471,-540,-828),(180,-855,660)),0,3,45⟩
/-- Rotation entry 1872 in the panel certificates modulo 73. -/
noncomputable def e73x1872 : Entry := ⟨((-660,-495,-720),(792,-720,-231),(-369,-660,792)),0,3,59⟩
/-- Rotation entry 1873 in the panel certificates modulo 73. -/
noncomputable def e73x1873 : Entry := ⟨((-657,0,876),(-660,720,-495),(-576,-825,-432)),0,3,62⟩
/-- Rotation entry 1874 in the panel certificates modulo 73. -/
noncomputable def e73x1874 : Entry := ⟨((-360,-1008,-231),(420,81,-1008),(945,-420,360)),0,6,24⟩
/-- Rotation entry 1875 in the panel certificates modulo 73. -/
noncomputable def e73x1875 : Entry := ⟨((120,-540,945),(-135,936,552),(-1080,-177,36)),0,6,38⟩
/-- Rotation entry 1876 in the panel certificates modulo 73. -/
noncomputable def e73x1876 : Entry := ⟨((-180,-495,960),(-1080,96,-153),(-15,-972,-504)),0,6,57⟩
/-- Rotation entry 1877 in the panel certificates modulo 73. -/
noncomputable def e73x1877 : Entry := ⟨((-120,-1080,-135),(945,-36,-552),(540,-177,936)),0,6,68⟩
/-- Rotation entry 1878 in the panel certificates modulo 73. -/
noncomputable def e73x1878 : Entry := ⟨((-22,-1085,146),(1030,-70,-365),(371,130,1022)),3,3,1⟩
/-- Rotation entry 1879 in the panel certificates modulo 73. -/
noncomputable def e73x1879 : Entry := ⟨((838,-685,166),(250,530,925),(-659,-670,562)),3,3,26⟩
/-- Rotation entry 1880 in the panel certificates modulo 73. -/
noncomputable def e73x1880 : Entry := ⟨((22,-490,979),(685,770,370),(-854,605,322)),3,3,69⟩
/-- Rotation entry 1881 in the panel certificates modulo 73. -/
noncomputable def e73x1881 : Entry := ⟨((-770,-370,685),(-301,1030,218),(-718,-35,-826)),3,3,73⟩
/-- Rotation entry 1882 in the panel certificates modulo 73. -/
noncomputable def e73x1882 : Entry := ⟨((365,-730,730),(1022,146,-365),(-146,-803,-730)),2,1,0⟩
/-- Rotation entry 1883 in the panel certificates modulo 73. -/
noncomputable def e73x1883 : Entry := ⟨((-595,-230,890),(470,835,530),(-790,670,-355)),3,0,6⟩
/-- Rotation entry 1884 in the panel certificates modulo 73. -/
noncomputable def e73x1884 : Entry := ⟨((-1010,-370,205),(230,-35,1070),(-355,1030,110)),3,0,33⟩
/-- Rotation entry 1885 in the panel certificates modulo 73. -/
noncomputable def e73x1885 : Entry := ⟨((-110,-1030,355),(-205,370,1010),(1070,-35,230)),3,0,41⟩
/-- Rotation entry 1886 in the panel certificates modulo 73. -/
noncomputable def e73x1886 : Entry := ⟨((540,-855,-420),(471,-180,972),(-828,-660,279)),0,3,31⟩
/-- Rotation entry 1887 in the panel certificates modulo 73. -/
noncomputable def e73x1887 : Entry := ⟨((-228,-1071,0),(0,0,-1095),(-1071,228,0)),0,4,1⟩
/-- Rotation entry 1888 in the panel certificates modulo 73. -/
noncomputable def e73x1888 : Entry := ⟨((657,-576,660),(0,825,720),(-876,-432,495)),0,4,17⟩
/-- Rotation entry 1889 in the panel certificates modulo 73. -/
noncomputable def e73x1889 : Entry := ⟨((663,-684,-540),(-684,12,-855),(-540,-855,420)),0,4,24⟩
/-- Rotation entry 1890 in the panel certificates modulo 73. -/
noncomputable def e73x1890 : Entry := ⟨((-180,-660,855),(-471,828,540),(-972,-279,-420)),0,4,63⟩
/-- Rotation entry 1891 in the panel certificates modulo 73. -/
noncomputable def e73x1891 : Entry := ⟨((360,420,945),(-945,540,120),(-420,-855,540)),0,0,37⟩
/-- Rotation entry 1892 in the panel certificates modulo 73. -/
noncomputable def e73x1892 : Entry := ⟨((540,855,420),(-120,540,-945),(-945,420,360)),0,0,38⟩
/-- Rotation entry 1893 in the panel certificates modulo 73. -/
noncomputable def e73x1893 : Entry := ⟨((540,945,120),(-855,420,540),(420,-360,945)),0,0,39⟩
/-- Rotation entry 1894 in the panel certificates modulo 73. -/
noncomputable def e73x1894 : Entry := ⟨((-355,890,530),(-670,230,-835),(790,595,-470)),1,0,19⟩
/-- Rotation entry 1895 in the panel certificates modulo 73. -/
noncomputable def e73x1895 : Entry := ⟨((1030,205,310),(365,-730,-730),(70,790,-755)),1,0,20⟩
/-- Rotation entry 1896 in the panel certificates modulo 73. -/
noncomputable def e73x1896 : Entry := ⟨((-370,845,590),(-770,190,-755),(-685,-670,530)),1,0,45⟩
/-- Rotation entry 1897 in the panel certificates modulo 73. -/
noncomputable def e73x1897 : Entry := ⟨((845,590,-370),(670,-530,685),(-190,755,770)),1,0,57⟩
/-- Rotation entry 1898 in the panel certificates modulo 73. -/
noncomputable def e73x1898 : Entry := ⟨((205,1010,370),(110,355,-1030),(1070,-230,35)),3,0,20⟩
/-- Rotation entry 1899 in the panel certificates modulo 73. -/
noncomputable def e73x1899 : Entry := ⟨((-355,-230,1010),(-1030,-35,-370),(-110,1070,205)),3,0,45⟩
/-- Rotation entry 1900 in the panel certificates modulo 73. -/
noncomputable def e73x1900 : Entry := ⟨((275,1030,-250),(-950,125,-530),(-470,350,925)),3,0,57⟩
/-- Rotation entry 1901 in the panel certificates modulo 73. -/
noncomputable def e73x1901 : Entry := ⟨((849,-432,540),(-432,-999,-120),(540,-120,-945)),0,4,19⟩
/-- Rotation entry 1902 in the panel certificates modulo 73. -/
noncomputable def e73x1902 : Entry := ⟨((120,1080,-135),(-540,177,936),(945,-36,552)),0,5,72⟩
/-- Rotation entry 1903 in the panel certificates modulo 73. -/
noncomputable def e73x1903 : Entry := ⟨((960,-153,504),(-180,-1080,15),(495,-96,-972)),0,6,13⟩
/-- Rotation entry 1904 in the panel certificates modulo 73. -/
noncomputable def e73x1904 : Entry := ⟨((945,420,-360),(-360,1008,231),(420,-81,1008)),0,6,29⟩
/-- Rotation entry 1905 in the panel certificates modulo 73. -/
noncomputable def e73x1905 : Entry := ⟨((792,369,660),(231,792,-720),(-720,660,495)),0,4,47⟩
/-- Rotation entry 1906 in the panel certificates modulo 73. -/
noncomputable def e73x1906 : Entry := ⟨((180,744,783),(15,792,-756),(-1080,135,120)),0,6,72⟩
/-- Rotation entry 1907 in the panel certificates modulo 73. -/
noncomputable def e73x1907 : Entry := ⟨((370,-770,685),(845,-190,-670),(590,755,530)),1,0,70⟩
/-- Rotation entry 1908 in the panel certificates modulo 73. -/
noncomputable def e73x1908 : Entry := ⟨((-972,504,15),(495,960,-180),(96,153,1080)),0,1,54⟩
/-- Rotation entry 1909 in the panel certificates modulo 73. -/
noncomputable def e73x1909 : Entry := ⟨((540,828,471),(420,279,-972),(855,-660,180)),0,6,55⟩
/-- Rotation entry 1910 in the panel certificates modulo 73. -/
noncomputable def e73x1910 : Entry := ⟨((818,674,275),(499,-218,-950),(530,-835,470)),1,1,14⟩
/-- Rotation entry 1911 in the panel certificates modulo 73. -/
noncomputable def e73x1911 : Entry := ⟨((-370,-770,685),(-845,-190,-670),(-590,755,530)),4,0,67⟩
/-- Rotation entry 1912 in the panel certificates modulo 73. -/
noncomputable def e73x1912 : Entry := ⟨((972,504,15),(-495,960,-180),(-96,153,1080)),0,4,51⟩
/-- Rotation entry 1913 in the panel certificates modulo 73. -/
noncomputable def e73x1913 : Entry := ⟨((-540,828,471),(-420,279,-972),(-855,-660,180)),0,6,62⟩
/-- Rotation entry 1914 in the panel certificates modulo 73. -/
noncomputable def e73x1914 : Entry := ⟨((-818,674,275),(-499,-218,-950),(-530,-835,470)),4,4,15⟩
/-- Rotation entry 1915 in the panel certificates modulo 73. -/
noncomputable def e73x1915 : Entry := ⟨((-230,355,1010),(-35,1030,-370),(-1070,-110,-205)),2,0,61⟩
/-- Rotation entry 1916 in the panel certificates modulo 73. -/
noncomputable def e73x1916 : Entry := ⟨((-792,369,660),(-231,792,-720),(720,660,495)),0,1,46⟩
/-- Rotation entry 1917 in the panel certificates modulo 73. -/
noncomputable def e73x1917 : Entry := ⟨((-540,855,420),(120,540,-945),(945,420,360)),0,0,31⟩
/-- Rotation entry 1918 in the panel certificates modulo 73. -/
noncomputable def e73x1918 : Entry := ⟨((-540,945,120),(855,420,540),(-420,-360,945)),0,0,42⟩
/-- Rotation entry 1919 in the panel certificates modulo 73. -/
noncomputable def e73x1919 : Entry := ⟨((-205,1010,370),(-110,355,-1030),(-1070,-230,35)),2,0,21⟩
/-- Rotation entry 1920 in the panel certificates modulo 73. -/
noncomputable def e73x1920 : Entry := ⟨((355,-230,1010),(1030,-35,-370),(110,1070,205)),2,0,48⟩
/-- Rotation entry 1921 in the panel certificates modulo 73. -/
noncomputable def e73x1921 : Entry := ⟨((-275,1030,-250),(950,125,-530),(470,350,925)),2,0,60⟩
/-- Rotation entry 1922 in the panel certificates modulo 73. -/
noncomputable def e73x1922 : Entry := ⟨((-1030,205,310),(-365,-730,-730),(-70,790,-755)),4,0,21⟩
/-- Rotation entry 1923 in the panel certificates modulo 73. -/
noncomputable def e73x1923 : Entry := ⟨((355,890,530),(670,230,-835),(-790,595,-470)),4,0,22⟩
/-- Rotation entry 1924 in the panel certificates modulo 73. -/
noncomputable def e73x1924 : Entry := ⟨((370,845,590),(770,190,-755),(685,-670,530)),4,0,48⟩
/-- Rotation entry 1925 in the panel certificates modulo 73. -/
noncomputable def e73x1925 : Entry := ⟨((-845,590,-370),(-670,-530,685),(190,755,770)),4,0,60⟩
/-- Rotation entry 1926 in the panel certificates modulo 73. -/
noncomputable def e73x1926 : Entry := ⟨((-849,-432,540),(432,-999,-120),(-540,-120,-945)),0,1,22⟩
/-- Rotation entry 1927 in the panel certificates modulo 73. -/
noncomputable def e73x1927 : Entry := ⟨((-120,1080,-135),(540,177,936),(-945,-36,552)),0,5,73⟩
/-- Rotation entry 1928 in the panel certificates modulo 73. -/
noncomputable def e73x1928 : Entry := ⟨((-960,-153,504),(180,-1080,15),(-495,-96,-972)),0,6,16⟩
/-- Rotation entry 1929 in the panel certificates modulo 73. -/
noncomputable def e73x1929 : Entry := ⟨((-945,420,-360),(360,1008,231),(-420,-81,1008)),0,6,24⟩
/-- Rotation entry 1930 in the panel certificates modulo 73. -/
noncomputable def e73x1930 : Entry := ⟨((-365,730,-730),(-1022,-365,146),(146,-730,-803)),2,3,0⟩
/-- Rotation entry 1931 in the panel certificates modulo 73. -/
noncomputable def e73x1931 : Entry := ⟨((595,890,-230),(-470,530,835),(790,-355,670)),3,0,8⟩
/-- Rotation entry 1932 in the panel certificates modulo 73. -/
noncomputable def e73x1932 : Entry := ⟨((1010,205,-370),(-230,1070,-35),(355,110,1030)),3,0,23⟩
/-- Rotation entry 1933 in the panel certificates modulo 73. -/
noncomputable def e73x1933 : Entry := ⟨((-540,-420,-855),(-471,972,-180),(828,279,-660)),0,1,25⟩
/-- Rotation entry 1934 in the panel certificates modulo 73. -/
noncomputable def e73x1934 : Entry := ⟨((660,-720,-495),(-792,-231,-720),(369,792,-660)),0,1,60⟩
/-- Rotation entry 1935 in the panel certificates modulo 73. -/
noncomputable def e73x1935 : Entry := ⟨((228,0,-1071),(0,-1095,0),(1071,0,228)),0,2,3⟩
/-- Rotation entry 1936 in the panel certificates modulo 73. -/
noncomputable def e73x1936 : Entry := ⟨((-657,660,-576),(0,720,825),(876,495,-432)),0,2,18⟩
/-- Rotation entry 1937 in the panel certificates modulo 73. -/
noncomputable def e73x1937 : Entry := ⟨((-663,-540,-684),(684,-855,12),(540,420,-855)),0,2,35⟩
/-- Rotation entry 1938 in the panel certificates modulo 73. -/
noncomputable def e73x1938 : Entry := ⟨((180,855,-660),(471,540,828),(972,-420,-279)),0,2,48⟩
/-- Rotation entry 1939 in the panel certificates modulo 73. -/
noncomputable def e73x1939 : Entry := ⟨((530,670,-685),(-590,845,370),(-755,-190,-770)),3,0,53⟩
/-- Rotation entry 1940 in the panel certificates modulo 73. -/
noncomputable def e73x1940 : Entry := ⟨((845,670,-190),(590,-530,755),(370,-685,-770)),3,0,68⟩
/-- Rotation entry 1941 in the panel certificates modulo 73. -/
noncomputable def e73x1941 : Entry := ⟨((-504,153,-960),(15,-1080,-180),(972,96,-495)),0,1,5⟩
/-- Rotation entry 1942 in the panel certificates modulo 73. -/
noncomputable def e73x1942 : Entry := ⟨((-15,180,-1080),(-756,-783,-120),(792,-744,-135)),0,1,8⟩
/-- Rotation entry 1943 in the panel certificates modulo 73. -/
noncomputable def e73x1943 : Entry := ⟨((36,873,-660),(-1065,180,180),(252,636,855)),0,1,13⟩
/-- Rotation entry 1944 in the panel certificates modulo 73. -/
noncomputable def e73x1944 : Entry := ⟨((-792,-231,-720),(660,-720,-495),(369,792,-660)),0,1,60⟩
/-- Rotation entry 1945 in the panel certificates modulo 73. -/
noncomputable def e73x1945 : Entry := ⟨((657,876,0),(660,-495,720),(576,-432,-825)),0,1,61⟩
/-- Rotation entry 1946 in the panel certificates modulo 73. -/
noncomputable def e73x1946 : Entry := ⟨((972,-279,-420),(-471,-828,-540),(-180,660,-855)),0,1,66⟩
/-- Rotation entry 1947 in the panel certificates modulo 73. -/
noncomputable def e73x1947 : Entry := ⟨((-120,945,-540),(135,552,936),(1080,36,-177)),0,5,28⟩
/-- Rotation entry 1948 in the panel certificates modulo 73. -/
noncomputable def e73x1948 : Entry := ⟨((360,-231,-1008),(-420,-1008,81),(-945,360,-420)),0,5,35⟩
/-- Rotation entry 1949 in the panel certificates modulo 73. -/
noncomputable def e73x1949 : Entry := ⟨((180,960,-495),(1080,-153,96),(15,-504,-972)),0,5,58⟩
/-- Rotation entry 1950 in the panel certificates modulo 73. -/
noncomputable def e73x1950 : Entry := ⟨((22,146,-1085),(-1030,-365,-70),(-371,1022,130)),3,1,3⟩
/-- Rotation entry 1951 in the panel certificates modulo 73. -/
noncomputable def e73x1951 : Entry := ⟨((-838,166,-685),(-250,925,530),(659,562,-670)),3,1,37⟩
/-- Rotation entry 1952 in the panel certificates modulo 73. -/
noncomputable def e73x1952 : Entry := ⟨((770,685,-370),(301,218,1030),(718,-826,-35)),3,1,67⟩
/-- Rotation entry 1953 in the panel certificates modulo 73. -/
noncomputable def e73x1953 : Entry := ⟨((-22,979,-490),(-685,370,770),(854,322,605)),3,1,71⟩
/-- Rotation entry 1954 in the panel certificates modulo 73. -/
noncomputable def e73x1954 : Entry := ⟨((-530,670,-685),(590,845,370),(755,-190,-770)),2,0,52⟩
/-- Rotation entry 1955 in the panel certificates modulo 73. -/
noncomputable def e73x1955 : Entry := ⟨((-845,670,-190),(-590,-530,755),(-370,-685,-770)),2,0,69⟩
/-- Rotation entry 1956 in the panel certificates modulo 73. -/
noncomputable def e73x1956 : Entry := ⟨((15,180,-1080),(756,-783,-120),(-792,-744,-135)),0,4,9⟩
/-- Rotation entry 1957 in the panel certificates modulo 73. -/
noncomputable def e73x1957 : Entry := ⟨((504,153,-960),(-15,-1080,-180),(-972,96,-495)),0,4,12⟩
/-- Rotation entry 1958 in the panel certificates modulo 73. -/
noncomputable def e73x1958 : Entry := ⟨((-36,873,-660),(1065,180,180),(-252,636,855)),0,4,16⟩
/-- Rotation entry 1959 in the panel certificates modulo 73. -/
noncomputable def e73x1959 : Entry := ⟨((-657,876,0),(-660,-495,720),(-576,-432,-825)),0,4,56⟩
/-- Rotation entry 1960 in the panel certificates modulo 73. -/
noncomputable def e73x1960 : Entry := ⟨((792,-231,-720),(-660,-720,-495),(-369,792,-660)),0,4,57⟩
/-- Rotation entry 1961 in the panel certificates modulo 73. -/
noncomputable def e73x1961 : Entry := ⟨((-972,-279,-420),(471,-828,-540),(180,660,-855)),0,4,63⟩
/-- Rotation entry 1962 in the panel certificates modulo 73. -/
noncomputable def e73x1962 : Entry := ⟨((120,945,-540),(-135,552,936),(-1080,36,-177)),0,5,25⟩
/-- Rotation entry 1963 in the panel certificates modulo 73. -/
noncomputable def e73x1963 : Entry := ⟨((-360,-231,-1008),(420,-1008,81),(945,360,-420)),0,5,34⟩
/-- Rotation entry 1964 in the panel certificates modulo 73. -/
noncomputable def e73x1964 : Entry := ⟨((-180,960,-495),(-1080,-153,96),(-15,-504,-972)),0,5,59⟩
/-- Rotation entry 1965 in the panel certificates modulo 73. -/
noncomputable def e73x1965 : Entry := ⟨((-22,146,-1085),(1030,-365,-70),(371,1022,130)),2,4,2⟩
/-- Rotation entry 1966 in the panel certificates modulo 73. -/
noncomputable def e73x1966 : Entry := ⟨((838,166,-685),(250,925,530),(-659,562,-670)),2,4,32⟩
/-- Rotation entry 1967 in the panel certificates modulo 73. -/
noncomputable def e73x1967 : Entry := ⟨((-770,685,-370),(-301,218,1030),(-718,-826,-35)),2,4,70⟩
/-- Rotation entry 1968 in the panel certificates modulo 73. -/
noncomputable def e73x1968 : Entry := ⟨((22,979,-490),(685,370,770),(-854,322,605)),2,4,74⟩
/-- Rotation entry 1969 in the panel certificates modulo 73. -/
noncomputable def e73x1969 : Entry := ⟨((365,730,-730),(1022,-365,146),(-146,-730,-803)),3,2,0⟩
/-- Rotation entry 1970 in the panel certificates modulo 73. -/
noncomputable def e73x1970 : Entry := ⟨((-595,890,-230),(470,530,835),(-790,-355,670)),2,0,9⟩
/-- Rotation entry 1971 in the panel certificates modulo 73. -/
noncomputable def e73x1971 : Entry := ⟨((-1010,205,-370),(230,1070,-35),(-355,110,1030)),2,0,30⟩
/-- Rotation entry 1972 in the panel certificates modulo 73. -/
noncomputable def e73x1972 : Entry := ⟨((-228,0,-1071),(0,-1095,0),(-1071,0,228)),0,3,2⟩
/-- Rotation entry 1973 in the panel certificates modulo 73. -/
noncomputable def e73x1973 : Entry := ⟨((-825,720,0),(-432,-495,876),(-576,-660,-657)),0,3,4⟩
/-- Rotation entry 1974 in the panel certificates modulo 73. -/
noncomputable def e73x1974 : Entry := ⟨((-1080,-180,15),(-153,960,504),(-96,495,-972)),0,3,7⟩
/-- Rotation entry 1975 in the panel certificates modulo 73. -/
noncomputable def e73x1975 : Entry := ⟨((-1065,180,-180),(-252,-855,636),(36,-660,-873)),0,3,14⟩
/-- Rotation entry 1976 in the panel certificates modulo 73. -/
noncomputable def e73x1976 : Entry := ⟨((-783,-120,-756),(-744,-135,792),(-180,1080,15)),0,3,15⟩
/-- Rotation entry 1977 in the panel certificates modulo 73. -/
noncomputable def e73x1977 : Entry := ⟨((657,660,-576),(0,720,825),(-876,495,-432)),0,3,18⟩
/-- Rotation entry 1978 in the panel certificates modulo 73. -/
noncomputable def e73x1978 : Entry := ⟨((-120,945,-540),(432,540,849),(-999,120,432)),0,3,28⟩
/-- Rotation entry 1979 in the panel certificates modulo 73. -/
noncomputable def e73x1979 : Entry := ⟨((663,-540,-684),(-684,-855,12),(-540,420,-855)),0,3,34⟩
/-- Rotation entry 1980 in the panel certificates modulo 73. -/
noncomputable def e73x1980 : Entry := ⟨((495,720,-660),(432,-825,-576),(-876,0,-657)),0,3,44⟩
/-- Rotation entry 1981 in the panel certificates modulo 73. -/
noncomputable def e73x1981 : Entry := ⟨((-180,855,-660),(-471,540,828),(-972,-420,-279)),0,3,45⟩
/-- Rotation entry 1982 in the panel certificates modulo 73. -/
noncomputable def e73x1982 : Entry := ⟨((-936,-540,-177),(-135,-120,1080),(-552,945,36)),0,3,68⟩
/-- Rotation entry 1983 in the panel certificates modulo 73. -/
noncomputable def e73x1983 : Entry := ⟨((-660,-720,-495),(792,-231,-720),(-369,792,-660)),0,4,57⟩
/-- Rotation entry 1984 in the panel certificates modulo 73. -/
noncomputable def e73x1984 : Entry := ⟨((1095,0,0),(0,0,-1095),(0,-1095,0)),0,0,0⟩
/-- Rotation entry 1985 in the panel certificates modulo 73. -/
noncomputable def e73x1985 : Entry := ⟨((730,730,-365),(365,-730,-730),(730,-365,730)),1,0,0⟩
/-- Rotation entry 1986 in the panel certificates modulo 73. -/
noncomputable def e73x1986 : Entry := ⟨((365,-730,730),(-730,365,730),(730,730,365)),2,0,0⟩
/-- Rotation entry 1987 in the panel certificates modulo 73. -/
noncomputable def e73x1987 : Entry := ⟨((876,-657,0),(0,0,1095),(-657,-876,0)),0,1,0⟩
/-- Rotation entry 1988 in the panel certificates modulo 73. -/
noncomputable def e73x1988 : Entry := ⟨((657,0,876),(0,1095,0),(876,0,-657)),0,2,0⟩
/-- Rotation entry 1989 in the panel certificates modulo 73. -/
noncomputable def e73x1989 : Entry := ⟨((876,0,657),(-657,0,876),(0,-1095,0)),0,3,0⟩
/-- Rotation entry 1990 in the panel certificates modulo 73. -/
noncomputable def e73x1990 : Entry := ⟨((657,-876,0),(-876,-657,0),(0,0,1095)),0,4,0⟩
/-- Rotation entry 1991 in the panel certificates modulo 73. -/
noncomputable def e73x1991 : Entry := ⟨((0,-657,-876),(0,876,-657),(1095,0,0)),0,5,0⟩
/-- Rotation entry 1992 in the panel certificates modulo 73. -/
noncomputable def e73x1992 : Entry := ⟨((730,-730,365),(-365,146,1022),(730,803,146)),4,6,0⟩
/-- Rotation entry 1993 in the panel certificates modulo 73. -/
noncomputable def e73x1993 : Entry := ⟨((825,0,720),(-720,0,825),(0,1095,0)),0,0,2⟩
/-- Rotation entry 1994 in the panel certificates modulo 73. -/
noncomputable def e73x1994 : Entry := ⟨((720,0,825),(0,-1095,0),(825,0,-720)),0,0,3⟩
/-- Rotation entry 1995 in the panel certificates modulo 73. -/
noncomputable def e73x1995 : Entry := ⟨((720,825,0),(-825,720,0),(0,0,1095)),0,0,4⟩
/-- Rotation entry 1996 in the panel certificates modulo 73. -/
noncomputable def e73x1996 : Entry := ⟨((15,-1080,-180),(180,180,-1065),(1080,-15,180)),0,0,5⟩
/-- Rotation entry 1997 in the panel certificates modulo 73. -/
noncomputable def e73x1997 : Entry := ⟨((1080,-15,-180),(180,180,1065),(-15,1080,-180)),0,0,6⟩
/-- Rotation entry 1998 in the panel certificates modulo 73. -/
noncomputable def e73x1998 : Entry := ⟨((180,1065,-180),(15,180,1080),(1080,-180,15)),0,0,10⟩
/-- Rotation entry 1999 in the panel certificates modulo 73. -/
noncomputable def e73x1999 : Entry := ⟨((-15,-1080,180),(-180,180,1065),(1080,15,180)),0,0,11⟩
/-- Rotation entry 2000 in the panel certificates modulo 73. -/
noncomputable def e73x2000 : Entry := ⟨((1080,15,-180),(180,-180,1065),(15,1080,180)),0,0,12⟩
/-- Rotation entry 2001 in the panel certificates modulo 73. -/
noncomputable def e73x2001 : Entry := ⟨((1065,-180,-180),(-180,-1080,15),(-180,15,-1080)),0,0,13⟩
/-- Rotation entry 2002 in the panel certificates modulo 73. -/
noncomputable def e73x2002 : Entry := ⟨((180,15,1080),(180,-1080,-15),(1065,180,-180)),0,0,15⟩
/-- Rotation entry 2003 in the panel certificates modulo 73. -/
noncomputable def e73x2003 : Entry := ⟨((1095,0,0),(0,825,720),(0,720,-825)),0,0,17⟩
/-- Rotation entry 2004 in the panel certificates modulo 73. -/
noncomputable def e73x2004 : Entry := ⟨((1095,0,0),(0,-825,720),(0,720,825)),0,0,18⟩
/-- Rotation entry 2005 in the panel certificates modulo 73. -/
noncomputable def e73x2005 : Entry := ⟨((855,540,420),(-420,945,-360),(540,-120,-945)),0,0,19⟩
/-- Rotation entry 2006 in the panel certificates modulo 73. -/
noncomputable def e73x2006 : Entry := ⟨((420,360,945),(-540,945,-120),(855,420,-540)),0,0,20⟩
/-- Rotation entry 2007 in the panel certificates modulo 73. -/
noncomputable def e73x2007 : Entry := ⟨((540,945,-120),(420,-360,-945),(855,-420,540)),0,0,21⟩
/-- Rotation entry 2008 in the panel certificates modulo 73. -/
noncomputable def e73x2008 : Entry := ⟨((945,-540,120),(-420,-855,-540),(360,420,-945)),0,0,23⟩
/-- Rotation entry 2009 in the panel certificates modulo 73. -/
noncomputable def e73x2009 : Entry := ⟨((945,-420,360),(-120,540,945),(-540,-855,420)),0,0,24⟩
/-- Rotation entry 2010 in the panel certificates modulo 73. -/
noncomputable def e73x2010 : Entry := ⟨((945,-360,-420),(-540,-420,-855),(120,945,-540)),0,0,25⟩
/-- Rotation entry 2011 in the panel certificates modulo 73. -/
noncomputable def e73x2011 : Entry := ⟨((420,540,-855),(-945,-120,-540),(360,-945,-420)),0,0,26⟩
/-- Rotation entry 2012 in the panel certificates modulo 73. -/
noncomputable def e73x2012 : Entry := ⟨((360,945,420),(-420,540,-855),(945,-120,-540)),0,0,27⟩
/-- Rotation entry 2013 in the panel certificates modulo 73. -/
noncomputable def e73x2013 : Entry := ⟨((540,-420,-855),(-120,945,-540),(945,360,420)),0,0,28⟩
/-- Rotation entry 2014 in the panel certificates modulo 73. -/
noncomputable def e73x2014 : Entry := ⟨((420,-855,-540),(360,-420,945),(945,540,-120)),0,0,30⟩
/-- Rotation entry 2015 in the panel certificates modulo 73. -/
noncomputable def e73x2015 : Entry := ⟨((945,-120,540),(-420,540,855),(-360,-945,420)),0,0,33⟩
/-- Rotation entry 2016 in the panel certificates modulo 73. -/
noncomputable def e73x2016 : Entry := ⟨((540,-420,855),(120,-945,-540),(945,360,-420)),0,0,34⟩
/-- Rotation entry 2017 in the panel certificates modulo 73. -/
noncomputable def e73x2017 : Entry := ⟨((540,420,-855),(-945,360,-420),(-120,-945,-540)),0,0,35⟩
/-- Rotation entry 2018 in the panel certificates modulo 73. -/
noncomputable def e73x2018 : Entry := ⟨((945,-540,-120),(-360,-420,-945),(420,855,-540)),0,0,37⟩
/-- Rotation entry 2019 in the panel certificates modulo 73. -/
noncomputable def e73x2019 : Entry := ⟨((945,-420,-360),(-540,-855,-420),(-120,540,-945)),0,0,38⟩
/-- Rotation entry 2020 in the panel certificates modulo 73. -/
noncomputable def e73x2020 : Entry := ⟨((855,-540,420),(-420,-945,-360),(-540,-120,945)),0,0,40⟩
/-- Rotation entry 2021 in the panel certificates modulo 73. -/
noncomputable def e73x2021 : Entry := ⟨((420,-945,-360),(540,-120,945),(855,540,-420)),0,0,41⟩
/-- Rotation entry 2022 in the panel certificates modulo 73. -/
noncomputable def e73x2022 : Entry := ⟨((660,-180,-855),(-495,-960,-180),(720,-495,660)),0,0,43⟩
/-- Rotation entry 2023 in the panel certificates modulo 73. -/
noncomputable def e73x2023 : Entry := ⟨((660,-855,180),(-495,-180,960),(-720,-660,-495)),0,0,46⟩
/-- Rotation entry 2024 in the panel certificates modulo 73. -/
noncomputable def e73x2024 : Entry := ⟨((495,-180,960),(660,855,-180),(720,-660,-495)),0,0,47⟩
/-- Rotation entry 2025 in the panel certificates modulo 73. -/
noncomputable def e73x2025 : Entry := ⟨((495,-660,-720),(-180,-855,660),(960,180,495)),0,0,48⟩
/-- Rotation entry 2026 in the panel certificates modulo 73. -/
noncomputable def e73x2026 : Entry := ⟨((960,495,-180),(-180,660,855),(495,-720,660)),0,0,49⟩
/-- Rotation entry 2027 in the panel certificates modulo 73. -/
noncomputable def e73x2027 : Entry := ⟨((495,-960,-180),(-660,-180,-855),(-720,-495,660)),0,0,50⟩
/-- Rotation entry 2028 in the panel certificates modulo 73. -/
noncomputable def e73x2028 : Entry := ⟨((495,-960,180),(720,495,660),(660,180,-855)),0,0,51⟩
/-- Rotation entry 2029 in the panel certificates modulo 73. -/
noncomputable def e73x2029 : Entry := ⟨((495,180,960),(-720,-660,495),(660,-855,-180)),0,0,52⟩
/-- Rotation entry 2030 in the panel certificates modulo 73. -/
noncomputable def e73x2030 : Entry := ⟨((720,-495,-660),(-495,-960,180),(660,-180,855)),0,0,54⟩
/-- Rotation entry 2031 in the panel certificates modulo 73. -/
noncomputable def e73x2031 : Entry := ⟨((660,495,-720),(-180,960,495),(855,-180,660)),0,0,56⟩
/-- Rotation entry 2032 in the panel certificates modulo 73. -/
noncomputable def e73x2032 : Entry := ⟨((855,-660,-180),(-660,-720,-495),(-180,-495,960)),0,0,57⟩
/-- Rotation entry 2033 in the panel certificates modulo 73. -/
noncomputable def e73x2033 : Entry := ⟨((855,180,660),(180,960,-495),(660,-495,-720)),0,0,58⟩
/-- Rotation entry 2034 in the panel certificates modulo 73. -/
noncomputable def e73x2034 : Entry := ⟨((855,180,-660),(180,960,495),(-660,495,-720)),0,0,61⟩
/-- Rotation entry 2035 in the panel certificates modulo 73. -/
noncomputable def e73x2035 : Entry := ⟨((660,-720,495),(180,-495,-960),(855,660,-180)),0,0,62⟩
/-- Rotation entry 2036 in the panel certificates modulo 73. -/
noncomputable def e73x2036 : Entry := ⟨((495,720,660),(180,660,-855),(960,-495,-180)),0,0,63⟩
/-- Rotation entry 2037 in the panel certificates modulo 73. -/
noncomputable def e73x2037 : Entry := ⟨((960,-180,495),(-495,-660,720),(180,-855,-660)),0,0,64⟩
/-- Rotation entry 2038 in the panel certificates modulo 73. -/
noncomputable def e73x2038 : Entry := ⟨((495,-720,-660),(-960,-495,-180),(180,-660,855)),0,0,66⟩
/-- Rotation entry 2039 in the panel certificates modulo 73. -/
noncomputable def e73x2039 : Entry := ⟨((120,-135,1080),(135,1080,120),(1080,-120,-135)),0,0,67⟩
/-- Rotation entry 2040 in the panel certificates modulo 73. -/
noncomputable def e73x2040 : Entry := ⟨((1080,120,135),(-120,-135,1080),(135,-1080,-120)),0,0,70⟩
/-- Rotation entry 2041 in the panel certificates modulo 73. -/
noncomputable def e73x2041 : Entry := ⟨((135,-1080,120),(-120,-135,-1080),(1080,120,-135)),0,0,71⟩
/-- Rotation entry 2042 in the panel certificates modulo 73. -/
noncomputable def e73x2042 : Entry := ⟨((-135,-120,-1080),(120,1080,-135),(1080,-135,-120)),0,0,72⟩
/-- Rotation entry 2043 in the panel certificates modulo 73. -/
noncomputable def e73x2043 : Entry := ⟨((135,-120,-1080),(120,-1080,135),(1080,135,120)),0,0,73⟩
/-- Rotation entry 2044 in the panel certificates modulo 73. -/
noncomputable def e73x2044 : Entry := ⟨((205,-790,730),(310,755,730),(1030,-70,-365)),3,0,1⟩
/-- Rotation entry 2045 in the panel certificates modulo 73. -/
noncomputable def e73x2045 : Entry := ⟨((845,-650,-250),(250,650,-845),(-650,-595,-650)),3,0,7⟩
/-- Rotation entry 2046 in the panel certificates modulo 73. -/
noncomputable def e73x2046 : Entry := ⟨((595,890,-230),(-790,355,-670),(470,-530,-835)),3,0,8⟩
/-- Rotation entry 2047 in the panel certificates modulo 73. -/
noncomputable def e73x2047 : Entry := ⟨((770,115,770),(-490,-770,605),(605,-770,-490)),3,0,9⟩
/-- Rotation entry 2048 in the panel certificates modulo 73. -/
noncomputable def e73x2048 : Entry := ⟨((595,650,-650),(-650,845,250),(650,250,845)),3,0,14⟩
/-- Rotation entry 2049 in the panel certificates modulo 73. -/
noncomputable def e73x2049 : Entry := ⟨((925,530,250),(-470,950,-275),(-350,125,1030)),3,0,22⟩
/-- Rotation entry 2050 in the panel certificates modulo 73. -/
noncomputable def e73x2050 : Entry := ⟨((595,-790,-470),(-890,-355,-530),(-230,-670,835)),3,0,29⟩
/-- Rotation entry 2051 in the panel certificates modulo 73. -/
noncomputable def e73x2051 : Entry := ⟨((530,355,890),(-470,-790,595),(835,-670,-230)),3,0,32⟩
/-- Rotation entry 2052 in the panel certificates modulo 73. -/
noncomputable def e73x2052 : Entry := ⟨((790,755,70),(205,-310,1030),(730,-730,-365)),3,0,36⟩
/-- Rotation entry 2053 in the panel certificates modulo 73. -/
noncomputable def e73x2053 : Entry := ⟨((925,-250,-530),(-350,-1030,-125),(-470,275,-950)),3,0,42⟩
/-- Rotation entry 2054 in the panel certificates modulo 73. -/
noncomputable def e73x2054 : Entry := ⟨((595,-130,910),(-910,70,605),(-130,-1085,-70)),3,0,44⟩
/-- Rotation entry 2055 in the panel certificates modulo 73. -/
noncomputable def e73x2055 : Entry := ⟨((590,-845,-370),(530,670,-685),(755,190,770)),3,0,53⟩
/-- Rotation entry 2056 in the panel certificates modulo 73. -/
noncomputable def e73x2056 : Entry := ⟨((1070,205,110),(-230,1010,355),(35,370,-1030)),3,0,55⟩
/-- Rotation entry 2057 in the panel certificates modulo 73. -/
noncomputable def e73x2057 : Entry := ⟨((605,70,-910),(-910,130,-595),(-70,-1085,-130)),3,0,60⟩
/-- Rotation entry 2058 in the panel certificates modulo 73. -/
noncomputable def e73x2058 : Entry := ⟨((770,190,755),(-685,670,530),(-370,-845,590)),3,0,65⟩
/-- Rotation entry 2059 in the panel certificates modulo 73. -/
noncomputable def e73x2059 : Entry := ⟨((685,770,370),(-530,755,-590),(670,-190,-845)),3,0,69⟩
/-- Rotation entry 2060 in the panel certificates modulo 73. -/
noncomputable def e73x2060 : Entry := ⟨((590,-755,530),(-845,-190,670),(-370,-770,-685)),3,0,74⟩
/-- Rotation entry 2061 in the panel certificates modulo 73. -/
noncomputable def e73x2061 : Entry := ⟨((495,96,972),(180,-1080,15),(960,153,-504)),0,6,16⟩
/-- Rotation entry 2062 in the panel certificates modulo 73. -/
noncomputable def e73x2062 : Entry := ⟨((-135,-936,-552),(-120,-540,945),(1080,-177,36)),0,6,31⟩
/-- Rotation entry 2063 in the panel certificates modulo 73. -/
noncomputable def e73x2063 : Entry := ⟨((495,660,720),(-720,792,-231),(660,369,-792)),0,6,45⟩
/-- Rotation entry 2064 in the panel certificates modulo 73. -/
noncomputable def e73x2064 : Entry := ⟨((945,-36,-552),(-540,177,-936),(-120,-1080,-135)),0,6,68⟩
/-- Rotation entry 2065 in the panel certificates modulo 73. -/
noncomputable def e73x2065 : Entry := ⟨((365,-1022,146),(-1030,-371,-22),(70,-130,-1085)),3,6,59⟩
/-- Rotation entry 2066 in the panel certificates modulo 73. -/
noncomputable def e73x2066 : Entry := ⟨((0,-1095,0),(-1095,0,0),(0,0,-1095)),0,0,0⟩
/-- Rotation entry 2067 in the panel certificates modulo 73. -/
noncomputable def e73x2067 : Entry := ⟨((730,730,-365),(-365,730,730),(730,-365,730)),1,0,0⟩
/-- Rotation entry 2068 in the panel certificates modulo 73. -/
noncomputable def e73x2068 : Entry := ⟨((1065,-180,180),(-180,-1080,-15),(180,-15,-1080)),0,0,14⟩
/-- Rotation entry 2069 in the panel certificates modulo 73. -/
noncomputable def e73x2069 : Entry := ⟨((180,15,-1080),(-1065,-180,-180),(180,-1080,15)),0,0,16⟩
/-- Rotation entry 2070 in the panel certificates modulo 73. -/
noncomputable def e73x2070 : Entry := ⟨((420,-360,-945),(-855,420,-540),(540,945,-120)),0,0,21⟩
/-- Rotation entry 2071 in the panel certificates modulo 73. -/
noncomputable def e73x2071 : Entry := ⟨((945,-360,-420),(-120,-945,540),(540,420,855)),0,0,25⟩
/-- Rotation entry 2072 in the panel certificates modulo 73. -/
noncomputable def e73x2072 : Entry := ⟨((420,360,-945),(-540,945,120),(-855,-420,-540)),0,0,42⟩
/-- Rotation entry 2073 in the panel certificates modulo 73. -/
noncomputable def e73x2073 : Entry := ⟨((495,-180,960),(-660,-855,180),(720,-660,-495)),0,0,47⟩
/-- Rotation entry 2074 in the panel certificates modulo 73. -/
noncomputable def e73x2074 : Entry := ⟨((720,660,-495),(-660,855,180),(-495,-180,-960)),0,0,52⟩
/-- Rotation entry 2075 in the panel certificates modulo 73. -/
noncomputable def e73x2075 : Entry := ⟨((720,-660,495),(660,855,180),(495,-180,-960)),0,0,53⟩
/-- Rotation entry 2076 in the panel certificates modulo 73. -/
noncomputable def e73x2076 : Entry := ⟨((-180,-495,-960),(-855,660,-180),(660,720,-495)),0,0,55⟩
/-- Rotation entry 2077 in the panel certificates modulo 73. -/
noncomputable def e73x2077 : Entry := ⟨((-180,-855,-660),(-495,660,-720),(960,180,-495)),0,0,65⟩
/-- Rotation entry 2078 in the panel certificates modulo 73. -/
noncomputable def e73x2078 : Entry := ⟨((1080,-120,-135),(120,-135,1080),(-135,-1080,-120)),0,0,67⟩
/-- Rotation entry 2079 in the panel certificates modulo 73. -/
noncomputable def e73x2079 : Entry := ⟨((-135,120,-1080),(-120,1080,135),(1080,135,-120)),0,0,69⟩
/-- Rotation entry 2080 in the panel certificates modulo 73. -/
noncomputable def e73x2080 : Entry := ⟨((135,-120,-1080),(-1080,-135,-120),(-120,1080,-135)),0,0,73⟩
/-- Rotation entry 2081 in the panel certificates modulo 73. -/
noncomputable def e73x2081 : Entry := ⟨((835,-530,470),(-230,-890,-595),(670,355,-790)),2,0,7⟩
/-- Rotation entry 2082 in the panel certificates modulo 73. -/
noncomputable def e73x2082 : Entry := ⟨((790,670,-355),(-470,835,530),(595,-230,890)),2,0,11⟩
/-- Rotation entry 2083 in the panel certificates modulo 73. -/
noncomputable def e73x2083 : Entry := ⟨((670,835,230),(-790,470,595),(-355,530,-890)),2,0,20⟩
/-- Rotation entry 2084 in the panel certificates modulo 73. -/
noncomputable def e73x2084 : Entry := ⟨((1030,310,-205),(365,-730,730),(-70,755,790)),2,0,22⟩
/-- Rotation entry 2085 in the panel certificates modulo 73. -/
noncomputable def e73x2085 : Entry := ⟨((730,-365,-730),(-755,70,-790),(310,1030,-205)),2,0,29⟩
/-- Rotation entry 2086 in the panel certificates modulo 73. -/
noncomputable def e73x2086 : Entry := ⟨((1030,-110,-355),(-370,-205,-1010),(-35,-1070,230)),2,0,31⟩
/-- Rotation entry 2087 in the panel certificates modulo 73. -/
noncomputable def e73x2087 : Entry := ⟨((-250,-925,-530),(-275,-470,950),(1030,-350,125)),2,0,32⟩
/-- Rotation entry 2088 in the panel certificates modulo 73. -/
noncomputable def e73x2088 : Entry := ⟨((350,-1030,-125),(925,250,530),(470,275,-950)),2,0,39⟩
/-- Rotation entry 2089 in the panel certificates modulo 73. -/
noncomputable def e73x2089 : Entry := ⟨((590,-370,-845),(-755,-770,-190),(530,-685,670)),2,0,50⟩
/-- Rotation entry 2090 in the panel certificates modulo 73. -/
noncomputable def e73x2090 : Entry := ⟨((950,530,-125),(275,-250,1030),(-470,925,350)),2,0,59⟩
/-- Rotation entry 2091 in the panel certificates modulo 73. -/
noncomputable def e73x2091 : Entry := ⟨((470,350,925),(275,-1030,250),(950,125,-530)),2,0,60⟩
/-- Rotation entry 2092 in the panel certificates modulo 73. -/
noncomputable def e73x2092 : Entry := ⟨((685,370,770),(-670,845,190),(530,590,-755)),2,0,74⟩
/-- Rotation entry 2093 in the panel certificates modulo 73. -/
noncomputable def e73x2093 : Entry := ⟨((490,605,-770),(-770,770,115),(-605,-490,-770)),3,0,11⟩
/-- Rotation entry 2094 in the panel certificates modulo 73. -/
noncomputable def e73x2094 : Entry := ⟨((770,-605,-490),(-115,-770,770),(770,490,605)),3,0,15⟩
/-- Rotation entry 2095 in the panel certificates modulo 73. -/
noncomputable def e73x2095 : Entry := ⟨((1070,-230,35),(-205,-1010,-370),(-110,-355,1030)),3,0,20⟩
/-- Rotation entry 2096 in the panel certificates modulo 73. -/
noncomputable def e73x2096 : Entry := ⟨((365,730,-730),(-1030,205,-310),(70,-790,-755)),3,0,39⟩
/-- Rotation entry 2097 in the panel certificates modulo 73. -/
noncomputable def e73x2097 : Entry := ⟨((110,-1070,-205),(-1030,-35,-370),(355,230,-1010)),3,0,45⟩
/-- Rotation entry 2098 in the panel certificates modulo 73. -/
noncomputable def e73x2098 : Entry := ⟨((70,-130,-1085),(-910,595,-130),(605,910,-70)),3,0,59⟩
/-- Rotation entry 2099 in the panel certificates modulo 73. -/
noncomputable def e73x2099 : Entry := ⟨((495,432,-876),(-660,-576,-657),(-720,825,0)),0,6,1⟩
/-- Rotation entry 2100 in the panel certificates modulo 73. -/
noncomputable def e73x2100 : Entry := ⟨((855,252,-636),(-660,36,-873),(-180,1065,180)),0,6,8⟩
/-- Rotation entry 2101 in the panel certificates modulo 73. -/
noncomputable def e73x2101 : Entry := ⟨((-180,-15,-1080),(-495,-972,96),(960,-504,-153)),0,6,15⟩
/-- Rotation entry 2102 in the panel certificates modulo 73. -/
noncomputable def e73x2102 : Entry := ⟨((495,720,-660),(720,231,792),(660,-792,-369)),0,6,44⟩
/-- Rotation entry 2103 in the panel certificates modulo 73. -/
noncomputable def e73x2103 : Entry := ⟨((470,530,835),(275,818,-674),(950,-499,-218)),2,6,9⟩
/-- Rotation entry 2104 in the panel certificates modulo 73. -/
noncomputable def e73x2104 : Entry := ⟨((590,877,-286),(-845,650,250),(-370,-86,-1027)),3,6,7⟩
/-- Rotation entry 2105 in the panel certificates modulo 73. -/
noncomputable def e73x2105 : Entry := ⟨((0,657,-876),(-1095,0,0),(0,-876,-657)),0,6,0⟩
/-- Rotation entry 2106 in the panel certificates modulo 73. -/
noncomputable def e73x2106 : Entry := ⟨((146,-730,-803),(-1022,-365,146),(365,-730,730)),2,3,0⟩
/-- Rotation entry 2107 in the panel certificates modulo 73. -/
noncomputable def e73x2107 : Entry := ⟨((825,720,0),(720,-825,0),(0,0,-1095)),0,0,1⟩
/-- Rotation entry 2108 in the panel certificates modulo 73. -/
noncomputable def e73x2108 : Entry := ⟨((720,0,-825),(0,-1095,0),(-825,0,-720)),0,0,2⟩
/-- Rotation entry 2109 in the panel certificates modulo 73. -/
noncomputable def e73x2109 : Entry := ⟨((0,0,-1095),(-720,-825,0),(825,-720,0)),0,0,4⟩
/-- Rotation entry 2110 in the panel certificates modulo 73. -/
noncomputable def e73x2110 : Entry := ⟨((1080,-15,180),(-15,1080,180),(180,180,-1065)),0,0,5⟩
/-- Rotation entry 2111 in the panel certificates modulo 73. -/
noncomputable def e73x2111 : Entry := ⟨((-15,180,-1080),(-180,1065,180),(-1080,-180,-15)),0,0,8⟩
/-- Rotation entry 2112 in the panel certificates modulo 73. -/
noncomputable def e73x2112 : Entry := ⟨((15,180,-1080),(-1080,180,15),(180,1065,180)),0,0,9⟩
/-- Rotation entry 2113 in the panel certificates modulo 73. -/
noncomputable def e73x2113 : Entry := ⟨((855,-540,-420),(540,120,945),(420,945,-360)),0,0,22⟩
/-- Rotation entry 2114 in the panel certificates modulo 73. -/
noncomputable def e73x2114 : Entry := ⟨((360,945,-420),(-945,120,-540),(420,-540,-855)),0,0,33⟩
/-- Rotation entry 2115 in the panel certificates modulo 73. -/
noncomputable def e73x2115 : Entry := ⟨((-420,-540,-855),(360,-945,420),(945,120,-540)),0,0,36⟩
/-- Rotation entry 2116 in the panel certificates modulo 73. -/
noncomputable def e73x2116 : Entry := ⟨((855,-420,-540),(420,-360,945),(540,945,120)),0,0,39⟩
/-- Rotation entry 2117 in the panel certificates modulo 73. -/
noncomputable def e73x2117 : Entry := ⟨((540,120,-945),(-420,-945,-360),(-855,540,-420)),0,0,40⟩
/-- Rotation entry 2118 in the panel certificates modulo 73. -/
noncomputable def e73x2118 : Entry := ⟨((960,-180,-495),(495,660,720),(180,-855,660)),0,0,45⟩
/-- Rotation entry 2119 in the panel certificates modulo 73. -/
noncomputable def e73x2119 : Entry := ⟨((-660,-180,-855),(-495,960,180),(720,495,-660)),0,0,50⟩
/-- Rotation entry 2120 in the panel certificates modulo 73. -/
noncomputable def e73x2120 : Entry := ⟨((-660,-495,-720),(-180,960,-495),(855,-180,-660)),0,0,59⟩
/-- Rotation entry 2121 in the panel certificates modulo 73. -/
noncomputable def e73x2121 : Entry := ⟨((960,-495,-180),(-180,-660,855),(-495,-720,-660)),0,0,63⟩
/-- Rotation entry 2122 in the panel certificates modulo 73. -/
noncomputable def e73x2122 : Entry := ⟨((180,-855,-660),(-960,180,-495),(-495,-660,720)),0,0,64⟩
/-- Rotation entry 2123 in the panel certificates modulo 73. -/
noncomputable def e73x2123 : Entry := ⟨((1080,120,-135),(-135,1080,-120),(-120,-135,-1080)),0,0,71⟩
/-- Rotation entry 2124 in the panel certificates modulo 73. -/
noncomputable def e73x2124 : Entry := ⟨((845,-650,-250),(650,595,650),(-250,-650,845)),3,0,7⟩
/-- Rotation entry 2125 in the panel certificates modulo 73. -/
noncomputable def e73x2125 : Entry := ⟨((530,925,-250),(950,-470,275),(125,-350,-1030)),3,0,31⟩
/-- Rotation entry 2126 in the panel certificates modulo 73. -/
noncomputable def e73x2126 : Entry := ⟨((890,-530,-355),(-230,-835,670),(-595,-470,-790)),3,0,34⟩
/-- Rotation entry 2127 in the panel certificates modulo 73. -/
noncomputable def e73x2127 : Entry := ⟨((910,-70,-605),(595,-130,910),(130,1085,70)),3,0,44⟩
/-- Rotation entry 2128 in the panel certificates modulo 73. -/
noncomputable def e73x2128 : Entry := ⟨((1085,70,-130),(70,605,910),(-130,910,-595)),3,0,47⟩
/-- Rotation entry 2129 in the panel certificates modulo 73. -/
noncomputable def e73x2129 : Entry := ⟨((845,-590,-370),(670,530,685),(190,755,-770)),3,0,62⟩
/-- Rotation entry 2130 in the panel certificates modulo 73. -/
noncomputable def e73x2130 : Entry := ⟨((-370,-770,-685),(590,-755,530),(845,190,-670)),3,0,74⟩
/-- Rotation entry 2131 in the panel certificates modulo 73. -/
noncomputable def e73x2131 : Entry := ⟨((890,-230,595),(-530,-835,470),(355,-670,-790)),4,0,15⟩
/-- Rotation entry 2132 in the panel certificates modulo 73. -/
noncomputable def e73x2132 : Entry := ⟨((-230,-835,-670),(-595,-470,790),(890,-530,355)),4,0,28⟩
/-- Rotation entry 2133 in the panel certificates modulo 73. -/
noncomputable def e73x2133 : Entry := ⟨((890,355,-530),(-595,790,-470),(230,670,835)),4,0,31⟩
/-- Rotation entry 2134 in the panel certificates modulo 73. -/
noncomputable def e73x2134 : Entry := ⟨((205,-1030,-310),(-730,-365,730),(790,-70,755)),4,0,32⟩
/-- Rotation entry 2135 in the panel certificates modulo 73. -/
noncomputable def e73x2135 : Entry := ⟨((1030,-355,110),(-370,-1010,205),(35,-230,-1070)),4,0,34⟩
/-- Rotation entry 2136 in the panel certificates modulo 73. -/
noncomputable def e73x2136 : Entry := ⟨((530,-125,-950),(-925,-350,-470),(-250,1030,-275)),4,0,44⟩
/-- Rotation entry 2137 in the panel certificates modulo 73. -/
noncomputable def e73x2137 : Entry := ⟨((-190,-755,-770),(-845,590,-370),(670,530,-685)),4,0,60⟩
/-- Rotation entry 2138 in the panel certificates modulo 73. -/
noncomputable def e73x2138 : Entry := ⟨((910,-130,-595),(605,70,910),(70,1085,-130)),4,0,62⟩
/-- Rotation entry 2139 in the panel certificates modulo 73. -/
noncomputable def e73x2139 : Entry := ⟨((-350,-595,-850),(-850,-350,595),(595,-850,350)),4,0,68⟩
/-- Rotation entry 2140 in the panel certificates modulo 73. -/
noncomputable def e73x2140 : Entry := ⟨((-190,670,-845),(770,685,370),(755,-530,-590)),4,0,74⟩
/-- Rotation entry 2141 in the panel certificates modulo 73. -/
noncomputable def e73x2141 : Entry := ⟨((-96,495,-972),(-1080,-180,15),(153,-960,-504)),0,3,7⟩
/-- Rotation entry 2142 in the panel certificates modulo 73. -/
noncomputable def e73x2142 : Entry := ⟨((180,-180,-1065),(636,-855,252),(873,660,36)),0,3,11⟩
/-- Rotation entry 2143 in the panel certificates modulo 73. -/
noncomputable def e73x2143 : Entry := ⟨((999,-120,-432),(120,-945,540),(-432,-540,-849)),0,3,28⟩
/-- Rotation entry 2144 in the panel certificates modulo 73. -/
noncomputable def e73x2144 : Entry := ⟨((660,855,-180),(828,-540,471),(279,-420,-972)),0,3,47⟩
/-- Rotation entry 2145 in the panel certificates modulo 73. -/
noncomputable def e73x2145 : Entry := ⟨((936,540,177),(-552,945,36),(-135,-120,1080)),0,3,68⟩
/-- Rotation entry 2146 in the panel certificates modulo 73. -/
noncomputable def e73x2146 : Entry := ⟨((218,835,-674),(-499,-530,-818),(950,-470,-275)),4,3,29⟩
/-- Rotation entry 2147 in the panel certificates modulo 73. -/
noncomputable def e73x2147 : Entry := ⟨((365,730,-730),(730,-730,-365),(730,365,730)),3,0,0⟩
/-- Rotation entry 2148 in the panel certificates modulo 73. -/
noncomputable def e73x2148 : Entry := ⟨((876,-657,0),(0,0,1095),(657,876,0)),0,1,0⟩
/-- Rotation entry 2149 in the panel certificates modulo 73. -/
noncomputable def e73x2149 : Entry := ⟨((0,1095,0),(-876,0,657),(657,0,876)),0,2,0⟩
/-- Rotation entry 2150 in the panel certificates modulo 73. -/
noncomputable def e73x2150 : Entry := ⟨((0,0,-1095),(-657,876,0),(876,657,0)),0,4,0⟩
/-- Rotation entry 2151 in the panel certificates modulo 73. -/
noncomputable def e73x2151 : Entry := ⟨((1095,0,0),(0,-876,-657),(0,657,-876)),0,6,0⟩
/-- Rotation entry 2152 in the panel certificates modulo 73. -/
noncomputable def e73x2152 : Entry := ⟨((730,-146,-803),(-730,365,-730),(365,1022,146)),1,5,0⟩
/-- Rotation entry 2153 in the panel certificates modulo 73. -/
noncomputable def e73x2153 : Entry := ⟨((730,730,365),(-730,803,-146),(365,146,-1022)),2,5,0⟩
/-- Rotation entry 2154 in the panel certificates modulo 73. -/
noncomputable def e73x2154 : Entry := ⟨((730,365,-730),(-730,-146,-803),(-365,1022,146)),4,5,0⟩
/-- Rotation entry 2155 in the panel certificates modulo 73. -/
noncomputable def e73x2155 : Entry := ⟨((803,730,146),(146,-365,1022),(-730,730,365)),3,3,0⟩
/-- Rotation entry 2156 in the panel certificates modulo 73. -/
noncomputable def e73x2156 : Entry := ⟨((365,730,730),(-146,-730,803),(1022,-365,-146)),4,3,0⟩
/-- Rotation entry 2157 in the panel certificates modulo 73. -/
noncomputable def e73x2157 : Entry := ⟨((540,855,-420),(-945,420,-360),(120,-540,-945)),0,0,24⟩
/-- Rotation entry 2158 in the panel certificates modulo 73. -/
noncomputable def e73x2158 : Entry := ⟨((120,540,-945),(540,-855,-420),(945,420,360)),0,0,31⟩
/-- Rotation entry 2159 in the panel certificates modulo 73. -/
noncomputable def e73x2159 : Entry := ⟨((945,360,-420),(120,-945,-540),(540,-420,855)),0,0,34⟩
/-- Rotation entry 2160 in the panel certificates modulo 73. -/
noncomputable def e73x2160 : Entry := ⟨((660,855,-180),(495,-180,960),(-720,660,495)),0,0,47⟩
/-- Rotation entry 2161 in the panel certificates modulo 73. -/
noncomputable def e73x2161 : Entry := ⟨((-495,720,-660),(180,-660,-855),(960,495,-180)),0,0,49⟩
/-- Rotation entry 2162 in the panel certificates modulo 73. -/
noncomputable def e73x2162 : Entry := ⟨((660,180,-855),(-720,-495,-660),(-495,960,-180)),0,0,51⟩
/-- Rotation entry 2163 in the panel certificates modulo 73. -/
noncomputable def e73x2163 : Entry := ⟨((-180,960,-495),(-660,-495,-720),(855,-180,-660)),0,0,59⟩
/-- Rotation entry 2164 in the panel certificates modulo 73. -/
noncomputable def e73x2164 : Entry := ⟨((-180,495,-960),(-855,-660,-180),(-660,720,495)),0,0,60⟩
/-- Rotation entry 2165 in the panel certificates modulo 73. -/
noncomputable def e73x2165 : Entry := ⟨((855,660,-180),(660,-720,495),(-180,495,960)),0,0,62⟩
/-- Rotation entry 2166 in the panel certificates modulo 73. -/
noncomputable def e73x2166 : Entry := ⟨((-495,660,-720),(-180,-855,-660),(960,180,-495)),0,0,65⟩
/-- Rotation entry 2167 in the panel certificates modulo 73. -/
noncomputable def e73x2167 : Entry := ⟨((1080,120,135),(135,-1080,-120),(-120,-135,1080)),0,0,70⟩
/-- Rotation entry 2168 in the panel certificates modulo 73. -/
noncomputable def e73x2168 : Entry := ⟨((135,1080,-120),(-120,135,1080),(-1080,120,-135)),0,0,74⟩
/-- Rotation entry 2169 in the panel certificates modulo 73. -/
noncomputable def e73x2169 : Entry := ⟨((275,470,-950),(-250,-925,-530),(-1030,350,-125)),2,0,32⟩
/-- Rotation entry 2170 in the panel certificates modulo 73. -/
noncomputable def e73x2170 : Entry := ⟨((355,1030,110),(-230,-35,1070),(-1010,370,-205)),2,0,36⟩
/-- Rotation entry 2171 in the panel certificates modulo 73. -/
noncomputable def e73x2171 : Entry := ⟨((70,-605,-910),(130,910,-595),(1085,-70,130)),2,0,46⟩
/-- Rotation entry 2172 in the panel certificates modulo 73. -/
noncomputable def e73x2172 : Entry := ⟨((1030,-275,-250),(-125,-950,530),(-350,-470,-925)),2,0,53⟩
/-- Rotation entry 2173 in the panel certificates modulo 73. -/
noncomputable def e73x2173 : Entry := ⟨((370,-770,-685),(-590,-755,530),(845,-190,670)),2,0,71⟩
/-- Rotation entry 2174 in the panel certificates modulo 73. -/
noncomputable def e73x2174 : Entry := ⟨((504,960,153),(15,-180,1080),(-972,495,96)),0,3,8⟩
/-- Rotation entry 2175 in the panel certificates modulo 73. -/
noncomputable def e73x2175 : Entry := ⟨((-180,1080,15),(783,120,756),(744,135,-792)),0,3,15⟩
/-- Rotation entry 2176 in the panel certificates modulo 73. -/
noncomputable def e73x2176 : Entry := ⟨((495,720,-660),(-876,0,-657),(432,-825,-576)),0,3,44⟩
/-- Rotation entry 2177 in the panel certificates modulo 73. -/
noncomputable def e73x2177 : Entry := ⟨((369,-660,-792),(660,-495,720),(792,720,-231)),0,3,61⟩
/-- Rotation entry 2178 in the panel certificates modulo 73. -/
noncomputable def e73x2178 : Entry := ⟨((350,1030,-125),(-470,275,950),(-925,250,-530)),4,0,20⟩
/-- Rotation entry 2179 in the panel certificates modulo 73. -/
noncomputable def e73x2179 : Entry := ⟨((890,-530,355),(-595,-470,790),(-230,-835,-670)),4,0,28⟩
/-- Rotation entry 2180 in the panel certificates modulo 73. -/
noncomputable def e73x2180 : Entry := ⟨((530,925,250),(-950,470,275),(-125,350,-1030)),4,0,29⟩
/-- Rotation entry 2181 in the panel certificates modulo 73. -/
noncomputable def e73x2181 : Entry := ⟨((-350,470,-925),(-125,950,530),(1030,275,-250)),4,0,46⟩
/-- Rotation entry 2182 in the panel certificates modulo 73. -/
noncomputable def e73x2182 : Entry := ⟨((770,685,370),(-755,530,590),(-190,670,-845)),4,0,74⟩
/-- Rotation entry 2183 in the panel certificates modulo 73. -/
noncomputable def e73x2183 : Entry := ⟨((-420,855,-540),(279,660,828),(972,180,-471)),0,3,32⟩
/-- Rotation entry 2184 in the panel certificates modulo 73. -/
noncomputable def e73x2184 : Entry := ⟨((803,-730,-146),(-730,-730,-365),(146,365,-1022)),2,2,0⟩
/-- Rotation entry 2185 in the panel certificates modulo 73. -/
noncomputable def e73x2185 : Entry := ⟨((803,730,-146),(-146,365,1022),(-730,730,-365)),4,2,0⟩
/-- Rotation entry 2186 in the panel certificates modulo 73. -/
noncomputable def e73x2186 : Entry := ⟨((146,730,-803),(365,730,730),(-1022,365,146)),4,3,0⟩
/-- Rotation entry 2187 in the panel certificates modulo 73. -/
noncomputable def e73x2187 : Entry := ⟨((180,495,-960),(-660,-720,-495),(-855,660,180)),0,0,57⟩
/-- Rotation entry 2188 in the panel certificates modulo 73. -/
noncomputable def e73x2188 : Entry := ⟨((-595,650,-650),(650,845,250),(650,-250,-845)),2,0,15⟩
/-- Rotation entry 2189 in the panel certificates modulo 73. -/
noncomputable def e73x2189 : Entry := ⟨((650,595,650),(845,-650,-250),(250,650,-845)),3,0,7⟩
/-- Rotation entry 2190 in the panel certificates modulo 73. -/
noncomputable def e73x2190 : Entry := ⟨((115,770,-770),(-770,-490,-605),(-770,605,490)),3,0,15⟩
/-- Rotation entry 2191 in the panel certificates modulo 73. -/
noncomputable def e73x2191 : Entry := ⟨((370,1010,205),(-35,230,-1070),(1030,-355,-110)),3,0,28⟩
/-- Rotation entry 2192 in the panel certificates modulo 73. -/
noncomputable def e73x2192 : Entry := ⟨((470,790,-595),(530,355,890),(-835,670,230)),3,0,32⟩
/-- Rotation entry 2193 in the panel certificates modulo 73. -/
noncomputable def e73x2193 : Entry := ⟨((845,670,-190),(590,-530,755),(-370,685,770)),3,0,68⟩
/-- Rotation entry 2194 in the panel certificates modulo 73. -/
noncomputable def e73x2194 : Entry := ⟨((828,540,-471),(279,420,972),(-660,855,-180)),0,2,46⟩
/-- Rotation entry 2195 in the panel certificates modulo 73. -/
noncomputable def e73x2195 : Entry := ⟨((660,855,180),(279,-420,972),(828,-540,-471)),0,2,53⟩
/-- Rotation entry 2196 in the panel certificates modulo 73. -/
noncomputable def e73x2196 : Entry := ⟨((-369,660,-792),(792,720,231),(660,-495,-720)),0,2,58⟩
/-- Rotation entry 2197 in the panel certificates modulo 73. -/
noncomputable def e73x2197 : Entry := ⟨((-252,1065,36),(-855,-180,-660),(636,180,-873)),0,3,58⟩
/-- Rotation entry 2198 in the panel certificates modulo 73. -/
noncomputable def e73x2198 : Entry := ⟨((0,0,-1095),(-720,825,0),(-825,-720,0)),0,0,1⟩
/-- Rotation entry 2199 in the panel certificates modulo 73. -/
noncomputable def e73x2199 : Entry := ⟨((845,-650,250),(-250,-650,-845),(650,595,-650)),4,0,8⟩
/-- Rotation entry 2200 in the panel certificates modulo 73. -/
noncomputable def e73x2200 : Entry := ⟨((595,350,-850),(350,850,595),(-850,595,-350)),4,0,71⟩
/-- Rotation entry 2201 in the panel certificates modulo 73. -/
noncomputable def e73x2201 : Entry := ⟨((720,495,-660),(231,720,792),(792,-660,369)),0,3,50⟩
/-- Rotation entry 2202 in the panel certificates modulo 73. -/
noncomputable def e73x2202 : Entry := ⟨((730,803,-146),(-730,730,365),(-365,146,-1022)),3,5,0⟩
/-- Rotation entry 2203 in the panel certificates modulo 73. -/
noncomputable def e73x2203 : Entry := ⟨((-180,1080,15),(-1065,-180,180),(-180,-15,-1080)),0,0,15⟩
/-- Rotation entry 2204 in the panel certificates modulo 73. -/
noncomputable def e73x2204 : Entry := ⟨((660,495,-720),(-180,960,495),(-855,180,-660)),0,0,56⟩
/-- Rotation entry 2205 in the panel certificates modulo 73. -/
noncomputable def e73x2205 : Entry := ⟨((120,1080,-135),(-135,-120,-1080),(1080,-135,-120)),0,0,72⟩
/-- Rotation entry 2206 in the panel certificates modulo 73. -/
noncomputable def e73x2206 : Entry := ⟨((-490,770,-605),(-770,115,770),(605,770,490)),2,0,8⟩
/-- Rotation entry 2207 in the panel certificates modulo 73. -/
noncomputable def e73x2207 : Entry := ⟨((925,-350,470),(-250,-1030,-275),(530,125,-950)),2,0,66⟩
/-- Rotation entry 2208 in the panel certificates modulo 73. -/
noncomputable def e73x2208 : Entry := ⟨((-470,530,-835),(-790,355,670),(595,890,230)),4,0,7⟩
/-- Rotation entry 2209 in the panel certificates modulo 73. -/
noncomputable def e73x2209 : Entry := ⟨((250,530,-925),(-275,950,470),(-1030,-125,-350)),4,0,36⟩
/-- Rotation entry 2210 in the panel certificates modulo 73. -/
noncomputable def e73x2210 : Entry := ⟨((-70,910,-605),(-1085,-130,-70),(-130,595,910)),4,0,50⟩
/-- Rotation entry 2211 in the panel certificates modulo 73. -/
noncomputable def e73x2211 : Entry := ⟨((370,590,845),(-770,755,-190),(685,530,-670)),4,0,66⟩
/-- Rotation entry 2212 in the panel certificates modulo 73. -/
noncomputable def e73x2212 : Entry := ⟨((850,350,-595),(595,-850,350),(-350,-595,-850)),4,0,68⟩
/-- Rotation entry 2213 in the panel certificates modulo 73. -/
noncomputable def e73x2213 : Entry := ⟨((495,180,-960),(96,-1080,-153),(-972,-15,-504)),0,3,46⟩
/-- Rotation entry 2214 in the panel certificates modulo 73. -/
noncomputable def e73x2214 : Entry := ⟨((96,1080,-153),(972,-15,504),(495,-180,-960)),0,3,53⟩
/-- Rotation entry 2215 in the panel certificates modulo 73. -/
noncomputable def e73x2215 : Entry := ⟨((792,15,-756),(135,-1080,120),(744,180,783)),0,3,71⟩
/-- Rotation entry 2216 in the panel certificates modulo 73. -/
noncomputable def e73x2216 : Entry := ⟨((925,-470,350),(274,925,518),(518,350,-899)),2,3,45⟩
/-- Rotation entry 2217 in the panel certificates modulo 73. -/
noncomputable def e73x2217 : Entry := ⟨((-130,70,-1085),(-371,-1030,-22),(1022,-365,-146)),4,3,45⟩
/-- Rotation entry 2218 in the panel certificates modulo 73. -/
noncomputable def e73x2218 : Entry := ⟨((365,1022,-146),(-730,365,730),(730,-146,803)),2,6,0⟩
/-- Rotation entry 2219 in the panel certificates modulo 73. -/
noncomputable def e73x2219 : Entry := ⟨((730,146,-803),(365,-1022,146),(-730,-365,-730)),3,6,0⟩
/-- Rotation entry 2220 in the panel certificates modulo 73. -/
noncomputable def e73x2220 : Entry := ⟨((-1095,0,0),(0,-1095,0),(0,0,1095)),0,0,0⟩
/-- Rotation entry 2221 in the panel certificates modulo 73. -/
noncomputable def e73x2221 : Entry := ⟨((0,0,-1095),(1095,0,0),(0,1095,0)),0,0,0⟩
/-- Rotation entry 2222 in the panel certificates modulo 73. -/
noncomputable def e73x2222 : Entry := ⟨((365,-730,-730),(730,730,-365),(-730,365,-730)),1,0,0⟩
/-- Rotation entry 2223 in the panel certificates modulo 73. -/
noncomputable def e73x2223 : Entry := ⟨((-730,365,730),(365,-730,730),(-730,-730,-365)),2,0,0⟩
/-- Rotation entry 2224 in the panel certificates modulo 73. -/
noncomputable def e73x2224 : Entry := ⟨((-730,730,-365),(-730,-365,730),(-365,-730,-730)),4,0,0⟩
/-- Rotation entry 2225 in the panel certificates modulo 73. -/
noncomputable def e73x2225 : Entry := ⟨((-876,0,657),(0,1095,0),(-657,0,-876)),0,2,0⟩
/-- Rotation entry 2226 in the panel certificates modulo 73. -/
noncomputable def e73x2226 : Entry := ⟨((-657,876,0),(0,0,-1095),(-876,-657,0)),0,4,0⟩
/-- Rotation entry 2227 in the panel certificates modulo 73. -/
noncomputable def e73x2227 : Entry := ⟨((-1095,0,0),(0,657,-876),(0,876,657)),0,6,0⟩
/-- Rotation entry 2228 in the panel certificates modulo 73. -/
noncomputable def e73x2228 : Entry := ⟨((-146,365,-1022),(730,-730,-365),(-803,-730,-146)),3,3,0⟩
/-- Rotation entry 2229 in the panel certificates modulo 73. -/
noncomputable def e73x2229 : Entry := ⟨((-720,0,825),(825,0,720),(0,-1095,0)),0,0,2⟩
/-- Rotation entry 2230 in the panel certificates modulo 73. -/
noncomputable def e73x2230 : Entry := ⟨((0,-1095,0),(720,0,825),(-825,0,720)),0,0,3⟩
/-- Rotation entry 2231 in the panel certificates modulo 73. -/
noncomputable def e73x2231 : Entry := ⟨((-825,720,0),(720,825,0),(0,0,-1095)),0,0,4⟩
/-- Rotation entry 2232 in the panel certificates modulo 73. -/
noncomputable def e73x2232 : Entry := ⟨((180,180,-1065),(15,-1080,-180),(-1080,15,-180)),0,0,5⟩
/-- Rotation entry 2233 in the panel certificates modulo 73. -/
noncomputable def e73x2233 : Entry := ⟨((-1080,15,180),(180,180,1065),(-15,1080,-180)),0,0,6⟩
/-- Rotation entry 2234 in the panel certificates modulo 73. -/
noncomputable def e73x2234 : Entry := ⟨((-1080,-180,15),(-180,1065,-180),(15,-180,-1080)),0,0,7⟩
/-- Rotation entry 2235 in the panel certificates modulo 73. -/
noncomputable def e73x2235 : Entry := ⟨((-1080,180,15),(15,180,-1080),(-180,-1065,-180)),0,0,9⟩
/-- Rotation entry 2236 in the panel certificates modulo 73. -/
noncomputable def e73x2236 : Entry := ⟨((-180,-1065,180),(1080,-180,15),(-15,-180,-1080)),0,0,10⟩
/-- Rotation entry 2237 in the panel certificates modulo 73. -/
noncomputable def e73x2237 : Entry := ⟨((-180,-1080,15),(1065,-180,-180),(180,-15,1080)),0,0,13⟩
/-- Rotation entry 2238 in the panel certificates modulo 73. -/
noncomputable def e73x2238 : Entry := ⟨((-1065,180,-180),(180,-15,-1080),(180,1080,15)),0,0,14⟩
/-- Rotation entry 2239 in the panel certificates modulo 73. -/
noncomputable def e73x2239 : Entry := ⟨((-1065,-180,180),(-180,1080,15),(180,15,1080)),0,0,15⟩
/-- Rotation entry 2240 in the panel certificates modulo 73. -/
noncomputable def e73x2240 : Entry := ⟨((-1065,-180,-180),(180,15,-1080),(-180,1080,-15)),0,0,16⟩
/-- Rotation entry 2241 in the panel certificates modulo 73. -/
noncomputable def e73x2241 : Entry := ⟨((-1095,0,0),(0,720,-825),(0,-825,-720)),0,0,17⟩
/-- Rotation entry 2242 in the panel certificates modulo 73. -/
noncomputable def e73x2242 : Entry := ⟨((-1095,0,0),(0,720,825),(0,825,-720)),0,0,18⟩
/-- Rotation entry 2243 in the panel certificates modulo 73. -/
noncomputable def e73x2243 : Entry := ⟨((-420,945,-360),(540,-120,-945),(-855,-540,-420)),0,0,19⟩
/-- Rotation entry 2244 in the panel certificates modulo 73. -/
noncomputable def e73x2244 : Entry := ⟨((-855,-420,540),(-540,945,-120),(-420,-360,-945)),0,0,20⟩
/-- Rotation entry 2245 in the panel certificates modulo 73. -/
noncomputable def e73x2245 : Entry := ⟨((-855,420,-540),(420,-360,-945),(-540,-945,120)),0,0,21⟩
/-- Rotation entry 2246 in the panel certificates modulo 73. -/
noncomputable def e73x2246 : Entry := ⟨((-420,-855,-540),(945,-540,120),(-360,-420,945)),0,0,23⟩
/-- Rotation entry 2247 in the panel certificates modulo 73. -/
noncomputable def e73x2247 : Entry := ⟨((-945,420,-360),(540,855,-420),(-120,540,945)),0,0,24⟩
/-- Rotation entry 2248 in the panel certificates modulo 73. -/
noncomputable def e73x2248 : Entry := ⟨((-120,-945,540),(945,-360,-420),(-540,-420,-855)),0,0,25⟩
/-- Rotation entry 2249 in the panel certificates modulo 73. -/
noncomputable def e73x2249 : Entry := ⟨((-945,-120,-540),(420,540,-855),(-360,945,420)),0,0,26⟩
/-- Rotation entry 2250 in the panel certificates modulo 73. -/
noncomputable def e73x2250 : Entry := ⟨((-945,120,540),(-420,540,-855),(-360,-945,-420)),0,0,27⟩
/-- Rotation entry 2251 in the panel certificates modulo 73. -/
noncomputable def e73x2251 : Entry := ⟨((-945,-360,-420),(120,-945,540),(540,-420,-855)),0,0,28⟩
/-- Rotation entry 2252 in the panel certificates modulo 73. -/
noncomputable def e73x2252 : Entry := ⟨((-945,-420,360),(120,540,945),(-540,855,-420)),0,0,29⟩
/-- Rotation entry 2253 in the panel certificates modulo 73. -/
noncomputable def e73x2253 : Entry := ⟨((-360,420,-945),(420,-855,-540),(-945,-540,120)),0,0,30⟩
/-- Rotation entry 2254 in the panel certificates modulo 73. -/
noncomputable def e73x2254 : Entry := ⟨((-945,-420,-360),(-120,-540,945),(-540,855,420)),0,0,31⟩
/-- Rotation entry 2255 in the panel certificates modulo 73. -/
noncomputable def e73x2255 : Entry := ⟨((-945,-540,-120),(420,-855,540),(360,-420,-945)),0,0,32⟩
/-- Rotation entry 2256 in the panel certificates modulo 73. -/
noncomputable def e73x2256 : Entry := ⟨((-945,120,-540),(360,945,-420),(-420,540,855)),0,0,33⟩
/-- Rotation entry 2257 in the panel certificates modulo 73. -/
noncomputable def e73x2257 : Entry := ⟨((120,-945,-540),(945,360,-420),(-540,420,-855)),0,0,34⟩
/-- Rotation entry 2258 in the panel certificates modulo 73. -/
noncomputable def e73x2258 : Entry := ⟨((-945,360,-420),(540,420,-855),(120,945,540)),0,0,35⟩
/-- Rotation entry 2259 in the panel certificates modulo 73. -/
noncomputable def e73x2259 : Entry := ⟨((-360,-420,-945),(945,-540,-120),(-420,-855,540)),0,0,37⟩
/-- Rotation entry 2260 in the panel certificates modulo 73. -/
noncomputable def e73x2260 : Entry := ⟨((-540,-855,-420),(945,-420,-360),(120,-540,945)),0,0,38⟩
/-- Rotation entry 2261 in the panel certificates modulo 73. -/
noncomputable def e73x2261 : Entry := ⟨((-420,-945,-360),(855,-540,420),(540,120,-945)),0,0,40⟩
/-- Rotation entry 2262 in the panel certificates modulo 73. -/
noncomputable def e73x2262 : Entry := ⟨((-855,-540,420),(-420,945,360),(-540,120,-945)),0,0,41⟩
/-- Rotation entry 2263 in the panel certificates modulo 73. -/
noncomputable def e73x2263 : Entry := ⟨((-420,-360,945),(-540,945,120),(-855,-420,-540)),0,0,42⟩
/-- Rotation entry 2264 in the panel certificates modulo 73. -/
noncomputable def e73x2264 : Entry := ⟨((-495,-960,-180),(660,-180,-855),(-720,495,-660)),0,0,43⟩
/-- Rotation entry 2265 in the panel certificates modulo 73. -/
noncomputable def e73x2265 : Entry := ⟨((-495,-720,660),(180,660,855),(-960,495,-180)),0,0,44⟩
/-- Rotation entry 2266 in the panel certificates modulo 73. -/
noncomputable def e73x2266 : Entry := ⟨((-960,180,495),(180,-855,660),(-495,-660,-720)),0,0,45⟩
/-- Rotation entry 2267 in the panel certificates modulo 73. -/
noncomputable def e73x2267 : Entry := ⟨((-660,855,-180),(-495,-180,960),(-720,-660,-495)),0,0,46⟩
/-- Rotation entry 2268 in the panel certificates modulo 73. -/
noncomputable def e73x2268 : Entry := ⟨((-660,-855,180),(495,-180,960),(-720,660,495)),0,0,47⟩
/-- Rotation entry 2269 in the panel certificates modulo 73. -/
noncomputable def e73x2269 : Entry := ⟨((495,-660,-720),(-180,-855,660),(-960,-180,-495)),0,0,48⟩
/-- Rotation entry 2270 in the panel certificates modulo 73. -/
noncomputable def e73x2270 : Entry := ⟨((180,-660,-855),(-495,720,-660),(-960,-495,180)),0,0,49⟩
/-- Rotation entry 2271 in the panel certificates modulo 73. -/
noncomputable def e73x2271 : Entry := ⟨((-720,-495,-660),(660,180,-855),(495,-960,180)),0,0,51⟩
/-- Rotation entry 2272 in the panel certificates modulo 73. -/
noncomputable def e73x2272 : Entry := ⟨((-720,-660,495),(495,180,960),(-660,855,180)),0,0,52⟩
/-- Rotation entry 2273 in the panel certificates modulo 73. -/
noncomputable def e73x2273 : Entry := ⟨((-495,180,960),(-720,660,-495),(-660,-855,-180)),0,0,53⟩
/-- Rotation entry 2274 in the panel certificates modulo 73. -/
noncomputable def e73x2274 : Entry := ⟨((-495,-960,180),(720,-495,-660),(-660,180,-855)),0,0,54⟩
/-- Rotation entry 2275 in the panel certificates modulo 73. -/
noncomputable def e73x2275 : Entry := ⟨((-855,660,-180),(-180,-495,-960),(-660,-720,495)),0,0,55⟩
/-- Rotation entry 2276 in the panel certificates modulo 73. -/
noncomputable def e73x2276 : Entry := ⟨((-660,-720,-495),(855,-660,-180),(180,495,-960)),0,0,57⟩
/-- Rotation entry 2277 in the panel certificates modulo 73. -/
noncomputable def e73x2277 : Entry := ⟨((-855,-180,-660),(-660,495,720),(180,960,-495)),0,0,58⟩
/-- Rotation entry 2278 in the panel certificates modulo 73. -/
noncomputable def e73x2278 : Entry := ⟨((-855,-660,-180),(-180,495,-960),(660,-720,-495)),0,0,60⟩
/-- Rotation entry 2279 in the panel certificates modulo 73. -/
noncomputable def e73x2279 : Entry := ⟨((-855,-180,660),(660,-495,720),(180,960,495)),0,0,61⟩
/-- Rotation entry 2280 in the panel certificates modulo 73. -/
noncomputable def e73x2280 : Entry := ⟨((180,-495,-960),(660,-720,495),(-855,-660,180)),0,0,62⟩
/-- Rotation entry 2281 in the panel certificates modulo 73. -/
noncomputable def e73x2281 : Entry := ⟨((-495,-660,720),(960,-180,495),(-180,855,660)),0,0,64⟩
/-- Rotation entry 2282 in the panel certificates modulo 73. -/
noncomputable def e73x2282 : Entry := ⟨((-495,660,-720),(-180,-855,-660),(-960,-180,495)),0,0,65⟩
/-- Rotation entry 2283 in the panel certificates modulo 73. -/
noncomputable def e73x2283 : Entry := ⟨((495,-720,-660),(180,-660,855),(-960,-495,-180)),0,0,66⟩
/-- Rotation entry 2284 in the panel certificates modulo 73. -/
noncomputable def e73x2284 : Entry := ⟨((-1080,135,-120),(-135,-120,1080),(120,1080,135)),0,0,68⟩
/-- Rotation entry 2285 in the panel certificates modulo 73. -/
noncomputable def e73x2285 : Entry := ⟨((135,-1080,-120),(1080,120,135),(120,135,-1080)),0,0,70⟩
/-- Rotation entry 2286 in the panel certificates modulo 73. -/
noncomputable def e73x2286 : Entry := ⟨((-120,-135,-1080),(135,-1080,120),(-1080,-120,135)),0,0,71⟩
/-- Rotation entry 2287 in the panel certificates modulo 73. -/
noncomputable def e73x2287 : Entry := ⟨((-135,-120,-1080),(120,1080,-135),(-1080,135,120)),0,0,72⟩
/-- Rotation entry 2288 in the panel certificates modulo 73. -/
noncomputable def e73x2288 : Entry := ⟨((120,-1080,135),(135,-120,-1080),(-1080,-135,-120)),0,0,73⟩
/-- Rotation entry 2289 in the panel certificates modulo 73. -/
noncomputable def e73x2289 : Entry := ⟨((-135,-1080,120),(-120,135,1080),(-1080,120,-135)),0,0,74⟩
/-- Rotation entry 2290 in the panel certificates modulo 73. -/
noncomputable def e73x2290 : Entry := ⟨((-845,-250,-650),(250,845,-650),(-650,650,595)),3,0,12⟩
/-- Rotation entry 2291 in the panel certificates modulo 73. -/
noncomputable def e73x2291 : Entry := ⟨((-365,-730,730),(-70,790,755),(-1030,205,-310)),3,0,39⟩
/-- Rotation entry 2292 in the panel certificates modulo 73. -/
noncomputable def e73x2292 : Entry := ⟨((-35,-1030,370),(-230,-355,-1010),(-1070,110,205)),3,0,56⟩
/-- Rotation entry 2293 in the panel certificates modulo 73. -/
noncomputable def e73x2293 : Entry := ⟨((250,-1030,-275),(530,-125,950),(-925,-350,470)),3,0,63⟩
/-- Rotation entry 2294 in the panel certificates modulo 73. -/
noncomputable def e73x2294 : Entry := ⟨((-755,530,-590),(190,-670,-845),(-770,-685,370)),3,0,67⟩
/-- Rotation entry 2295 in the panel certificates modulo 73. -/
noncomputable def e73x2295 : Entry := ⟨((-530,755,-590),(685,770,370),(-670,190,845)),3,0,69⟩
/-- Rotation entry 2296 in the panel certificates modulo 73. -/
noncomputable def e73x2296 : Entry := ⟨((96,-972,-495),(1080,15,180),(-153,-504,960)),0,1,11⟩
/-- Rotation entry 2297 in the panel certificates modulo 73. -/
noncomputable def e73x2297 : Entry := ⟨((-855,540,420),(180,-471,972),(-660,-828,-279)),0,5,22⟩
/-- Rotation entry 2298 in the panel certificates modulo 73. -/
noncomputable def e73x2298 : Entry := ⟨((-657,0,876),(876,0,657),(0,1095,0)),0,3,0⟩
/-- Rotation entry 2299 in the panel certificates modulo 73. -/
noncomputable def e73x2299 : Entry := ⟨((-146,-803,730),(1022,146,365),(-365,730,730)),1,1,0⟩
/-- Rotation entry 2300 in the panel certificates modulo 73. -/
noncomputable def e73x2300 : Entry := ⟨((-365,-1022,-146),(730,-365,730),(730,-146,-803)),1,5,0⟩
/-- Rotation entry 2301 in the panel certificates modulo 73. -/
noncomputable def e73x2301 : Entry := ⟨((146,-1022,365),(730,365,730),(-803,146,730)),3,1,0⟩
/-- Rotation entry 2302 in the panel certificates modulo 73. -/
noncomputable def e73x2302 : Entry := ⟨((-730,730,365),(730,803,-146),(365,-146,1022)),3,5,0⟩
/-- Rotation entry 2303 in the panel certificates modulo 73. -/
noncomputable def e73x2303 : Entry := ⟨((540,-855,-420),(120,540,-945),(-945,-420,-360)),0,0,31⟩
/-- Rotation entry 2304 in the panel certificates modulo 73. -/
noncomputable def e73x2304 : Entry := ⟨((-180,-855,660),(495,-660,-720),(-960,-180,-495)),0,0,48⟩
/-- Rotation entry 2305 in the panel certificates modulo 73. -/
noncomputable def e73x2305 : Entry := ⟨((-770,-770,115),(490,-605,-770),(-605,490,-770)),1,0,5⟩
/-- Rotation entry 2306 in the panel certificates modulo 73. -/
noncomputable def e73x2306 : Entry := ⟨((-1070,-35,-230),(205,370,-1010),(-110,1030,355)),1,0,22⟩
/-- Rotation entry 2307 in the panel certificates modulo 73. -/
noncomputable def e73x2307 : Entry := ⟨((-770,-755,190),(685,-530,670),(370,-590,-845)),1,0,63⟩
/-- Rotation entry 2308 in the panel certificates modulo 73. -/
noncomputable def e73x2308 : Entry := ⟨((-530,-590,-755),(670,-845,190),(685,370,-770)),1,0,67⟩
/-- Rotation entry 2309 in the panel certificates modulo 73. -/
noncomputable def e73x2309 : Entry := ⟨((-850,350,-595),(595,850,-350),(350,-595,-850)),1,0,69⟩
/-- Rotation entry 2310 in the panel certificates modulo 73. -/
noncomputable def e73x2310 : Entry := ⟨((-595,-350,-850),(-850,595,350),(-350,-850,595)),3,0,70⟩
/-- Rotation entry 2311 in the panel certificates modulo 73. -/
noncomputable def e73x2311 : Entry := ⟨((96,-972,495),(-153,-504,-960),(-1080,-15,180)),0,1,12⟩
/-- Rotation entry 2312 in the panel certificates modulo 73. -/
noncomputable def e73x2312 : Entry := ⟨((-540,-945,-120),(177,36,-1080),(-936,552,-135)),0,1,39⟩
/-- Rotation entry 2313 in the panel certificates modulo 73. -/
noncomputable def e73x2313 : Entry := ⟨((-1041,-288,180),(-288,441,-960),(-180,960,495)),0,1,56⟩
/-- Rotation entry 2314 in the panel certificates modulo 73. -/
noncomputable def e73x2314 : Entry := ⟨((-1080,15,-180),(-135,-792,744),(-120,756,783)),0,5,5⟩
/-- Rotation entry 2315 in the panel certificates modulo 73. -/
noncomputable def e73x2315 : Entry := ⟨((-180,180,1065),(-15,-1080,180),(-1080,-15,-180)),0,0,11⟩
/-- Rotation entry 2316 in the panel certificates modulo 73. -/
noncomputable def e73x2316 : Entry := ⟨((-540,-120,-945),(-420,-945,360),(-855,540,420)),0,0,22⟩
/-- Rotation entry 2317 in the panel certificates modulo 73. -/
noncomputable def e73x2317 : Entry := ⟨((-855,420,540),(420,-360,945),(540,945,120)),0,0,39⟩
/-- Rotation entry 2318 in the panel certificates modulo 73. -/
noncomputable def e73x2318 : Entry := ⟨((-755,70,790),(310,1030,205),(730,-365,730)),1,0,31⟩
/-- Rotation entry 2319 in the panel certificates modulo 73. -/
noncomputable def e73x2319 : Entry := ⟨((-530,-925,250),(-125,350,1030),(950,-470,275)),3,0,31⟩
/-- Rotation entry 2320 in the panel certificates modulo 73. -/
noncomputable def e73x2320 : Entry := ⟨((-576,432,-825),(660,-495,-720),(-657,-876,0)),0,1,58⟩
/-- Rotation entry 2321 in the panel certificates modulo 73. -/
noncomputable def e73x2321 : Entry := ⟨((-783,-744,-180),(-120,-135,1080),(756,-792,-15)),0,1,70⟩
/-- Rotation entry 2322 in the panel certificates modulo 73. -/
noncomputable def e73x2322 : Entry := ⟨((15,-504,-972),(-180,-960,495),(-1080,153,-96)),0,5,58⟩
/-- Rotation entry 2323 in the panel certificates modulo 73. -/
noncomputable def e73x2323 : Entry := ⟨((0,-1095,0),(720,0,-825),(825,0,720)),0,0,2⟩
/-- Rotation entry 2324 in the panel certificates modulo 73. -/
noncomputable def e73x2324 : Entry := ⟨((-660,-180,-855),(495,-960,-180),(720,495,-660)),0,0,50⟩
/-- Rotation entry 2325 in the panel certificates modulo 73. -/
noncomputable def e73x2325 : Entry := ⟨((-1080,-135,-120),(135,-120,-1080),(120,-1080,135)),0,0,73⟩
/-- Rotation entry 2326 in the panel certificates modulo 73. -/
noncomputable def e73x2326 : Entry := ⟨((-790,-755,-70),(730,-730,-365),(-205,310,-1030)),3,0,36⟩
/-- Rotation entry 2327 in the panel certificates modulo 73. -/
noncomputable def e73x2327 : Entry := ⟨((-1080,15,-180),(-120,756,783),(-135,-792,744)),0,5,5⟩
/-- Rotation entry 2328 in the panel certificates modulo 73. -/
noncomputable def e73x2328 : Entry := ⟨((-803,730,-146),(-146,-365,-1022),(-730,-730,365)),1,3,0⟩
/-- Rotation entry 2329 in the panel certificates modulo 73. -/
noncomputable def e73x2329 : Entry := ⟨((-803,146,-730),(730,365,-730),(-146,1022,365)),4,1,0⟩
/-- Rotation entry 2330 in the panel certificates modulo 73. -/
noncomputable def e73x2330 : Entry := ⟨((-146,-730,803),(365,730,730),(-1022,365,146)),4,3,0⟩
/-- Rotation entry 2331 in the panel certificates modulo 73. -/
noncomputable def e73x2331 : Entry := ⟨((-730,-146,-803),(730,365,-730),(365,-1022,-146)),4,5,0⟩
/-- Rotation entry 2332 in the panel certificates modulo 73. -/
noncomputable def e73x2332 : Entry := ⟨((-180,-855,-660),(-495,660,-720),(-960,-180,495)),0,0,65⟩
/-- Rotation entry 2333 in the panel certificates modulo 73. -/
noncomputable def e73x2333 : Entry := ⟨((70,-1030,-365),(-790,205,-730),(-755,-310,730)),3,0,4⟩
/-- Rotation entry 2334 in the panel certificates modulo 73. -/
noncomputable def e73x2334 : Entry := ⟨((-365,-730,730),(1030,-310,205),(70,755,790)),3,0,19⟩
/-- Rotation entry 2335 in the panel certificates modulo 73. -/
noncomputable def e73x2335 : Entry := ⟨((-135,-552,-936),(1080,36,-177),(-120,945,-540)),0,5,28⟩
/-- Rotation entry 2336 in the panel certificates modulo 73. -/
noncomputable def e73x2336 : Entry := ⟨((70,-946,547),(605,490,770),(-910,253,554)),3,5,11⟩
/-- Rotation entry 2337 in the panel certificates modulo 73. -/
noncomputable def e73x2337 : Entry := ⟨((730,-730,-365),(365,730,-730),(-730,-365,-730)),3,0,0⟩
/-- Rotation entry 2338 in the panel certificates modulo 73. -/
noncomputable def e73x2338 : Entry := ⟨((-365,-730,-730),(146,-803,730),(1022,-146,-365)),4,4,0⟩
/-- Rotation entry 2339 in the panel certificates modulo 73. -/
noncomputable def e73x2339 : Entry := ⟨((-660,720,495),(180,-495,960),(-855,-660,-180)),0,0,60⟩
/-- Rotation entry 2340 in the panel certificates modulo 73. -/
noncomputable def e73x2340 : Entry := ⟨((-35,230,-1070),(370,1010,205),(-1030,355,110)),3,0,28⟩
/-- Rotation entry 2341 in the panel certificates modulo 73. -/
noncomputable def e73x2341 : Entry := ⟨((-755,-190,-770),(-590,845,370),(-530,-670,685)),3,0,53⟩
/-- Rotation entry 2342 in the panel certificates modulo 73. -/
noncomputable def e73x2342 : Entry := ⟨((15,-1080,-180),(972,96,-495),(-504,153,-960)),0,1,5⟩
/-- Rotation entry 2343 in the panel certificates modulo 73. -/
noncomputable def e73x2343 : Entry := ⟨((-744,783,180),(135,-120,1080),(-792,-756,15)),0,1,69⟩
/-- Rotation entry 2344 in the panel certificates modulo 73. -/
noncomputable def e73x2344 : Entry := ⟨((-670,190,845),(835,-142,694),(-230,-1069,58)),3,5,69⟩
/-- Rotation entry 2345 in the panel certificates modulo 73. -/
noncomputable def e73x2345 : Entry := ⟨((146,-1022,365),(730,365,730),(803,-146,-730)),3,1,0⟩
/-- Rotation entry 2346 in the panel certificates modulo 73. -/
noncomputable def e73x2346 : Entry := ⟨((365,-1022,-146),(-730,-146,-803),(-730,-365,730)),4,5,0⟩
/-- Rotation entry 2347 in the panel certificates modulo 73. -/
noncomputable def e73x2347 : Entry := ⟨((-1080,-180,-15),(-180,1065,180),(-15,180,-1080)),0,0,8⟩
/-- Rotation entry 2348 in the panel certificates modulo 73. -/
noncomputable def e73x2348 : Entry := ⟨((-180,-1080,-15),(1065,-180,180),(-180,15,1080)),0,0,14⟩
/-- Rotation entry 2349 in the panel certificates modulo 73. -/
noncomputable def e73x2349 : Entry := ⟨((420,-855,540),(-360,420,945),(-945,-540,-120)),0,0,32⟩
/-- Rotation entry 2350 in the panel certificates modulo 73. -/
noncomputable def e73x2350 : Entry := ⟨((-205,-1070,110),(370,35,1030),(-1010,230,355)),3,0,46⟩
/-- Rotation entry 2351 in the panel certificates modulo 73. -/
noncomputable def e73x2351 : Entry := ⟨((-845,-670,190),(-370,685,770),(-590,530,-755)),3,0,68⟩
/-- Rotation entry 2352 in the panel certificates modulo 73. -/
noncomputable def e73x2352 : Entry := ⟨((530,-755,590),(-670,190,845),(-685,-770,-370)),3,0,69⟩
/-- Rotation entry 2353 in the panel certificates modulo 73. -/
noncomputable def e73x2353 : Entry := ⟨((-730,-365,730),(-730,730,-365),(365,730,730)),4,0,0⟩
/-- Rotation entry 2354 in the panel certificates modulo 73. -/
noncomputable def e73x2354 : Entry := ⟨((0,0,1095),(876,-657,0),(-657,-876,0)),0,1,0⟩
/-- Rotation entry 2355 in the panel certificates modulo 73. -/
noncomputable def e73x2355 : Entry := ⟨((365,-146,1022),(-730,730,365),(-730,-803,146)),3,5,0⟩
/-- Rotation entry 2356 in the panel certificates modulo 73. -/
noncomputable def e73x2356 : Entry := ⟨((-720,-825,0),(0,0,-1095),(-825,720,0)),0,0,4⟩
/-- Rotation entry 2357 in the panel certificates modulo 73. -/
noncomputable def e73x2357 : Entry := ⟨((360,-420,945),(420,-855,-540),(-945,-540,120)),0,0,30⟩
/-- Rotation entry 2358 in the panel certificates modulo 73. -/
noncomputable def e73x2358 : Entry := ⟨((120,-945,-540),(540,-420,855),(-945,-360,420)),0,0,34⟩
/-- Rotation entry 2359 in the panel certificates modulo 73. -/
noncomputable def e73x2359 : Entry := ⟨((360,-945,420),(-420,-540,-855),(-945,-120,540)),0,0,36⟩
/-- Rotation entry 2360 in the panel certificates modulo 73. -/
noncomputable def e73x2360 : Entry := ⟨((-180,-660,855),(960,-495,-180),(495,720,660)),0,0,63⟩
/-- Rotation entry 2361 in the panel certificates modulo 73. -/
noncomputable def e73x2361 : Entry := ⟨((-960,-495,-180),(495,-720,-660),(-180,660,-855)),0,0,66⟩
/-- Rotation entry 2362 in the panel certificates modulo 73. -/
noncomputable def e73x2362 : Entry := ⟨((-1030,70,365),(-205,790,-730),(-310,-755,-730)),3,0,1⟩
/-- Rotation entry 2363 in the panel certificates modulo 73. -/
noncomputable def e73x2363 : Entry := ⟨((-1030,250,275),(-125,530,-950),(-350,-925,-470)),3,0,50⟩
/-- Rotation entry 2364 in the panel certificates modulo 73. -/
noncomputable def e73x2364 : Entry := ⟨((-670,-845,-190),(685,-370,-770),(530,-590,755)),3,0,71⟩
/-- Rotation entry 2365 in the panel certificates modulo 73. -/
noncomputable def e73x2365 : Entry := ⟨((-350,-595,850),(850,350,595),(595,-850,-350)),3,0,72⟩
/-- Rotation entry 2366 in the panel certificates modulo 73. -/
noncomputable def e73x2366 : Entry := ⟨((-180,-960,495),(1080,-153,96),(15,-504,-972)),0,5,58⟩
/-- Rotation entry 2367 in the panel certificates modulo 73. -/
noncomputable def e73x2367 : Entry := ⟨((-845,422,-554),(-590,29,922),(-370,-1010,-205)),3,5,28⟩
/-- Rotation entry 2368 in the panel certificates modulo 73. -/
noncomputable def e73x2368 : Entry := ⟨((-365,730,730),(730,730,-365),(-730,365,-730)),1,0,0⟩
/-- Rotation entry 2369 in the panel certificates modulo 73. -/
noncomputable def e73x2369 : Entry := ⟨((-730,-365,-730),(-365,-730,730),(-730,730,365)),3,0,0⟩
/-- Rotation entry 2370 in the panel certificates modulo 73. -/
noncomputable def e73x2370 : Entry := ⟨((-730,-365,730),(-365,-730,-730),(730,-730,365)),4,0,0⟩
/-- Rotation entry 2371 in the panel certificates modulo 73. -/
noncomputable def e73x2371 : Entry := ⟨((-730,365,-730),(730,-146,-803),(-365,-1022,-146)),1,5,0⟩
/-- Rotation entry 2372 in the panel certificates modulo 73. -/
noncomputable def e73x2372 : Entry := ⟨((-876,-657,0),(657,-876,0),(0,0,-1095)),0,4,0⟩
/-- Rotation entry 2373 in the panel certificates modulo 73. -/
noncomputable def e73x2373 : Entry := ⟨((-825,0,720),(-720,0,-825),(0,1095,0)),0,0,3⟩
/-- Rotation entry 2374 in the panel certificates modulo 73. -/
noncomputable def e73x2374 : Entry := ⟨((15,180,1080),(180,1065,-180),(-1080,180,-15)),0,0,10⟩
/-- Rotation entry 2375 in the panel certificates modulo 73. -/
noncomputable def e73x2375 : Entry := ⟨((180,-180,1065),(1080,15,-180),(-15,-1080,-180)),0,0,12⟩
/-- Rotation entry 2376 in the panel certificates modulo 73. -/
noncomputable def e73x2376 : Entry := ⟨((-420,-945,360),(-540,-120,-945),(855,-540,-420)),0,0,22⟩
/-- Rotation entry 2377 in the panel certificates modulo 73. -/
noncomputable def e73x2377 : Entry := ⟨((120,-945,540),(-945,-360,-420),(-540,420,855)),0,0,28⟩
/-- Rotation entry 2378 in the panel certificates modulo 73. -/
noncomputable def e73x2378 : Entry := ⟨((420,-360,945),(855,-420,-540),(-540,-945,-120)),0,0,39⟩
/-- Rotation entry 2379 in the panel certificates modulo 73. -/
noncomputable def e73x2379 : Entry := ⟨((-420,-945,-360),(540,120,-945),(855,-540,420)),0,0,40⟩
/-- Rotation entry 2380 in the panel certificates modulo 73. -/
noncomputable def e73x2380 : Entry := ⟨((-495,-180,960),(-660,855,-180),(720,660,495)),0,0,46⟩
/-- Rotation entry 2381 in the panel certificates modulo 73. -/
noncomputable def e73x2381 : Entry := ⟨((-180,-855,660),(495,-660,-720),(960,180,495)),0,0,48⟩
/-- Rotation entry 2382 in the panel certificates modulo 73. -/
noncomputable def e73x2382 : Entry := ⟨((-495,960,180),(-660,-180,-855),(-720,-495,660)),0,0,50⟩
/-- Rotation entry 2383 in the panel certificates modulo 73. -/
noncomputable def e73x2383 : Entry := ⟨((-660,495,720),(-855,-180,-660),(-180,-960,495)),0,0,58⟩
/-- Rotation entry 2384 in the panel certificates modulo 73. -/
noncomputable def e73x2384 : Entry := ⟨((-660,-495,-720),(-180,960,-495),(-855,180,660)),0,0,59⟩
/-- Rotation entry 2385 in the panel certificates modulo 73. -/
noncomputable def e73x2385 : Entry := ⟨((120,-135,1080),(1080,-120,-135),(135,1080,120)),0,0,67⟩
/-- Rotation entry 2386 in the panel certificates modulo 73. -/
noncomputable def e73x2386 : Entry := ⟨((-120,-1080,-135),(-1080,135,-120),(-135,-120,1080)),0,0,68⟩
/-- Rotation entry 2387 in the panel certificates modulo 73. -/
noncomputable def e73x2387 : Entry := ⟨((-1080,-135,120),(120,-1080,-135),(-135,120,-1080)),0,0,69⟩
/-- Rotation entry 2388 in the panel certificates modulo 73. -/
noncomputable def e73x2388 : Entry := ⟨((-120,-135,1080),(1080,120,135),(-135,1080,120)),0,0,70⟩
/-- Rotation entry 2389 in the panel certificates modulo 73. -/
noncomputable def e73x2389 : Entry := ⟨((-790,-205,-730),(70,1030,-365),(-755,310,730)),1,0,1⟩
/-- Rotation entry 2390 in the panel certificates modulo 73. -/
noncomputable def e73x2390 : Entry := ⟨((605,-490,770),(-490,605,770),(-770,-770,115)),1,0,5⟩
/-- Rotation entry 2391 in the panel certificates modulo 73. -/
noncomputable def e73x2391 : Entry := ⟨((-250,-1030,275),(530,125,950),(925,-350,-470)),1,0,49⟩
/-- Rotation entry 2392 in the panel certificates modulo 73. -/
noncomputable def e73x2392 : Entry := ⟨((-950,-125,-530),(-275,1030,250),(-470,-350,925)),1,0,62⟩
/-- Rotation entry 2393 in the panel certificates modulo 73. -/
noncomputable def e73x2393 : Entry := ⟨((-755,-530,-590),(770,-685,-370),(-190,-670,845)),1,0,71⟩
/-- Rotation entry 2394 in the panel certificates modulo 73. -/
noncomputable def e73x2394 : Entry := ⟨((-855,-540,-420),(660,-828,-279),(-180,-471,972)),0,5,19⟩
/-- Rotation entry 2395 in the panel certificates modulo 73. -/
noncomputable def e73x2395 : Entry := ⟨((-1065,-252,-36),(-180,855,-660),(-180,636,873)),0,5,45⟩
/-- Rotation entry 2396 in the panel certificates modulo 73. -/
noncomputable def e73x2396 : Entry := ⟨((-855,180,-660),(540,-471,-828),(-420,-972,279)),0,5,56⟩
/-- Rotation entry 2397 in the panel certificates modulo 73. -/
noncomputable def e73x2397 : Entry := ⟨((0,0,1095),(876,-657,0),(657,876,0)),0,1,0⟩
/-- Rotation entry 2398 in the panel certificates modulo 73. -/
noncomputable def e73x2398 : Entry := ⟨((0,876,-657),(0,-657,-876),(-1095,0,0)),0,5,0⟩
/-- Rotation entry 2399 in the panel certificates modulo 73. -/
noncomputable def e73x2399 : Entry := ⟨((-146,730,803),(365,-730,730),(1022,365,-146)),2,3,0⟩
/-- Rotation entry 2400 in the panel certificates modulo 73. -/
noncomputable def e73x2400 : Entry := ⟨((146,1022,-365),(-803,-146,-730),(-730,365,730)),2,4,0⟩
/-- Rotation entry 2401 in the panel certificates modulo 73. -/
noncomputable def e73x2401 : Entry := ⟨((-180,1065,-180),(-1080,-180,15),(-15,180,1080)),0,0,7⟩
/-- Rotation entry 2402 in the panel certificates modulo 73. -/
noncomputable def e73x2402 : Entry := ⟨((-180,1065,180),(-15,180,-1080),(1080,180,15)),0,0,8⟩
/-- Rotation entry 2403 in the panel certificates modulo 73. -/
noncomputable def e73x2403 : Entry := ⟨((1080,-180,15),(-180,-1065,180),(15,180,1080)),0,0,10⟩
/-- Rotation entry 2404 in the panel certificates modulo 73. -/
noncomputable def e73x2404 : Entry := ⟨((1065,180,180),(180,15,-1080),(-180,1080,-15)),0,0,16⟩
/-- Rotation entry 2405 in the panel certificates modulo 73. -/
noncomputable def e73x2405 : Entry := ⟨((0,720,-825),(-1095,0,0),(0,825,720)),0,0,17⟩
/-- Rotation entry 2406 in the panel certificates modulo 73. -/
noncomputable def e73x2406 : Entry := ⟨((-540,945,-120),(-855,-420,540),(420,360,945)),0,0,20⟩
/-- Rotation entry 2407 in the panel certificates modulo 73. -/
noncomputable def e73x2407 : Entry := ⟨((420,855,540),(945,-540,120),(-360,-420,945)),0,0,23⟩
/-- Rotation entry 2408 in the panel certificates modulo 73. -/
noncomputable def e73x2408 : Entry := ⟨((-360,945,420),(-420,-540,855),(945,120,540)),0,0,26⟩
/-- Rotation entry 2409 in the panel certificates modulo 73. -/
noncomputable def e73x2409 : Entry := ⟨((-420,540,-855),(-945,120,540),(360,945,420)),0,0,27⟩
/-- Rotation entry 2410 in the panel certificates modulo 73. -/
noncomputable def e73x2410 : Entry := ⟨((120,540,945),(-945,-420,360),(540,-855,420)),0,0,29⟩
/-- Rotation entry 2411 in the panel certificates modulo 73. -/
noncomputable def e73x2411 : Entry := ⟨((-360,420,945),(420,-855,540),(945,540,120)),0,0,32⟩
/-- Rotation entry 2412 in the panel certificates modulo 73. -/
noncomputable def e73x2412 : Entry := ⟨((420,855,-540),(945,-540,-120),(360,420,945)),0,0,37⟩
/-- Rotation entry 2413 in the panel certificates modulo 73. -/
noncomputable def e73x2413 : Entry := ⟨((-420,945,360),(-855,-540,420),(540,-120,945)),0,0,41⟩
/-- Rotation entry 2414 in the panel certificates modulo 73. -/
noncomputable def e73x2414 : Entry := ⟨((-540,945,120),(-420,-360,945),(855,420,540)),0,0,42⟩
/-- Rotation entry 2415 in the panel certificates modulo 73. -/
noncomputable def e73x2415 : Entry := ⟨((495,960,180),(660,-180,-855),(-720,495,-660)),0,0,43⟩
/-- Rotation entry 2416 in the panel certificates modulo 73. -/
noncomputable def e73x2416 : Entry := ⟨((180,660,855),(-495,-720,660),(960,-495,180)),0,0,44⟩
/-- Rotation entry 2417 in the panel certificates modulo 73. -/
noncomputable def e73x2417 : Entry := ⟨((495,660,720),(960,-180,-495),(-180,855,-660)),0,0,45⟩
/-- Rotation entry 2418 in the panel certificates modulo 73. -/
noncomputable def e73x2418 : Entry := ⟨((720,495,660),(495,-960,180),(-660,-180,855)),0,0,51⟩
/-- Rotation entry 2419 in the panel certificates modulo 73. -/
noncomputable def e73x2419 : Entry := ⟨((660,855,180),(720,-660,495),(-495,180,960)),0,0,53⟩
/-- Rotation entry 2420 in the panel certificates modulo 73. -/
noncomputable def e73x2420 : Entry := ⟨((135,1080,120),(120,-135,1080),(-1080,120,135)),0,0,67⟩
/-- Rotation entry 2421 in the panel certificates modulo 73. -/
noncomputable def e73x2421 : Entry := ⟨((-120,1080,135),(-135,120,-1080),(-1080,-135,120)),0,0,69⟩
/-- Rotation entry 2422 in the panel certificates modulo 73. -/
noncomputable def e73x2422 : Entry := ⟨((120,1080,-135),(-135,-120,-1080),(-1080,135,120)),0,0,72⟩
/-- Rotation entry 2423 in the panel certificates modulo 73. -/
noncomputable def e73x2423 : Entry := ⟨((755,310,730),(-790,205,730),(-70,1030,-365)),4,0,4⟩
/-- Rotation entry 2424 in the panel certificates modulo 73. -/
noncomputable def e73x2424 : Entry := ⟨((595,650,650),(-650,-250,845),(-650,845,-250)),4,0,13⟩
/-- Rotation entry 2425 in the panel certificates modulo 73. -/
noncomputable def e73x2425 : Entry := ⟨((355,890,530),(790,-595,470),(670,230,-835)),4,0,22⟩
/-- Rotation entry 2426 in the panel certificates modulo 73. -/
noncomputable def e73x2426 : Entry := ⟨((530,355,-890),(-470,-790,-595),(-835,670,-230)),4,0,30⟩
/-- Rotation entry 2427 in the panel certificates modulo 73. -/
noncomputable def e73x2427 : Entry := ⟨((125,1030,-350),(-530,-250,-925),(950,-275,-470)),4,0,35⟩
/-- Rotation entry 2428 in the panel certificates modulo 73. -/
noncomputable def e73x2428 : Entry := ⟨((-275,950,470),(250,530,-925),(1030,125,350)),4,0,36⟩
/-- Rotation entry 2429 in the panel certificates modulo 73. -/
noncomputable def e73x2429 : Entry := ⟨((755,70,790),(-730,-365,730),(-310,1030,205)),4,0,38⟩
/-- Rotation entry 2430 in the panel certificates modulo 73. -/
noncomputable def e73x2430 : Entry := ⟨((-470,950,275),(-350,125,-1030),(925,530,-250)),4,0,40⟩
/-- Rotation entry 2431 in the panel certificates modulo 73. -/
noncomputable def e73x2431 : Entry := ⟨((-125,950,530),(-1030,-275,250),(-350,470,-925)),4,0,46⟩
/-- Rotation entry 2432 in the panel certificates modulo 73. -/
noncomputable def e73x2432 : Entry := ⟨((-590,845,-370),(-530,-670,-685),(755,190,-770)),4,0,47⟩
/-- Rotation entry 2433 in the panel certificates modulo 73. -/
noncomputable def e73x2433 : Entry := ⟨((470,-350,925),(950,-125,-530),(275,1030,250)),4,0,55⟩
/-- Rotation entry 2434 in the panel certificates modulo 73. -/
noncomputable def e73x2434 : Entry := ⟨((-670,685,-530),(-845,-370,590),(190,770,755)),4,0,58⟩
/-- Rotation entry 2435 in the panel certificates modulo 73. -/
noncomputable def e73x2435 : Entry := ⟨((190,755,770),(-670,-530,685),(-845,590,-370)),4,0,60⟩
/-- Rotation entry 2436 in the panel certificates modulo 73. -/
noncomputable def e73x2436 : Entry := ⟨((275,250,1030),(-470,-925,350),(950,-530,-125)),4,0,61⟩
/-- Rotation entry 2437 in the panel certificates modulo 73. -/
noncomputable def e73x2437 : Entry := ⟨((910,-70,605),(-130,-1085,70),(595,-130,-910)),4,0,63⟩
/-- Rotation entry 2438 in the panel certificates modulo 73. -/
noncomputable def e73x2438 : Entry := ⟨((355,230,1010),(110,-1070,205),(1030,35,-370)),4,0,64⟩
/-- Rotation entry 2439 in the panel certificates modulo 73. -/
noncomputable def e73x2439 : Entry := ⟨((350,850,595),(-850,595,-350),(-595,-350,850)),4,0,71⟩
/-- Rotation entry 2440 in the panel certificates modulo 73. -/
noncomputable def e73x2440 : Entry := ⟨((685,770,-370),(670,-190,845),(530,-755,-590)),4,0,73⟩
/-- Rotation entry 2441 in the panel certificates modulo 73. -/
noncomputable def e73x2441 : Entry := ⟨((15,1080,-180),(-972,96,495),(504,153,960)),0,4,11⟩
/-- Rotation entry 2442 in the panel certificates modulo 73. -/
noncomputable def e73x2442 : Entry := ⟨((849,-432,540),(-540,120,945),(432,999,120)),0,4,19⟩
/-- Rotation entry 2443 in the panel certificates modulo 73. -/
noncomputable def e73x2443 : Entry := ⟨((-495,660,720),(432,-576,825),(876,657,0)),0,4,48⟩
/-- Rotation entry 2444 in the panel certificates modulo 73. -/
noncomputable def e73x2444 : Entry := ⟨((828,471,-540),(-660,180,-855),(279,-972,-420)),0,4,54⟩
/-- Rotation entry 2445 in the panel certificates modulo 73. -/
noncomputable def e73x2445 : Entry := ⟨((-657,876,0),(-660,-495,720),(576,432,825)),0,4,56⟩
/-- Rotation entry 2446 in the panel certificates modulo 73. -/
noncomputable def e73x2446 : Entry := ⟨((-194,317,-1030),(790,-670,-355),(733,806,110)),4,4,5⟩
/-- Rotation entry 2447 in the panel certificates modulo 73. -/
noncomputable def e73x2447 : Entry := ⟨((730,730,365),(730,-365,-730),(-365,730,-730)),2,0,0⟩
/-- Rotation entry 2448 in the panel certificates modulo 73. -/
noncomputable def e73x2448 : Entry := ⟨((-120,135,1080),(-135,-1080,120),(1080,-120,135)),0,0,74⟩
/-- Rotation entry 2449 in the panel certificates modulo 73. -/
noncomputable def e73x2449 : Entry := ⟨((-230,890,-595),(-835,-530,-470),(-670,355,790)),4,0,9⟩
/-- Rotation entry 2450 in the panel certificates modulo 73. -/
noncomputable def e73x2450 : Entry := ⟨((755,790,70),(-730,730,-365),(310,-205,-1030)),4,0,25⟩
/-- Rotation entry 2451 in the panel certificates modulo 73. -/
noncomputable def e73x2451 : Entry := ⟨((-835,670,-230),(530,355,-890),(470,790,595)),4,0,30⟩
/-- Rotation entry 2452 in the panel certificates modulo 73. -/
noncomputable def e73x2452 : Entry := ⟨((-595,910,130),(-910,-605,70),(130,-70,1085)),4,0,45⟩
/-- Rotation entry 2453 in the panel certificates modulo 73. -/
noncomputable def e73x2453 : Entry := ⟨((35,370,1030),(230,-1010,355),(1070,205,-110)),4,0,57⟩
/-- Rotation entry 2454 in the panel certificates modulo 73. -/
noncomputable def e73x2454 : Entry := ⟨((370,590,845),(-770,755,-190),(-685,-530,670)),4,0,66⟩
/-- Rotation entry 2455 in the panel certificates modulo 73. -/
noncomputable def e73x2455 : Entry := ⟨((-153,504,960),(-96,-972,495),(-1080,15,-180)),0,4,5⟩
/-- Rotation entry 2456 in the panel certificates modulo 73. -/
noncomputable def e73x2456 : Entry := ⟨((-432,576,825),(-876,-657,0),(-495,660,-720)),0,4,65⟩
/-- Rotation entry 2457 in the panel certificates modulo 73. -/
noncomputable def e73x2457 : Entry := ⟨((1080,135,120),(36,552,-945),(-177,936,540)),0,4,73⟩
/-- Rotation entry 2458 in the panel certificates modulo 73. -/
noncomputable def e73x2458 : Entry := ⟨((749,718,-350),(118,-574,-925),(-790,595,-470)),4,4,22⟩
/-- Rotation entry 2459 in the panel certificates modulo 73. -/
noncomputable def e73x2459 : Entry := ⟨((-29,422,1010),(-922,-554,205),(-590,845,-370)),4,4,47⟩
/-- Rotation entry 2460 in the panel certificates modulo 73. -/
noncomputable def e73x2460 : Entry := ⟨((850,350,-595),(77,-986,-470),(686,-323,790)),4,4,68⟩
/-- Rotation entry 2461 in the panel certificates modulo 73. -/
noncomputable def e73x2461 : Entry := ⟨((-120,945,-540),(540,-420,-855),(-945,-360,-420)),0,0,28⟩
/-- Rotation entry 2462 in the panel certificates modulo 73. -/
noncomputable def e73x2462 : Entry := ⟨((-355,790,670),(530,-470,835),(-890,-595,230)),4,0,14⟩
/-- Rotation entry 2463 in the panel certificates modulo 73. -/
noncomputable def e73x2463 : Entry := ⟨((792,744,-135),(-15,-180,-1080),(-756,783,-120)),0,4,10⟩
/-- Rotation entry 2464 in the panel certificates modulo 73. -/
noncomputable def e73x2464 : Entry := ⟨((972,279,420),(-180,-660,855),(-471,828,540)),0,4,63⟩
/-- Rotation entry 2465 in the panel certificates modulo 73. -/
noncomputable def e73x2465 : Entry := ⟨((960,495,180),(153,96,-1080),(-504,972,15)),0,4,66⟩
/-- Rotation entry 2466 in the panel certificates modulo 73. -/
noncomputable def e73x2466 : Entry := ⟨((1042,194,275),(310,-205,-1030),(-131,1058,-250)),4,4,25⟩
/-- Rotation entry 2467 in the panel certificates modulo 73. -/
noncomputable def e73x2467 : Entry := ⟨((-790,730,205),(-755,-730,-310),(70,365,-1030)),4,0,3⟩
/-- Rotation entry 2468 in the panel certificates modulo 73. -/
noncomputable def e73x2468 : Entry := ⟨((755,790,70),(-310,205,1030),(730,-730,365)),4,0,25⟩
/-- Rotation entry 2469 in the panel certificates modulo 73. -/
noncomputable def e73x2469 : Entry := ⟨((1030,125,350),(250,530,-925),(-275,950,470)),4,0,36⟩
/-- Rotation entry 2470 in the panel certificates modulo 73. -/
noncomputable def e73x2470 : Entry := ⟨((370,35,-1030),(-1010,230,-355),(205,1070,110)),4,0,52⟩
/-- Rotation entry 2471 in the panel certificates modulo 73. -/
noncomputable def e73x2471 : Entry := ⟨((783,756,120),(-180,15,1080),(744,-792,135)),0,4,14⟩
/-- Rotation entry 2472 in the panel certificates modulo 73. -/
noncomputable def e73x2472 : Entry := ⟨((-849,432,-540),(-540,120,945),(432,999,120)),0,4,19⟩
/-- Rotation entry 2473 in the panel certificates modulo 73. -/
noncomputable def e73x2473 : Entry := ⟨((275,250,1030),(-946,-422,355),(-478,979,-110)),4,4,61⟩
/-- Rotation entry 2474 in the panel certificates modulo 73. -/
noncomputable def e73x2474 : Entry := ⟨((163,866,650),(190,-670,845),(1066,-13,-250)),4,4,74⟩
/-- Rotation entry 2475 in the panel certificates modulo 73. -/
noncomputable def e73x2475 : Entry := ⟨((-180,1065,180),(-1080,-180,-15),(15,-180,1080)),0,0,8⟩
/-- Rotation entry 2476 in the panel certificates modulo 73. -/
noncomputable def e73x2476 : Entry := ⟨((0,825,720),(1095,0,0),(0,-720,825)),0,0,17⟩
/-- Rotation entry 2477 in the panel certificates modulo 73. -/
noncomputable def e73x2477 : Entry := ⟨((0,720,825),(-1095,0,0),(0,-825,720)),0,0,18⟩
/-- Rotation entry 2478 in the panel certificates modulo 73. -/
noncomputable def e73x2478 : Entry := ⟨((-120,540,945),(945,-420,360),(540,855,-420)),0,0,24⟩
/-- Rotation entry 2479 in the panel certificates modulo 73. -/
noncomputable def e73x2479 : Entry := ⟨((180,960,495),(855,180,-660),(660,-495,720)),0,0,61⟩
/-- Rotation entry 2480 in the panel certificates modulo 73. -/
noncomputable def e73x2480 : Entry := ⟨((470,835,-530),(595,230,890),(-790,670,355)),4,0,5⟩
/-- Rotation entry 2481 in the panel certificates modulo 73. -/
noncomputable def e73x2481 : Entry := ⟨((135,744,-792),(-120,-783,-756),(1080,-180,15)),0,6,10⟩
/-- Rotation entry 2482 in the panel certificates modulo 73. -/
noncomputable def e73x2482 : Entry := ⟨((120,756,-783),(135,-792,-744),(-1080,-15,-180)),0,6,11⟩
/-- Rotation entry 2483 in the panel certificates modulo 73. -/
noncomputable def e73x2483 : Entry := ⟨((-120,945,540),(1080,36,177),(-135,-552,936)),0,6,34⟩
/-- Rotation entry 2484 in the panel certificates modulo 73. -/
noncomputable def e73x2484 : Entry := ⟨((-495,660,720),(-720,-792,231),(-660,369,-792)),0,6,48⟩
/-- Rotation entry 2485 in the panel certificates modulo 73. -/
noncomputable def e73x2485 : Entry := ⟨((15,504,-972),(180,-960,-495),(1080,153,96)),0,6,56⟩
/-- Rotation entry 2486 in the panel certificates modulo 73. -/
noncomputable def e73x2486 : Entry := ⟨((-180,636,-873),(1065,252,-36),(-180,855,660)),0,6,64⟩
/-- Rotation entry 2487 in the panel certificates modulo 73. -/
noncomputable def e73x2487 : Entry := ⟨((-180,660,-855),(1065,-36,-252),(180,873,636)),0,6,66⟩
/-- Rotation entry 2488 in the panel certificates modulo 73. -/
noncomputable def e73x2488 : Entry := ⟨((540,936,177),(120,135,-1080),(945,-552,36)),0,6,70⟩
/-- Rotation entry 2489 in the panel certificates modulo 73. -/
noncomputable def e73x2489 : Entry := ⟨((15,756,792),(180,-783,744),(-1080,-120,135)),0,6,71⟩
/-- Rotation entry 2490 in the panel certificates modulo 73. -/
noncomputable def e73x2490 : Entry := ⟨((530,685,670),(250,-838,659),(-925,166,562)),4,6,54⟩
/-- Rotation entry 2491 in the panel certificates modulo 73. -/
noncomputable def e73x2491 : Entry := ⟨((650,826,307),(-595,130,910),(650,-707,526)),4,6,63⟩
/-- Rotation entry 2492 in the panel certificates modulo 73. -/
noncomputable def e73x2492 : Entry := ⟨((540,120,945),(855,-540,-420),(-420,-945,360)),0,0,22⟩
/-- Rotation entry 2493 in the panel certificates modulo 73. -/
noncomputable def e73x2493 : Entry := ⟨((-180,960,495),(660,495,-720),(-855,180,-660)),0,0,56⟩
/-- Rotation entry 2494 in the panel certificates modulo 73. -/
noncomputable def e73x2494 : Entry := ⟨((-135,1080,-120),(1080,120,-135),(120,135,1080)),0,0,71⟩
/-- Rotation entry 2495 in the panel certificates modulo 73. -/
noncomputable def e73x2495 : Entry := ⟨((-670,790,355),(-230,-595,890),(835,470,530)),4,0,6⟩
/-- Rotation entry 2496 in the panel certificates modulo 73. -/
noncomputable def e73x2496 : Entry := ⟨((-670,355,790),(230,-890,595),(-835,-530,-470)),4,0,9⟩
/-- Rotation entry 2497 in the panel certificates modulo 73. -/
noncomputable def e73x2497 : Entry := ⟨((670,-190,845),(685,770,-370),(-530,755,590)),4,0,73⟩
/-- Rotation entry 2498 in the panel certificates modulo 73. -/
noncomputable def e73x2498 : Entry := ⟨((1080,36,177),(135,552,-936),(-120,945,540)),0,6,34⟩
/-- Rotation entry 2499 in the panel certificates modulo 73. -/
noncomputable def e73x2499 : Entry := ⟨((-1065,252,-36),(-180,-636,873),(180,855,660)),0,6,65⟩
/-- Rotation entry 2500 in the panel certificates modulo 73. -/
noncomputable def e73x2500 : Entry := ⟨((-495,-180,960),(660,-855,180),(720,660,495)),0,0,46⟩
/-- Rotation entry 2501 in the panel certificates modulo 73. -/
noncomputable def e73x2501 : Entry := ⟨((70,-130,1085),(-605,-910,-70),(-910,595,130)),4,0,56⟩
/-- Rotation entry 2502 in the panel certificates modulo 73. -/
noncomputable def e73x2502 : Entry := ⟨((790,509,-562),(730,-730,365),(205,638,866)),4,6,25⟩
/-- Rotation entry 2503 in the panel certificates modulo 73. -/
noncomputable def e73x2503 : Entry := ⟨((-730,730,-365),(-146,365,1022),(803,730,-146)),4,2,0⟩
/-- Rotation entry 2504 in the panel certificates modulo 73. -/
noncomputable def e73x2504 : Entry := ⟨((-15,1080,180),(1080,-15,180),(-180,-180,1065)),0,0,5⟩
/-- Rotation entry 2505 in the panel certificates modulo 73. -/
noncomputable def e73x2505 : Entry := ⟨((-945,360,420),(-420,-1008,-81),(-360,231,-1008)),0,6,25⟩
/-- Rotation entry 2506 in the panel certificates modulo 73. -/
noncomputable def e73x2506 : Entry := ⟨((180,180,1065),(-1080,15,180),(15,-1080,180)),0,0,6⟩
/-- Rotation entry 2507 in the panel certificates modulo 73. -/
noncomputable def e73x2507 : Entry := ⟨((-650,845,-250),(-650,-250,845),(595,650,650)),4,0,13⟩
/-- Rotation entry 2508 in the panel certificates modulo 73. -/
noncomputable def e73x2508 : Entry := ⟨((-180,-180,1065),(660,-873,-36),(855,636,252)),0,6,5⟩
/-- Rotation entry 2509 in the panel certificates modulo 73. -/
noncomputable def e73x2509 : Entry := ⟨((230,835,670),(-1010,-58,419),(-355,706,-758)),4,6,28⟩
/-- Rotation entry 2510 in the panel certificates modulo 73. -/
noncomputable def e73x2510 : Entry := ⟨((350,931,-458),(-125,-442,-994),(-1030,370,-35)),4,6,49⟩
/-- Rotation entry 2511 in the panel certificates modulo 73. -/
noncomputable def e73x2511 : Entry := ⟨((890,541,-338),(530,-950,-125),(-355,-62,-1034)),4,6,65⟩
/-- Rotation entry 2512 in the panel certificates modulo 73. -/
noncomputable def e73x2512 : Entry := ⟨((-230,266,1037),(595,-850,350),(-890,-637,-34)),4,6,68⟩
/-- Rotation entry 2513 in the panel certificates modulo 73. -/
noncomputable def e73x2513 : Entry := ⟨((-420,540,855),(945,-120,540),(360,945,-420)),0,0,33⟩
/-- Rotation entry 2514 in the panel certificates modulo 73. -/
noncomputable def e73x2514 : Entry := ⟨((-720,495,660),(-660,180,-855),(-495,-960,180)),0,0,54⟩
/-- Rotation entry 2515 in the panel certificates modulo 73. -/
noncomputable def e73x2515 : Entry := ⟨((490,605,770),(770,-770,115),(-605,-490,770)),4,0,12⟩
/-- Rotation entry 2516 in the panel certificates modulo 73. -/
noncomputable def e73x2516 : Entry := ⟨((660,36,873),(-855,252,636),(180,1065,-180)),0,5,10⟩
/-- Rotation entry 2517 in the panel certificates modulo 73. -/
noncomputable def e73x2517 : Entry := ⟨((120,945,-540),(-1080,36,-177),(-135,552,936)),0,5,25⟩
/-- Rotation entry 2518 in the panel certificates modulo 73. -/
noncomputable def e73x2518 : Entry := ⟨((945,360,-420),(-360,-231,-1008),(-420,1008,-81)),0,5,34⟩
/-- Rotation entry 2519 in the panel certificates modulo 73. -/
noncomputable def e73x2519 : Entry := ⟨((180,855,-660),(-180,-636,-873),(-1065,252,36)),0,5,48⟩
/-- Rotation entry 2520 in the panel certificates modulo 73. -/
noncomputable def e73x2520 : Entry := ⟨((720,792,231),(660,-369,-792),(-495,660,-720)),0,5,65⟩
/-- Rotation entry 2521 in the panel certificates modulo 73. -/
noncomputable def e73x2521 : Entry := ⟨((-495,720,660),(720,-231,792),(660,792,-369)),0,5,66⟩
/-- Rotation entry 2522 in the panel certificates modulo 73. -/
noncomputable def e73x2522 : Entry := ⟨((15,792,756),(-180,-744,783),(-1080,135,-120)),0,5,68⟩
/-- Rotation entry 2523 in the panel certificates modulo 73. -/
noncomputable def e73x2523 : Entry := ⟨((-720,231,792),(-660,-792,-369),(-495,720,-660)),0,6,49⟩
/-- Rotation entry 2524 in the panel certificates modulo 73. -/
noncomputable def e73x2524 : Entry := ⟨((755,154,778),(190,-1078,29),(770,115,-770)),4,6,10⟩
/-- Rotation entry 2525 in the panel certificates modulo 73. -/
noncomputable def e73x2525 : Entry := ⟨((0,1095,0),(657,0,876),(-876,0,657)),0,2,0⟩
/-- Rotation entry 2526 in the panel certificates modulo 73. -/
noncomputable def e73x2526 : Entry := ⟨((0,657,876),(0,876,-657),(1095,0,0)),0,5,0⟩
/-- Rotation entry 2527 in the panel certificates modulo 73. -/
noncomputable def e73x2527 : Entry := ⟨((180,180,1065),(1080,-15,-180),(15,-1080,180)),0,0,6⟩
/-- Rotation entry 2528 in the panel certificates modulo 73. -/
noncomputable def e73x2528 : Entry := ⟨((-420,945,-360),(855,540,420),(-540,120,945)),0,0,19⟩
/-- Rotation entry 2529 in the panel certificates modulo 73. -/
noncomputable def e73x2529 : Entry := ⟨((-660,855,180),(720,660,-495),(495,180,960)),0,0,52⟩
/-- Rotation entry 2530 in the panel certificates modulo 73. -/
noncomputable def e73x2530 : Entry := ⟨((-180,960,495),(660,495,-720),(855,-180,660)),0,0,56⟩
/-- Rotation entry 2531 in the panel certificates modulo 73. -/
noncomputable def e73x2531 : Entry := ⟨((205,790,730),(1030,70,-365),(310,-755,730)),1,0,4⟩
/-- Rotation entry 2532 in the panel certificates modulo 73. -/
noncomputable def e73x2532 : Entry := ⟨((-595,890,230),(-790,-355,-670),(470,530,-835)),1,0,10⟩
/-- Rotation entry 2533 in the panel certificates modulo 73. -/
noncomputable def e73x2533 : Entry := ⟨((790,670,355),(595,-230,-890),(-470,835,-530)),1,0,12⟩
/-- Rotation entry 2534 in the panel certificates modulo 73. -/
noncomputable def e73x2534 : Entry := ⟨((-115,770,770),(770,605,-490),(770,-490,605)),1,0,13⟩
/-- Rotation entry 2535 in the panel certificates modulo 73. -/
noncomputable def e73x2535 : Entry := ⟨((-230,835,670),(-890,-530,355),(595,-470,790)),1,0,25⟩
/-- Rotation entry 2536 in the panel certificates modulo 73. -/
noncomputable def e73x2536 : Entry := ⟨((230,35,1070),(1010,-370,-205),(-355,-1030,110)),1,0,26⟩
/-- Rotation entry 2537 in the panel certificates modulo 73. -/
noncomputable def e73x2537 : Entry := ⟨((-755,70,790),(-310,-1030,-205),(730,-365,730)),1,0,31⟩
/-- Rotation entry 2538 in the panel certificates modulo 73. -/
noncomputable def e73x2538 : Entry := ⟨((-125,1030,-350),(-950,-275,-470),(-530,250,925)),1,0,34⟩
/-- Rotation entry 2539 in the panel certificates modulo 73. -/
noncomputable def e73x2539 : Entry := ⟨((-365,730,730),(70,-755,790),(1030,310,205)),1,0,40⟩
/-- Rotation entry 2540 in the panel certificates modulo 73. -/
noncomputable def e73x2540 : Entry := ⟨((530,125,950),(-250,-1030,275),(-925,350,470)),1,0,49⟩
/-- Rotation entry 2541 in the panel certificates modulo 73. -/
noncomputable def e73x2541 : Entry := ⟨((-130,1085,-70),(-595,-130,-910),(-910,-70,605)),1,0,66⟩
/-- Rotation entry 2542 in the panel certificates modulo 73. -/
noncomputable def e73x2542 : Entry := ⟨((590,530,755),(-370,-685,770),(845,-670,-190)),1,0,73⟩
/-- Rotation entry 2543 in the panel certificates modulo 73. -/
noncomputable def e73x2543 : Entry := ⟨((-275,950,-470),(-250,-530,-925),(1030,125,-350)),3,0,26⟩
/-- Rotation entry 2544 in the panel certificates modulo 73. -/
noncomputable def e73x2544 : Entry := ⟨((-125,350,1030),(-530,-925,250),(-950,470,-275)),3,0,31⟩
/-- Rotation entry 2545 in the panel certificates modulo 73. -/
noncomputable def e73x2545 : Entry := ⟨((205,-310,1030),(790,755,70),(-730,730,365)),3,0,36⟩
/-- Rotation entry 2546 in the panel certificates modulo 73. -/
noncomputable def e73x2546 : Entry := ⟨((-530,950,-125),(925,470,-350),(250,275,1030)),3,0,48⟩
/-- Rotation entry 2547 in the panel certificates modulo 73. -/
noncomputable def e73x2547 : Entry := ⟨((770,190,755),(-370,-845,590),(-685,670,530)),3,0,65⟩
/-- Rotation entry 2548 in the panel certificates modulo 73. -/
noncomputable def e73x2548 : Entry := ⟨((-825,720,0),(576,660,-657),(432,495,876)),0,2,4⟩
/-- Rotation entry 2549 in the panel certificates modulo 73. -/
noncomputable def e73x2549 : Entry := ⟨((-636,855,252),(-180,180,-1065),(-873,-660,36)),0,2,12⟩
/-- Rotation entry 2550 in the panel certificates modulo 73. -/
noncomputable def e73x2550 : Entry := ⟨((252,855,636),(36,-660,873),(1065,-180,-180)),0,2,13⟩
/-- Rotation entry 2551 in the panel certificates modulo 73. -/
noncomputable def e73x2551 : Entry := ⟨((-432,540,849),(999,120,432),(-120,-945,540)),0,2,25⟩
/-- Rotation entry 2552 in the panel certificates modulo 73. -/
noncomputable def e73x2552 : Entry := ⟨((-420,855,540),(-279,-660,828),(-972,-180,-471)),0,2,30⟩
/-- Rotation entry 2553 in the panel certificates modulo 73. -/
noncomputable def e73x2553 : Entry := ⟨((999,-120,432),(-432,-540,849),(-120,945,540)),0,2,34⟩
/-- Rotation entry 2554 in the panel certificates modulo 73. -/
noncomputable def e73x2554 : Entry := ⟨((540,855,420),(471,180,-972),(828,-660,279)),0,2,38⟩
/-- Rotation entry 2555 in the panel certificates modulo 73. -/
noncomputable def e73x2555 : Entry := ⟨((420,945,360),(-81,420,-1008),(-1008,360,231)),0,2,40⟩
/-- Rotation entry 2556 in the panel certificates modulo 73. -/
noncomputable def e73x2556 : Entry := ⟨((180,855,-660),(972,-420,-279),(471,540,828)),0,2,48⟩
/-- Rotation entry 2557 in the panel certificates modulo 73. -/
noncomputable def e73x2557 : Entry := ⟨((-876,0,657),(495,-720,660),(432,825,576)),0,2,49⟩
/-- Rotation entry 2558 in the panel certificates modulo 73. -/
noncomputable def e73x2558 : Entry := ⟨((-153,1080,96),(960,180,-495),(-504,15,-972)),0,2,65⟩
/-- Rotation entry 2559 in the panel certificates modulo 73. -/
noncomputable def e73x2559 : Entry := ⟨((-288,180,1041),(441,-960,288),(-960,-495,-180)),0,2,66⟩
/-- Rotation entry 2560 in the panel certificates modulo 73. -/
noncomputable def e73x2560 : Entry := ⟨((-120,1080,-135),(756,-15,-792),(783,180,744)),0,2,73⟩
/-- Rotation entry 2561 in the panel certificates modulo 73. -/
noncomputable def e73x2561 : Entry := ⟨((307,910,526),(-650,595,-650),(826,130,-707)),1,2,9⟩
/-- Rotation entry 2562 in the panel certificates modulo 73. -/
noncomputable def e73x2562 : Entry := ⟨((562,925,166),(659,-250,-838),(670,-530,685)),1,2,57⟩
/-- Rotation entry 2563 in the panel certificates modulo 73. -/
noncomputable def e73x2563 : Entry := ⟨((-586,925,2),(-398,-250,-989),(-835,-530,470)),3,2,10⟩
/-- Rotation entry 2564 in the panel certificates modulo 73. -/
noncomputable def e73x2564 : Entry := ⟨((275,1030,-250),(946,-355,-422),(478,110,979)),3,2,57⟩
/-- Rotation entry 2565 in the panel certificates modulo 73. -/
noncomputable def e73x2565 : Entry := ⟨((96,495,-972),(-1080,180,-15),(153,960,504)),0,2,10⟩
/-- Rotation entry 2566 in the panel certificates modulo 73. -/
noncomputable def e73x2566 : Entry := ⟨((945,420,360),(228,-945,504),(-504,360,903)),0,2,31⟩
/-- Rotation entry 2567 in the panel certificates modulo 73. -/
noncomputable def e73x2567 : Entry := ⟨((-120,945,540),(999,-120,432),(432,540,-849)),0,2,34⟩
/-- Rotation entry 2568 in the panel certificates modulo 73. -/
noncomputable def e73x2568 : Entry := ⟨((-972,-15,504),(-495,-180,-960),(-96,1080,-153)),0,2,52⟩
/-- Rotation entry 2569 in the panel certificates modulo 73. -/
noncomputable def e73x2569 : Entry := ⟨((-873,-180,636),(660,-180,855),(-36,1065,252)),0,2,54⟩
/-- Rotation entry 2570 in the panel certificates modulo 73. -/
noncomputable def e73x2570 : Entry := ⟨((-432,825,-576),(-495,-720,-660),(876,0,-657)),0,2,63⟩
/-- Rotation entry 2571 in the panel certificates modulo 73. -/
noncomputable def e73x2571 : Entry := ⟨((730,-365,-730),(730,730,365),(365,-730,730)),2,0,0⟩
/-- Rotation entry 2572 in the panel certificates modulo 73. -/
noncomputable def e73x2572 : Entry := ⟨((-365,-730,730),(-730,-365,-730),(730,-730,-365)),3,0,0⟩
/-- Rotation entry 2573 in the panel certificates modulo 73. -/
noncomputable def e73x2573 : Entry := ⟨((-365,-730,-730),(-730,-365,730),(-730,730,-365)),4,0,0⟩
/-- Rotation entry 2574 in the panel certificates modulo 73. -/
noncomputable def e73x2574 : Entry := ⟨((0,-876,-657),(1095,0,0),(0,-657,876)),0,6,0⟩
/-- Rotation entry 2575 in the panel certificates modulo 73. -/
noncomputable def e73x2575 : Entry := ⟨((720,-825,0),(825,720,0),(0,0,1095)),0,0,1⟩
/-- Rotation entry 2576 in the panel certificates modulo 73. -/
noncomputable def e73x2576 : Entry := ⟨((180,-15,-1080),(-1065,180,-180),(-180,-1080,-15)),0,0,14⟩
/-- Rotation entry 2577 in the panel certificates modulo 73. -/
noncomputable def e73x2577 : Entry := ⟨((180,15,-1080),(1065,180,180),(180,-1080,15)),0,0,16⟩
/-- Rotation entry 2578 in the panel certificates modulo 73. -/
noncomputable def e73x2578 : Entry := ⟨((0,-825,720),(1095,0,0),(0,-720,-825)),0,0,18⟩
/-- Rotation entry 2579 in the panel certificates modulo 73. -/
noncomputable def e73x2579 : Entry := ⟨((420,-360,-945),(540,945,-120),(-855,420,-540)),0,0,21⟩
/-- Rotation entry 2580 in the panel certificates modulo 73. -/
noncomputable def e73x2580 : Entry := ⟨((-420,-540,855),(-360,945,420),(-945,-120,-540)),0,0,26⟩
/-- Rotation entry 2581 in the panel certificates modulo 73. -/
noncomputable def e73x2581 : Entry := ⟨((-420,-540,-855),(-945,-120,540),(-360,945,-420)),0,0,36⟩
/-- Rotation entry 2582 in the panel certificates modulo 73. -/
noncomputable def e73x2582 : Entry := ⟨((945,-540,-120),(420,855,-540),(-360,-420,-945)),0,0,37⟩
/-- Rotation entry 2583 in the panel certificates modulo 73. -/
noncomputable def e73x2583 : Entry := ⟨((-540,-855,-420),(-120,540,-945),(-945,420,360)),0,0,38⟩
/-- Rotation entry 2584 in the panel certificates modulo 73. -/
noncomputable def e73x2584 : Entry := ⟨((420,-360,945),(-855,420,540),(-540,-945,-120)),0,0,39⟩
/-- Rotation entry 2585 in the panel certificates modulo 73. -/
noncomputable def e73x2585 : Entry := ⟨((-660,-720,-495),(180,495,-960),(855,-660,-180)),0,0,57⟩
/-- Rotation entry 2586 in the panel certificates modulo 73. -/
noncomputable def e73x2586 : Entry := ⟨((660,-495,720),(-855,-180,660),(-180,-960,-495)),0,0,61⟩
/-- Rotation entry 2587 in the panel certificates modulo 73. -/
noncomputable def e73x2587 : Entry := ⟨((-835,-470,-530),(230,595,-890),(-670,790,355)),4,0,6⟩
/-- Rotation entry 2588 in the panel certificates modulo 73. -/
noncomputable def e73x2588 : Entry := ⟨((770,-770,115),(490,605,770),(605,490,-770)),4,0,12⟩
/-- Rotation entry 2589 in the panel certificates modulo 73. -/
noncomputable def e73x2589 : Entry := ⟨((205,-370,1010),(-1070,35,230),(-110,-1030,-355)),4,0,19⟩
/-- Rotation entry 2590 in the panel certificates modulo 73. -/
noncomputable def e73x2590 : Entry := ⟨((275,-470,-950),(250,-925,530),(-1030,-350,-125)),4,0,23⟩
/-- Rotation entry 2591 in the panel certificates modulo 73. -/
noncomputable def e73x2591 : Entry := ⟨((35,-1070,-230),(-370,205,-1010),(1030,110,-355)),4,0,24⟩
/-- Rotation entry 2592 in the panel certificates modulo 73. -/
noncomputable def e73x2592 : Entry := ⟨((-835,-230,670),(530,-890,355),(-470,-595,-790)),4,0,33⟩
/-- Rotation entry 2593 in the panel certificates modulo 73. -/
noncomputable def e73x2593 : Entry := ⟨((-530,-250,-925),(125,1030,-350),(-950,275,470)),4,0,35⟩
/-- Rotation entry 2594 in the panel certificates modulo 73. -/
noncomputable def e73x2594 : Entry := ⟨((370,-1030,35),(-205,-110,-1070),(-1010,-355,230)),4,0,43⟩
/-- Rotation entry 2595 in the panel certificates modulo 73. -/
noncomputable def e73x2595 : Entry := ⟨((-910,-605,70),(-595,910,130),(-130,70,-1085)),4,0,45⟩
/-- Rotation entry 2596 in the panel certificates modulo 73. -/
noncomputable def e73x2596 : Entry := ⟨((-605,-910,-70),(70,-130,1085),(910,-595,-130)),4,0,56⟩
/-- Rotation entry 2597 in the panel certificates modulo 73. -/
noncomputable def e73x2597 : Entry := ⟨((-845,-190,-670),(-590,755,530),(370,770,-685)),4,0,67⟩
/-- Rotation entry 2598 in the panel certificates modulo 73. -/
noncomputable def e73x2598 : Entry := ⟨((755,-590,-530),(-190,-845,670),(-770,-370,-685)),4,0,69⟩
/-- Rotation entry 2599 in the panel certificates modulo 73. -/
noncomputable def e73x2599 : Entry := ⟨((177,-1080,36),(540,120,945),(-936,-135,552)),0,2,22⟩
/-- Rotation entry 2600 in the panel certificates modulo 73. -/
noncomputable def e73x2600 : Entry := ⟨((-873,-180,636),(660,-180,855),(36,-1065,-252)),0,2,54⟩
/-- Rotation entry 2601 in the panel certificates modulo 73. -/
noncomputable def e73x2601 : Entry := ⟨((552,-36,-945),(-936,-177,-540),(135,-1080,120)),0,4,71⟩
/-- Rotation entry 2602 in the panel certificates modulo 73. -/
noncomputable def e73x2602 : Entry := ⟨((118,-574,-925),(749,718,-350),(790,-595,470)),4,4,22⟩
/-- Rotation entry 2603 in the panel certificates modulo 73. -/
noncomputable def e73x2603 : Entry := ⟨((15,-180,-1080),(1080,180,-15),(-180,1065,-180)),0,0,7⟩
/-- Rotation entry 2604 in the panel certificates modulo 73. -/
noncomputable def e73x2604 : Entry := ⟨((-790,595,-470),(-670,-230,835),(-355,-890,-530)),4,0,22⟩
/-- Rotation entry 2605 in the panel certificates modulo 73. -/
noncomputable def e73x2605 : Entry := ⟨((-790,-470,595),(355,530,890),(-670,835,-230)),4,0,39⟩
/-- Rotation entry 2606 in the panel certificates modulo 73. -/
noncomputable def e73x2606 : Entry := ⟨((-1085,-70,-130),(-130,910,595),(70,605,-910)),4,0,53⟩
/-- Rotation entry 2607 in the panel certificates modulo 73. -/
noncomputable def e73x2607 : Entry := ⟨((-605,-910,-70),(910,-595,-130),(70,-130,1085)),4,0,56⟩
/-- Rotation entry 2608 in the panel certificates modulo 73. -/
noncomputable def e73x2608 : Entry := ⟨((110,-1070,205),(355,230,1010),(-1030,-35,370)),4,0,64⟩
/-- Rotation entry 2609 in the panel certificates modulo 73. -/
noncomputable def e73x2609 : Entry := ⟨((-576,-660,657),(432,495,876),(-825,720,0)),0,2,4⟩
/-- Rotation entry 2610 in the panel certificates modulo 73. -/
noncomputable def e73x2610 : Entry := ⟨((420,-945,360),(1008,360,-231),(-81,-420,-1008)),0,2,19⟩
/-- Rotation entry 2611 in the panel certificates modulo 73. -/
noncomputable def e73x2611 : Entry := ⟨((-783,180,-744),(120,1080,135),(-756,-15,792)),0,2,68⟩
/-- Rotation entry 2612 in the panel certificates modulo 73. -/
noncomputable def e73x2612 : Entry := ⟨((177,-540,936),(-1080,-120,135),(36,-945,-552)),0,2,71⟩
/-- Rotation entry 2613 in the panel certificates modulo 73. -/
noncomputable def e73x2613 : Entry := ⟨((0,0,-1095),(1092,-81,0),(-81,-1092,0)),0,4,4⟩
/-- Rotation entry 2614 in the panel certificates modulo 73. -/
noncomputable def e73x2614 : Entry := ⟨((-15,-1080,-180),(504,153,-960),(-972,96,-495)),0,4,12⟩
/-- Rotation entry 2615 in the panel certificates modulo 73. -/
noncomputable def e73x2615 : Entry := ⟨((792,-756,15),(135,120,-1080),(-744,-783,-180)),0,4,68⟩
/-- Rotation entry 2616 in the panel certificates modulo 73. -/
noncomputable def e73x2616 : Entry := ⟨((-936,-177,-540),(-552,36,945),(-135,1080,-120)),0,4,71⟩
/-- Rotation entry 2617 in the panel certificates modulo 73. -/
noncomputable def e73x2617 : Entry := ⟨((98,-914,595),(211,602,890),(1070,-35,-230)),4,4,19⟩
/-- Rotation entry 2618 in the panel certificates modulo 73. -/
noncomputable def e73x2618 : Entry := ⟨((365,-730,730),(-146,730,803),(-1022,-365,146)),2,3,0⟩
/-- Rotation entry 2619 in the panel certificates modulo 73. -/
noncomputable def e73x2619 : Entry := ⟨((-803,-146,-730),(146,1022,-365),(730,-365,-730)),2,4,0⟩
/-- Rotation entry 2620 in the panel certificates modulo 73. -/
noncomputable def e73x2620 : Entry := ⟨((-670,-790,355),(-835,470,-530),(-230,595,890)),2,0,12⟩
/-- Rotation entry 2621 in the panel certificates modulo 73. -/
noncomputable def e73x2621 : Entry := ⟨((-350,-125,-1030),(470,950,-275),(925,-530,-250)),2,0,19⟩
/-- Rotation entry 2622 in the panel certificates modulo 73. -/
noncomputable def e73x2622 : Entry := ⟨((365,-730,730),(1030,310,-205),(70,-755,-790)),2,0,22⟩
/-- Rotation entry 2623 in the panel certificates modulo 73. -/
noncomputable def e73x2623 : Entry := ⟨((-205,-1030,310),(730,-365,-730),(790,70,755)),2,0,23⟩
/-- Rotation entry 2624 in the panel certificates modulo 73. -/
noncomputable def e73x2624 : Entry := ⟨((230,-670,835),(890,-355,-530),(-595,-790,-470)),2,0,24⟩
/-- Rotation entry 2625 in the panel certificates modulo 73. -/
noncomputable def e73x2625 : Entry := ⟨((-530,250,-925),(950,275,-470),(125,-1030,-350)),2,0,28⟩
/-- Rotation entry 2626 in the panel certificates modulo 73. -/
noncomputable def e73x2626 : Entry := ⟨((205,310,-1030),(-790,755,70),(-730,-730,-365)),2,0,33⟩
/-- Rotation entry 2627 in the panel certificates modulo 73. -/
noncomputable def e73x2627 : Entry := ⟨((-125,-950,530),(1030,-275,-250),(350,470,925)),2,0,53⟩
/-- Rotation entry 2628 in the panel certificates modulo 73. -/
noncomputable def e73x2628 : Entry := ⟨((-1085,130,-70),(70,910,605),(-130,-595,910)),2,0,54⟩
/-- Rotation entry 2629 in the panel certificates modulo 73. -/
noncomputable def e73x2629 : Entry := ⟨((350,-850,595),(850,595,350),(-595,350,850)),2,0,67⟩
/-- Rotation entry 2630 in the panel certificates modulo 73. -/
noncomputable def e73x2630 : Entry := ⟨((-530,-755,590),(-685,770,370),(-670,-190,-845)),2,0,68⟩
/-- Rotation entry 2631 in the panel certificates modulo 73. -/
noncomputable def e73x2631 : Entry := ⟨((-530,-685,-670),(755,-770,190),(590,370,-845)),4,0,54⟩
/-- Rotation entry 2632 in the panel certificates modulo 73. -/
noncomputable def e73x2632 : Entry := ⟨((-663,-540,-684),(540,420,-855),(684,-855,12)),0,2,35⟩
/-- Rotation entry 2633 in the panel certificates modulo 73. -/
noncomputable def e73x2633 : Entry := ⟨((-369,-660,-792),(-792,720,-231),(660,495,-720)),0,2,56⟩
/-- Rotation entry 2634 in the panel certificates modulo 73. -/
noncomputable def e73x2634 : Entry := ⟨((-552,-945,-36),(-936,540,177),(-135,120,-1080)),0,2,69⟩
/-- Rotation entry 2635 in the panel certificates modulo 73. -/
noncomputable def e73x2635 : Entry := ⟨((420,-855,-540),(-360,420,-945),(945,540,-120)),0,0,30⟩
/-- Rotation entry 2636 in the panel certificates modulo 73. -/
noncomputable def e73x2636 : Entry := ⟨((-945,-120,540),(-420,-540,-855),(360,-945,420)),0,0,36⟩
/-- Rotation entry 2637 in the panel certificates modulo 73. -/
noncomputable def e73x2637 : Entry := ⟨((-495,-720,660),(-960,495,-180),(180,660,855)),0,0,44⟩
/-- Rotation entry 2638 in the panel certificates modulo 73. -/
noncomputable def e73x2638 : Entry := ⟨((-135,-120,1080),(-1080,135,-120),(-120,-1080,-135)),0,0,68⟩
/-- Rotation entry 2639 in the panel certificates modulo 73. -/
noncomputable def e73x2639 : Entry := ⟨((490,-605,770),(770,770,115),(605,-490,-770)),2,0,6⟩
/-- Rotation entry 2640 in the panel certificates modulo 73. -/
noncomputable def e73x2640 : Entry := ⟨((230,-835,670),(-595,470,790),(890,530,355)),2,0,35⟩
/-- Rotation entry 2641 in the panel certificates modulo 73. -/
noncomputable def e73x2641 : Entry := ⟨((-530,-950,125),(-250,275,1030),(925,-470,350)),2,0,45⟩
/-- Rotation entry 2642 in the panel certificates modulo 73. -/
noncomputable def e73x2642 : Entry := ⟨((-910,-595,130),(-605,910,-70),(-70,-130,-1085)),2,0,58⟩
/-- Rotation entry 2643 in the panel certificates modulo 73. -/
noncomputable def e73x2643 : Entry := ⟨((-360,-945,420),(-1008,420,81),(231,360,1008)),0,2,33⟩
/-- Rotation entry 2644 in the panel certificates modulo 73. -/
noncomputable def e73x2644 : Entry := ⟨((-471,-540,-828),(-972,420,279),(180,855,-660)),0,2,48⟩
/-- Rotation entry 2645 in the panel certificates modulo 73. -/
noncomputable def e73x2645 : Entry := ⟨((552,-945,36),(936,540,-177),(-135,-120,-1080)),0,2,72⟩
/-- Rotation entry 2646 in the panel certificates modulo 73. -/
noncomputable def e73x2646 : Entry := ⟨((-845,-370,590),(-670,685,-530),(-190,-770,-755)),4,0,58⟩
/-- Rotation entry 2647 in the panel certificates modulo 73. -/
noncomputable def e73x2647 : Entry := ⟨((-552,135,-936),(945,120,-540),(36,-1080,-177)),0,2,36⟩
/-- Rotation entry 2648 in the panel certificates modulo 73. -/
noncomputable def e73x2648 : Entry := ⟨((-279,-828,660),(420,540,855),(972,-471,-180)),0,4,36⟩
/-- Rotation entry 2649 in the panel certificates modulo 73. -/
noncomputable def e73x2649 : Entry := ⟨((-876,-657,0),(-432,576,-825),(-495,660,720)),0,4,48⟩
/-- Rotation entry 2650 in the panel certificates modulo 73. -/
noncomputable def e73x2650 : Entry := ⟨((-350,-850,-595),(-34,637,-890),(-1037,266,230)),4,4,71⟩
/-- Rotation entry 2651 in the panel certificates modulo 73. -/
noncomputable def e73x2651 : Entry := ⟨((-115,-770,-770),(-770,605,-490),(-770,-490,605)),4,0,16⟩
/-- Rotation entry 2652 in the panel certificates modulo 73. -/
noncomputable def e73x2652 : Entry := ⟨((-470,-790,-595),(530,355,-890),(835,-670,230)),4,0,30⟩
/-- Rotation entry 2653 in the panel certificates modulo 73. -/
noncomputable def e73x2653 : Entry := ⟨((-470,-925,350),(275,250,1030),(-950,530,125)),4,0,61⟩
/-- Rotation entry 2654 in the panel certificates modulo 73. -/
noncomputable def e73x2654 : Entry := ⟨((-130,-1085,70),(910,-70,605),(-595,130,910)),4,0,63⟩
/-- Rotation entry 2655 in the panel certificates modulo 73. -/
noncomputable def e73x2655 : Entry := ⟨((-540,120,945),(-849,432,-540),(-432,-999,-120)),0,4,19⟩
/-- Rotation entry 2656 in the panel certificates modulo 73. -/
noncomputable def e73x2656 : Entry := ⟨((-279,-828,660),(972,-471,-180),(420,540,855)),0,4,36⟩
/-- Rotation entry 2657 in the panel certificates modulo 73. -/
noncomputable def e73x2657 : Entry := ⟨((177,-936,540),(1080,135,-120),(-36,-552,-945)),0,4,69⟩
/-- Rotation entry 2658 in the panel certificates modulo 73. -/
noncomputable def e73x2658 : Entry := ⟨((-936,-177,-540),(552,-36,-945),(-135,1080,-120)),0,4,71⟩
/-- Rotation entry 2659 in the panel certificates modulo 73. -/
noncomputable def e73x2659 : Entry := ⟨((211,-898,590),(950,-125,-530),(-502,-614,-755)),4,4,55⟩
/-- Rotation entry 2660 in the panel certificates modulo 73. -/
noncomputable def e73x2660 : Entry := ⟨((-1092,81,0),(81,1092,0),(0,0,1095)),0,4,4⟩
/-- Rotation entry 2661 in the panel certificates modulo 73. -/
noncomputable def e73x2661 : Entry := ⟨((-275,-1030,-250),(-470,350,-925),(-950,125,530)),4,0,55⟩
/-- Rotation entry 2662 in the panel certificates modulo 73. -/
noncomputable def e73x2662 : Entry := ⟨((-792,756,-15),(135,120,-1080),(-744,-783,-180)),0,4,68⟩
/-- Rotation entry 2663 in the panel certificates modulo 73. -/
noncomputable def e73x2663 : Entry := ⟨((0,-1095,0),(-876,0,-657),(-657,0,876)),0,3,0⟩
/-- Rotation entry 2664 in the panel certificates modulo 73. -/
noncomputable def e73x2664 : Entry := ⟨((-15,-1080,180),(-1080,-15,-180),(180,-180,-1065)),0,0,11⟩
/-- Rotation entry 2665 in the panel certificates modulo 73. -/
noncomputable def e73x2665 : Entry := ⟨((-1080,-15,180),(-15,-1080,-180),(180,-180,1065)),0,0,12⟩
/-- Rotation entry 2666 in the panel certificates modulo 73. -/
noncomputable def e73x2666 : Entry := ⟨((660,-720,495),(855,660,-180),(180,-495,-960)),0,0,62⟩
/-- Rotation entry 2667 in the panel certificates modulo 73. -/
noncomputable def e73x2667 : Entry := ⟨((180,-660,855),(495,-720,-660),(960,495,180)),0,0,66⟩
/-- Rotation entry 2668 in the panel certificates modulo 73. -/
noncomputable def e73x2668 : Entry := ⟨((120,-1080,-135),(-1080,-135,120),(135,-120,1080)),0,0,69⟩
/-- Rotation entry 2669 in the panel certificates modulo 73. -/
noncomputable def e73x2669 : Entry := ⟨((-120,135,1080),(135,1080,-120),(1080,-120,135)),0,0,74⟩
/-- Rotation entry 2670 in the panel certificates modulo 73. -/
noncomputable def e73x2670 : Entry := ⟨((-490,770,605),(-770,115,-770),(-605,-770,490)),1,0,7⟩
/-- Rotation entry 2671 in the panel certificates modulo 73. -/
noncomputable def e73x2671 : Entry := ⟨((835,-530,-470),(670,355,790),(-230,-890,595)),1,0,8⟩
/-- Rotation entry 2672 in the panel certificates modulo 73. -/
noncomputable def e73x2672 : Entry := ⟨((730,-755,310),(730,790,205),(-365,70,1030)),1,0,17⟩
/-- Rotation entry 2673 in the panel certificates modulo 73. -/
noncomputable def e73x2673 : Entry := ⟨((-925,-250,530),(470,275,950),(350,-1030,125)),1,0,21⟩
/-- Rotation entry 2674 in the panel certificates modulo 73. -/
noncomputable def e73x2674 : Entry := ⟨((310,205,1030),(730,730,-365),(755,-790,-70)),1,0,28⟩
/-- Rotation entry 2675 in the panel certificates modulo 73. -/
noncomputable def e73x2675 : Entry := ⟨((-205,-1030,-310),(790,70,-755),(730,-365,730)),1,0,37⟩
/-- Rotation entry 2676 in the panel certificates modulo 73. -/
noncomputable def e73x2676 : Entry := ⟨((530,125,950),(250,1030,-275),(-925,350,470)),1,0,49⟩
/-- Rotation entry 2677 in the panel certificates modulo 73. -/
noncomputable def e73x2677 : Entry := ⟨((845,-370,590),(-190,770,755),(-670,-685,530)),1,0,59⟩
/-- Rotation entry 2678 in the panel certificates modulo 73. -/
noncomputable def e73x2678 : Entry := ⟨((-670,-355,790),(-835,530,-470),(230,890,595)),2,0,7⟩
/-- Rotation entry 2679 in the panel certificates modulo 73. -/
noncomputable def e73x2679 : Entry := ⟨((-770,115,770),(-490,770,-605),(-605,-770,-490)),2,0,8⟩
/-- Rotation entry 2680 in the panel certificates modulo 73. -/
noncomputable def e73x2680 : Entry := ⟨((530,470,835),(890,-595,-230),(-355,-790,670)),2,0,16⟩
/-- Rotation entry 2681 in the panel certificates modulo 73. -/
noncomputable def e73x2681 : Entry := ⟨((-730,-205,790),(-730,-310,-755),(-365,1030,-70)),2,0,17⟩
/-- Rotation entry 2682 in the panel certificates modulo 73. -/
noncomputable def e73x2682 : Entry := ⟨((-470,-950,275),(925,-530,-250),(-350,-125,-1030)),2,0,19⟩
/-- Rotation entry 2683 in the panel certificates modulo 73. -/
noncomputable def e73x2683 : Entry := ⟨((110,-355,1030),(1070,230,-35),(-205,1010,370)),2,0,21⟩
/-- Rotation entry 2684 in the panel certificates modulo 73. -/
noncomputable def e73x2684 : Entry := ⟨((-730,365,730),(310,1030,-205),(755,-70,790)),2,0,29⟩
/-- Rotation entry 2685 in the panel certificates modulo 73. -/
noncomputable def e73x2685 : Entry := ⟨((925,-470,350),(530,950,-125),(-250,275,1030)),2,0,45⟩
/-- Rotation entry 2686 in the panel certificates modulo 73. -/
noncomputable def e73x2686 : Entry := ⟨((275,-250,1030),(950,530,-125),(470,-925,-350)),2,0,59⟩
/-- Rotation entry 2687 in the panel certificates modulo 73. -/
noncomputable def e73x2687 : Entry := ⟨((-180,-15,1080),(-960,504,-153),(495,972,96)),0,5,16⟩
/-- Rotation entry 2688 in the panel certificates modulo 73. -/
noncomputable def e73x2688 : Entry := ⟨((-1080,177,36),(-120,-540,-945),(-135,-936,552)),0,5,29⟩
/-- Rotation entry 2689 in the panel certificates modulo 73. -/
noncomputable def e73x2689 : Entry := ⟨((-945,-420,-360),(-360,1008,-231),(-420,81,1008)),0,5,31⟩
/-- Rotation entry 2690 in the panel certificates modulo 73. -/
noncomputable def e73x2690 : Entry := ⟨((945,-360,420),(360,-231,-1008),(-420,-1008,81)),0,5,35⟩
/-- Rotation entry 2691 in the panel certificates modulo 73. -/
noncomputable def e73x2691 : Entry := ⟨((-120,-432,999),(540,849,432),(945,-540,-120)),0,5,37⟩
/-- Rotation entry 2692 in the panel certificates modulo 73. -/
noncomputable def e73x2692 : Entry := ⟨((180,-660,-855),(1065,-36,252),(-180,-873,636)),0,5,49⟩
/-- Rotation entry 2693 in the panel certificates modulo 73. -/
noncomputable def e73x2693 : Entry := ⟨((180,495,960),(-1080,96,153),(-15,-972,504)),0,5,55⟩
/-- Rotation entry 2694 in the panel certificates modulo 73. -/
noncomputable def e73x2694 : Entry := ⟨((855,-180,660),(540,-471,-828),(-420,-972,279)),0,5,56⟩
/-- Rotation entry 2695 in the panel certificates modulo 73. -/
noncomputable def e73x2695 : Entry := ⟨((-855,-180,660),(540,471,828),(420,-972,279)),0,5,61⟩
/-- Rotation entry 2696 in the panel certificates modulo 73. -/
noncomputable def e73x2696 : Entry := ⟨((-120,-1080,135),(540,-177,-936),(945,-36,552)),0,5,72⟩
/-- Rotation entry 2697 in the panel certificates modulo 73. -/
noncomputable def e73x2697 : Entry := ⟨((530,-250,925),(685,838,-166),(-670,659,562)),2,5,28⟩
/-- Rotation entry 2698 in the panel certificates modulo 73. -/
noncomputable def e73x2698 : Entry := ⟨((180,-855,660),(-960,180,495),(495,660,720)),0,0,45⟩
/-- Rotation entry 2699 in the panel certificates modulo 73. -/
noncomputable def e73x2699 : Entry := ⟨((-1030,35,370),(110,1070,205),(355,-230,1010)),2,0,48⟩
/-- Rotation entry 2700 in the panel certificates modulo 73. -/
noncomputable def e73x2700 : Entry := ⟨((-845,-590,-370),(-190,755,-770),(670,-530,-685)),2,0,55⟩
/-- Rotation entry 2701 in the panel certificates modulo 73. -/
noncomputable def e73x2701 : Entry := ⟨((-685,-370,-770),(530,590,-755),(670,-845,-190)),2,0,74⟩
/-- Rotation entry 2702 in the panel certificates modulo 73. -/
noncomputable def e73x2702 : Entry := ⟨((-1065,-180,-180),(252,-636,-855),(36,-873,660)),0,4,16⟩
/-- Rotation entry 2703 in the panel certificates modulo 73. -/
noncomputable def e73x2703 : Entry := ⟨((-471,-972,180),(-828,279,-660),(540,-420,-855)),0,4,28⟩
/-- Rotation entry 2704 in the panel certificates modulo 73. -/
noncomputable def e73x2704 : Entry := ⟨((657,-876,0),(576,432,825),(660,495,-720)),0,4,56⟩
/-- Rotation entry 2705 in the panel certificates modulo 73. -/
noncomputable def e73x2705 : Entry := ⟨((-205,-310,1030),(730,730,365),(-790,755,70)),2,0,33⟩
/-- Rotation entry 2706 in the panel certificates modulo 73. -/
noncomputable def e73x2706 : Entry := ⟨((730,-365,730),(-803,-146,730),(-146,-1022,-365)),1,4,0⟩
/-- Rotation entry 2707 in the panel certificates modulo 73. -/
noncomputable def e73x2707 : Entry := ⟨((730,-803,146),(-365,-146,1022),(-730,-730,-365)),2,5,0⟩
/-- Rotation entry 2708 in the panel certificates modulo 73. -/
noncomputable def e73x2708 : Entry := ⟨((-250,-1030,-275),(925,-350,470),(-530,-125,950)),2,0,66⟩
/-- Rotation entry 2709 in the panel certificates modulo 73. -/
noncomputable def e73x2709 : Entry := ⟨((-595,350,850),(850,595,350),(350,-850,595)),2,0,67⟩
/-- Rotation entry 2710 in the panel certificates modulo 73. -/
noncomputable def e73x2710 : Entry := ⟨((-660,-495,720),(-657,876,0),(-576,-432,-825)),0,4,56⟩
/-- Rotation entry 2711 in the panel certificates modulo 73. -/
noncomputable def e73x2711 : Entry := ⟨((-790,-470,-595),(355,530,-890),(670,-835,-230)),3,0,21⟩
/-- Rotation entry 2712 in the panel certificates modulo 73. -/
noncomputable def e73x2712 : Entry := ⟨((35,-230,1070),(-1030,355,110),(-370,-1010,-205)),3,0,28⟩
/-- Rotation entry 2713 in the panel certificates modulo 73. -/
noncomputable def e73x2713 : Entry := ⟨((310,-205,1030),(730,-730,-365),(-755,-790,70)),3,0,35⟩
/-- Rotation entry 2714 in the panel certificates modulo 73. -/
noncomputable def e73x2714 : Entry := ⟨((-1070,-205,-110),(35,370,-1030),(230,-1010,-355)),3,0,55⟩
/-- Rotation entry 2715 in the panel certificates modulo 73. -/
noncomputable def e73x2715 : Entry := ⟨((250,-530,925),(275,950,470),(-1030,125,350)),1,0,33⟩
/-- Rotation entry 2716 in the panel certificates modulo 73. -/
noncomputable def e73x2716 : Entry := ⟨((-1030,275,-250),(350,470,-925),(-125,-950,-530)),1,0,47⟩
/-- Rotation entry 2717 in the panel certificates modulo 73. -/
noncomputable def e73x2717 : Entry := ⟨((670,-845,190),(530,590,755),(-685,-370,770)),1,0,67⟩
/-- Rotation entry 2718 in the panel certificates modulo 73. -/
noncomputable def e73x2718 : Entry := ⟨((-850,-595,350),(595,-350,850),(-350,850,595)),1,0,74⟩
/-- Rotation entry 2719 in the panel certificates modulo 73. -/
noncomputable def e73x2719 : Entry := ⟨((-1030,-35,-370),(110,-1070,-205),(-355,-230,1010)),3,0,45⟩
/-- Rotation entry 2720 in the panel certificates modulo 73. -/
noncomputable def e73x2720 : Entry := ⟨((190,-670,-845),(-755,530,-590),(-770,-685,370)),3,0,67⟩
/-- Rotation entry 2721 in the panel certificates modulo 73. -/
noncomputable def e73x2721 : Entry := ⟨((-350,-595,850),(595,-850,-350),(850,350,595)),3,0,72⟩
/-- Rotation entry 2722 in the panel certificates modulo 73. -/
noncomputable def e73x2722 : Entry := ⟨((590,-755,530),(-370,-770,-685),(-845,-190,670)),3,0,74⟩
/-- Rotation entry 2723 in the panel certificates modulo 73. -/
noncomputable def e73x2723 : Entry := ⟨((-903,504,360),(504,228,945),(-360,-945,420)),0,4,33⟩
/-- Rotation entry 2724 in the panel certificates modulo 73. -/
noncomputable def e73x2724 : Entry := ⟨((-504,-903,360),(228,-504,-945),(-945,360,-420)),0,4,35⟩
/-- Rotation entry 2725 in the panel certificates modulo 73. -/
noncomputable def e73x2725 : Entry := ⟨((441,-288,960),(960,-180,-495),(-288,-1041,-180)),0,4,45⟩
/-- Rotation entry 2726 in the panel certificates modulo 73. -/
noncomputable def e73x2726 : Entry := ⟨((-231,-792,720),(-720,660,495),(792,369,660)),0,4,47⟩
/-- Rotation entry 2727 in the panel certificates modulo 73. -/
noncomputable def e73x2727 : Entry := ⟨((792,-231,720),(369,-792,-660),(-660,-720,495)),0,4,55⟩
/-- Rotation entry 2728 in the panel certificates modulo 73. -/
noncomputable def e73x2728 : Entry := ⟨((-180,-960,-495),(288,441,-960),(-1041,288,-180)),0,4,61⟩
/-- Rotation entry 2729 in the panel certificates modulo 73. -/
noncomputable def e73x2729 : Entry := ⟨((-730,-730,365),(-146,-365,-1022),(-803,730,-146)),1,3,0⟩
/-- Rotation entry 2730 in the panel certificates modulo 73. -/
noncomputable def e73x2730 : Entry := ⟨((-650,-650,595),(-845,250,-650),(-250,845,650)),1,0,6⟩
/-- Rotation entry 2731 in the panel certificates modulo 73. -/
noncomputable def e73x2731 : Entry := ⟨((-228,504,945),(-945,360,-420),(-504,-903,360)),0,4,35⟩
/-- Rotation entry 2732 in the panel certificates modulo 73. -/
noncomputable def e73x2732 : Entry := ⟨((-744,-783,180),(-792,756,15),(-135,-120,-1080)),0,4,72⟩
/-- Rotation entry 2733 in the panel certificates modulo 73. -/
noncomputable def e73x2733 : Entry := ⟨((70,-1085,130),(1091,62,-70),(-62,-134,-1085)),1,4,55⟩
/-- Rotation entry 2734 in the panel certificates modulo 73. -/
noncomputable def e73x2734 : Entry := ⟨((-1022,146,-365),(365,730,-730),(146,-803,-730)),3,4,0⟩
/-- Rotation entry 2735 in the panel certificates modulo 73. -/
noncomputable def e73x2735 : Entry := ⟨((-35,-230,-1070),(-370,1010,-205),(-1030,-355,110)),1,0,35⟩
/-- Rotation entry 2736 in the panel certificates modulo 73. -/
noncomputable def e73x2736 : Entry := ⟨((-180,-960,-495),(-1041,288,-180),(288,441,-960)),0,4,61⟩
/-- Rotation entry 2737 in the panel certificates modulo 73. -/
noncomputable def e73x2737 : Entry := ⟨((-365,-730,730),(146,-803,-730),(-1022,146,-365)),3,4,0⟩
/-- Rotation entry 2738 in the panel certificates modulo 73. -/
noncomputable def e73x2738 : Entry := ⟨((420,-855,540),(-945,-540,-120),(-360,420,945)),0,0,32⟩
/-- Rotation entry 2739 in the panel certificates modulo 73. -/
noncomputable def e73x2739 : Entry := ⟨((-540,-420,855),(-120,-945,-540),(945,-360,420)),0,0,35⟩
/-- Rotation entry 2740 in the panel certificates modulo 73. -/
noncomputable def e73x2740 : Entry := ⟨((180,-495,960),(-660,720,495),(855,660,180)),0,0,60⟩
/-- Rotation entry 2741 in the panel certificates modulo 73. -/
noncomputable def e73x2741 : Entry := ⟨((355,-790,670),(530,-470,-835),(890,595,230)),3,0,13⟩
/-- Rotation entry 2742 in the panel certificates modulo 73. -/
noncomputable def e73x2742 : Entry := ⟨((650,250,845),(650,-845,-250),(-595,-650,650)),3,0,14⟩
/-- Rotation entry 2743 in the panel certificates modulo 73. -/
noncomputable def e73x2743 : Entry := ⟨((730,-205,790),(-365,-1030,70),(730,-310,-755)),3,0,17⟩
/-- Rotation entry 2744 in the panel certificates modulo 73. -/
noncomputable def e73x2744 : Entry := ⟨((950,-275,470),(-125,-1030,-350),(-530,-250,925)),3,0,25⟩
/-- Rotation entry 2745 in the panel certificates modulo 73. -/
noncomputable def e73x2745 : Entry := ⟨((-355,1030,110),(-230,35,-1070),(1010,370,-205)),3,0,33⟩
/-- Rotation entry 2746 in the panel certificates modulo 73. -/
noncomputable def e73x2746 : Entry := ⟨((-230,1010,355),(1070,205,110),(-35,-370,1030)),3,0,55⟩
/-- Rotation entry 2747 in the panel certificates modulo 73. -/
noncomputable def e73x2747 : Entry := ⟨((-130,70,1085),(595,-910,130),(910,605,70)),3,0,64⟩
/-- Rotation entry 2748 in the panel certificates modulo 73. -/
noncomputable def e73x2748 : Entry := ⟨((190,845,670),(-770,-370,685),(-755,590,-530)),3,0,73⟩
/-- Rotation entry 2749 in the panel certificates modulo 73. -/
noncomputable def e73x2749 : Entry := ⟨((-432,495,876),(-825,-720,0),(-576,660,-657)),0,3,1⟩
/-- Rotation entry 2750 in the panel certificates modulo 73. -/
noncomputable def e73x2750 : Entry := ⟨((1071,0,-228),(0,-1095,0),(228,0,1071)),0,3,2⟩
/-- Rotation entry 2751 in the panel certificates modulo 73. -/
noncomputable def e73x2751 : Entry := ⟨((-828,660,279),(-540,-855,420),(471,180,972)),0,3,24⟩
/-- Rotation entry 2752 in the panel certificates modulo 73. -/
noncomputable def e73x2752 : Entry := ⟨((-231,360,1008),(-360,945,-420),(-1008,-420,-81)),0,3,36⟩
/-- Rotation entry 2753 in the panel certificates modulo 73. -/
noncomputable def e73x2753 : Entry := ⟨((504,360,903),(-228,-945,504),(945,-420,-360)),0,3,38⟩
/-- Rotation entry 2754 in the panel certificates modulo 73. -/
noncomputable def e73x2754 : Entry := ⟨((-441,960,288),(-960,-495,180),(-288,180,-1041)),0,3,49⟩
/-- Rotation entry 2755 in the panel certificates modulo 73. -/
noncomputable def e73x2755 : Entry := ⟨((660,720,495),(576,-825,432),(-657,0,876)),0,3,57⟩
/-- Rotation entry 2756 in the panel certificates modulo 73. -/
noncomputable def e73x2756 : Entry := ⟨((228,1071,0),(1071,-228,0),(0,0,1095)),0,4,1⟩
/-- Rotation entry 2757 in the panel certificates modulo 73. -/
noncomputable def e73x2757 : Entry := ⟨((540,855,420),(684,-12,-855),(-663,684,-540)),0,4,38⟩
/-- Rotation entry 2758 in the panel certificates modulo 73. -/
noncomputable def e73x2758 : Entry := ⟨((960,495,-180),(504,-972,15),(153,96,1080)),0,4,49⟩
/-- Rotation entry 2759 in the panel certificates modulo 73. -/
noncomputable def e73x2759 : Entry := ⟨((369,-792,660),(-792,231,720),(660,720,495)),0,4,57⟩
/-- Rotation entry 2760 in the panel certificates modulo 73. -/
noncomputable def e73x2760 : Entry := ⟨((-495,-432,876),(-660,-576,-657),(-720,825,0)),0,6,1⟩
/-- Rotation entry 2761 in the panel certificates modulo 73. -/
noncomputable def e73x2761 : Entry := ⟨((495,876,432),(-660,657,-576),(720,0,-825)),0,6,2⟩
/-- Rotation entry 2762 in the panel certificates modulo 73. -/
noncomputable def e73x2762 : Entry := ⟨((360,1008,231),(420,81,-1008),(-945,420,-360)),0,6,24⟩
/-- Rotation entry 2763 in the panel certificates modulo 73. -/
noncomputable def e73x2763 : Entry := ⟨((-540,-663,684),(-855,684,-12),(420,540,855)),0,6,36⟩
/-- Rotation entry 2764 in the panel certificates modulo 73. -/
noncomputable def e73x2764 : Entry := ⟨((-135,936,552),(-1080,-177,36),(-120,540,-945)),0,6,38⟩
/-- Rotation entry 2765 in the panel certificates modulo 73. -/
noncomputable def e73x2765 : Entry := ⟨((-180,-495,960),(-15,-972,-504),(1080,-96,153)),0,6,57⟩
/-- Rotation entry 2766 in the panel certificates modulo 73. -/
noncomputable def e73x2766 : Entry := ⟨((1078,146,-125),(-179,1022,-350),(70,365,1030)),3,4,2⟩
/-- Rotation entry 2767 in the panel certificates modulo 73. -/
noncomputable def e73x2767 : Entry := ⟨((1037,334,110),(166,-163,-1070),(-310,1030,-205)),3,4,24⟩
/-- Rotation entry 2768 in the panel certificates modulo 73. -/
noncomputable def e73x2768 : Entry := ⟨((-365,1022,-146),(-730,-365,-730),(730,146,-803)),3,6,0⟩
/-- Rotation entry 2769 in the panel certificates modulo 73. -/
noncomputable def e73x2769 : Entry := ⟨((-720,825,0),(0,0,-1095),(825,720,0)),0,0,1⟩
/-- Rotation entry 2770 in the panel certificates modulo 73. -/
noncomputable def e73x2770 : Entry := ⟨((-120,-540,945),(-945,-420,-360),(540,-855,-420)),0,0,31⟩
/-- Rotation entry 2771 in the panel certificates modulo 73. -/
noncomputable def e73x2771 : Entry := ⟨((-180,660,855),(960,495,-180),(-495,720,-660)),0,0,49⟩
/-- Rotation entry 2772 in the panel certificates modulo 73. -/
noncomputable def e73x2772 : Entry := ⟨((180,495,960),(660,720,-495),(855,-660,180)),0,0,55⟩
/-- Rotation entry 2773 in the panel certificates modulo 73. -/
noncomputable def e73x2773 : Entry := ⟨((365,1030,-70),(730,-205,790),(-730,310,755)),3,0,17⟩
/-- Rotation entry 2774 in the panel certificates modulo 73. -/
noncomputable def e73x2774 : Entry := ⟨((-310,1030,-205),(-730,-365,-730),(-755,-70,790)),3,0,24⟩
/-- Rotation entry 2775 in the panel certificates modulo 73. -/
noncomputable def e73x2775 : Entry := ⟨((910,-130,595),(70,1085,130),(-605,-70,910)),3,0,60⟩
/-- Rotation entry 2776 in the panel certificates modulo 73. -/
noncomputable def e73x2776 : Entry := ⟨((783,-120,756),(744,-135,-792),(-180,-1080,15)),0,3,13⟩
/-- Rotation entry 2777 in the panel certificates modulo 73. -/
noncomputable def e73x2777 : Entry := ⟨((-540,-120,945),(177,-1080,-36),(936,135,552)),0,3,40⟩
/-- Rotation entry 2778 in the panel certificates modulo 73. -/
noncomputable def e73x2778 : Entry := ⟨((660,495,720),(369,660,-792),(792,-720,-231)),0,3,59⟩
/-- Rotation entry 2779 in the panel certificates modulo 73. -/
noncomputable def e73x2779 : Entry := ⟨((-135,120,1080),(-552,-945,36),(-936,540,-177)),0,3,73⟩
/-- Rotation entry 2780 in the panel certificates modulo 73. -/
noncomputable def e73x2780 : Entry := ⟨((-576,-657,660),(-825,0,-720),(-432,876,495)),0,4,2⟩
/-- Rotation entry 2781 in the panel certificates modulo 73. -/
noncomputable def e73x2781 : Entry := ⟨((180,-15,1080),(-783,-756,120),(-744,792,135)),0,4,13⟩
/-- Rotation entry 2782 in the panel certificates modulo 73. -/
noncomputable def e73x2782 : Entry := ⟨((660,720,495),(-369,792,-660),(-792,231,720)),0,4,57⟩
/-- Rotation entry 2783 in the panel certificates modulo 73. -/
noncomputable def e73x2783 : Entry := ⟨((180,1080,-15),(495,-96,-972),(960,-153,504)),0,6,13⟩
/-- Rotation entry 2784 in the panel certificates modulo 73. -/
noncomputable def e73x2784 : Entry := ⟨((855,-540,420),(660,828,-279),(-180,471,972)),0,6,40⟩
/-- Rotation entry 2785 in the panel certificates modulo 73. -/
noncomputable def e73x2785 : Entry := ⟨((420,972,279),(855,-180,-660),(-540,471,-828)),0,6,59⟩
/-- Rotation entry 2786 in the panel certificates modulo 73. -/
noncomputable def e73x2786 : Entry := ⟨((-790,595,470),(-749,-718,-350),(118,-574,925)),3,4,40⟩
/-- Rotation entry 2787 in the panel certificates modulo 73. -/
noncomputable def e73x2787 : Entry := ⟨((-540,-855,420),(-828,660,279),(471,180,972)),0,3,24⟩
/-- Rotation entry 2788 in the panel certificates modulo 73. -/
noncomputable def e73x2788 : Entry := ⟨((36,1080,177),(552,135,-936),(-945,120,-540)),0,3,33⟩
/-- Rotation entry 2789 in the panel certificates modulo 73. -/
noncomputable def e73x2789 : Entry := ⟨((231,720,792),(720,495,-660),(-792,660,-369)),0,3,50⟩
/-- Rotation entry 2790 in the panel certificates modulo 73. -/
noncomputable def e73x2790 : Entry := ⟨((180,855,660),(-972,420,-279),(-471,-540,828)),0,3,65⟩
/-- Rotation entry 2791 in the panel certificates modulo 73. -/
noncomputable def e73x2791 : Entry := ⟨((-495,960,180),(-96,153,-1080),(972,504,-15)),0,4,50⟩
/-- Rotation entry 2792 in the panel certificates modulo 73. -/
noncomputable def e73x2792 : Entry := ⟨((495,-660,720),(432,-576,-825),(876,657,0)),0,4,65⟩
/-- Rotation entry 2793 in the panel certificates modulo 73. -/
noncomputable def e73x2793 : Entry := ⟨((540,-663,684),(420,-540,-855),(855,684,-12)),0,6,33⟩
/-- Rotation entry 2794 in the panel certificates modulo 73. -/
noncomputable def e73x2794 : Entry := ⟨((-855,180,660),(420,972,279),(540,-471,828)),0,6,59⟩
/-- Rotation entry 2795 in the panel certificates modulo 73. -/
noncomputable def e73x2795 : Entry := ⟨((180,855,660),(180,636,-873),(1065,-252,36)),0,6,65⟩
/-- Rotation entry 2796 in the panel certificates modulo 73. -/
noncomputable def e73x2796 : Entry := ⟨((-540,936,177),(-120,135,-1080),(945,552,-36)),0,6,67⟩
/-- Rotation entry 2797 in the panel certificates modulo 73. -/
noncomputable def e73x2797 : Entry := ⟨((1010,370,-205),(146,-803,-730),(397,-646,790)),3,4,33⟩
/-- Rotation entry 2798 in the panel certificates modulo 73. -/
noncomputable def e73x2798 : Entry := ⟨((605,910,-70),(-602,461,790),(686,-398,755)),3,4,59⟩
/-- Rotation entry 2799 in the panel certificates modulo 73. -/
noncomputable def e73x2799 : Entry := ⟨((-730,803,146),(-730,-730,365),(365,146,1022)),1,6,0⟩
/-- Rotation entry 2800 in the panel certificates modulo 73. -/
noncomputable def e73x2800 : Entry := ⟨((1080,180,-15),(15,-180,-1080),(180,-1065,180)),0,0,7⟩
/-- Rotation entry 2801 in the panel certificates modulo 73. -/
noncomputable def e73x2801 : Entry := ⟨((70,-365,1030),(-755,730,310),(-790,-730,-205)),1,0,2⟩
/-- Rotation entry 2802 in the panel certificates modulo 73. -/
noncomputable def e73x2802 : Entry := ⟨((650,-595,650),(845,650,-250),(-250,650,845)),1,0,9⟩
/-- Rotation entry 2803 in the panel certificates modulo 73. -/
noncomputable def e73x2803 : Entry := ⟨((470,275,950),(-925,-250,530),(-350,1030,-125)),1,0,21⟩
/-- Rotation entry 2804 in the panel certificates modulo 73. -/
noncomputable def e73x2804 : Entry := ⟨((595,-470,790),(230,-835,-670),(-890,-530,355)),1,0,25⟩
/-- Rotation entry 2805 in the panel certificates modulo 73. -/
noncomputable def e73x2805 : Entry := ⟨((250,-530,925),(1030,-125,-350),(-275,-950,-470)),1,0,33⟩
/-- Rotation entry 2806 in the panel certificates modulo 73. -/
noncomputable def e73x2806 : Entry := ⟨((-230,670,835),(595,790,-470),(-890,355,-530)),1,0,38⟩
/-- Rotation entry 2807 in the panel certificates modulo 73. -/
noncomputable def e73x2807 : Entry := ⟨((1085,-130,-70),(70,910,-605),(130,595,910)),1,0,43⟩
/-- Rotation entry 2808 in the panel certificates modulo 73. -/
noncomputable def e73x2808 : Entry := ⟨((350,-925,470),(-125,-530,-950),(-1030,-250,275)),1,0,54⟩
/-- Rotation entry 2809 in the panel certificates modulo 73. -/
noncomputable def e73x2809 : Entry := ⟨((-190,755,770),(-670,530,-685),(845,590,-370)),1,0,57⟩
/-- Rotation entry 2810 in the panel certificates modulo 73. -/
noncomputable def e73x2810 : Entry := ⟨((845,-370,590),(-670,-685,530),(-190,770,755)),1,0,59⟩
/-- Rotation entry 2811 in the panel certificates modulo 73. -/
noncomputable def e73x2811 : Entry := ⟨((1070,-205,110),(35,-370,-1030),(-230,-1010,355)),1,0,60⟩
/-- Rotation entry 2812 in the panel certificates modulo 73. -/
noncomputable def e73x2812 : Entry := ⟨((670,-845,190),(-530,-590,-755),(-685,-370,770)),1,0,67⟩
/-- Rotation entry 2813 in the panel certificates modulo 73. -/
noncomputable def e73x2813 : Entry := ⟨((850,-350,595),(595,850,-350),(350,-595,-850)),1,0,69⟩
/-- Rotation entry 2814 in the panel certificates modulo 73. -/
noncomputable def e73x2814 : Entry := ⟨((755,530,590),(190,670,-845),(770,-685,-370)),1,0,71⟩
/-- Rotation entry 2815 in the panel certificates modulo 73. -/
noncomputable def e73x2815 : Entry := ⟨((1065,-180,180),(36,-660,-873),(-252,-855,636)),0,3,14⟩
/-- Rotation entry 2816 in the panel certificates modulo 73. -/
noncomputable def e73x2816 : Entry := ⟨((-849,-540,432),(540,-945,-120),(432,120,999)),0,3,42⟩
/-- Rotation entry 2817 in the panel certificates modulo 73. -/
noncomputable def e73x2817 : Entry := ⟨((-504,-15,972),(-960,180,-495),(-153,-1080,-96)),0,3,64⟩
/-- Rotation entry 2818 in the panel certificates modulo 73. -/
noncomputable def e73x2818 : Entry := ⟨((756,15,792),(783,-180,-744),(120,1080,-135)),0,3,72⟩
/-- Rotation entry 2819 in the panel certificates modulo 73. -/
noncomputable def e73x2819 : Entry := ⟨((120,540,945),(-540,855,-420),(945,420,-360)),0,0,29⟩
/-- Rotation entry 2820 in the panel certificates modulo 73. -/
noncomputable def e73x2820 : Entry := ⟨((-355,-530,890),(-790,-470,-595),(-670,835,230)),3,0,21⟩
/-- Rotation entry 2821 in the panel certificates modulo 73. -/
noncomputable def e73x2821 : Entry := ⟨((-250,925,530),(-1030,-350,125),(275,-470,950)),3,0,37⟩
/-- Rotation entry 2822 in the panel certificates modulo 73. -/
noncomputable def e73x2822 : Entry := ⟨((-657,0,876),(-576,825,-432),(-660,-720,-495)),0,3,57⟩
/-- Rotation entry 2823 in the panel certificates modulo 73. -/
noncomputable def e73x2823 : Entry := ⟨((660,495,720),(-657,876,0),(-576,-432,825)),0,4,59⟩
/-- Rotation entry 2824 in the panel certificates modulo 73. -/
noncomputable def e73x2824 : Entry := ⟨((-36,-660,873),(252,-855,-636),(1065,180,180)),0,3,16⟩
/-- Rotation entry 2825 in the panel certificates modulo 73. -/
noncomputable def e73x2825 : Entry := ⟨((540,945,-120),(-849,540,432),(432,-120,999)),0,3,21⟩
/-- Rotation entry 2826 in the panel certificates modulo 73. -/
noncomputable def e73x2826 : Entry := ⟨((-1022,-146,365),(-365,730,-730),(146,803,730)),2,1,0⟩
/-- Rotation entry 2827 in the panel certificates modulo 73. -/
noncomputable def e73x2827 : Entry := ⟨((730,-146,803),(730,-365,-730),(-365,-1022,146)),2,6,0⟩
/-- Rotation entry 2828 in the panel certificates modulo 73. -/
noncomputable def e73x2828 : Entry := ⟨((790,-755,70),(730,730,-365),(205,310,1030)),1,0,27⟩
/-- Rotation entry 2829 in the panel certificates modulo 73. -/
noncomputable def e73x2829 : Entry := ⟨((130,910,595),(-70,605,-910),(1085,-70,-130)),1,0,52⟩
/-- Rotation entry 2830 in the panel certificates modulo 73. -/
noncomputable def e73x2830 : Entry := ⟨((845,-670,-190),(-590,-530,-755),(-370,-685,770)),1,0,73⟩
/-- Rotation entry 2831 in the panel certificates modulo 73. -/
noncomputable def e73x2831 : Entry := ⟨((-96,972,495),(1080,15,180),(-153,-504,960)),0,1,11⟩
/-- Rotation entry 2832 in the panel certificates modulo 73. -/
noncomputable def e73x2832 : Entry := ⟨((-180,-15,1080),(744,792,135),(-783,756,-120)),0,1,16⟩
/-- Rotation entry 2833 in the panel certificates modulo 73. -/
noncomputable def e73x2833 : Entry := ⟨((-540,-945,120),(936,-552,-135),(177,36,1080)),0,1,21⟩
/-- Rotation entry 2834 in the panel certificates modulo 73. -/
noncomputable def e73x2834 : Entry := ⟨((432,-849,540),(120,-540,-945),(999,432,-120)),0,1,24⟩
/-- Rotation entry 2835 in the panel certificates modulo 73. -/
noncomputable def e73x2835 : Entry := ⟨((-945,540,120),(552,936,135),(36,-177,1080)),0,1,37⟩
/-- Rotation entry 2836 in the panel certificates modulo 73. -/
noncomputable def e73x2836 : Entry := ⟨((-279,-972,420),(-828,471,540),(660,180,855)),0,1,50⟩
/-- Rotation entry 2837 in the panel certificates modulo 73. -/
noncomputable def e73x2837 : Entry := ⟨((876,-657,0),(495,660,-720),(432,576,825)),0,1,64⟩
/-- Rotation entry 2838 in the panel certificates modulo 73. -/
noncomputable def e73x2838 : Entry := ⟨((-960,-180,495),(288,-1041,180),(441,288,960)),0,1,65⟩
/-- Rotation entry 2839 in the panel certificates modulo 73. -/
noncomputable def e73x2839 : Entry := ⟨((360,-903,504),(-945,-504,-228),(420,-360,-945)),0,6,21⟩
/-- Rotation entry 2840 in the panel certificates modulo 73. -/
noncomputable def e73x2840 : Entry := ⟨((-420,-855,540),(540,-684,-663),(-855,-12,-684)),0,6,37⟩
/-- Rotation entry 2841 in the panel certificates modulo 73. -/
noncomputable def e73x2841 : Entry := ⟨((825,-432,576),(720,495,-660),(0,-876,-657)),0,6,50⟩
/-- Rotation entry 2842 in the panel certificates modulo 73. -/
noncomputable def e73x2842 : Entry := ⟨((670,790,355),(685,-758,394),(-530,19,958)),1,6,11⟩
/-- Rotation entry 2843 in the panel certificates modulo 73. -/
noncomputable def e73x2843 : Entry := ⟨((-835,-586,398),(530,-925,-250),(470,2,989)),1,6,24⟩
/-- Rotation entry 2844 in the panel certificates modulo 73. -/
noncomputable def e73x2844 : Entry := ⟨((-355,62,1034),(530,950,125),(-890,541,-338)),1,6,64⟩
/-- Rotation entry 2845 in the panel certificates modulo 73. -/
noncomputable def e73x2845 : Entry := ⟨((205,790,730),(-310,755,-730),(-1030,-70,365)),1,0,4⟩
/-- Rotation entry 2846 in the panel certificates modulo 73. -/
noncomputable def e73x2846 : Entry := ⟨((670,355,790),(835,-530,-470),(230,890,-595)),1,0,8⟩
/-- Rotation entry 2847 in the panel certificates modulo 73. -/
noncomputable def e73x2847 : Entry := ⟨((650,-250,845),(-595,650,650),(650,845,-250)),1,0,16⟩
/-- Rotation entry 2848 in the panel certificates modulo 73. -/
noncomputable def e73x2848 : Entry := ⟨((-355,890,530),(790,595,-470),(670,-230,835)),1,0,19⟩
/-- Rotation entry 2849 in the panel certificates modulo 73. -/
noncomputable def e73x2849 : Entry := ⟨((36,-177,1080),(-552,-936,-135),(945,-540,-120)),0,1,37⟩
/-- Rotation entry 2850 in the panel certificates modulo 73. -/
noncomputable def e73x2850 : Entry := ⟨((792,-369,660),(720,660,-495),(-231,792,720)),0,1,52⟩
/-- Rotation entry 2851 in the panel certificates modulo 73. -/
noncomputable def e73x2851 : Entry := ⟨((1080,-135,-120),(-177,-936,-540),(36,-552,945)),0,1,72⟩
/-- Rotation entry 2852 in the panel certificates modulo 73. -/
noncomputable def e73x2852 : Entry := ⟨((495,180,960),(960,-288,-441),(-180,-1041,288)),0,6,52⟩
/-- Rotation entry 2853 in the panel certificates modulo 73. -/
noncomputable def e73x2853 : Entry := ⟨((-1065,-252,36),(180,-855,-660),(180,-636,873)),0,6,64⟩
/-- Rotation entry 2854 in the panel certificates modulo 73. -/
noncomputable def e73x2854 : Entry := ⟨((70,946,547),(-605,490,-770),(-910,-253,554)),1,6,5⟩
/-- Rotation entry 2855 in the panel certificates modulo 73. -/
noncomputable def e73x2855 : Entry := ⟨((-670,-190,845),(-230,1069,58),(835,142,694)),1,6,72⟩
/-- Rotation entry 2856 in the panel certificates modulo 73. -/
noncomputable def e73x2856 : Entry := ⟨((540,-120,945),(420,-945,-360),(-855,-540,420)),0,0,41⟩
/-- Rotation entry 2857 in the panel certificates modulo 73. -/
noncomputable def e73x2857 : Entry := ⟨((470,275,950),(-925,-250,530),(350,-1030,125)),1,0,21⟩
/-- Rotation entry 2858 in the panel certificates modulo 73. -/
noncomputable def e73x2858 : Entry := ⟨((-790,-355,670),(-595,890,-230),(470,530,835)),2,0,9⟩
/-- Rotation entry 2859 in the panel certificates modulo 73. -/
noncomputable def e73x2859 : Entry := ⟨((890,-595,-230),(355,790,-670),(530,470,835)),2,0,16⟩
/-- Rotation entry 2860 in the panel certificates modulo 73. -/
noncomputable def e73x2860 : Entry := ⟨((925,-530,-250),(-470,-950,275),(350,125,1030)),2,0,19⟩
/-- Rotation entry 2861 in the panel certificates modulo 73. -/
noncomputable def e73x2861 : Entry := ⟨((-275,-950,470),(1030,-125,350),(-250,530,925)),2,0,27⟩
/-- Rotation entry 2862 in the panel certificates modulo 73. -/
noncomputable def e73x2862 : Entry := ⟨((835,670,230),(530,-355,-890),(470,-790,595)),2,0,37⟩
/-- Rotation entry 2863 in the panel certificates modulo 73. -/
noncomputable def e73x2863 : Entry := ⟨((-350,925,470),(1030,250,275),(-125,-530,950)),2,0,43⟩
/-- Rotation entry 2864 in the panel certificates modulo 73. -/
noncomputable def e73x2864 : Entry := ⟨((910,70,605),(-130,1085,70),(-595,-130,910)),2,0,49⟩
/-- Rotation entry 2865 in the panel certificates modulo 73. -/
noncomputable def e73x2865 : Entry := ⟨((670,685,530),(-190,770,-755),(-845,370,590)),2,0,56⟩
/-- Rotation entry 2866 in the panel certificates modulo 73. -/
noncomputable def e73x2866 : Entry := ⟨((275,-250,1030),(470,-925,-350),(950,530,-125)),2,0,59⟩
/-- Rotation entry 2867 in the panel certificates modulo 73. -/
noncomputable def e73x2867 : Entry := ⟨((370,-845,590),(685,670,530),(770,-190,-755)),2,0,64⟩
/-- Rotation entry 2868 in the panel certificates modulo 73. -/
noncomputable def e73x2868 : Entry := ⟨((130,70,1085),(595,910,-130),(910,-605,-70)),2,0,65⟩
/-- Rotation entry 2869 in the panel certificates modulo 73. -/
noncomputable def e73x2869 : Entry := ⟨((0,0,1095),(-1071,-228,0),(228,-1071,0)),0,1,4⟩
/-- Rotation entry 2870 in the panel certificates modulo 73. -/
noncomputable def e73x2870 : Entry := ⟨((180,-960,-495),(1041,288,-180),(288,-441,960)),0,1,56⟩
/-- Rotation entry 2871 in the panel certificates modulo 73. -/
noncomputable def e73x2871 : Entry := ⟨((288,-1041,180),(960,180,-495),(-441,-288,-960)),0,1,65⟩
/-- Rotation entry 2872 in the panel certificates modulo 73. -/
noncomputable def e73x2872 : Entry := ⟨((1080,-135,-120),(180,744,783),(-15,-792,756)),0,6,72⟩
/-- Rotation entry 2873 in the panel certificates modulo 73. -/
noncomputable def e73x2873 : Entry := ⟨((-730,365,730),(365,1022,-146),(-730,146,-803)),2,6,0⟩
/-- Rotation entry 2874 in the panel certificates modulo 73. -/
noncomputable def e73x2874 : Entry := ⟨((755,398,686),(-790,461,602),(-70,-910,605)),1,6,43⟩
/-- Rotation entry 2875 in the panel certificates modulo 73. -/
noncomputable def e73x2875 : Entry := ⟨((-146,-803,730),(1022,146,365),(365,-730,-730)),1,1,0⟩
/-- Rotation entry 2876 in the panel certificates modulo 73. -/
noncomputable def e73x2876 : Entry := ⟨((730,-365,730),(-365,-1022,-146),(-730,146,803)),1,5,0⟩
/-- Rotation entry 2877 in the panel certificates modulo 73. -/
noncomputable def e73x2877 : Entry := ⟨((-945,540,120),(-540,-849,-432),(-120,-432,999)),0,5,37⟩
/-- Rotation entry 2878 in the panel certificates modulo 73. -/
noncomputable def e73x2878 : Entry := ⟨((825,-576,432),(0,-657,-876),(720,660,-495)),0,5,52⟩
/-- Rotation entry 2879 in the panel certificates modulo 73. -/
noncomputable def e73x2879 : Entry := ⟨((-540,177,936),(-945,36,-552),(120,1080,-135)),0,5,72⟩
/-- Rotation entry 2880 in the panel certificates modulo 73. -/
noncomputable def e73x2880 : Entry := ⟨((205,-110,1070),(1010,-355,-230),(-370,-1030,-35)),2,0,51⟩
/-- Rotation entry 2881 in the panel certificates modulo 73. -/
noncomputable def e73x2881 : Entry := ⟨((0,657,876),(825,-576,432),(-720,-660,495)),0,5,52⟩
/-- Rotation entry 2882 in the panel certificates modulo 73. -/
noncomputable def e73x2882 : Entry := ⟨((-35,-1070,230),(-1030,110,355),(-370,-205,-1010)),2,0,31⟩
/-- Rotation entry 2883 in the panel certificates modulo 73. -/
noncomputable def e73x2883 : Entry := ⟨((-275,-470,950),(-250,-925,-530),(-1030,350,-125)),2,0,32⟩
/-- Rotation entry 2884 in the panel certificates modulo 73. -/
noncomputable def e73x2884 : Entry := ⟨((230,-835,670),(-890,-530,-355),(595,-470,-790)),2,0,35⟩
/-- Rotation entry 2885 in the panel certificates modulo 73. -/
noncomputable def e73x2885 : Entry := ⟨((755,-790,70),(310,205,-1030),(-730,-730,-365)),2,0,34⟩
/-- Rotation entry 2886 in the panel certificates modulo 73. -/
noncomputable def e73x2886 : Entry := ⟨((-530,355,890),(835,670,230),(-470,790,-595)),2,0,37⟩
/-- Rotation entry 2887 in the panel certificates modulo 73. -/
noncomputable def e73x2887 : Entry := ⟨((540,-849,-432),(945,540,120),(120,-432,999)),0,5,32⟩
/-- Rotation entry 2888 in the panel certificates modulo 73. -/
noncomputable def e73x2888 : Entry := ⟨((0,876,-657),(0,657,876),(-1095,0,0)),0,5,0⟩
/-- Rotation entry 2889 in the panel certificates modulo 73. -/
noncomputable def e73x2889 : Entry := ⟨((180,960,-495),(855,180,660),(-660,495,720)),0,0,58⟩
/-- Rotation entry 2890 in the panel certificates modulo 73. -/
noncomputable def e73x2890 : Entry := ⟨((790,730,-205),(-755,730,-310),(-70,365,1030)),2,0,3⟩
/-- Rotation entry 2891 in the panel certificates modulo 73. -/
noncomputable def e73x2891 : Entry := ⟨((1070,110,205),(-35,1030,-370),(230,-355,-1010)),2,0,61⟩
/-- Rotation entry 2892 in the panel certificates modulo 73. -/
noncomputable def e73x2892 : Entry := ⟨((1027,250,-286),(370,-845,590),(-86,-650,-877)),2,3,64⟩
/-- Rotation entry 2893 in the panel certificates modulo 73. -/
noncomputable def e73x2893 : Entry := ⟨((-876,0,-657),(0,-1095,0),(657,0,-876)),0,3,0⟩
/-- Rotation entry 2894 in the panel certificates modulo 73. -/
noncomputable def e73x2894 : Entry := ⟨((-803,146,-730),(-146,1022,365),(730,365,-730)),4,1,0⟩
/-- Rotation entry 2895 in the panel certificates modulo 73. -/
noncomputable def e73x2895 : Entry := ⟨((-720,660,-495),(-495,180,960),(660,855,180)),0,0,53⟩
/-- Rotation entry 2896 in the panel certificates modulo 73. -/
noncomputable def e73x2896 : Entry := ⟨((180,660,-855),(495,720,660),(-960,495,180)),0,0,63⟩
/-- Rotation entry 2897 in the panel certificates modulo 73. -/
noncomputable def e73x2897 : Entry := ⟨((-960,180,-495),(180,-855,-660),(495,660,-720)),0,0,64⟩
/-- Rotation entry 2898 in the panel certificates modulo 73. -/
noncomputable def e73x2898 : Entry := ⟨((-205,730,-790),(-1030,-365,-70),(-310,730,755)),3,0,3⟩
/-- Rotation entry 2899 in the panel certificates modulo 73. -/
noncomputable def e73x2899 : Entry := ⟨((1070,-230,35),(-205,-1010,-370),(110,355,-1030)),3,0,20⟩
/-- Rotation entry 2900 in the panel certificates modulo 73. -/
noncomputable def e73x2900 : Entry := ⟨((-370,-35,-1030),(1010,-230,-355),(205,1070,-110)),3,0,46⟩
/-- Rotation entry 2901 in the panel certificates modulo 73. -/
noncomputable def e73x2901 : Entry := ⟨((-110,-205,-1070),(-355,-1010,230),(1030,-370,-35)),3,0,66⟩
/-- Rotation entry 2902 in the panel certificates modulo 73. -/
noncomputable def e73x2902 : Entry := ⟨((855,540,-420),(-12,684,855),(684,-663,540)),0,1,41⟩
/-- Rotation entry 2903 in the panel certificates modulo 73. -/
noncomputable def e73x2903 : Entry := ⟨((-495,-660,-720),(876,-657,0),(432,576,-825)),0,1,45⟩
/-- Rotation entry 2904 in the panel certificates modulo 73. -/
noncomputable def e73x2904 : Entry := ⟨((-646,397,-790),(-370,-1010,-205),(803,-146,-730)),3,1,28⟩
/-- Rotation entry 2905 in the panel certificates modulo 73. -/
noncomputable def e73x2905 : Entry := ⟨((595,-790,-470),(-718,-749,350),(-574,118,-925)),3,1,29⟩
/-- Rotation entry 2906 in the panel certificates modulo 73. -/
noncomputable def e73x2906 : Entry := ⟨((190,770,-755),(845,370,590),(-670,685,530)),3,0,61⟩
/-- Rotation entry 2907 in the panel certificates modulo 73. -/
noncomputable def e73x2907 : Entry := ⟨((130,-70,-1085),(-910,-605,-70),(595,-910,130)),3,0,64⟩
/-- Rotation entry 2908 in the panel certificates modulo 73. -/
noncomputable def e73x2908 : Entry := ⟨((972,-495,96),(-15,180,1080),(504,960,-153)),0,2,7⟩
/-- Rotation entry 2909 in the panel certificates modulo 73. -/
noncomputable def e73x2909 : Entry := ⟨((-540,855,-420),(828,660,279),(471,-180,-972)),0,2,29⟩
/-- Rotation entry 2910 in the panel certificates modulo 73. -/
noncomputable def e73x2910 : Entry := ⟨((-365,730,-730),(-1022,-146,365),(-146,-803,-730)),2,1,0⟩
/-- Rotation entry 2911 in the panel certificates modulo 73. -/
noncomputable def e73x2911 : Entry := ⟨((-720,0,-825),(-825,0,720),(0,-1095,0)),0,0,3⟩
/-- Rotation entry 2912 in the panel certificates modulo 73. -/
noncomputable def e73x2912 : Entry := ⟨((-540,855,-420),(120,540,945),(-945,-420,360)),0,0,29⟩
/-- Rotation entry 2913 in the panel certificates modulo 73. -/
noncomputable def e73x2913 : Entry := ⟨((1085,130,-70),(130,-595,910),(-70,910,605)),3,0,51⟩
/-- Rotation entry 2914 in the panel certificates modulo 73. -/
noncomputable def e73x2914 : Entry := ⟨((-595,-350,-850),(-850,595,350),(350,850,-595)),3,0,70⟩
/-- Rotation entry 2915 in the panel certificates modulo 73. -/
noncomputable def e73x2915 : Entry := ⟨((-205,-1010,-370),(1070,-230,35),(110,355,-1030)),3,0,20⟩
/-- Rotation entry 2916 in the panel certificates modulo 73. -/
noncomputable def e73x2916 : Entry := ⟨((-890,-355,-530),(595,-790,-470),(230,670,-835)),3,0,29⟩
/-- Rotation entry 2917 in the panel certificates modulo 73. -/
noncomputable def e73x2917 : Entry := ⟨((792,-369,-660),(720,660,495),(231,-792,720)),0,1,46⟩
/-- Rotation entry 2918 in the panel certificates modulo 73. -/
noncomputable def e73x2918 : Entry := ⟨((-177,-936,-540),(1080,-135,-120),(-36,552,-945)),0,1,72⟩
/-- Rotation entry 2919 in the panel certificates modulo 73. -/
noncomputable def e73x2919 : Entry := ⟨((-365,730,-730),(-146,-803,-730),(-1022,-146,365)),2,1,0⟩
/-- Rotation entry 2920 in the panel certificates modulo 73. -/
noncomputable def e73x2920 : Entry := ⟨((-605,-490,-770),(-490,-605,770),(-770,770,115)),3,0,11⟩
/-- Rotation entry 2921 in the panel certificates modulo 73. -/
noncomputable def e73x2921 : Entry := ⟨((-730,790,-205),(-730,-755,-310),(365,70,-1030)),3,0,18⟩
/-- Rotation entry 2922 in the panel certificates modulo 73. -/
noncomputable def e73x2922 : Entry := ⟨((730,-730,-365),(310,-205,1030),(755,790,-70)),3,0,35⟩
/-- Rotation entry 2923 in the panel certificates modulo 73. -/
noncomputable def e73x2923 : Entry := ⟨((595,-850,-350),(-350,-595,850),(-850,-350,-595)),3,0,72⟩
/-- Rotation entry 2924 in the panel certificates modulo 73. -/
noncomputable def e73x2924 : Entry := ⟨((-15,-1080,-180),(-1080,-15,180),(-180,180,-1065)),0,0,12⟩
/-- Rotation entry 2925 in the panel certificates modulo 73. -/
noncomputable def e73x2925 : Entry := ⟨((-120,-945,-540),(-540,-420,855),(-945,360,-420)),0,0,35⟩
/-- Rotation entry 2926 in the panel certificates modulo 73. -/
noncomputable def e73x2926 : Entry := ⟨((365,730,-730),(70,755,790),(-1030,310,-205)),3,0,19⟩
/-- Rotation entry 2927 in the panel certificates modulo 73. -/
noncomputable def e73x2927 : Entry := ⟨((355,530,-890),(-790,-470,-595),(-670,835,230)),3,0,21⟩
/-- Rotation entry 2928 in the panel certificates modulo 73. -/
noncomputable def e73x2928 : Entry := ⟨((231,720,-792),(720,495,660),(792,-660,-369)),0,2,51⟩
/-- Rotation entry 2929 in the panel certificates modulo 73. -/
noncomputable def e73x2929 : Entry := ⟨((286,-877,-590),(-250,-650,845),(1027,86,370)),3,1,7⟩
/-- Rotation entry 2930 in the panel certificates modulo 73. -/
noncomputable def e73x2930 : Entry := ⟨((146,1022,-365),(803,146,730),(-730,365,730)),2,4,0⟩
/-- Rotation entry 2931 in the panel certificates modulo 73. -/
noncomputable def e73x2931 : Entry := ⟨((-730,-146,-803),(365,-1022,-146),(730,365,-730)),4,5,0⟩
/-- Rotation entry 2932 in the panel certificates modulo 73. -/
noncomputable def e73x2932 : Entry := ⟨((-180,-1080,15),(-180,15,-1080),(-1065,180,180)),0,0,13⟩
/-- Rotation entry 2933 in the panel certificates modulo 73. -/
noncomputable def e73x2933 : Entry := ⟨((-540,945,-120),(420,360,945),(-855,-420,540)),0,0,20⟩
/-- Rotation entry 2934 in the panel certificates modulo 73. -/
noncomputable def e73x2934 : Entry := ⟨((-540,-420,-855),(945,-360,-420),(-120,-945,540)),0,0,25⟩
/-- Rotation entry 2935 in the panel certificates modulo 73. -/
noncomputable def e73x2935 : Entry := ⟨((-420,540,-855),(360,945,420),(-945,120,540)),0,0,27⟩
/-- Rotation entry 2936 in the panel certificates modulo 73. -/
noncomputable def e73x2936 : Entry := ⟨((-365,-1030,70),(730,-205,790),(-730,310,755)),3,0,17⟩
/-- Rotation entry 2937 in the panel certificates modulo 73. -/
noncomputable def e73x2937 : Entry := ⟨((-890,530,355),(595,470,790),(-230,-835,670)),3,0,34⟩
/-- Rotation entry 2938 in the panel certificates modulo 73. -/
noncomputable def e73x2938 : Entry := ⟨((-685,-530,-670),(770,-755,-190),(-370,-590,845)),3,0,49⟩
/-- Rotation entry 2939 in the panel certificates modulo 73. -/
noncomputable def e73x2939 : Entry := ⟨((-845,590,370),(670,530,685),(190,755,-770)),3,0,62⟩
/-- Rotation entry 2940 in the panel certificates modulo 73. -/
noncomputable def e73x2940 : Entry := ⟨((-355,-1010,230),(-110,-205,-1070),(-1030,370,35)),3,0,66⟩
/-- Rotation entry 2941 in the panel certificates modulo 73. -/
noncomputable def e73x2941 : Entry := ⟨((-825,0,720),(432,876,495),(-576,657,-660)),0,1,3⟩
/-- Rotation entry 2942 in the panel certificates modulo 73. -/
noncomputable def e73x2942 : Entry := ⟨((-756,-783,120),(792,-744,135),(15,-180,-1080)),0,1,7⟩
/-- Rotation entry 2943 in the panel certificates modulo 73. -/
noncomputable def e73x2943 : Entry := ⟨((-180,-1065,180),(-636,252,855),(-873,36,-660)),0,1,10⟩
/-- Rotation entry 2944 in the panel certificates modulo 73. -/
noncomputable def e73x2944 : Entry := ⟨((-783,756,-120),(744,792,135),(-180,-15,1080)),0,1,16⟩
/-- Rotation entry 2945 in the panel certificates modulo 73. -/
noncomputable def e73x2945 : Entry := ⟨((-660,-855,-180),(873,-636,-180),(-36,252,-1065)),0,1,53⟩
/-- Rotation entry 2946 in the panel certificates modulo 73. -/
noncomputable def e73x2946 : Entry := ⟨((-960,495,180),(153,-96,1080),(-504,-972,-15)),0,1,63⟩
/-- Rotation entry 2947 in the panel certificates modulo 73. -/
noncomputable def e73x2947 : Entry := ⟨((-792,-756,-15),(-135,120,1080),(-744,783,-180)),0,1,73⟩
/-- Rotation entry 2948 in the panel certificates modulo 73. -/
noncomputable def e73x2948 : Entry := ⟨((-495,-432,-876),(720,-825,0),(660,576,-657)),0,5,1⟩
/-- Rotation entry 2949 in the panel certificates modulo 73. -/
noncomputable def e73x2949 : Entry := ⟨((-1080,180,15),(120,783,-756),(135,744,792)),0,5,9⟩
/-- Rotation entry 2950 in the panel certificates modulo 73. -/
noncomputable def e73x2950 : Entry := ⟨((-180,-495,-960),(15,972,-504),(-1080,96,153)),0,5,55⟩
/-- Rotation entry 2951 in the panel certificates modulo 73. -/
noncomputable def e73x2951 : Entry := ⟨((-660,-369,-792),(720,-792,-231),(-495,-660,720)),0,5,64⟩
/-- Rotation entry 2952 in the panel certificates modulo 73. -/
noncomputable def e73x2952 : Entry := ⟨((125,-350,-1030),(146,-1022,365),(-1078,-179,-70)),3,1,31⟩
/-- Rotation entry 2953 in the panel certificates modulo 73. -/
noncomputable def e73x2953 : Entry := ⟨((-730,365,-730),(146,1022,365),(-803,-146,730)),1,4,0⟩
/-- Rotation entry 2954 in the panel certificates modulo 73. -/
noncomputable def e73x2954 : Entry := ⟨((-670,230,-835),(790,595,-470),(355,-890,-530)),1,0,19⟩
/-- Rotation entry 2955 in the panel certificates modulo 73. -/
noncomputable def e73x2955 : Entry := ⟨((-310,-205,-1030),(730,730,-365),(755,-790,-70)),1,0,28⟩
/-- Rotation entry 2956 in the panel certificates modulo 73. -/
noncomputable def e73x2956 : Entry := ⟨((-355,110,-1030),(230,1070,35),(-1010,205,370)),1,0,32⟩
/-- Rotation entry 2957 in the panel certificates modulo 73. -/
noncomputable def e73x2957 : Entry := ⟨((-530,-890,355),(470,-595,-790),(-835,230,-670)),1,0,36⟩
/-- Rotation entry 2958 in the panel certificates modulo 73. -/
noncomputable def e73x2958 : Entry := ⟨((-590,-845,370),(755,-190,770),(-530,670,685)),1,0,46⟩
/-- Rotation entry 2959 in the panel certificates modulo 73. -/
noncomputable def e73x2959 : Entry := ⟨((-370,-1030,35),(205,-110,-1070),(-1010,355,-230)),1,0,50⟩
/-- Rotation entry 2960 in the panel certificates modulo 73. -/
noncomputable def e73x2960 : Entry := ⟨((-1010,-230,355),(-205,1070,110),(-370,35,-1030)),1,0,53⟩
/-- Rotation entry 2961 in the panel certificates modulo 73. -/
noncomputable def e73x2961 : Entry := ⟨((-910,-595,-130),(-70,-130,1085),(605,-910,-70)),1,0,61⟩
/-- Rotation entry 2962 in the panel certificates modulo 73. -/
noncomputable def e73x2962 : Entry := ⟨((70,-1030,-365),(790,-205,730),(-755,-310,730)),3,0,4⟩
/-- Rotation entry 2963 in the panel certificates modulo 73. -/
noncomputable def e73x2963 : Entry := ⟨((-470,-790,595),(530,355,890),(-835,670,230)),3,0,32⟩
/-- Rotation entry 2964 in the panel certificates modulo 73. -/
noncomputable def e73x2964 : Entry := ⟨((-1071,-228,0),(0,0,1095),(228,-1071,0)),0,1,4⟩
/-- Rotation entry 2965 in the panel certificates modulo 73. -/
noncomputable def e73x2965 : Entry := ⟨((-684,663,540),(12,-684,855),(-855,-540,-420)),0,1,19⟩
/-- Rotation entry 2966 in the panel certificates modulo 73. -/
noncomputable def e73x2966 : Entry := ⟨((-660,495,-720),(-576,432,825),(-657,-876,0)),0,1,61⟩
/-- Rotation entry 2967 in the panel certificates modulo 73. -/
noncomputable def e73x2967 : Entry := ⟨((-177,-936,540),(1080,-135,120),(36,-552,-945)),0,1,68⟩
/-- Rotation entry 2968 in the panel certificates modulo 73. -/
noncomputable def e73x2968 : Entry := ⟨((-756,-120,783),(15,1080,180),(-792,135,-744)),0,3,12⟩
/-- Rotation entry 2969 in the panel certificates modulo 73. -/
noncomputable def e73x2969 : Entry := ⟨((-855,420,540),(12,-855,684),(-684,-540,-663)),0,3,39⟩
/-- Rotation entry 2970 in the panel certificates modulo 73. -/
noncomputable def e73x2970 : Entry := ⟨((730,365,-730),(-803,146,-730),(146,-1022,-365)),4,1,0⟩
/-- Rotation entry 2971 in the panel certificates modulo 73. -/
noncomputable def e73x2971 : Entry := ⟨((-540,945,120),(420,360,-945),(855,420,540)),0,0,42⟩
/-- Rotation entry 2972 in the panel certificates modulo 73. -/
noncomputable def e73x2972 : Entry := ⟨((-180,960,-495),(-660,-495,-720),(-855,180,660)),0,0,59⟩
/-- Rotation entry 2973 in the panel certificates modulo 73. -/
noncomputable def e73x2973 : Entry := ⟨((-250,845,650),(-650,-650,595),(845,-250,650)),1,0,6⟩
/-- Rotation entry 2974 in the panel certificates modulo 73. -/
noncomputable def e73x2974 : Entry := ⟨((-595,650,650),(650,-250,845),(-650,-845,250)),1,0,16⟩
/-- Rotation entry 2975 in the panel certificates modulo 73. -/
noncomputable def e73x2975 : Entry := ⟨((730,205,790),(365,-1030,-70),(-730,-310,755)),1,0,18⟩
/-- Rotation entry 2976 in the panel certificates modulo 73. -/
noncomputable def e73x2976 : Entry := ⟨((730,730,-365),(-310,-205,-1030),(-755,790,70)),1,0,28⟩
/-- Rotation entry 2977 in the panel certificates modulo 73. -/
noncomputable def e73x2977 : Entry := ⟨((275,950,470),(250,-530,925),(1030,-125,-350)),1,0,33⟩
/-- Rotation entry 2978 in the panel certificates modulo 73. -/
noncomputable def e73x2978 : Entry := ⟨((-925,530,-250),(-350,-125,1030),(470,950,275)),1,0,41⟩
/-- Rotation entry 2979 in the panel certificates modulo 73. -/
noncomputable def e73x2979 : Entry := ⟨((470,835,530),(790,-670,355),(-595,-230,890)),3,0,6⟩
/-- Rotation entry 2980 in the panel certificates modulo 73. -/
noncomputable def e73x2980 : Entry := ⟨((-890,230,595),(-530,-835,-470),(355,-670,790)),3,0,16⟩
/-- Rotation entry 2981 in the panel certificates modulo 73. -/
noncomputable def e73x2981 : Entry := ⟨((925,530,250),(470,-950,275),(-350,125,1030)),3,0,22⟩
/-- Rotation entry 2982 in the panel certificates modulo 73. -/
noncomputable def e73x2982 : Entry := ⟨((-1030,355,110),(35,-230,1070),(370,1010,205)),3,0,28⟩
/-- Rotation entry 2983 in the panel certificates modulo 73. -/
noncomputable def e73x2983 : Entry := ⟨((-205,370,1010),(-1070,35,-230),(-110,-1030,355)),3,0,41⟩
/-- Rotation entry 2984 in the panel certificates modulo 73. -/
noncomputable def e73x2984 : Entry := ⟨((-250,1030,275),(925,350,-470),(530,-125,950)),3,0,63⟩
/-- Rotation entry 2985 in the panel certificates modulo 73. -/
noncomputable def e73x2985 : Entry := ⟨((-205,730,790),(310,-730,755),(-1030,-365,70)),4,0,2⟩
/-- Rotation entry 2986 in the panel certificates modulo 73. -/
noncomputable def e73x2986 : Entry := ⟨((115,770,770),(-770,-490,605),(770,-605,490)),4,0,16⟩
/-- Rotation entry 2987 in the panel certificates modulo 73. -/
noncomputable def e73x2987 : Entry := ⟨((-730,730,-365),(755,790,70),(-310,205,1030)),4,0,25⟩
/-- Rotation entry 2988 in the panel certificates modulo 73. -/
noncomputable def e73x2988 : Entry := ⟨((790,755,-70),(205,-310,-1030),(-730,730,-365)),4,0,26⟩
/-- Rotation entry 2989 in the panel certificates modulo 73. -/
noncomputable def e73x2989 : Entry := ⟨((-595,-470,790),(890,-530,355),(230,835,670)),4,0,28⟩
/-- Rotation entry 2990 in the panel certificates modulo 73. -/
noncomputable def e73x2990 : Entry := ⟨((-530,890,-355),(-470,-595,-790),(-835,-230,670)),4,0,33⟩
/-- Rotation entry 2991 in the panel certificates modulo 73. -/
noncomputable def e73x2991 : Entry := ⟨((-1030,370,-35),(-355,-1010,-230),(-110,-205,1070)),4,0,49⟩
/-- Rotation entry 2992 in the panel certificates modulo 73. -/
noncomputable def e73x2992 : Entry := ⟨((0,1095,0),(81,0,-1092),(-1092,0,-81)),0,2,2⟩
/-- Rotation entry 2993 in the panel certificates modulo 73. -/
noncomputable def e73x2993 : Entry := ⟨((177,1080,36),(936,-135,-552),(540,-120,945)),0,2,41⟩
/-- Rotation entry 2994 in the panel certificates modulo 73. -/
noncomputable def e73x2994 : Entry := ⟨((-180,855,660),(-471,540,-828),(972,420,-279)),0,2,64⟩
/-- Rotation entry 2995 in the panel certificates modulo 73. -/
noncomputable def e73x2995 : Entry := ⟨((120,1080,135),(783,-180,744),(756,15,-792)),0,2,68⟩
/-- Rotation entry 2996 in the panel certificates modulo 73. -/
noncomputable def e73x2996 : Entry := ⟨((-855,540,420),(180,-471,972),(660,828,279)),0,5,22⟩
/-- Rotation entry 2997 in the panel certificates modulo 73. -/
noncomputable def e73x2997 : Entry := ⟨((540,663,684),(855,-684,-12),(420,540,-855)),0,5,26⟩
/-- Rotation entry 2998 in the panel certificates modulo 73. -/
noncomputable def e73x2998 : Entry := ⟨((-945,-120,540),(-540,432,-849),(120,999,432)),0,5,36⟩
/-- Rotation entry 2999 in the panel certificates modulo 73. -/
noncomputable def e73x2999 : Entry := ⟨((-855,660,180),(-420,-279,-972),(540,828,-471)),0,5,57⟩
/-- Rotation entry 3000 in the panel certificates modulo 73. -/
noncomputable def e73x3000 : Entry := ⟨((495,720,660),(720,231,-792),(-660,792,-369)),0,5,63⟩
/-- Rotation entry 3001 in the panel certificates modulo 73. -/
noncomputable def e73x3001 : Entry := ⟨((854,685,22),(605,-770,490),(-322,370,979)),4,2,10⟩
/-- Rotation entry 3002 in the panel certificates modulo 73. -/
noncomputable def e73x3002 : Entry := ⟨((180,-1080,-15),(180,15,1080),(-1065,-180,180)),0,0,15⟩
/-- Rotation entry 3003 in the panel certificates modulo 73. -/
noncomputable def e73x3003 : Entry := ⟨((-490,-770,-605),(770,115,-770),(605,-770,490)),4,0,10⟩
/-- Rotation entry 3004 in the panel certificates modulo 73. -/
noncomputable def e73x3004 : Entry := ⟨((-365,-730,-730),(-70,790,-755),(1030,-205,-310)),4,0,21⟩
/-- Rotation entry 3005 in the panel certificates modulo 73. -/
noncomputable def e73x3005 : Entry := ⟨((790,-595,470),(355,890,530),(-670,-230,835)),4,0,22⟩
/-- Rotation entry 3006 in the panel certificates modulo 73. -/
noncomputable def e73x3006 : Entry := ⟨((275,-470,-950),(-1030,-350,-125),(250,-925,530)),4,0,23⟩
/-- Rotation entry 3007 in the panel certificates modulo 73. -/
noncomputable def e73x3007 : Entry := ⟨((-1010,-370,-205),(-355,1030,-110),(230,-35,-1070)),4,0,27⟩
/-- Rotation entry 3008 in the panel certificates modulo 73. -/
noncomputable def e73x3008 : Entry := ⟨((125,-350,1030),(-950,470,275),(-530,-925,-250)),4,0,29⟩
/-- Rotation entry 3009 in the panel certificates modulo 73. -/
noncomputable def e73x3009 : Entry := ⟨((-470,-595,-790),(-530,890,-355),(835,230,-670)),4,0,33⟩
/-- Rotation entry 3010 in the panel certificates modulo 73. -/
noncomputable def e73x3010 : Entry := ⟨((470,-950,-275),(-350,125,-1030),(925,530,-250)),4,0,40⟩
/-- Rotation entry 3011 in the panel certificates modulo 73. -/
noncomputable def e73x3011 : Entry := ⟨((-1085,-130,-70),(-70,910,-605),(130,-595,-910)),4,0,50⟩
/-- Rotation entry 3012 in the panel certificates modulo 73. -/
noncomputable def e73x3012 : Entry := ⟨((370,-685,770),(-590,530,755),(-845,-670,-190)),4,0,72⟩
/-- Rotation entry 3013 in the panel certificates modulo 73. -/
noncomputable def e73x3013 : Entry := ⟨((-504,-960,153),(-15,180,1080),(-972,495,-96)),0,2,7⟩
/-- Rotation entry 3014 in the panel certificates modulo 73. -/
noncomputable def e73x3014 : Entry := ⟨((153,-960,504),(-96,495,972),(-1080,-180,-15)),0,2,8⟩
/-- Rotation entry 3015 in the panel certificates modulo 73. -/
noncomputable def e73x3015 : Entry := ⟨((441,-960,288),(-288,180,1041),(960,495,180)),0,2,66⟩
/-- Rotation entry 3016 in the panel certificates modulo 73. -/
noncomputable def e73x3016 : Entry := ⟨((945,-420,360),(504,360,-903),(-228,-945,-504)),0,2,24⟩
/-- Rotation entry 3017 in the panel certificates modulo 73. -/
noncomputable def e73x3017 : Entry := ⟨((-540,-945,-120),(-849,540,-432),(432,-120,-999)),0,2,39⟩
/-- Rotation entry 3018 in the panel certificates modulo 73. -/
noncomputable def e73x3018 : Entry := ⟨((-828,-471,-540),(-279,972,-420),(660,-180,-855)),0,4,43⟩
/-- Rotation entry 3019 in the panel certificates modulo 73. -/
noncomputable def e73x3019 : Entry := ⟨((828,-540,-471),(-279,420,-972),(-660,-855,-180)),0,2,53⟩
/-- Rotation entry 3020 in the panel certificates modulo 73. -/
noncomputable def e73x3020 : Entry := ⟨((-146,-803,-730),(-365,730,-730),(1022,146,-365)),2,1,0⟩
/-- Rotation entry 3021 in the panel certificates modulo 73. -/
noncomputable def e73x3021 : Entry := ⟨((-310,-730,-755),(1030,-365,-70),(-205,-730,790)),2,0,2⟩
/-- Rotation entry 3022 in the panel certificates modulo 73. -/
noncomputable def e73x3022 : Entry := ⟨((-275,-950,470),(1030,-125,350),(250,-530,-925)),2,0,27⟩
/-- Rotation entry 3023 in the panel certificates modulo 73. -/
noncomputable def e73x3023 : Entry := ⟨((-230,-1070,35),(1010,-205,370),(355,-110,-1030)),2,0,30⟩
/-- Rotation entry 3024 in the panel certificates modulo 73. -/
noncomputable def e73x3024 : Entry := ⟨((-890,-530,-355),(230,-835,670),(-595,470,790)),2,0,35⟩
/-- Rotation entry 3025 in the panel certificates modulo 73. -/
noncomputable def e73x3025 : Entry := ⟨((-1030,-205,310),(70,790,755),(-365,730,-730)),2,0,42⟩
/-- Rotation entry 3026 in the panel certificates modulo 73. -/
noncomputable def e73x3026 : Entry := ⟨((-770,-755,-190),(-685,530,670),(370,-590,845)),2,0,44⟩
/-- Rotation entry 3027 in the panel certificates modulo 73. -/
noncomputable def e73x3027 : Entry := ⟨((275,-1030,250),(470,350,925),(-950,-125,530)),2,0,60⟩
/-- Rotation entry 3028 in the panel certificates modulo 73. -/
noncomputable def e73x3028 : Entry := ⟨((35,-1030,370),(-230,355,1010),(-1070,-110,-205)),2,0,61⟩
/-- Rotation entry 3029 in the panel certificates modulo 73. -/
noncomputable def e73x3029 : Entry := ⟨((-370,205,-1010),(-35,1070,230),(-1030,-110,355)),4,0,24⟩
/-- Rotation entry 3030 in the panel certificates modulo 73. -/
noncomputable def e73x3030 : Entry := ⟨((-205,-1010,370),(110,355,1030),(1070,-230,-35)),4,0,42⟩
/-- Rotation entry 3031 in the panel certificates modulo 73. -/
noncomputable def e73x3031 : Entry := ⟨((370,-1030,35),(-1010,-355,230),(-205,-110,-1070)),4,0,43⟩
/-- Rotation entry 3032 in the panel certificates modulo 73. -/
noncomputable def e73x3032 : Entry := ⟨((-925,-350,-470),(-530,125,950),(250,-1030,275)),4,0,44⟩
/-- Rotation entry 3033 in the panel certificates modulo 73. -/
noncomputable def e73x3033 : Entry := ⟨((-350,-925,470),(-125,530,950),(-1030,250,-275)),4,0,51⟩
/-- Rotation entry 3034 in the panel certificates modulo 73. -/
noncomputable def e73x3034 : Entry := ⟨((230,-1010,355),(35,370,1030),(-1070,-205,110)),4,0,57⟩
/-- Rotation entry 3035 in the panel certificates modulo 73. -/
noncomputable def e73x3035 : Entry := ⟨((-1092,0,-81),(0,1095,0),(-81,0,1092)),0,2,2⟩
/-- Rotation entry 3036 in the panel certificates modulo 73. -/
noncomputable def e73x3036 : Entry := ⟨((-180,180,-1065),(873,660,-36),(-636,855,252)),0,2,12⟩
/-- Rotation entry 3037 in the panel certificates modulo 73. -/
noncomputable def e73x3037 : Entry := ⟨((-663,540,-684),(-540,420,855),(-684,-855,-12)),0,2,28⟩
/-- Rotation entry 3038 in the panel certificates modulo 73. -/
noncomputable def e73x3038 : Entry := ⟨((288,-960,-441),(1041,180,288),(-180,-495,960)),0,2,57⟩
/-- Rotation entry 3039 in the panel certificates modulo 73. -/
noncomputable def e73x3039 : Entry := ⟨((-495,-720,-660),(-432,825,-576),(-876,0,657)),0,2,63⟩
/-- Rotation entry 3040 in the panel certificates modulo 73. -/
noncomputable def e73x3040 : Entry := ⟨((-471,540,-828),(-180,855,660),(-972,-420,279)),0,2,64⟩
/-- Rotation entry 3041 in the panel certificates modulo 73. -/
noncomputable def e73x3041 : Entry := ⟨((-1080,120,135),(-36,-945,552),(-177,-540,-936)),0,2,67⟩
/-- Rotation entry 3042 in the panel certificates modulo 73. -/
noncomputable def e73x3042 : Entry := ⟨((-1080,-120,135),(-36,945,552),(177,-540,936)),0,2,71⟩
/-- Rotation entry 3043 in the panel certificates modulo 73. -/
noncomputable def e73x3043 : Entry := ⟨((-432,-495,876),(825,-720,0),(-576,-660,-657)),0,3,4⟩
/-- Rotation entry 3044 in the panel certificates modulo 73. -/
noncomputable def e73x3044 : Entry := ⟨((180,180,-1065),(-873,660,-36),(-636,-855,-252)),0,3,5⟩
/-- Rotation entry 3045 in the panel certificates modulo 73. -/
noncomputable def e73x3045 : Entry := ⟨((-540,-855,420),(-828,660,279),(-471,-180,-972)),0,3,24⟩
/-- Rotation entry 3046 in the panel certificates modulo 73. -/
noncomputable def e73x3046 : Entry := ⟨((-873,-180,-636),(-36,1065,-252),(-660,180,855)),0,3,43⟩
/-- Rotation entry 3047 in the panel certificates modulo 73. -/
noncomputable def e73x3047 : Entry := ⟨((-36,-1065,-252),(873,-180,636),(-660,-180,855)),0,3,51⟩
/-- Rotation entry 3048 in the panel certificates modulo 73. -/
noncomputable def e73x3048 : Entry := ⟨((365,-730,-730),(1022,365,146),(146,-730,803)),1,2,0⟩
/-- Rotation entry 3049 in the panel certificates modulo 73. -/
noncomputable def e73x3049 : Entry := ⟨((-730,-730,-365),(803,-730,-146),(-146,-365,1022)),2,2,0⟩
/-- Rotation entry 3050 in the panel certificates modulo 73. -/
noncomputable def e73x3050 : Entry := ⟨((-146,-730,-803),(-1022,365,-146),(-365,-730,730)),3,2,0⟩
/-- Rotation entry 3051 in the panel certificates modulo 73. -/
noncomputable def e73x3051 : Entry := ⟨((-790,-730,205),(-755,730,-310),(-70,365,1030)),2,0,3⟩
/-- Rotation entry 3052 in the panel certificates modulo 73. -/
noncomputable def e73x3052 : Entry := ⟨((-250,-925,-530),(275,470,-950),(1030,-350,125)),2,0,32⟩
/-- Rotation entry 3053 in the panel certificates modulo 73. -/
noncomputable def e73x3053 : Entry := ⟨((605,-70,910),(-70,1085,130),(-910,-130,595)),2,0,57⟩
/-- Rotation entry 3054 in the panel certificates modulo 73. -/
noncomputable def e73x3054 : Entry := ⟨((-576,-657,-660),(825,0,-720),(432,-876,495)),0,4,3⟩
/-- Rotation entry 3055 in the panel certificates modulo 73. -/
noncomputable def e73x3055 : Entry := ⟨((-432,-849,-540),(-999,432,120),(-120,-540,945)),0,4,31⟩
/-- Rotation entry 3056 in the panel certificates modulo 73. -/
noncomputable def e73x3056 : Entry := ⟨((-36,-177,1080),(-552,936,135),(945,540,120)),0,4,32⟩
/-- Rotation entry 3057 in the panel certificates modulo 73. -/
noncomputable def e73x3057 : Entry := ⟨((-471,-972,-180),(-540,420,-855),(828,-279,-660)),0,4,34⟩
/-- Rotation entry 3058 in the panel certificates modulo 73. -/
noncomputable def e73x3058 : Entry := ⟨((231,-1008,360),(360,420,945),(1008,81,-420)),0,4,37⟩
/-- Rotation entry 3059 in the panel certificates modulo 73. -/
noncomputable def e73x3059 : Entry := ⟨((504,-972,15),(960,495,-180),(-153,-96,-1080)),0,4,49⟩
/-- Rotation entry 3060 in the panel certificates modulo 73. -/
noncomputable def e73x3060 : Entry := ⟨((495,-960,180),(972,504,15),(-96,153,1080)),0,4,51⟩
/-- Rotation entry 3061 in the panel certificates modulo 73. -/
noncomputable def e73x3061 : Entry := ⟨((135,120,1080),(744,783,-180),(792,-756,-15)),0,4,72⟩
/-- Rotation entry 3062 in the panel certificates modulo 73. -/
noncomputable def e73x3062 : Entry := ⟨((180,-1065,180),(-855,-252,-636),(660,-36,-873)),0,5,7⟩
/-- Rotation entry 3063 in the panel certificates modulo 73. -/
noncomputable def e73x3063 : Entry := ⟨((0,-81,1092),(0,1092,81),(-1095,0,0)),0,5,17⟩
/-- Rotation entry 3064 in the panel certificates modulo 73. -/
noncomputable def e73x3064 : Entry := ⟨((-540,-828,471),(-855,660,180),(-420,-279,-972)),0,5,57⟩
/-- Rotation entry 3065 in the panel certificates modulo 73. -/
noncomputable def e73x3065 : Entry := ⟨((81,-1008,420),(1008,231,360),(420,-360,-945)),0,4,21⟩
/-- Rotation entry 3066 in the panel certificates modulo 73. -/
noncomputable def e73x3066 : Entry := ⟨((-125,-350,1030),(950,470,275),(-530,925,250)),1,0,24⟩
/-- Rotation entry 3067 in the panel certificates modulo 73. -/
noncomputable def e73x3067 : Entry := ⟨((130,-1085,70),(-595,-130,-910),(-910,-70,605)),1,0,66⟩
/-- Rotation entry 3068 in the panel certificates modulo 73. -/
noncomputable def e73x3068 : Entry := ⟨((230,-670,835),(595,790,470),(-890,355,530)),2,0,24⟩
/-- Rotation entry 3069 in the panel certificates modulo 73. -/
noncomputable def e73x3069 : Entry := ⟨((-1085,70,-130),(-70,605,910),(-130,-910,595)),2,0,46⟩
/-- Rotation entry 3070 in the panel certificates modulo 73. -/
noncomputable def e73x3070 : Entry := ⟨((-230,-1010,-355),(1070,-205,-110),(35,-370,1030)),2,0,62⟩
/-- Rotation entry 3071 in the panel certificates modulo 73. -/
noncomputable def e73x3071 : Entry := ⟨((-530,-835,-470),(-355,670,-790),(-890,230,595)),3,0,16⟩
/-- Rotation entry 3072 in the panel certificates modulo 73. -/
noncomputable def e73x3072 : Entry := ⟨((470,-950,275),(925,530,250),(350,-125,-1030)),3,0,22⟩
/-- Rotation entry 3073 in the panel certificates modulo 73. -/
noncomputable def e73x3073 : Entry := ⟨((-355,-1010,230),(1030,-370,-35),(110,205,1070)),3,0,66⟩
/-- Rotation entry 3074 in the panel certificates modulo 73. -/
noncomputable def e73x3074 : Entry := ⟨((-36,-660,873),(252,-855,-636),(-1065,-180,-180)),0,3,16⟩
/-- Rotation entry 3075 in the panel certificates modulo 73. -/
noncomputable def e73x3075 : Entry := ⟨((120,-945,540),(999,-120,-432),(432,540,849)),0,3,28⟩
/-- Rotation entry 3076 in the panel certificates modulo 73. -/
noncomputable def e73x3076 : Entry := ⟨((-36,-1080,-177),(552,135,-936),(-945,120,-540)),0,3,33⟩
/-- Rotation entry 3077 in the panel certificates modulo 73. -/
noncomputable def e73x3077 : Entry := ⟨((180,-855,660),(-471,540,828),(-972,-420,-279)),0,3,45⟩
/-- Rotation entry 3078 in the panel certificates modulo 73. -/
noncomputable def e73x3078 : Entry := ⟨((96,-1080,-153),(495,180,-960),(972,15,504)),0,3,46⟩
/-- Rotation entry 3079 in the panel certificates modulo 73. -/
noncomputable def e73x3079 : Entry := ⟨((-660,-855,180),(828,-540,471),(279,-420,-972)),0,3,47⟩
/-- Rotation entry 3080 in the panel certificates modulo 73. -/
noncomputable def e73x3080 : Entry := ⟨((-1041,-180,288),(-288,960,-441),(180,495,960)),0,3,55⟩
/-- Rotation entry 3081 in the panel certificates modulo 73. -/
noncomputable def e73x3081 : Entry := ⟨((-855,-180,-660),(-252,1065,36),(-636,-180,873)),0,3,58⟩
/-- Rotation entry 3082 in the panel certificates modulo 73. -/
noncomputable def e73x3082 : Entry := ⟨((660,-495,720),(369,-660,-792),(-792,-720,231)),0,3,61⟩
/-- Rotation entry 3083 in the panel certificates modulo 73. -/
noncomputable def e73x3083 : Entry := ⟨((-228,-1071,0),(0,0,-1095),(1071,-228,0)),0,4,1⟩
/-- Rotation entry 3084 in the panel certificates modulo 73. -/
noncomputable def e73x3084 : Entry := ⟨((-1080,15,180),(153,-504,960),(-96,-972,-495)),0,4,6⟩
/-- Rotation entry 3085 in the panel certificates modulo 73. -/
noncomputable def e73x3085 : Entry := ⟨((-855,-660,180),(252,-36,1065),(-636,873,180)),0,4,62⟩
/-- Rotation entry 3086 in the panel certificates modulo 73. -/
noncomputable def e73x3086 : Entry := ⟨((-180,-660,855),(972,279,420),(471,-828,-540)),0,4,63⟩
/-- Rotation entry 3087 in the panel certificates modulo 73. -/
noncomputable def e73x3087 : Entry := ⟨((-552,36,945),(-936,-177,-540),(135,-1080,120)),0,4,71⟩
/-- Rotation entry 3088 in the panel certificates modulo 73. -/
noncomputable def e73x3088 : Entry := ⟨((-979,-250,422),(-110,1030,355),(-478,275,-946)),1,3,22⟩
/-- Rotation entry 3089 in the panel certificates modulo 73. -/
noncomputable def e73x3089 : Entry := ⟨((418,-974,275),(950,275,-470),(-349,-418,-950)),2,4,28⟩
/-- Rotation entry 3090 in the panel certificates modulo 73. -/
noncomputable def e73x3090 : Entry := ⟨((350,-850,-595),(-595,350,-850),(-850,-595,350)),1,0,74⟩
/-- Rotation entry 3091 in the panel certificates modulo 73. -/
noncomputable def e73x3091 : Entry := ⟨((205,-1070,110),(-1010,-230,-355),(-370,35,1030)),2,0,47⟩
/-- Rotation entry 3092 in the panel certificates modulo 73. -/
noncomputable def e73x3092 : Entry := ⟨((-230,-1010,-355),(-1070,205,110),(35,-370,1030)),2,0,62⟩
/-- Rotation entry 3093 in the panel certificates modulo 73. -/
noncomputable def e73x3093 : Entry := ⟨((-972,96,495),(15,1080,-180),(-504,-153,-960)),0,4,11⟩
/-- Rotation entry 3094 in the panel certificates modulo 73. -/
noncomputable def e73x3094 : Entry := ⟨((-756,-792,15),(-783,744,-180),(-120,135,1080)),0,4,74⟩
/-- Rotation entry 3095 in the panel certificates modulo 73. -/
noncomputable def e73x3095 : Entry := ⟨((146,1022,365),(-730,365,-730),(803,146,-730)),1,4,0⟩
/-- Rotation entry 3096 in the panel certificates modulo 73. -/
noncomputable def e73x3096 : Entry := ⟨((670,-355,790),(230,-890,-595),(-835,-530,470)),3,0,10⟩
/-- Rotation entry 3097 in the panel certificates modulo 73. -/
noncomputable def e73x3097 : Entry := ⟨((355,110,1030),(1010,205,-370),(230,-1070,35)),3,0,23⟩
/-- Rotation entry 3098 in the panel certificates modulo 73. -/
noncomputable def e73x3098 : Entry := ⟨((755,790,-70),(-310,205,-1030),(-730,730,365)),3,0,35⟩
/-- Rotation entry 3099 in the panel certificates modulo 73. -/
noncomputable def e73x3099 : Entry := ⟨((-441,960,288),(-960,-495,180),(288,-180,1041)),0,3,49⟩
/-- Rotation entry 3100 in the panel certificates modulo 73. -/
noncomputable def e73x3100 : Entry := ⟨((-15,-180,1080),(756,-783,-120),(-792,-744,-135)),0,4,9⟩
/-- Rotation entry 3101 in the panel certificates modulo 73. -/
noncomputable def e73x3101 : Entry := ⟨((-504,-153,960),(972,-96,495),(15,1080,180)),0,4,12⟩
/-- Rotation entry 3102 in the panel certificates modulo 73. -/
noncomputable def e73x3102 : Entry := ⟨((180,-180,1065),(855,-636,-252),(660,873,36)),0,6,12⟩
/-- Rotation entry 3103 in the panel certificates modulo 73. -/
noncomputable def e73x3103 : Entry := ⟨((-420,-279,972),(-855,660,-180),(540,828,471)),0,6,55⟩
/-- Rotation entry 3104 in the panel certificates modulo 73. -/
noncomputable def e73x3104 : Entry := ⟨((509,730,638),(-790,730,-205),(562,365,-866)),3,3,2⟩
/-- Rotation entry 3105 in the panel certificates modulo 73. -/
noncomputable def e73x3105 : Entry := ⟨((419,910,-442),(-910,130,-595),(-442,595,806)),3,3,60⟩
/-- Rotation entry 3106 in the panel certificates modulo 73. -/
noncomputable def e73x3106 : Entry := ⟨((130,595,910),(-1085,130,70),(70,910,-605)),1,0,43⟩
/-- Rotation entry 3107 in the panel certificates modulo 73. -/
noncomputable def e73x3107 : Entry := ⟨((792,231,720),(369,792,-660),(660,-720,-495)),0,1,60⟩
/-- Rotation entry 3108 in the panel certificates modulo 73. -/
noncomputable def e73x3108 : Entry := ⟨((873,-660,36),(636,855,252),(-180,-180,1065)),0,3,5⟩
/-- Rotation entry 3109 in the panel certificates modulo 73. -/
noncomputable def e73x3109 : Entry := ⟨((180,-495,960),(-288,-960,-441),(1041,-180,-288)),0,3,60⟩
/-- Rotation entry 3110 in the panel certificates modulo 73. -/
noncomputable def e73x3110 : Entry := ⟨((-180,-180,1065),(660,-873,-36),(-855,-636,-252)),0,6,5⟩
/-- Rotation entry 3111 in the panel certificates modulo 73. -/
noncomputable def e73x3111 : Entry := ⟨((-420,360,945),(945,504,228),(360,-903,504)),0,6,21⟩
/-- Rotation entry 3112 in the panel certificates modulo 73. -/
noncomputable def e73x3112 : Entry := ⟨((-180,744,783),(-15,792,-756),(-1080,-135,-120)),0,6,73⟩
/-- Rotation entry 3113 in the panel certificates modulo 73. -/
noncomputable def e73x3113 : Entry := ⟨((770,-190,755),(685,670,-530),(-370,845,590)),1,0,45⟩
/-- Rotation entry 3114 in the panel certificates modulo 73. -/
noncomputable def e73x3114 : Entry := ⟨((22,-854,685),(490,-605,-770),(979,322,370)),1,1,5⟩
/-- Rotation entry 3115 in the panel certificates modulo 73. -/
noncomputable def e73x3115 : Entry := ⟨((946,-422,355),(275,-250,-1030),(478,979,-110)),1,1,56⟩
/-- Rotation entry 3116 in the panel certificates modulo 73. -/
noncomputable def e73x3116 : Entry := ⟨((35,602,914),(230,890,-595),(1070,-211,98)),1,6,8⟩
/-- Rotation entry 3117 in the panel certificates modulo 73. -/
noncomputable def e73x3117 : Entry := ⟨((530,-355,890),(835,670,-230),(470,-790,-595)),1,0,23⟩
/-- Rotation entry 3118 in the panel certificates modulo 73. -/
noncomputable def e73x3118 : Entry := ⟨((275,470,950),(-1030,350,125),(-250,-925,530)),1,0,30⟩
/-- Rotation entry 3119 in the panel certificates modulo 73. -/
noncomputable def e73x3119 : Entry := ⟨((-70,-130,1085),(-910,-595,-130),(-605,910,70)),1,0,61⟩
/-- Rotation entry 3120 in the panel certificates modulo 73. -/
noncomputable def e73x3120 : Entry := ⟨((-370,590,845),(-685,530,-670),(-770,-755,190)),1,0,63⟩
/-- Rotation entry 3121 in the panel certificates modulo 73. -/
noncomputable def e73x3121 : Entry := ⟨((792,-744,135),(-756,-783,120),(-15,180,1080)),0,1,7⟩
/-- Rotation entry 3122 in the panel certificates modulo 73. -/
noncomputable def e73x3122 : Entry := ⟨((855,540,420),(-684,663,540),(12,-684,855)),0,1,19⟩
/-- Rotation entry 3123 in the panel certificates modulo 73. -/
noncomputable def e73x3123 : Entry := ⟨((180,-1065,-180),(-660,36,-873),(-855,-252,636)),0,6,8⟩
/-- Rotation entry 3124 in the panel certificates modulo 73. -/
noncomputable def e73x3124 : Entry := ⟨((205,730,790),(1030,-365,70),(-310,-730,755)),1,0,3⟩
/-- Rotation entry 3125 in the panel certificates modulo 73. -/
noncomputable def e73x3125 : Entry := ⟨((310,-755,-730),(-1030,-70,-365),(-205,-790,730)),2,0,4⟩
/-- Rotation entry 3126 in the panel certificates modulo 73. -/
noncomputable def e73x3126 : Entry := ⟨((1010,-205,370),(-355,110,1030),(-230,-1070,35)),2,0,30⟩
/-- Rotation entry 3127 in the panel certificates modulo 73. -/
noncomputable def e73x3127 : Entry := ⟨((-231,-1008,360),(360,-420,-945),(1008,-81,420)),0,1,32⟩
/-- Rotation entry 3128 in the panel certificates modulo 73. -/
noncomputable def e73x3128 : Entry := ⟨((-660,-180,855),(-279,-972,-420),(828,-471,540)),0,1,51⟩
/-- Rotation entry 3129 in the panel certificates modulo 73. -/
noncomputable def e73x3129 : Entry := ⟨((96,153,1080),(495,960,-180),(-972,504,15)),0,1,54⟩
/-- Rotation entry 3130 in the panel certificates modulo 73. -/
noncomputable def e73x3130 : Entry := ⟨((-576,432,825),(-660,495,-720),(-657,-876,0)),0,1,61⟩
/-- Rotation entry 3131 in the panel certificates modulo 73. -/
noncomputable def e73x3131 : Entry := ⟨((153,-96,1080),(-960,495,180),(-504,-972,-15)),0,1,63⟩
/-- Rotation entry 3132 in the panel certificates modulo 73. -/
noncomputable def e73x3132 : Entry := ⟨((1080,180,15),(135,-744,-792),(120,-783,756)),0,5,8⟩
/-- Rotation entry 3133 in the panel certificates modulo 73. -/
noncomputable def e73x3133 : Entry := ⟨((-855,-684,-12),(540,-663,-684),(420,-540,855)),0,5,27⟩
/-- Rotation entry 3134 in the panel certificates modulo 73. -/
noncomputable def e73x3134 : Entry := ⟨((-730,-730,365),(-730,803,146),(-365,-146,-1022)),1,6,0⟩
/-- Rotation entry 3135 in the panel certificates modulo 73. -/
noncomputable def e73x3135 : Entry := ⟨((-530,-950,-125),(-250,275,-1030),(-925,470,350)),1,0,64⟩
/-- Rotation entry 3136 in the panel certificates modulo 73. -/
noncomputable def e73x3136 : Entry := ⟨((-636,-252,855),(-873,-36,-660),(-180,1065,180)),0,4,8⟩
/-- Rotation entry 3137 in the panel certificates modulo 73. -/
noncomputable def e73x3137 : Entry := ⟨((-135,-792,744),(-1080,15,-180),(120,-756,-783)),0,5,5⟩
/-- Rotation entry 3138 in the panel certificates modulo 73. -/
noncomputable def e73x3138 : Entry := ⟨((180,-1065,180),(-855,-252,-636),(-660,36,873)),0,5,7⟩
/-- Rotation entry 3139 in the panel certificates modulo 73. -/
noncomputable def e73x3139 : Entry := ⟨((-495,-960,-180),(960,-441,-288),(180,-288,1041)),0,5,43⟩
/-- Rotation entry 3140 in the panel certificates modulo 73. -/
noncomputable def e73x3140 : Entry := ⟨((-670,-790,-355),(806,-733,110),(-317,-194,1030)),1,4,11⟩
/-- Rotation entry 3141 in the panel certificates modulo 73. -/
noncomputable def e73x3141 : Entry := ⟨((70,-605,910),(755,686,398),(790,-602,-461)),1,5,52⟩
/-- Rotation entry 3142 in the panel certificates modulo 73. -/
noncomputable def e73x3142 : Entry := ⟨((755,-790,70),(398,461,910),(-686,-602,605)),2,4,34⟩
/-- Rotation entry 3143 in the panel certificates modulo 73. -/
noncomputable def e73x3143 : Entry := ⟨((-755,190,770),(778,-29,770),(-154,-1078,115)),2,4,52⟩
/-- Rotation entry 3144 in the panel certificates modulo 73. -/
noncomputable def e73x3144 : Entry := ⟨((355,230,-1010),(1030,35,370),(-110,1070,205)),3,0,45⟩
/-- Rotation entry 3145 in the panel certificates modulo 73. -/
noncomputable def e73x3145 : Entry := ⟨((-755,530,-590),(190,-670,-845),(770,685,-370)),3,0,67⟩
/-- Rotation entry 3146 in the panel certificates modulo 73. -/
noncomputable def e73x3146 : Entry := ⟨((-663,540,-684),(-540,420,855),(684,855,12)),0,2,28⟩
/-- Rotation entry 3147 in the panel certificates modulo 73. -/
noncomputable def e73x3147 : Entry := ⟨((670,-190,-845),(13,-1066,250),(-866,-163,-650)),3,1,69⟩
/-- Rotation entry 3148 in the panel certificates modulo 73. -/
noncomputable def e73x3148 : Entry := ⟨((-36,252,-1065),(-660,-855,-180),(-873,636,180)),0,1,53⟩
/-- Rotation entry 3149 in the panel certificates modulo 73. -/
noncomputable def e73x3149 : Entry := ⟨((1095,0,0),(0,-1095,0),(0,0,-1095)),0,0,0⟩
/-- Rotation entry 3150 in the panel certificates modulo 73. -/
noncomputable def e73x3150 : Entry := ⟨((730,-365,730),(365,-730,-730),(730,730,-365)),1,0,0⟩
/-- Rotation entry 3151 in the panel certificates modulo 73. -/
noncomputable def e73x3151 : Entry := ⟨((365,730,-730),(-730,730,365),(730,365,730)),3,0,0⟩
/-- Rotation entry 3152 in the panel certificates modulo 73. -/
noncomputable def e73x3152 : Entry := ⟨((657,876,0),(0,0,1095),(876,-657,0)),0,1,0⟩
/-- Rotation entry 3153 in the panel certificates modulo 73. -/
noncomputable def e73x3153 : Entry := ⟨((657,0,-876),(-876,0,-657),(0,1095,0)),0,3,0⟩
/-- Rotation entry 3154 in the panel certificates modulo 73. -/
noncomputable def e73x3154 : Entry := ⟨((730,365,-730),(-365,1022,146),(730,146,803)),4,5,0⟩
/-- Rotation entry 3155 in the panel certificates modulo 73. -/
noncomputable def e73x3155 : Entry := ⟨((730,-146,803),(-730,365,730),(-365,-1022,146)),2,6,0⟩
/-- Rotation entry 3156 in the panel certificates modulo 73. -/
noncomputable def e73x3156 : Entry := ⟨((730,365,730),(-730,-146,803),(365,-1022,146)),3,6,0⟩
/-- Rotation entry 3157 in the panel certificates modulo 73. -/
noncomputable def e73x3157 : Entry := ⟨((365,-146,-1022),(-730,-803,-146),(-730,730,-365)),4,6,0⟩
/-- Rotation entry 3158 in the panel certificates modulo 73. -/
noncomputable def e73x3158 : Entry := ⟨((825,720,0),(-720,825,0),(0,0,1095)),0,0,1⟩
/-- Rotation entry 3159 in the panel certificates modulo 73. -/
noncomputable def e73x3159 : Entry := ⟨((0,-1095,0),(-720,0,-825),(825,0,-720)),0,0,3⟩
/-- Rotation entry 3160 in the panel certificates modulo 73. -/
noncomputable def e73x3160 : Entry := ⟨((1080,180,-15),(-15,180,1080),(180,-1065,180)),0,0,7⟩
/-- Rotation entry 3161 in the panel certificates modulo 73. -/
noncomputable def e73x3161 : Entry := ⟨((-15,180,-1080),(-180,1065,180),(1080,180,15)),0,0,8⟩
/-- Rotation entry 3162 in the panel certificates modulo 73. -/
noncomputable def e73x3162 : Entry := ⟨((1080,-180,-15),(180,1065,180),(-15,-180,1080)),0,0,9⟩
/-- Rotation entry 3163 in the panel certificates modulo 73. -/
noncomputable def e73x3163 : Entry := ⟨((1080,-180,15),(180,1065,-180),(15,180,1080)),0,0,10⟩
/-- Rotation entry 3164 in the panel certificates modulo 73. -/
noncomputable def e73x3164 : Entry := ⟨((-180,15,-1080),(-180,-1080,15),(1065,-180,-180)),0,0,13⟩
/-- Rotation entry 3165 in the panel certificates modulo 73. -/
noncomputable def e73x3165 : Entry := ⟨((180,-1080,-15),(-1065,-180,180),(-180,-15,-1080)),0,0,15⟩
/-- Rotation entry 3166 in the panel certificates modulo 73. -/
noncomputable def e73x3166 : Entry := ⟨((855,420,-540),(-420,-360,-945),(-540,945,-120)),0,0,20⟩
/-- Rotation entry 3167 in the panel certificates modulo 73. -/
noncomputable def e73x3167 : Entry := ⟨((420,-360,-945),(540,945,-120),(855,-420,540)),0,0,21⟩
/-- Rotation entry 3168 in the panel certificates modulo 73. -/
noncomputable def e73x3168 : Entry := ⟨((945,-540,120),(420,855,540),(360,420,-945)),0,0,23⟩
/-- Rotation entry 3169 in the panel certificates modulo 73. -/
noncomputable def e73x3169 : Entry := ⟨((540,-420,-855),(120,-945,540),(-945,-360,-420)),0,0,28⟩
/-- Rotation entry 3170 in the panel certificates modulo 73. -/
noncomputable def e73x3170 : Entry := ⟨((540,-855,420),(-945,-420,360),(-120,-540,-945)),0,0,29⟩
/-- Rotation entry 3171 in the panel certificates modulo 73. -/
noncomputable def e73x3171 : Entry := ⟨((420,-855,540),(-945,-540,-120),(360,-420,-945)),0,0,32⟩
/-- Rotation entry 3172 in the panel certificates modulo 73. -/
noncomputable def e73x3172 : Entry := ⟨((540,-420,855),(-945,-360,420),(120,-945,-540)),0,0,34⟩
/-- Rotation entry 3173 in the panel certificates modulo 73. -/
noncomputable def e73x3173 : Entry := ⟨((945,120,-540),(420,540,855),(360,-945,420)),0,0,36⟩
/-- Rotation entry 3174 in the panel certificates modulo 73. -/
noncomputable def e73x3174 : Entry := ⟨((945,-420,-360),(-120,540,-945),(540,855,420)),0,0,38⟩
/-- Rotation entry 3175 in the panel certificates modulo 73. -/
noncomputable def e73x3175 : Entry := ⟨((855,420,540),(-420,-360,945),(540,-945,-120)),0,0,42⟩
/-- Rotation entry 3176 in the panel certificates modulo 73. -/
noncomputable def e73x3176 : Entry := ⟨((720,-495,660),(-660,180,855),(-495,-960,-180)),0,0,43⟩
/-- Rotation entry 3177 in the panel certificates modulo 73. -/
noncomputable def e73x3177 : Entry := ⟨((495,660,720),(180,-855,660),(960,-180,-495)),0,0,45⟩
/-- Rotation entry 3178 in the panel certificates modulo 73. -/
noncomputable def e73x3178 : Entry := ⟨((495,180,-960),(720,660,495),(660,-855,180)),0,0,46⟩
/-- Rotation entry 3179 in the panel certificates modulo 73. -/
noncomputable def e73x3179 : Entry := ⟨((660,-855,-180),(-495,-180,-960),(720,660,-495)),0,0,52⟩
/-- Rotation entry 3180 in the panel certificates modulo 73. -/
noncomputable def e73x3180 : Entry := ⟨((495,-180,-960),(-660,-855,-180),(-720,660,-495)),0,0,53⟩
/-- Rotation entry 3181 in the panel certificates modulo 73. -/
noncomputable def e73x3181 : Entry := ⟨((495,960,-180),(660,-180,855),(720,-495,-660)),0,0,54⟩
/-- Rotation entry 3182 in the panel certificates modulo 73. -/
noncomputable def e73x3182 : Entry := ⟨((855,-660,180),(180,495,960),(-660,-720,495)),0,0,55⟩
/-- Rotation entry 3183 in the panel certificates modulo 73. -/
noncomputable def e73x3183 : Entry := ⟨((855,-180,-660),(-660,-495,-720),(-180,960,-495)),0,0,59⟩
/-- Rotation entry 3184 in the panel certificates modulo 73. -/
noncomputable def e73x3184 : Entry := ⟨((855,660,180),(180,-495,960),(660,-720,-495)),0,0,60⟩
/-- Rotation entry 3185 in the panel certificates modulo 73. -/
noncomputable def e73x3185 : Entry := ⟨((660,-720,495),(-180,495,960),(-855,-660,180)),0,0,62⟩
/-- Rotation entry 3186 in the panel certificates modulo 73. -/
noncomputable def e73x3186 : Entry := ⟨((180,-855,-660),(-495,-660,720),(-960,180,-495)),0,0,64⟩
/-- Rotation entry 3187 in the panel certificates modulo 73. -/
noncomputable def e73x3187 : Entry := ⟨((1080,-135,120),(-135,-120,1080),(-120,-1080,-135)),0,0,68⟩
/-- Rotation entry 3188 in the panel certificates modulo 73. -/
noncomputable def e73x3188 : Entry := ⟨((135,-1080,-120),(120,135,-1080),(1080,120,135)),0,0,70⟩
/-- Rotation entry 3189 in the panel certificates modulo 73. -/
noncomputable def e73x3189 : Entry := ⟨((120,-135,-1080),(-1080,120,-135),(135,1080,-120)),0,0,74⟩
/-- Rotation entry 3190 in the panel certificates modulo 73. -/
noncomputable def e73x3190 : Entry := ⟨((205,370,-1010),(-1070,-35,-230),(110,-1030,-355)),1,0,22⟩
/-- Rotation entry 3191 in the panel certificates modulo 73. -/
noncomputable def e73x3191 : Entry := ⟨((-205,-310,-1030),(-790,755,-70),(730,730,-365)),1,0,27⟩
/-- Rotation entry 3192 in the panel certificates modulo 73. -/
noncomputable def e73x3192 : Entry := ⟨((-205,-1030,-310),(-790,-70,755),(730,-365,730)),1,0,37⟩
/-- Rotation entry 3193 in the panel certificates modulo 73. -/
noncomputable def e73x3193 : Entry := ⟨((205,-1010,370),(-1070,-230,-35),(110,-355,-1030)),1,0,39⟩
/-- Rotation entry 3194 in the panel certificates modulo 73. -/
noncomputable def e73x3194 : Entry := ⟨((355,-1010,-230),(-1030,-370,35),(-110,205,-1070)),1,0,44⟩
/-- Rotation entry 3195 in the panel certificates modulo 73. -/
noncomputable def e73x3195 : Entry := ⟨((355,-230,-1010),(-1030,35,-370),(-110,-1070,205)),1,0,65⟩
/-- Rotation entry 3196 in the panel certificates modulo 73. -/
noncomputable def e73x3196 : Entry := ⟨((670,-845,190),(-685,-370,770),(-530,-590,-755)),1,0,67⟩
/-- Rotation entry 3197 in the panel certificates modulo 73. -/
noncomputable def e73x3197 : Entry := ⟨((730,-365,-730),(365,-730,730),(-730,-730,-365)),2,0,0⟩
/-- Rotation entry 3198 in the panel certificates modulo 73. -/
noncomputable def e73x3198 : Entry := ⟨((-365,-146,-1022),(730,730,-365),(730,-803,-146)),1,6,0⟩
/-- Rotation entry 3199 in the panel certificates modulo 73. -/
noncomputable def e73x3199 : Entry := ⟨((0,-1095,0),(-720,0,825),(-825,0,-720)),0,0,2⟩
/-- Rotation entry 3200 in the panel certificates modulo 73. -/
noncomputable def e73x3200 : Entry := ⟨((855,-540,-420),(420,945,-360),(540,120,945)),0,0,22⟩
/-- Rotation entry 3201 in the panel certificates modulo 73. -/
noncomputable def e73x3201 : Entry := ⟨((855,-420,-540),(540,945,120),(420,-360,945)),0,0,39⟩
/-- Rotation entry 3202 in the panel certificates modulo 73. -/
noncomputable def e73x3202 : Entry := ⟨((420,-945,-360),(540,-120,945),(-855,-540,420)),0,0,41⟩
/-- Rotation entry 3203 in the panel certificates modulo 73. -/
noncomputable def e73x3203 : Entry := ⟨((660,495,-720),(855,-180,660),(180,-960,-495)),0,0,56⟩
/-- Rotation entry 3204 in the panel certificates modulo 73. -/
noncomputable def e73x3204 : Entry := ⟨((-120,-135,-1080),(-1080,-120,135),(-135,1080,-120)),0,0,71⟩
/-- Rotation entry 3205 in the panel certificates modulo 73. -/
noncomputable def e73x3205 : Entry := ⟨((790,-470,-595),(-355,530,-890),(670,835,230)),2,0,20⟩
/-- Rotation entry 3206 in the panel certificates modulo 73. -/
noncomputable def e73x3206 : Entry := ⟨((1030,-125,350),(-275,-950,470),(-250,530,925)),2,0,27⟩
/-- Rotation entry 3207 in the panel certificates modulo 73. -/
noncomputable def e73x3207 : Entry := ⟨((530,-355,-890),(835,670,230),(-470,790,-595)),2,0,37⟩
/-- Rotation entry 3208 in the panel certificates modulo 73. -/
noncomputable def e73x3208 : Entry := ⟨((925,-470,350),(-250,275,1030),(-530,-950,125)),2,0,45⟩
/-- Rotation entry 3209 in the panel certificates modulo 73. -/
noncomputable def e73x3209 : Entry := ⟨((1030,370,35),(-355,1010,-230),(110,-205,-1070)),2,0,63⟩
/-- Rotation entry 3210 in the panel certificates modulo 73. -/
noncomputable def e73x3210 : Entry := ⟨((910,-605,-70),(595,910,-130),(130,70,1085)),2,0,65⟩
/-- Rotation entry 3211 in the panel certificates modulo 73. -/
noncomputable def e73x3211 : Entry := ⟨((755,590,-530),(-770,370,-685),(190,-845,-670)),2,0,72⟩
/-- Rotation entry 3212 in the panel certificates modulo 73. -/
noncomputable def e73x3212 : Entry := ⟨((470,595,-790),(-530,890,355),(-835,-230,-670)),3,0,27⟩
/-- Rotation entry 3213 in the panel certificates modulo 73. -/
noncomputable def e73x3213 : Entry := ⟨((1030,350,-125),(-275,470,-950),(-250,925,530)),3,0,37⟩
/-- Rotation entry 3214 in the panel certificates modulo 73. -/
noncomputable def e73x3214 : Entry := ⟨((790,-595,-470),(-355,-890,530),(670,230,835)),3,0,40⟩
/-- Rotation entry 3215 in the panel certificates modulo 73. -/
noncomputable def e73x3215 : Entry := ⟨((1030,35,370),(-355,-230,1010),(110,-1070,-205)),3,0,45⟩
/-- Rotation entry 3216 in the panel certificates modulo 73. -/
noncomputable def e73x3216 : Entry := ⟨((925,350,-470),(-250,1030,275),(-530,125,-950)),3,0,63⟩
/-- Rotation entry 3217 in the panel certificates modulo 73. -/
noncomputable def e73x3217 : Entry := ⟨((755,-530,590),(-770,-685,370),(190,-670,-845)),3,0,67⟩
/-- Rotation entry 3218 in the panel certificates modulo 73. -/
noncomputable def e73x3218 : Entry := ⟨((855,420,-540),(-660,279,-828),(180,-972,-471)),0,5,20⟩
/-- Rotation entry 3219 in the panel certificates modulo 73. -/
noncomputable def e73x3219 : Entry := ⟨((360,-504,903),(420,945,360),(945,-228,-504)),0,5,40⟩
/-- Rotation entry 3220 in the panel certificates modulo 73. -/
noncomputable def e73x3220 : Entry := ⟨((660,-369,-792),(-720,-792,-231),(-495,660,-720)),0,5,65⟩
/-- Rotation entry 3221 in the panel certificates modulo 73. -/
noncomputable def e73x3221 : Entry := ⟨((1080,-120,-135),(-15,756,-792),(-180,-783,-744)),0,5,67⟩
/-- Rotation entry 3222 in the panel certificates modulo 73. -/
noncomputable def e73x3222 : Entry := ⟨((360,903,-504),(420,360,945),(945,-504,-228)),0,6,20⟩
/-- Rotation entry 3223 in the panel certificates modulo 73. -/
noncomputable def e73x3223 : Entry := ⟨((855,-540,420),(-660,-828,279),(180,-471,-972)),0,6,40⟩
/-- Rotation entry 3224 in the panel certificates modulo 73. -/
noncomputable def e73x3224 : Entry := ⟨((660,-792,-369),(-720,-231,-792),(-495,-720,660)),0,6,44⟩
/-- Rotation entry 3225 in the panel certificates modulo 73. -/
noncomputable def e73x3225 : Entry := ⟨((1080,-135,-120),(-15,-792,756),(-180,-744,-783)),0,6,72⟩
/-- Rotation entry 3226 in the panel certificates modulo 73. -/
noncomputable def e73x3226 : Entry := ⟨((-730,730,365),(365,730,-730),(-730,-365,-730)),3,0,0⟩
/-- Rotation entry 3227 in the panel certificates modulo 73. -/
noncomputable def e73x3227 : Entry := ⟨((0,0,1095),(657,876,0),(-876,657,0)),0,1,0⟩
/-- Rotation entry 3228 in the panel certificates modulo 73. -/
noncomputable def e73x3228 : Entry := ⟨((-1095,0,0),(0,-876,657),(0,657,876)),0,5,0⟩
/-- Rotation entry 3229 in the panel certificates modulo 73. -/
noncomputable def e73x3229 : Entry := ⟨((-730,-730,365),(146,365,1022),(-803,730,-146)),1,3,0⟩
/-- Rotation entry 3230 in the panel certificates modulo 73. -/
noncomputable def e73x3230 : Entry := ⟨((-720,825,0),(825,720,0),(0,0,-1095)),0,0,1⟩
/-- Rotation entry 3231 in the panel certificates modulo 73. -/
noncomputable def e73x3231 : Entry := ⟨((-825,720,0),(-720,-825,0),(0,0,1095)),0,0,4⟩
/-- Rotation entry 3232 in the panel certificates modulo 73. -/
noncomputable def e73x3232 : Entry := ⟨((-15,180,1080),(1080,180,-15),(-180,1065,-180)),0,0,7⟩
/-- Rotation entry 3233 in the panel certificates modulo 73. -/
noncomputable def e73x3233 : Entry := ⟨((-180,180,1065),(-15,-1080,180),(1080,15,180)),0,0,11⟩
/-- Rotation entry 3234 in the panel certificates modulo 73. -/
noncomputable def e73x3234 : Entry := ⟨((-1065,-180,180),(180,-1080,-15),(180,15,1080)),0,0,15⟩
/-- Rotation entry 3235 in the panel certificates modulo 73. -/
noncomputable def e73x3235 : Entry := ⟨((0,720,825),(1095,0,0),(0,825,-720)),0,0,18⟩
/-- Rotation entry 3236 in the panel certificates modulo 73. -/
noncomputable def e73x3236 : Entry := ⟨((-945,-420,360),(540,-855,420),(120,540,945)),0,0,29⟩
/-- Rotation entry 3237 in the panel certificates modulo 73. -/
noncomputable def e73x3237 : Entry := ⟨((-945,-540,120),(360,-420,945),(-420,855,540)),0,0,30⟩
/-- Rotation entry 3238 in the panel certificates modulo 73. -/
noncomputable def e73x3238 : Entry := ⟨((-945,-540,-120),(420,-855,540),(-360,420,945)),0,0,32⟩
/-- Rotation entry 3239 in the panel certificates modulo 73. -/
noncomputable def e73x3239 : Entry := ⟨((-945,-360,420),(540,-420,855),(-120,945,540)),0,0,34⟩
/-- Rotation entry 3240 in the panel certificates modulo 73. -/
noncomputable def e73x3240 : Entry := ⟨((420,540,855),(945,120,-540),(-360,945,-420)),0,0,36⟩
/-- Rotation entry 3241 in the panel certificates modulo 73. -/
noncomputable def e73x3241 : Entry := ⟨((-540,-120,945),(420,945,360),(-855,540,-420)),0,0,40⟩
/-- Rotation entry 3242 in the panel certificates modulo 73. -/
noncomputable def e73x3242 : Entry := ⟨((-660,180,855),(720,-495,660),(495,960,180)),0,0,43⟩
/-- Rotation entry 3243 in the panel certificates modulo 73. -/
noncomputable def e73x3243 : Entry := ⟨((-960,-495,180),(180,-660,-855),(495,-720,660)),0,0,49⟩
/-- Rotation entry 3244 in the panel certificates modulo 73. -/
noncomputable def e73x3244 : Entry := ⟨((180,495,960),(855,-660,180),(660,720,-495)),0,0,55⟩
/-- Rotation entry 3245 in the panel certificates modulo 73. -/
noncomputable def e73x3245 : Entry := ⟨((180,-495,960),(855,660,180),(-660,720,495)),0,0,60⟩
/-- Rotation entry 3246 in the panel certificates modulo 73. -/
noncomputable def e73x3246 : Entry := ⟨((-180,495,960),(660,-720,495),(855,660,-180)),0,0,62⟩
/-- Rotation entry 3247 in the panel certificates modulo 73. -/
noncomputable def e73x3247 : Entry := ⟨((-960,495,180),(180,660,-855),(-495,-720,-660)),0,0,63⟩
/-- Rotation entry 3248 in the panel certificates modulo 73. -/
noncomputable def e73x3248 : Entry := ⟨((-135,-120,1080),(1080,-135,120),(120,1080,135)),0,0,68⟩
/-- Rotation entry 3249 in the panel certificates modulo 73. -/
noncomputable def e73x3249 : Entry := ⟨((135,120,1080),(120,1080,-135),(-1080,135,120)),0,0,72⟩
/-- Rotation entry 3250 in the panel certificates modulo 73. -/
noncomputable def e73x3250 : Entry := ⟨((-1080,120,-135),(120,-135,-1080),(-135,-1080,120)),0,0,74⟩
/-- Rotation entry 3251 in the panel certificates modulo 73. -/
noncomputable def e73x3251 : Entry := ⟨((-835,-530,-470),(230,-890,595),(-670,355,790)),4,0,9⟩
/-- Rotation entry 3252 in the panel certificates modulo 73. -/
noncomputable def e73x3252 : Entry := ⟨((-605,770,-490),(490,770,605),(-770,-115,770)),4,0,10⟩
/-- Rotation entry 3253 in the panel certificates modulo 73. -/
noncomputable def e73x3253 : Entry := ⟨((-605,-490,770),(490,605,770),(-770,770,-115)),4,0,12⟩
/-- Rotation entry 3254 in the panel certificates modulo 73. -/
noncomputable def e73x3254 : Entry := ⟨((-595,-470,790),(-230,-835,-670),(-890,530,-355)),4,0,28⟩
/-- Rotation entry 3255 in the panel certificates modulo 73. -/
noncomputable def e73x3255 : Entry := ⟨((-595,790,-470),(-230,-670,-835),(-890,-355,530)),4,0,31⟩
/-- Rotation entry 3256 in the panel certificates modulo 73. -/
noncomputable def e73x3256 : Entry := ⟨((-730,-365,730),(755,70,790),(-310,1030,205)),4,0,38⟩
/-- Rotation entry 3257 in the panel certificates modulo 73. -/
noncomputable def e73x3257 : Entry := ⟨((-925,-350,-470),(250,-1030,275),(-530,125,950)),4,0,44⟩
/-- Rotation entry 3258 in the panel certificates modulo 73. -/
noncomputable def e73x3258 : Entry := ⟨((-1030,-275,250),(125,-950,-530),(350,-470,925)),4,0,46⟩
/-- Rotation entry 3259 in the panel certificates modulo 73. -/
noncomputable def e73x3259 : Entry := ⟨((-1085,-130,-70),(130,-595,-910),(70,-910,605)),4,0,50⟩
/-- Rotation entry 3260 in the panel certificates modulo 73. -/
noncomputable def e73x3260 : Entry := ⟨((-1030,250,-275),(125,-530,-950),(350,925,-470)),4,0,51⟩
/-- Rotation entry 3261 in the panel certificates modulo 73. -/
noncomputable def e73x3261 : Entry := ⟨((-1085,-70,-130),(130,-910,-595),(70,605,-910)),4,0,53⟩
/-- Rotation entry 3262 in the panel certificates modulo 73. -/
noncomputable def e73x3262 : Entry := ⟨((-1070,-205,110),(230,-1010,355),(35,370,1030)),4,0,57⟩
/-- Rotation entry 3263 in the panel certificates modulo 73. -/
noncomputable def e73x3263 : Entry := ⟨((-1070,110,-205),(230,355,-1010),(35,1030,370)),4,0,59⟩
/-- Rotation entry 3264 in the panel certificates modulo 73. -/
noncomputable def e73x3264 : Entry := ⟨((-925,-470,-350),(250,275,-1030),(-530,950,125)),4,0,65⟩
/-- Rotation entry 3265 in the panel certificates modulo 73. -/
noncomputable def e73x3265 : Entry := ⟨((-530,590,755),(685,-370,770),(670,845,-190)),4,0,70⟩
/-- Rotation entry 3266 in the panel certificates modulo 73. -/
noncomputable def e73x3266 : Entry := ⟨((-530,755,590),(685,770,-370),(670,-190,845)),4,0,73⟩
/-- Rotation entry 3267 in the panel certificates modulo 73. -/
noncomputable def e73x3267 : Entry := ⟨((180,1080,-15),(-783,120,-756),(-744,135,792)),0,3,13⟩
/-- Rotation entry 3268 in the panel certificates modulo 73. -/
noncomputable def e73x3268 : Entry := ⟨((-849,540,432),(-432,120,-999),(540,945,-120)),0,3,21⟩
/-- Rotation entry 3269 in the panel certificates modulo 73. -/
noncomputable def e73x3269 : Entry := ⟨((360,945,420),(231,360,-1008),(-1008,420,-81)),0,3,27⟩
/-- Rotation entry 3270 in the panel certificates modulo 73. -/
noncomputable def e73x3270 : Entry := ⟨((-903,-360,504),(-360,-420,-945),(504,-945,228)),0,3,37⟩
/-- Rotation entry 3271 in the panel certificates modulo 73. -/
noncomputable def e73x3271 : Entry := ⟨((-504,15,972),(960,180,495),(153,-1080,96)),0,3,48⟩
/-- Rotation entry 3272 in the panel certificates modulo 73. -/
noncomputable def e73x3272 : Entry := ⟨((-876,0,-657),(-432,-825,576),(-495,720,660)),0,3,66⟩
/-- Rotation entry 3273 in the panel certificates modulo 73. -/
noncomputable def e73x3273 : Entry := ⟨((-855,540,420),(12,684,-855),(-684,-663,-540)),0,4,22⟩
/-- Rotation entry 3274 in the panel certificates modulo 73. -/
noncomputable def e73x3274 : Entry := ⟨((-903,504,-360),(-360,-945,-420),(504,228,-945)),0,4,27⟩
/-- Rotation entry 3275 in the panel certificates modulo 73. -/
noncomputable def e73x3275 : Entry := ⟨((360,420,945),(231,-1008,360),(-1008,-81,420)),0,4,37⟩
/-- Rotation entry 3276 in the panel certificates modulo 73. -/
noncomputable def e73x3276 : Entry := ⟨((-849,432,540),(-432,-999,120),(540,-120,945)),0,4,41⟩
/-- Rotation entry 3277 in the panel certificates modulo 73. -/
noncomputable def e73x3277 : Entry := ⟨((-504,972,15),(960,495,180),(153,96,-1080)),0,4,66⟩
/-- Rotation entry 3278 in the panel certificates modulo 73. -/
noncomputable def e73x3278 : Entry := ⟨((-419,1010,-58),(670,230,-835),(-758,-355,-706)),4,3,22⟩
/-- Rotation entry 3279 in the panel certificates modulo 73. -/
noncomputable def e73x3279 : Entry := ⟨((-866,-205,638),(-365,-730,-730),(562,-790,509)),4,3,41⟩
/-- Rotation entry 3280 in the panel certificates modulo 73. -/
noncomputable def e73x3280 : Entry := ⟨((-958,355,394),(-19,790,-758),(-530,-670,-685)),4,3,47⟩
/-- Rotation entry 3281 in the panel certificates modulo 73. -/
noncomputable def e73x3281 : Entry := ⟨((-866,638,-205),(-365,-730,-730),(562,509,-790)),4,4,21⟩
/-- Rotation entry 3282 in the panel certificates modulo 73. -/
noncomputable def e73x3282 : Entry := ⟨((-419,-58,1010),(670,-835,230),(-758,-706,-355)),4,4,39⟩
/-- Rotation entry 3283 in the panel certificates modulo 73. -/
noncomputable def e73x3283 : Entry := ⟨((-590,845,-370),(-922,-554,205),(-29,422,1010)),4,4,47⟩
/-- Rotation entry 3284 in the panel certificates modulo 73. -/
noncomputable def e73x3284 : Entry := ⟨((-876,0,-657),(657,0,-876),(0,-1095,0)),0,3,0⟩
/-- Rotation entry 3285 in the panel certificates modulo 73. -/
noncomputable def e73x3285 : Entry := ⟨((-730,803,146),(-365,-146,-1022),(730,730,-365)),1,6,0⟩
/-- Rotation entry 3286 in the panel certificates modulo 73. -/
noncomputable def e73x3286 : Entry := ⟨((-365,146,1022),(730,-730,365),(-730,-803,-146)),4,6,0⟩
/-- Rotation entry 3287 in the panel certificates modulo 73. -/
noncomputable def e73x3287 : Entry := ⟨((-730,146,803),(-365,-1022,-146),(730,-365,730)),1,5,0⟩
/-- Rotation entry 3288 in the panel certificates modulo 73. -/
noncomputable def e73x3288 : Entry := ⟨((-365,1022,146),(730,365,-730),(-730,-146,-803)),4,5,0⟩
/-- Rotation entry 3289 in the panel certificates modulo 73. -/
noncomputable def e73x3289 : Entry := ⟨((180,1065,180),(1080,-180,-15),(15,180,-1080)),0,0,9⟩
/-- Rotation entry 3290 in the panel certificates modulo 73. -/
noncomputable def e73x3290 : Entry := ⟨((180,1065,-180),(1080,-180,15),(-15,-180,-1080)),0,0,10⟩
/-- Rotation entry 3291 in the panel certificates modulo 73. -/
noncomputable def e73x3291 : Entry := ⟨((540,945,-120),(420,-360,-945),(-855,420,-540)),0,0,21⟩
/-- Rotation entry 3292 in the panel certificates modulo 73. -/
noncomputable def e73x3292 : Entry := ⟨((-420,-855,540),(360,420,945),(-945,540,120)),0,0,37⟩
/-- Rotation entry 3293 in the panel certificates modulo 73. -/
noncomputable def e73x3293 : Entry := ⟨((-960,495,-180),(-495,-720,660),(-180,-660,-855)),0,0,44⟩
/-- Rotation entry 3294 in the panel certificates modulo 73. -/
noncomputable def e73x3294 : Entry := ⟨((720,660,495),(495,180,-960),(-660,855,-180)),0,0,46⟩
/-- Rotation entry 3295 in the panel certificates modulo 73. -/
noncomputable def e73x3295 : Entry := ⟨((-960,-180,-495),(495,-660,-720),(-180,-855,660)),0,0,48⟩
/-- Rotation entry 3296 in the panel certificates modulo 73. -/
noncomputable def e73x3296 : Entry := ⟨((-660,-720,-495),(-180,-495,960),(-855,660,180)),0,0,57⟩
/-- Rotation entry 3297 in the panel certificates modulo 73. -/
noncomputable def e73x3297 : Entry := ⟨((-420,360,-945),(81,-1008,-420),(-1008,-231,360)),0,4,39⟩
/-- Rotation entry 3298 in the panel certificates modulo 73. -/
noncomputable def e73x3298 : Entry := ⟨((-660,180,-855),(828,471,-540),(-279,972,420)),0,4,54⟩
/-- Rotation entry 3299 in the panel certificates modulo 73. -/
noncomputable def e73x3299 : Entry := ⟨((-1022,146,-365),(146,-803,-730),(-365,-730,730)),3,4,0⟩
/-- Rotation entry 3300 in the panel certificates modulo 73. -/
noncomputable def e73x3300 : Entry := ⟨((-720,0,-825),(0,-1095,0),(-825,0,720)),0,0,3⟩
/-- Rotation entry 3301 in the panel certificates modulo 73. -/
noncomputable def e73x3301 : Entry := ⟨((-180,1065,180),(-15,180,-1080),(-1080,-180,-15)),0,0,8⟩
/-- Rotation entry 3302 in the panel certificates modulo 73. -/
noncomputable def e73x3302 : Entry := ⟨((-180,15,-1080),(-180,-1080,15),(-1065,180,180)),0,0,13⟩
/-- Rotation entry 3303 in the panel certificates modulo 73. -/
noncomputable def e73x3303 : Entry := ⟨((-540,-420,-855),(-120,-945,540),(-945,360,420)),0,0,25⟩
/-- Rotation entry 3304 in the panel certificates modulo 73. -/
noncomputable def e73x3304 : Entry := ⟨((-495,180,-960),(720,-660,-495),(-660,-855,180)),0,0,47⟩
/-- Rotation entry 3305 in the panel certificates modulo 73. -/
noncomputable def e73x3305 : Entry := ⟨((-660,495,720),(180,960,-495),(-855,-180,-660)),0,0,58⟩
/-- Rotation entry 3306 in the panel certificates modulo 73. -/
noncomputable def e73x3306 : Entry := ⟨((-1080,135,-120),(-120,-1080,-135),(135,120,-1080)),0,0,68⟩
/-- Rotation entry 3307 in the panel certificates modulo 73. -/
noncomputable def e73x3307 : Entry := ⟨((-70,790,-755),(1030,-205,-310),(365,730,730)),4,0,21⟩
/-- Rotation entry 3308 in the panel certificates modulo 73. -/
noncomputable def e73x3308 : Entry := ⟨((-275,470,950),(250,-925,530),(1030,350,125)),4,0,23⟩
/-- Rotation entry 3309 in the panel certificates modulo 73. -/
noncomputable def e73x3309 : Entry := ⟨((-470,350,-925),(-275,-1030,-250),(-950,125,530)),4,0,55⟩
/-- Rotation entry 3310 in the panel certificates modulo 73. -/
noncomputable def e73x3310 : Entry := ⟨((-275,-250,-1030),(-470,-925,350),(-950,530,125)),4,0,61⟩
/-- Rotation entry 3311 in the panel certificates modulo 73. -/
noncomputable def e73x3311 : Entry := ⟨((-590,530,755),(845,670,190),(-370,685,-770)),4,0,72⟩
/-- Rotation entry 3312 in the panel certificates modulo 73. -/
noncomputable def e73x3312 : Entry := ⟨((-660,180,-855),(828,471,-540),(279,-972,-420)),0,4,54⟩
/-- Rotation entry 3313 in the panel certificates modulo 73. -/
noncomputable def e73x3313 : Entry := ⟨((0,0,-1095),(-876,-657,0),(-657,876,0)),0,4,0⟩
/-- Rotation entry 3314 in the panel certificates modulo 73. -/
noncomputable def e73x3314 : Entry := ⟨((-1065,180,-180),(-180,15,1080),(180,1080,15)),0,0,14⟩
/-- Rotation entry 3315 in the panel certificates modulo 73. -/
noncomputable def e73x3315 : Entry := ⟨((120,540,-945),(-945,-420,-360),(-540,855,420)),0,0,31⟩
/-- Rotation entry 3316 in the panel certificates modulo 73. -/
noncomputable def e73x3316 : Entry := ⟨((-650,845,-250),(595,650,650),(650,250,-845)),4,0,13⟩
/-- Rotation entry 3317 in the panel certificates modulo 73. -/
noncomputable def e73x3317 : Entry := ⟨((-420,360,945),(-81,1008,-420),(-1008,-231,-360)),0,4,21⟩
/-- Rotation entry 3318 in the panel certificates modulo 73. -/
noncomputable def e73x3318 : Entry := ⟨((-495,-720,660),(-180,-660,-855),(960,-495,180)),0,0,44⟩
/-- Rotation entry 3319 in the panel certificates modulo 73. -/
noncomputable def e73x3319 : Entry := ⟨((180,-855,660),(495,660,720),(-960,180,495)),0,0,45⟩
/-- Rotation entry 3320 in the panel certificates modulo 73. -/
noncomputable def e73x3320 : Entry := ⟨((660,-180,855),(495,960,-180),(-720,495,660)),0,0,54⟩
/-- Rotation entry 3321 in the panel certificates modulo 73. -/
noncomputable def e73x3321 : Entry := ⟨((-495,-660,720),(180,-855,-660),(960,-180,495)),0,0,64⟩
/-- Rotation entry 3322 in the panel certificates modulo 73. -/
noncomputable def e73x3322 : Entry := ⟨((-960,-180,495),(-495,660,-720),(-180,-855,-660)),0,0,65⟩
/-- Rotation entry 3323 in the panel certificates modulo 73. -/
noncomputable def e73x3323 : Entry := ⟨((135,-120,1080),(-120,1080,135),(-1080,-135,120)),0,0,69⟩
/-- Rotation entry 3324 in the panel certificates modulo 73. -/
noncomputable def e73x3324 : Entry := ⟨((595,650,650),(-650,845,-250),(-650,-250,845)),4,0,13⟩
/-- Rotation entry 3325 in the panel certificates modulo 73. -/
noncomputable def e73x3325 : Entry := ⟨((-420,-945,360),(81,-420,-1008),(-1008,360,-231)),0,3,22⟩
/-- Rotation entry 3326 in the panel certificates modulo 73. -/
noncomputable def e73x3326 : Entry := ⟨((-660,-855,180),(828,-540,471),(-279,420,972)),0,3,47⟩
/-- Rotation entry 3327 in the panel certificates modulo 73. -/
noncomputable def e73x3327 : Entry := ⟨((-1022,-365,146),(146,-730,-803),(-365,730,-730)),2,3,0⟩
/-- Rotation entry 3328 in the panel certificates modulo 73. -/
noncomputable def e73x3328 : Entry := ⟨((-945,-420,-360),(120,540,-945),(540,-855,-420)),0,0,31⟩
/-- Rotation entry 3329 in the panel certificates modulo 73. -/
noncomputable def e73x3329 : Entry := ⟨((-1080,-120,135),(-120,-135,-1080),(135,-1080,120)),0,0,71⟩
/-- Rotation entry 3330 in the panel certificates modulo 73. -/
noncomputable def e73x3330 : Entry := ⟨((-70,-755,790),(1030,-310,-205),(365,730,730)),4,0,41⟩
/-- Rotation entry 3331 in the panel certificates modulo 73. -/
noncomputable def e73x3331 : Entry := ⟨((-470,-925,350),(-275,-250,-1030),(-950,530,125)),4,0,61⟩
/-- Rotation entry 3332 in the panel certificates modulo 73. -/
noncomputable def e73x3332 : Entry := ⟨((-590,755,530),(845,190,670),(-370,-770,685)),4,0,67⟩
/-- Rotation entry 3333 in the panel certificates modulo 73. -/
noncomputable def e73x3333 : Entry := ⟨((-650,-250,845),(595,650,650),(650,-845,250)),4,0,13⟩
/-- Rotation entry 3334 in the panel certificates modulo 73. -/
noncomputable def e73x3334 : Entry := ⟨((-590,-370,845),(-530,-685,-670),(755,-770,190)),4,0,54⟩
/-- Rotation entry 3335 in the panel certificates modulo 73. -/
noncomputable def e73x3335 : Entry := ⟨((-420,945,360),(-81,-420,1008),(-1008,-360,-231)),0,3,41⟩
/-- Rotation entry 3336 in the panel certificates modulo 73. -/
noncomputable def e73x3336 : Entry := ⟨((-730,-365,730),(-730,730,-365),(-365,-730,-730)),4,0,0⟩
/-- Rotation entry 3337 in the panel certificates modulo 73. -/
noncomputable def e73x3337 : Entry := ⟨((-803,-730,146),(730,-730,365),(-146,365,1022)),4,2,0⟩
/-- Rotation entry 3338 in the panel certificates modulo 73. -/
noncomputable def e73x3338 : Entry := ⟨((-15,-1080,180),(-180,180,1065),(-1080,-15,-180)),0,0,11⟩
/-- Rotation entry 3339 in the panel certificates modulo 73. -/
noncomputable def e73x3339 : Entry := ⟨((-180,-660,-855),(-495,-720,660),(-960,495,-180)),0,0,44⟩
/-- Rotation entry 3340 in the panel certificates modulo 73. -/
noncomputable def e73x3340 : Entry := ⟨((-660,-180,855),(-495,960,-180),(-720,-495,-660)),0,0,51⟩
/-- Rotation entry 3341 in the panel certificates modulo 73. -/
noncomputable def e73x3341 : Entry := ⟨((-495,-180,-960),(660,-855,-180),(-720,-660,495)),0,0,52⟩
/-- Rotation entry 3342 in the panel certificates modulo 73. -/
noncomputable def e73x3342 : Entry := ⟨((-660,-855,-180),(495,-180,-960),(720,-660,495)),0,0,53⟩
/-- Rotation entry 3343 in the panel certificates modulo 73. -/
noncomputable def e73x3343 : Entry := ⟨((-660,-495,-720),(855,-180,-660),(180,-960,495)),0,0,59⟩
/-- Rotation entry 3344 in the panel certificates modulo 73. -/
noncomputable def e73x3344 : Entry := ⟨((-180,660,-855),(495,-720,-660),(-960,-495,-180)),0,0,66⟩
/-- Rotation entry 3345 in the panel certificates modulo 73. -/
noncomputable def e73x3345 : Entry := ⟨((-135,-1080,-120),(120,-135,1080),(-1080,120,135)),0,0,67⟩
/-- Rotation entry 3346 in the panel certificates modulo 73. -/
noncomputable def e73x3346 : Entry := ⟨((-770,115,-770),(490,-770,-605),(-605,-770,490)),1,0,7⟩
/-- Rotation entry 3347 in the panel certificates modulo 73. -/
noncomputable def e73x3347 : Entry := ⟨((-730,-790,-205),(365,-70,-1030),(-730,755,-310)),1,0,17⟩
/-- Rotation entry 3348 in the panel certificates modulo 73. -/
noncomputable def e73x3348 : Entry := ⟨((-730,-205,-790),(365,-1030,-70),(-730,-310,755)),1,0,18⟩
/-- Rotation entry 3349 in the panel certificates modulo 73. -/
noncomputable def e73x3349 : Entry := ⟨((-790,-595,470),(670,-230,835),(-355,890,530)),1,0,19⟩
/-- Rotation entry 3350 in the panel certificates modulo 73. -/
noncomputable def e73x3350 : Entry := ⟨((-530,355,-890),(470,-790,-595),(-835,-670,230)),1,0,23⟩
/-- Rotation entry 3351 in the panel certificates modulo 73. -/
noncomputable def e73x3351 : Entry := ⟨((-1070,-230,-35),(205,-1010,370),(-110,355,1030)),1,0,39⟩
/-- Rotation entry 3352 in the panel certificates modulo 73. -/
noncomputable def e73x3352 : Entry := ⟨((-925,530,-250),(470,950,275),(350,125,-1030)),1,0,41⟩
/-- Rotation entry 3353 in the panel certificates modulo 73. -/
noncomputable def e73x3353 : Entry := ⟨((-790,470,-595),(670,835,-230),(-355,530,890)),1,0,42⟩
/-- Rotation entry 3354 in the panel certificates modulo 73. -/
noncomputable def e73x3354 : Entry := ⟨((-910,-130,-595),(-70,1085,-130),(605,-70,-910)),1,0,55⟩
/-- Rotation entry 3355 in the panel certificates modulo 73. -/
noncomputable def e73x3355 : Entry := ⟨((-590,-755,-530),(845,-190,-670),(370,-770,685)),1,0,70⟩
/-- Rotation entry 3356 in the panel certificates modulo 73. -/
noncomputable def e73x3356 : Entry := ⟨((-590,-530,-755),(845,-670,-190),(370,685,-770)),1,0,73⟩
/-- Rotation entry 3357 in the panel certificates modulo 73. -/
noncomputable def e73x3357 : Entry := ⟨((-432,-876,-495),(576,-657,660),(825,0,-720)),0,1,3⟩
/-- Rotation entry 3358 in the panel certificates modulo 73. -/
noncomputable def e73x3358 : Entry := ⟨((15,-1080,180),(504,-153,-960),(-972,-96,-495)),0,1,6⟩
/-- Rotation entry 3359 in the panel certificates modulo 73. -/
noncomputable def e73x3359 : Entry := ⟨((-873,36,660),(636,-252,855),(180,1065,180)),0,1,9⟩
/-- Rotation entry 3360 in the panel certificates modulo 73. -/
noncomputable def e73x3360 : Entry := ⟨((-783,756,-120),(180,15,-1080),(-744,-792,-135)),0,1,16⟩
/-- Rotation entry 3361 in the panel certificates modulo 73. -/
noncomputable def e73x3361 : Entry := ⟨((-471,-828,540),(-180,660,855),(-972,279,-420)),0,1,49⟩
/-- Rotation entry 3362 in the panel certificates modulo 73. -/
noncomputable def e73x3362 : Entry := ⟨((-792,-231,720),(369,792,660),(660,-720,495)),0,1,62⟩
/-- Rotation entry 3363 in the panel certificates modulo 73. -/
noncomputable def e73x3363 : Entry := ⟨((-1080,135,-120),(-36,552,945),(177,936,-540)),0,1,68⟩
/-- Rotation entry 3364 in the panel certificates modulo 73. -/
noncomputable def e73x3364 : Entry := ⟨((-783,-744,180),(120,135,1080),(-756,792,-15)),0,1,71⟩
/-- Rotation entry 3365 in the panel certificates modulo 73. -/
noncomputable def e73x3365 : Entry := ⟨((-1071,0,-228),(0,1095,0),(228,0,-1071)),0,2,3⟩
/-- Rotation entry 3366 in the panel certificates modulo 73. -/
noncomputable def e73x3366 : Entry := ⟨((-432,-495,-876),(576,660,-657),(825,-720,0)),0,2,4⟩
/-- Rotation entry 3367 in the panel certificates modulo 73. -/
noncomputable def e73x3367 : Entry := ⟨((-873,660,36),(636,855,-252),(180,180,1065)),0,2,6⟩
/-- Rotation entry 3368 in the panel certificates modulo 73. -/
noncomputable def e73x3368 : Entry := ⟨((15,180,-1080),(504,-960,-153),(-972,-495,-96)),0,2,9⟩
/-- Rotation entry 3369 in the panel certificates modulo 73. -/
noncomputable def e73x3369 : Entry := ⟨((-783,-120,756),(744,135,792),(-180,1080,-15)),0,2,16⟩
/-- Rotation entry 3370 in the panel certificates modulo 73. -/
noncomputable def e73x3370 : Entry := ⟨((-792,720,-231),(369,660,792),(660,495,-720)),0,2,56⟩
/-- Rotation entry 3371 in the panel certificates modulo 73. -/
noncomputable def e73x3371 : Entry := ⟨((-744,180,783),(135,1080,-120),(-792,15,-756)),0,2,74⟩
/-- Rotation entry 3372 in the panel certificates modulo 73. -/
noncomputable def e73x3372 : Entry := ⟨((-914,-602,-35),(595,-890,-230),(-98,211,-1070)),1,1,10⟩
/-- Rotation entry 3373 in the panel certificates modulo 73. -/
noncomputable def e73x3373 : Entry := ⟨((-790,-670,-355),(733,-806,-110),(194,317,-1030)),1,1,12⟩
/-- Rotation entry 3374 in the panel certificates modulo 73. -/
noncomputable def e73x3374 : Entry := ⟨((-946,422,-355),(478,979,-110),(275,-250,-1030)),1,1,56⟩
/-- Rotation entry 3375 in the panel certificates modulo 73. -/
noncomputable def e73x3375 : Entry := ⟨((-1058,-194,205),(-131,1042,310),(250,-275,1030)),1,1,64⟩
/-- Rotation entry 3376 in the panel certificates modulo 73. -/
noncomputable def e73x3376 : Entry := ⟨((-790,-355,-670),(733,-110,-806),(194,-1030,317)),1,2,10⟩
/-- Rotation entry 3377 in the panel certificates modulo 73. -/
noncomputable def e73x3377 : Entry := ⟨((-914,-35,-602),(595,-230,-890),(-98,-1070,211)),1,2,12⟩
/-- Rotation entry 3378 in the panel certificates modulo 73. -/
noncomputable def e73x3378 : Entry := ⟨((-1058,205,-194),(-131,310,1042),(250,1030,-275)),1,2,49⟩
/-- Rotation entry 3379 in the panel certificates modulo 73. -/
noncomputable def e73x3379 : Entry := ⟨((-946,-355,422),(478,-110,979),(275,-1030,-250)),1,2,62⟩
/-- Rotation entry 3380 in the panel certificates modulo 73. -/
noncomputable def e73x3380 : Entry := ⟨((0,-1095,0),(1095,0,0),(0,0,1095)),0,0,0⟩
/-- Rotation entry 3381 in the panel certificates modulo 73. -/
noncomputable def e73x3381 : Entry := ⟨((0,876,657),(0,-657,876),(1095,0,0)),0,6,0⟩
/-- Rotation entry 3382 in the panel certificates modulo 73. -/
noncomputable def e73x3382 : Entry := ⟨((-365,730,730),(1022,146,365),(146,803,-730)),1,1,0⟩
/-- Rotation entry 3383 in the panel certificates modulo 73. -/
noncomputable def e73x3383 : Entry := ⟨((360,420,-945),(-420,-855,-540),(-945,540,-120)),0,0,23⟩
/-- Rotation entry 3384 in the panel certificates modulo 73. -/
noncomputable def e73x3384 : Entry := ⟨((-120,540,-945),(945,-420,-360),(-540,-855,-420)),0,0,38⟩
/-- Rotation entry 3385 in the panel certificates modulo 73. -/
noncomputable def e73x3385 : Entry := ⟨((660,720,-495),(180,495,960),(-855,660,-180)),0,0,55⟩
/-- Rotation entry 3386 in the panel certificates modulo 73. -/
noncomputable def e73x3386 : Entry := ⟨((-845,250,-650),(-650,-650,595),(250,-845,-650)),1,0,6⟩
/-- Rotation entry 3387 in the panel certificates modulo 73. -/
noncomputable def e73x3387 : Entry := ⟨((-790,-670,-355),(-595,230,890),(-470,835,-530)),1,0,12⟩
/-- Rotation entry 3388 in the panel certificates modulo 73. -/
noncomputable def e73x3388 : Entry := ⟨((-530,925,250),(125,350,-1030),(950,470,275)),1,0,24⟩
/-- Rotation entry 3389 in the panel certificates modulo 73. -/
noncomputable def e73x3389 : Entry := ⟨((-790,-70,755),(-205,-1030,-310),(-730,365,-730)),1,0,37⟩
/-- Rotation entry 3390 in the panel certificates modulo 73. -/
noncomputable def e73x3390 : Entry := ⟨((-925,530,-250),(350,125,-1030),(470,950,275)),1,0,41⟩
/-- Rotation entry 3391 in the panel certificates modulo 73. -/
noncomputable def e73x3391 : Entry := ⟨((-370,35,-1030),(205,-1070,-110),(-1010,-230,355)),1,0,53⟩
/-- Rotation entry 3392 in the panel certificates modulo 73. -/
noncomputable def e73x3392 : Entry := ⟨((-470,925,-350),(950,530,125),(-275,250,1030)),1,0,56⟩
/-- Rotation entry 3393 in the panel certificates modulo 73. -/
noncomputable def e73x3393 : Entry := ⟨((-790,355,670),(470,-530,835),(-595,-890,-230)),4,0,7⟩
/-- Rotation entry 3394 in the panel certificates modulo 73. -/
noncomputable def e73x3394 : Entry := ⟨((-730,-755,310),(365,70,1030),(-730,790,205)),4,0,17⟩
/-- Rotation entry 3395 in the panel certificates modulo 73. -/
noncomputable def e73x3395 : Entry := ⟨((-1030,-125,-350),(275,-950,-470),(-250,-530,925)),4,0,36⟩
/-- Rotation entry 3396 in the panel certificates modulo 73. -/
noncomputable def e73x3396 : Entry := ⟨((-1010,-205,-370),(355,110,-1030),(230,-1070,-35)),4,0,37⟩
/-- Rotation entry 3397 in the panel certificates modulo 73. -/
noncomputable def e73x3397 : Entry := ⟨((-530,-685,-670),(-590,-370,845),(-755,770,-190)),4,0,54⟩
/-- Rotation entry 3398 in the panel certificates modulo 73. -/
noncomputable def e73x3398 : Entry := ⟨((70,1085,-130),(-605,-70,-910),(-910,130,595)),4,0,62⟩
/-- Rotation entry 3399 in the panel certificates modulo 73. -/
noncomputable def e73x3399 : Entry := ⟨((420,945,-360),(-360,504,903),(-945,228,-504)),0,6,22⟩
/-- Rotation entry 3400 in the panel certificates modulo 73. -/
noncomputable def e73x3400 : Entry := ⟨((-855,684,-12),(-540,-663,684),(-420,-540,-855)),0,6,36⟩
/-- Rotation entry 3401 in the panel certificates modulo 73. -/
noncomputable def e73x3401 : Entry := ⟨((-855,-540,420),(-180,-471,-972),(-660,828,-279)),0,6,41⟩
/-- Rotation entry 3402 in the panel certificates modulo 73. -/
noncomputable def e73x3402 : Entry := ⟨((0,657,-876),(720,660,495),(-825,576,432)),0,6,46⟩
/-- Rotation entry 3403 in the panel certificates modulo 73. -/
noncomputable def e73x3403 : Entry := ⟨((-495,960,-180),(180,288,1041),(-960,-441,288)),0,6,51⟩
/-- Rotation entry 3404 in the panel certificates modulo 73. -/
noncomputable def e73x3404 : Entry := ⟨((-420,279,-972),(540,-828,-471),(855,660,-180)),0,6,62⟩
/-- Rotation entry 3405 in the panel certificates modulo 73. -/
noncomputable def e73x3405 : Entry := ⟨((120,135,-1080),(540,936,177),(-945,552,-36)),0,6,70⟩
/-- Rotation entry 3406 in the panel certificates modulo 73. -/
noncomputable def e73x3406 : Entry := ⟨((-1080,-135,-120),(180,-744,-783),(15,-792,756)),0,6,73⟩
/-- Rotation entry 3407 in the panel certificates modulo 73. -/
noncomputable def e73x3407 : Entry := ⟨((-1030,-250,275),(-110,979,478),(-355,422,-946)),1,6,54⟩
/-- Rotation entry 3408 in the panel certificates modulo 73. -/
noncomputable def e73x3408 : Entry := ⟨((-845,-694,-58),(670,-835,230),(-190,142,1069)),4,6,39⟩
/-- Rotation entry 3409 in the panel certificates modulo 73. -/
noncomputable def e73x3409 : Entry := ⟨((-180,180,-1065),(1080,15,-180),(-15,-1080,-180)),0,0,12⟩
/-- Rotation entry 3410 in the panel certificates modulo 73. -/
noncomputable def e73x3410 : Entry := ⟨((120,135,-1080),(135,-1080,-120),(-1080,-120,-135)),0,0,70⟩
/-- Rotation entry 3411 in the panel certificates modulo 73. -/
noncomputable def e73x3411 : Entry := ⟨((-70,1085,-130),(910,130,595),(-605,70,910)),1,0,55⟩
/-- Rotation entry 3412 in the panel certificates modulo 73. -/
noncomputable def e73x3412 : Entry := ⟨((-855,252,-636),(-180,-1065,-180),(660,36,-873)),0,6,9⟩
/-- Rotation entry 3413 in the panel certificates modulo 73. -/
noncomputable def e73x3413 : Entry := ⟨((-120,-783,-756),(135,744,-792),(-1080,180,-15)),0,6,10⟩
/-- Rotation entry 3414 in the panel certificates modulo 73. -/
noncomputable def e73x3414 : Entry := ⟨((0,720,-825),(1095,0,0),(0,-825,-720)),0,0,17⟩
/-- Rotation entry 3415 in the panel certificates modulo 73. -/
noncomputable def e73x3415 : Entry := ⟨((-495,960,-180),(-660,-180,855),(720,495,660)),0,0,51⟩
/-- Rotation entry 3416 in the panel certificates modulo 73. -/
noncomputable def e73x3416 : Entry := ⟨((-730,310,-755),(365,1030,70),(-730,205,790)),4,0,18⟩
/-- Rotation entry 3417 in the panel certificates modulo 73. -/
noncomputable def e73x3417 : Entry := ⟨((-70,790,-755),(1030,-205,-310),(-365,-730,-730)),4,0,21⟩
/-- Rotation entry 3418 in the panel certificates modulo 73. -/
noncomputable def e73x3418 : Entry := ⟨((-855,420,540),(180,972,-471),(-660,-279,-828)),0,6,39⟩
/-- Rotation entry 3419 in the panel certificates modulo 73. -/
noncomputable def e73x3419 : Entry := ⟨((-960,441,-288),(-180,288,1041),(495,960,-180)),0,6,54⟩
/-- Rotation entry 3420 in the panel certificates modulo 73. -/
noncomputable def e73x3420 : Entry := ⟨((-190,1043,-274),(755,-70,-790),(770,326,707)),1,6,31⟩
/-- Rotation entry 3421 in the panel certificates modulo 73. -/
noncomputable def e73x3421 : Entry := ⟨((-1065,-180,-180),(180,-1080,15),(-180,-15,1080)),0,0,16⟩
/-- Rotation entry 3422 in the panel certificates modulo 73. -/
noncomputable def e73x3422 : Entry := ⟨((-420,-360,945),(855,420,540),(-540,945,120)),0,0,42⟩
/-- Rotation entry 3423 in the panel certificates modulo 73. -/
noncomputable def e73x3423 : Entry := ⟨((-470,-350,925),(950,125,530),(-275,1030,250)),1,0,62⟩
/-- Rotation entry 3424 in the panel certificates modulo 73. -/
noncomputable def e73x3424 : Entry := ⟨((-1030,35,-370),(355,-230,-1010),(110,1070,-205)),1,0,65⟩
/-- Rotation entry 3425 in the panel certificates modulo 73. -/
noncomputable def e73x3425 : Entry := ⟨((-972,-96,-495),(504,-153,-960),(15,-1080,180)),0,1,6⟩
/-- Rotation entry 3426 in the panel certificates modulo 73. -/
noncomputable def e73x3426 : Entry := ⟨((96,495,-972),(-153,-960,-504),(-1080,180,-15)),0,2,10⟩
/-- Rotation entry 3427 in the panel certificates modulo 73. -/
noncomputable def e73x3427 : Entry := ⟨((-1080,15,180),(120,-756,783),(135,792,744)),0,6,6⟩
/-- Rotation entry 3428 in the panel certificates modulo 73. -/
noncomputable def e73x3428 : Entry := ⟨((-855,636,252),(660,873,36),(-180,180,-1065)),0,6,12⟩
/-- Rotation entry 3429 in the panel certificates modulo 73. -/
noncomputable def e73x3429 : Entry := ⟨((-365,730,730),(1022,365,146),(146,-730,803)),1,2,0⟩
/-- Rotation entry 3430 in the panel certificates modulo 73. -/
noncomputable def e73x3430 : Entry := ⟨((660,-495,720),(180,960,495),(-855,-180,660)),0,0,61⟩
/-- Rotation entry 3431 in the panel certificates modulo 73. -/
noncomputable def e73x3431 : Entry := ⟨((-845,-650,250),(-650,595,-650),(250,-650,-845)),1,0,9⟩
/-- Rotation entry 3432 in the panel certificates modulo 73. -/
noncomputable def e73x3432 : Entry := ⟨((-790,-355,-670),(-595,890,230),(-470,-530,835)),1,0,10⟩
/-- Rotation entry 3433 in the panel certificates modulo 73. -/
noncomputable def e73x3433 : Entry := ⟨((-790,755,-70),(-205,-310,-1030),(-730,-730,365)),1,0,27⟩
/-- Rotation entry 3434 in the panel certificates modulo 73. -/
noncomputable def e73x3434 : Entry := ⟨((-530,250,925),(125,-1030,350),(950,275,470)),1,0,34⟩
/-- Rotation entry 3435 in the panel certificates modulo 73. -/
noncomputable def e73x3435 : Entry := ⟨((-790,670,355),(470,835,-530),(-595,-230,-890)),4,0,5⟩
/-- Rotation entry 3436 in the panel certificates modulo 73. -/
noncomputable def e73x3436 : Entry := ⟨((-1030,-350,-125),(275,-470,-950),(-250,925,-530)),4,0,23⟩
/-- Rotation entry 3437 in the panel certificates modulo 73. -/
noncomputable def e73x3437 : Entry := ⟨((-1010,-370,-205),(355,-1030,110),(230,-35,-1070)),4,0,27⟩
/-- Rotation entry 3438 in the panel certificates modulo 73. -/
noncomputable def e73x3438 : Entry := ⟨((-370,-1010,205),(-35,230,1070),(-1030,355,-110)),4,0,34⟩
/-- Rotation entry 3439 in the panel certificates modulo 73. -/
noncomputable def e73x3439 : Entry := ⟨((-530,-670,-685),(-590,845,-370),(-755,-190,770)),4,0,47⟩
/-- Rotation entry 3440 in the panel certificates modulo 73. -/
noncomputable def e73x3440 : Entry := ⟨((-855,420,-540),(-180,-972,-471),(-660,-279,828)),0,5,21⟩
/-- Rotation entry 3441 in the panel certificates modulo 73. -/
noncomputable def e73x3441 : Entry := ⟨((-855,-12,684),(-540,684,-663),(-420,-855,-540)),0,5,23⟩
/-- Rotation entry 3442 in the panel certificates modulo 73. -/
noncomputable def e73x3442 : Entry := ⟨((-360,903,504),(945,504,-228),(420,-360,945)),0,5,39⟩
/-- Rotation entry 3443 in the panel certificates modulo 73. -/
noncomputable def e73x3443 : Entry := ⟨((-495,-180,960),(180,1041,288),(-960,288,-441)),0,5,46⟩
/-- Rotation entry 3444 in the panel certificates modulo 73. -/
noncomputable def e73x3444 : Entry := ⟨((0,-876,657),(720,495,660),(-825,432,576)),0,5,51⟩
/-- Rotation entry 3445 in the panel certificates modulo 73. -/
noncomputable def e73x3445 : Entry := ⟨((-420,-972,279),(540,-471,-828),(855,-180,660)),0,5,56⟩
/-- Rotation entry 3446 in the panel certificates modulo 73. -/
noncomputable def e73x3446 : Entry := ⟨((-1080,-120,-135),(180,-783,-744),(15,756,-792)),0,5,70⟩
/-- Rotation entry 3447 in the panel certificates modulo 73. -/
noncomputable def e73x3447 : Entry := ⟨((120,-1080,135),(540,177,936),(-945,-36,552)),0,5,73⟩
/-- Rotation entry 3448 in the panel certificates modulo 73. -/
noncomputable def e73x3448 : Entry := ⟨((-1030,275,-250),(-110,478,979),(-355,-946,422)),1,5,47⟩
/-- Rotation entry 3449 in the panel certificates modulo 73. -/
noncomputable def e73x3449 : Entry := ⟨((-845,-58,-694),(670,230,-835),(-190,1069,142)),4,5,22⟩
/-- Rotation entry 3450 in the panel certificates modulo 73. -/
noncomputable def e73x3450 : Entry := ⟨((-70,-130,1085),(910,595,130),(-605,910,70)),1,0,61⟩
/-- Rotation entry 3451 in the panel certificates modulo 73. -/
noncomputable def e73x3451 : Entry := ⟨((-855,-636,252),(-180,-180,-1065),(660,-873,36)),0,5,6⟩
/-- Rotation entry 3452 in the panel certificates modulo 73. -/
noncomputable def e73x3452 : Entry := ⟨((-120,-756,-783),(135,-792,744),(-1080,-15,180)),0,5,12⟩
/-- Rotation entry 3453 in the panel certificates modulo 73. -/
noncomputable def e73x3453 : Entry := ⟨((250,-925,530),(-275,470,950),(-1030,-350,-125)),4,0,23⟩
/-- Rotation entry 3454 in the panel certificates modulo 73. -/
noncomputable def e73x3454 : Entry := ⟨((-70,-755,790),(1030,-310,-205),(-365,-730,-730)),4,0,41⟩
/-- Rotation entry 3455 in the panel certificates modulo 73. -/
noncomputable def e73x3455 : Entry := ⟨((-960,-288,441),(-180,1041,288),(495,-180,960)),0,5,47⟩
/-- Rotation entry 3456 in the panel certificates modulo 73. -/
noncomputable def e73x3456 : Entry := ⟨((-190,-274,1043),(755,-790,-70),(770,707,326)),1,5,28⟩
/-- Rotation entry 3457 in the panel certificates modulo 73. -/
noncomputable def e73x3457 : Entry := ⟨((-1030,-370,35),(355,-1010,-230),(110,-205,1070)),1,0,44⟩
/-- Rotation entry 3458 in the panel certificates modulo 73. -/
noncomputable def e73x3458 : Entry := ⟨((-180,-1065,180),(873,-36,660),(-636,252,855)),0,1,10⟩
/-- Rotation entry 3459 in the panel certificates modulo 73. -/
noncomputable def e73x3459 : Entry := ⟨((-972,-495,-96),(504,-960,-153),(15,180,-1080)),0,2,9⟩
/-- Rotation entry 3460 in the panel certificates modulo 73. -/
noncomputable def e73x3460 : Entry := ⟨((-855,252,636),(660,36,873),(-180,-1065,180)),0,5,10⟩
/-- Rotation entry 3461 in the panel certificates modulo 73. -/
noncomputable def e73x3461 : Entry := ⟨((-730,730,-365),(-730,-365,730),(365,730,730)),4,0,0⟩
/-- Rotation entry 3462 in the panel certificates modulo 73. -/
noncomputable def e73x3462 : Entry := ⟨((0,1095,0),(876,0,-657),(-657,0,-876)),0,2,0⟩
/-- Rotation entry 3463 in the panel certificates modulo 73. -/
noncomputable def e73x3463 : Entry := ⟨((15,180,-1080),(1080,-180,-15),(180,1065,180)),0,0,9⟩
/-- Rotation entry 3464 in the panel certificates modulo 73. -/
noncomputable def e73x3464 : Entry := ⟨((1095,0,0),(0,720,-825),(0,825,720)),0,0,17⟩
/-- Rotation entry 3465 in the panel certificates modulo 73. -/
noncomputable def e73x3465 : Entry := ⟨((-540,120,945),(420,-945,360),(855,540,420)),0,0,19⟩
/-- Rotation entry 3466 in the panel certificates modulo 73. -/
noncomputable def e73x3466 : Entry := ⟨((420,945,-360),(855,-540,-420),(-540,-120,-945)),0,0,22⟩
/-- Rotation entry 3467 in the panel certificates modulo 73. -/
noncomputable def e73x3467 : Entry := ⟨((420,540,-855),(-945,-120,-540),(-360,945,420)),0,0,26⟩
/-- Rotation entry 3468 in the panel certificates modulo 73. -/
noncomputable def e73x3468 : Entry := ⟨((540,945,120),(855,-420,-540),(-420,360,-945)),0,0,39⟩
/-- Rotation entry 3469 in the panel certificates modulo 73. -/
noncomputable def e73x3469 : Entry := ⟨((420,945,360),(-540,-120,945),(855,-540,420)),0,0,40⟩
/-- Rotation entry 3470 in the panel certificates modulo 73. -/
noncomputable def e73x3470 : Entry := ⟨((540,-120,945),(420,-945,-360),(855,540,-420)),0,0,41⟩
/-- Rotation entry 3471 in the panel certificates modulo 73. -/
noncomputable def e73x3471 : Entry := ⟨((660,180,855),(720,495,-660),(-495,960,180)),0,0,50⟩
/-- Rotation entry 3472 in the panel certificates modulo 73. -/
noncomputable def e73x3472 : Entry := ⟨((855,-180,660),(660,495,-720),(-180,960,495)),0,0,56⟩
/-- Rotation entry 3473 in the panel certificates modulo 73. -/
noncomputable def e73x3473 : Entry := ⟨((180,960,-495),(-660,495,720),(855,180,660)),0,0,58⟩
/-- Rotation entry 3474 in the panel certificates modulo 73. -/
noncomputable def e73x3474 : Entry := ⟨((180,960,495),(660,-495,720),(855,180,-660)),0,0,61⟩
/-- Rotation entry 3475 in the panel certificates modulo 73. -/
noncomputable def e73x3475 : Entry := ⟨((180,660,-855),(-960,495,180),(495,720,660)),0,0,63⟩
/-- Rotation entry 3476 in the panel certificates modulo 73. -/
noncomputable def e73x3476 : Entry := ⟨((1080,135,120),(135,-120,-1080),(-120,1080,-135)),0,0,73⟩
/-- Rotation entry 3477 in the panel certificates modulo 73. -/
noncomputable def e73x3477 : Entry := ⟨((-115,770,-770),(-770,-605,-490),(770,-490,-605)),2,0,14⟩
/-- Rotation entry 3478 in the panel certificates modulo 73. -/
noncomputable def e73x3478 : Entry := ⟨((-370,1010,205),(-1030,-355,-110),(35,230,-1070)),2,0,25⟩
/-- Rotation entry 3479 in the panel certificates modulo 73. -/
noncomputable def e73x3479 : Entry := ⟨((-125,1030,350),(-530,250,-925),(-950,-275,470)),2,0,28⟩
/-- Rotation entry 3480 in the panel certificates modulo 73. -/
noncomputable def e73x3480 : Entry := ⟨((-355,110,1030),(-230,-1070,35),(1010,-205,370)),2,0,30⟩
/-- Rotation entry 3481 in the panel certificates modulo 73. -/
noncomputable def e73x3481 : Entry := ⟨((950,470,-275),(-125,-350,-1030),(-530,925,-250)),2,0,38⟩
/-- Rotation entry 3482 in the panel certificates modulo 73. -/
noncomputable def e73x3482 : Entry := ⟨((-685,530,670),(-770,-755,-190),(-370,590,-845)),2,0,44⟩
/-- Rotation entry 3483 in the panel certificates modulo 73. -/
noncomputable def e73x3483 : Entry := ⟨((110,1070,205),(-1030,35,370),(-355,230,-1010)),2,0,48⟩
/-- Rotation entry 3484 in the panel certificates modulo 73. -/
noncomputable def e73x3484 : Entry := ⟨((685,670,530),(370,-845,590),(-770,190,755)),2,0,64⟩
/-- Rotation entry 3485 in the panel certificates modulo 73. -/
noncomputable def e73x3485 : Entry := ⟨((-530,-125,950),(925,-350,470),(250,1030,275)),2,0,66⟩
/-- Rotation entry 3486 in the panel certificates modulo 73. -/
noncomputable def e73x3486 : Entry := ⟨((590,530,-755),(-370,-685,-770),(-845,670,-190)),2,0,69⟩
/-- Rotation entry 3487 in the panel certificates modulo 73. -/
noncomputable def e73x3487 : Entry := ⟨((845,-190,670),(590,755,-530),(-370,770,685)),2,0,71⟩
/-- Rotation entry 3488 in the panel certificates modulo 73. -/
noncomputable def e73x3488 : Entry := ⟨((685,370,770),(-530,-590,755),(670,-845,-190)),2,0,74⟩
/-- Rotation entry 3489 in the panel certificates modulo 73. -/
noncomputable def e73x3489 : Entry := ⟨((-873,660,-36),(180,180,-1065),(636,855,252)),0,3,5⟩
/-- Rotation entry 3490 in the panel certificates modulo 73. -/
noncomputable def e73x3490 : Entry := ⟨((-420,855,-540),(-972,-180,471),(279,660,828)),0,3,32⟩
/-- Rotation entry 3491 in the panel certificates modulo 73. -/
noncomputable def e73x3491 : Entry := ⟨((783,756,-120),(744,-792,-135),(-180,15,-1080)),0,4,13⟩
/-- Rotation entry 3492 in the panel certificates modulo 73. -/
noncomputable def e73x3492 : Entry := ⟨((945,540,120),(552,-936,-135),(36,177,-1080)),0,4,32⟩
/-- Rotation entry 3493 in the panel certificates modulo 73. -/
noncomputable def e73x3493 : Entry := ⟨((-120,756,783),(-135,-792,744),(1080,-15,180)),0,5,5⟩
/-- Rotation entry 3494 in the panel certificates modulo 73. -/
noncomputable def e73x3494 : Entry := ⟨((-495,972,96),(-960,-504,153),(-180,15,-1080)),0,5,13⟩
/-- Rotation entry 3495 in the panel certificates modulo 73. -/
noncomputable def e73x3495 : Entry := ⟨((945,540,120),(120,-432,999),(-540,849,432)),0,5,32⟩
/-- Rotation entry 3496 in the panel certificates modulo 73. -/
noncomputable def e73x3496 : Entry := ⟨((-495,660,-720),(-960,-180,495),(180,855,660)),0,0,65⟩
/-- Rotation entry 3497 in the panel certificates modulo 73. -/
noncomputable def e73x3497 : Entry := ⟨((120,-135,1080),(-135,-1080,-120),(1080,-120,-135)),0,0,67⟩
/-- Rotation entry 3498 in the panel certificates modulo 73. -/
noncomputable def e73x3498 : Entry := ⟨((-845,250,650),(-650,-650,-595),(-250,845,-650)),2,0,5⟩
/-- Rotation entry 3499 in the panel certificates modulo 73. -/
noncomputable def e73x3499 : Entry := ⟨((310,1030,-205),(730,-365,-730),(-755,70,-790)),2,0,29⟩
/-- Rotation entry 3500 in the panel certificates modulo 73. -/
noncomputable def e73x3500 : Entry := ⟨((-360,420,945),(1008,-81,420),(231,1008,-360)),0,1,32⟩
/-- Rotation entry 3501 in the panel certificates modulo 73. -/
noncomputable def e73x3501 : Entry := ⟨((636,873,-180),(-252,-36,-1065),(855,-660,-180)),0,1,57⟩
/-- Rotation entry 3502 in the panel certificates modulo 73. -/
noncomputable def e73x3502 : Entry := ⟨((-180,15,1080),(-744,792,-135),(783,756,120)),0,4,14⟩
/-- Rotation entry 3503 in the panel certificates modulo 73. -/
noncomputable def e73x3503 : Entry := ⟨((180,1080,15),(960,-153,-504),(495,-96,972)),0,5,14⟩
/-- Rotation entry 3504 in the panel certificates modulo 73. -/
noncomputable def e73x3504 : Entry := ⟨((-530,835,470),(-499,218,-950),(818,674,-275)),2,1,13⟩
/-- Rotation entry 3505 in the panel certificates modulo 73. -/
noncomputable def e73x3505 : Entry := ⟨((1080,-15,180),(15,-1080,-180),(180,180,-1065)),0,0,5⟩
/-- Rotation entry 3506 in the panel certificates modulo 73. -/
noncomputable def e73x3506 : Entry := ⟨((120,945,540),(-540,-420,855),(945,-360,420)),0,0,35⟩
/-- Rotation entry 3507 in the panel certificates modulo 73. -/
noncomputable def e73x3507 : Entry := ⟨((-120,1080,135),(135,-120,1080),(1080,135,-120)),0,0,69⟩
/-- Rotation entry 3508 in the panel certificates modulo 73. -/
noncomputable def e73x3508 : Entry := ⟨((-355,890,-530),(-790,-595,-470),(-670,230,835)),2,0,41⟩
/-- Rotation entry 3509 in the panel certificates modulo 73. -/
noncomputable def e73x3509 : Entry := ⟨((670,685,530),(845,-370,-590),(-190,770,-755)),2,0,56⟩
/-- Rotation entry 3510 in the panel certificates modulo 73. -/
noncomputable def e73x3510 : Entry := ⟨((-70,1085,130),(605,-70,910),(-910,-130,595)),2,0,57⟩
/-- Rotation entry 3511 in the panel certificates modulo 73. -/
noncomputable def e73x3511 : Entry := ⟨((250,1030,275),(925,-350,470),(-530,-125,950)),2,0,66⟩
/-- Rotation entry 3512 in the panel certificates modulo 73. -/
noncomputable def e73x3512 : Entry := ⟨((590,755,-530),(845,-190,670),(370,-770,-685)),2,0,71⟩
/-- Rotation entry 3513 in the panel certificates modulo 73. -/
noncomputable def e73x3513 : Entry := ⟨((495,876,-432),(660,-657,-576),(-720,0,-825)),0,5,3⟩
/-- Rotation entry 3514 in the panel certificates modulo 73. -/
noncomputable def e73x3514 : Entry := ⟨((660,873,-36),(855,-636,252),(-180,180,1065)),0,5,11⟩
/-- Rotation entry 3515 in the panel certificates modulo 73. -/
noncomputable def e73x3515 : Entry := ⟨((-660,828,279),(-855,-540,-420),(-180,-471,972)),0,5,19⟩
/-- Rotation entry 3516 in the panel certificates modulo 73. -/
noncomputable def e73x3516 : Entry := ⟨((855,684,12),(420,-540,855),(-540,663,684)),0,5,27⟩
/-- Rotation entry 3517 in the panel certificates modulo 73. -/
noncomputable def e73x3517 : Entry := ⟨((-180,1041,288),(-960,-288,441),(-495,180,-960)),0,5,47⟩
/-- Rotation entry 3518 in the panel certificates modulo 73. -/
noncomputable def e73x3518 : Entry := ⟨((790,730,-205),(-397,146,-1010),(-646,803,370)),2,4,3⟩
/-- Rotation entry 3519 in the panel certificates modulo 73. -/
noncomputable def e73x3519 : Entry := ⟨((989,398,250),(470,-835,-530),(2,-586,925)),2,4,11⟩
/-- Rotation entry 3520 in the panel certificates modulo 73. -/
noncomputable def e73x3520 : Entry := ⟨((-29,922,590),(-1010,205,-370),(-422,-554,845)),2,4,30⟩
/-- Rotation entry 3521 in the panel certificates modulo 73. -/
noncomputable def e73x3521 : Entry := ⟨((931,-458,350),(370,-35,-1030),(442,994,125)),2,4,47⟩
/-- Rotation entry 3522 in the panel certificates modulo 73. -/
noncomputable def e73x3522 : Entry := ⟨((778,-29,770),(-755,190,770),(154,1078,-115)),2,4,52⟩
/-- Rotation entry 3523 in the panel certificates modulo 73. -/
noncomputable def e73x3523 : Entry := ⟨((910,595,-130),(442,-806,-595),(-419,442,-910)),2,4,58⟩
/-- Rotation entry 3524 in the panel certificates modulo 73. -/
noncomputable def e73x3524 : Entry := ⟨((13,1066,-250),(-866,163,650),(-670,-190,-845)),2,4,68⟩
/-- Rotation entry 3525 in the panel certificates modulo 73. -/
noncomputable def e73x3525 : Entry := ⟨((790,733,194),(355,-110,-1030),(670,-806,317)),2,5,30⟩
/-- Rotation entry 3526 in the panel certificates modulo 73. -/
noncomputable def e73x3526 : Entry := ⟨((190,670,845),(-770,685,-370),(755,530,-590)),2,0,70⟩
/-- Rotation entry 3527 in the panel certificates modulo 73. -/
noncomputable def e73x3527 : Entry := ⟨((-135,1080,-120),(-552,36,945),(936,177,540)),0,4,71⟩
/-- Rotation entry 3528 in the panel certificates modulo 73. -/
noncomputable def e73x3528 : Entry := ⟨((-945,552,36),(-120,-135,-1080),(540,936,-177)),0,5,71⟩
/-- Rotation entry 3529 in the panel certificates modulo 73. -/
noncomputable def e73x3529 : Entry := ⟨((770,770,115),(490,-605,770),(-605,490,770)),2,0,6⟩
/-- Rotation entry 3530 in the panel certificates modulo 73. -/
noncomputable def e73x3530 : Entry := ⟨((-1065,180,180),(36,873,-660),(252,636,855)),0,1,13⟩
/-- Rotation entry 3531 in the panel certificates modulo 73. -/
noncomputable def e73x3531 : Entry := ⟨((999,432,-120),(-432,849,-540),(-120,540,945)),0,1,24⟩
/-- Rotation entry 3532 in the panel certificates modulo 73. -/
noncomputable def e73x3532 : Entry := ⟨((471,180,972),(-540,-855,420),(828,-660,-279)),0,3,24⟩
/-- Rotation entry 3533 in the panel certificates modulo 73. -/
noncomputable def e73x3533 : Entry := ⟨((540,855,-420),(-684,12,-855),(-663,684,540)),0,4,24⟩
/-- Rotation entry 3534 in the panel certificates modulo 73. -/
noncomputable def e73x3534 : Entry := ⟨((-120,540,945),(1080,177,36),(-135,936,-552)),0,5,24⟩
/-- Rotation entry 3535 in the panel certificates modulo 73. -/
noncomputable def e73x3535 : Entry := ⟨((850,595,350),(-350,850,-595),(-595,350,850)),2,0,67⟩
/-- Rotation entry 3536 in the panel certificates modulo 73. -/
noncomputable def e73x3536 : Entry := ⟨((-420,1008,-81),(-360,-231,-1008),(945,360,-420)),0,5,34⟩
/-- Rotation entry 3537 in the panel certificates modulo 73. -/
noncomputable def e73x3537 : Entry := ⟨((850,595,350),(-595,350,850),(-350,850,-595)),2,0,67⟩
/-- Rotation entry 3538 in the panel certificates modulo 73. -/
noncomputable def e73x3538 : Entry := ⟨((279,420,-972),(660,-855,-180),(828,540,471)),0,3,52⟩
/-- Rotation entry 3539 in the panel certificates modulo 73. -/
noncomputable def e73x3539 : Entry := ⟨((660,720,495),(369,-792,660),(792,-231,-720)),0,4,57⟩
/-- Rotation entry 3540 in the panel certificates modulo 73. -/
noncomputable def e73x3540 : Entry := ⟨((365,-730,730),(730,-365,-730),(730,730,365)),2,0,0⟩
/-- Rotation entry 3541 in the panel certificates modulo 73. -/
noncomputable def e73x3541 : Entry := ⟨((945,-420,360),(120,-540,-945),(540,855,-420)),0,0,24⟩
/-- Rotation entry 3542 in the panel certificates modulo 73. -/
noncomputable def e73x3542 : Entry := ⟨((70,910,605),(-1085,130,-70),(130,595,-910)),2,0,54⟩
/-- Rotation entry 3543 in the panel certificates modulo 73. -/
noncomputable def e73x3543 : Entry := ⟨((-35,1030,-370),(1070,110,205),(-230,355,1010)),2,0,61⟩
/-- Rotation entry 3544 in the panel certificates modulo 73. -/
noncomputable def e73x3544 : Entry := ⟨((1065,-180,-180),(36,873,-660),(252,636,855)),0,1,13⟩
/-- Rotation entry 3545 in the panel certificates modulo 73. -/
noncomputable def e73x3545 : Entry := ⟨((1008,-81,420),(360,-420,-945),(-231,-1008,360)),0,1,32⟩
/-- Rotation entry 3546 in the panel certificates modulo 73. -/
noncomputable def e73x3546 : Entry := ⟨((471,828,-540),(972,-279,420),(-180,660,855)),0,1,49⟩
/-- Rotation entry 3547 in the panel certificates modulo 73. -/
noncomputable def e73x3547 : Entry := ⟨((960,495,-180),(-153,-96,-1080),(-504,972,-15)),0,4,49⟩
/-- Rotation entry 3548 in the panel certificates modulo 73. -/
noncomputable def e73x3548 : Entry := ⟨((370,205,1010),(-35,-1070,230),(1030,-110,-355)),2,0,31⟩
/-- Rotation entry 3549 in the panel certificates modulo 73. -/
noncomputable def e73x3549 : Entry := ⟨((135,-120,1080),(-744,783,180),(792,756,-15)),0,1,69⟩
/-- Rotation entry 3550 in the panel certificates modulo 73. -/
noncomputable def e73x3550 : Entry := ⟨((-855,660,180),(420,279,972),(540,828,-471)),0,5,57⟩
/-- Rotation entry 3551 in the panel certificates modulo 73. -/
noncomputable def e73x3551 : Entry := ⟨((-15,792,756),(180,-744,783),(-1080,-135,120)),0,5,69⟩
/-- Rotation entry 3552 in the panel certificates modulo 73. -/
noncomputable def e73x3552 : Entry := ⟨((-845,670,-190),(-694,-835,142),(-58,230,1069)),2,3,69⟩
/-- Rotation entry 3553 in the panel certificates modulo 73. -/
noncomputable def e73x3553 : Entry := ⟨((1070,35,-230),(-205,-370,-1010),(-110,1030,-355)),2,0,40⟩
/-- Rotation entry 3554 in the panel certificates modulo 73. -/
noncomputable def e73x3554 : Entry := ⟨((-850,686,-77),(-595,-790,-470),(-350,-323,986)),2,5,24⟩
/-- Rotation entry 3555 in the panel certificates modulo 73. -/
noncomputable def e73x3555 : Entry := ⟨((803,146,730),(146,1022,-365),(-730,365,730)),2,4,0⟩
/-- Rotation entry 3556 in the panel certificates modulo 73. -/
noncomputable def e73x3556 : Entry := ⟨((125,350,1030),(950,470,-275),(530,-925,250)),2,0,38⟩
/-- Rotation entry 3557 in the panel certificates modulo 73. -/
noncomputable def e73x3557 : Entry := ⟨((540,-420,855),(-684,-855,12),(-663,540,684)),0,3,34⟩
/-- Rotation entry 3558 in the panel certificates modulo 73. -/
noncomputable def e73x3558 : Entry := ⟨((936,135,552),(177,-1080,-36),(540,120,-945)),0,3,40⟩
/-- Rotation entry 3559 in the panel certificates modulo 73. -/
noncomputable def e73x3559 : Entry := ⟨((-120,540,945),(1080,177,36),(135,-936,552)),0,5,24⟩
/-- Rotation entry 3560 in the panel certificates modulo 73. -/
noncomputable def e73x3560 : Entry := ⟨((-945,228,504),(-420,-945,-360),(360,-504,903)),0,5,40⟩
/-- Rotation entry 3561 in the panel certificates modulo 73. -/
noncomputable def e73x3561 : Entry := ⟨((471,972,180),(-540,420,-855),(828,-279,-660)),0,4,34⟩
/-- Rotation entry 3562 in the panel certificates modulo 73. -/
noncomputable def e73x3562 : Entry := ⟨((684,663,-540),(-855,540,-420),(12,684,855)),0,4,40⟩
/-- Rotation entry 3563 in the panel certificates modulo 73. -/
noncomputable def e73x3563 : Entry := ⟨((-365,-146,1022),(-730,-730,-365),(730,-803,146)),2,5,0⟩
/-- Rotation entry 3564 in the panel certificates modulo 73. -/
noncomputable def e73x3564 : Entry := ⟨((360,945,-420),(420,-540,-855),(-945,120,-540)),0,0,33⟩
/-- Rotation entry 3565 in the panel certificates modulo 73. -/
noncomputable def e73x3565 : Entry := ⟨((670,790,-355),(230,-595,-890),(-835,470,-530)),2,0,12⟩
/-- Rotation entry 3566 in the panel certificates modulo 73. -/
noncomputable def e73x3566 : Entry := ⟨((530,890,355),(470,-595,790),(835,-230,-670)),2,0,26⟩
/-- Rotation entry 3567 in the panel certificates modulo 73. -/
noncomputable def e73x3567 : Entry := ⟨((470,350,925),(-950,-125,530),(-275,1030,-250)),2,0,60⟩
/-- Rotation entry 3568 in the panel certificates modulo 73. -/
noncomputable def e73x3568 : Entry := ⟨((15,180,1080),(-972,-495,96),(-504,960,-153)),0,3,10⟩
/-- Rotation entry 3569 in the panel certificates modulo 73. -/
noncomputable def e73x3569 : Entry := ⟨((684,-540,663),(-855,-420,540),(12,855,684)),0,3,20⟩
/-- Rotation entry 3570 in the panel certificates modulo 73. -/
noncomputable def e73x3570 : Entry := ⟨((146,365,1022),(-730,-730,365),(803,-730,146)),1,3,0⟩
/-- Rotation entry 3571 in the panel certificates modulo 73. -/
noncomputable def e73x3571 : Entry := ⟨((-730,365,-730),(-146,-1022,-365),(-803,-146,730)),1,4,0⟩
/-- Rotation entry 3572 in the panel certificates modulo 73. -/
noncomputable def e73x3572 : Entry := ⟨((120,1080,-135),(135,120,1080),(1080,-135,-120)),0,0,72⟩
/-- Rotation entry 3573 in the panel certificates modulo 73. -/
noncomputable def e73x3573 : Entry := ⟨((-595,230,890),(-790,-670,-355),(470,-835,530)),1,0,12⟩
/-- Rotation entry 3574 in the panel certificates modulo 73. -/
noncomputable def e73x3574 : Entry := ⟨((730,730,-365),(310,205,1030),(-755,790,70)),1,0,28⟩
/-- Rotation entry 3575 in the panel certificates modulo 73. -/
noncomputable def e73x3575 : Entry := ⟨((250,925,-530),(1030,-350,-125),(-275,-470,-950)),1,0,30⟩
/-- Rotation entry 3576 in the panel certificates modulo 73. -/
noncomputable def e73x3576 : Entry := ⟨((230,1070,35),(-355,110,-1030),(1010,-205,-370)),1,0,32⟩
/-- Rotation entry 3577 in the panel certificates modulo 73. -/
noncomputable def e73x3577 : Entry := ⟨((595,790,-470),(230,-670,-835),(-890,355,-530)),1,0,38⟩
/-- Rotation entry 3578 in the panel certificates modulo 73. -/
noncomputable def e73x3578 : Entry := ⟨((845,590,-370),(-670,530,-685),(-190,755,770)),1,0,57⟩
/-- Rotation entry 3579 in the panel certificates modulo 73. -/
noncomputable def e73x3579 : Entry := ⟨((-595,350,-850),(350,-850,-595),(850,595,-350)),1,0,74⟩
/-- Rotation entry 3580 in the panel certificates modulo 73. -/
noncomputable def e73x3580 : Entry := ⟨((228,0,1071),(1071,0,-228),(0,1095,0)),0,3,2⟩
/-- Rotation entry 3581 in the panel certificates modulo 73. -/
noncomputable def e73x3581 : Entry := ⟨((-15,1080,-180),(756,-120,-783),(-792,-135,-744)),0,3,6⟩
/-- Rotation entry 3582 in the panel certificates modulo 73. -/
noncomputable def e73x3582 : Entry := ⟨((960,180,495),(504,-15,-972),(-153,1080,-96)),0,3,48⟩
/-- Rotation entry 3583 in the panel certificates modulo 73. -/
noncomputable def e73x3583 : Entry := ⟨((-660,855,180),(-828,-540,-471),(-279,-420,972)),0,3,52⟩
/-- Rotation entry 3584 in the panel certificates modulo 73. -/
noncomputable def e73x3584 : Entry := ⟨((-36,945,-552),(177,-540,-936),(1080,120,135)),0,3,70⟩
/-- Rotation entry 3585 in the panel certificates modulo 73. -/
noncomputable def e73x3585 : Entry := ⟨((-595,470,-790),(-718,350,749),(574,925,118)),1,3,25⟩
/-- Rotation entry 3586 in the panel certificates modulo 73. -/
noncomputable def e73x3586 : Entry := ⟨((-720,0,825),(0,-1095,0),(825,0,720)),0,0,2⟩
/-- Rotation entry 3587 in the panel certificates modulo 73. -/
noncomputable def e73x3587 : Entry := ⟨((-504,360,-903),(228,-945,-504),(-945,-420,360)),0,3,29⟩
/-- Rotation entry 3588 in the panel certificates modulo 73. -/
noncomputable def e73x3588 : Entry := ⟨((370,685,-770),(845,-670,-190),(-590,-530,-755)),1,0,73⟩
/-- Rotation entry 3589 in the panel certificates modulo 73. -/
noncomputable def e73x3589 : Entry := ⟨((755,770,-190),(530,-685,-670),(-590,370,-845)),1,0,51⟩
/-- Rotation entry 3590 in the panel certificates modulo 73. -/
noncomputable def e73x3590 : Entry := ⟨((70,790,-755),(365,-730,-730),(-1030,-205,-310)),1,0,20⟩
/-- Rotation entry 3591 in the panel certificates modulo 73. -/
noncomputable def e73x3591 : Entry := ⟨((125,530,950),(1030,250,-275),(-350,925,-470)),1,0,54⟩
/-- Rotation entry 3592 in the panel certificates modulo 73. -/
noncomputable def e73x3592 : Entry := ⟨((-890,355,-530),(230,-670,-835),(595,790,-470)),1,0,38⟩
/-- Rotation entry 3593 in the panel certificates modulo 73. -/
noncomputable def e73x3593 : Entry := ⟨((36,1065,252),(660,180,-855),(873,-180,636)),0,3,51⟩
/-- Rotation entry 3594 in the panel certificates modulo 73. -/
noncomputable def e73x3594 : Entry := ⟨((-595,470,-790),(718,-350,-749),(574,925,118)),1,3,25⟩
/-- Rotation entry 3595 in the panel certificates modulo 73. -/
noncomputable def e73x3595 : Entry := ⟨((-1030,-205,-310),(365,-730,-730),(70,790,-755)),1,0,20⟩
/-- Rotation entry 3596 in the panel certificates modulo 73. -/
noncomputable def e73x3596 : Entry := ⟨((790,670,355),(470,-835,530),(-595,230,890)),1,0,12⟩
/-- Rotation entry 3597 in the panel certificates modulo 73. -/
noncomputable def e73x3597 : Entry := ⟨((-670,530,-685),(845,590,-370),(190,-755,-770)),1,0,57⟩
/-- Rotation entry 3598 in the panel certificates modulo 73. -/
noncomputable def e73x3598 : Entry := ⟨((-540,-420,-855),(663,540,-684),(-684,855,12)),0,3,25⟩
/-- Rotation entry 3599 in the panel certificates modulo 73. -/
noncomputable def e73x3599 : Entry := ⟨((146,730,-803),(-365,-730,-730),(-1022,365,146)),4,3,0⟩
/-- Rotation entry 3600 in the panel certificates modulo 73. -/
noncomputable def e73x3600 : Entry := ⟨((365,730,730),(146,-803,730),(1022,-146,-365)),4,4,0⟩
/-- Rotation entry 3601 in the panel certificates modulo 73. -/
noncomputable def e73x3601 : Entry := ⟨((530,950,125),(-250,275,-1030),(-925,470,350)),1,0,64⟩
/-- Rotation entry 3602 in the panel certificates modulo 73. -/
noncomputable def e73x3602 : Entry := ⟨((-999,120,432),(-432,-540,-849),(120,-945,540)),0,3,28⟩
/-- Rotation entry 3603 in the panel certificates modulo 73. -/
noncomputable def e73x3603 : Entry := ⟨((-540,-120,945),(-936,-135,-552),(-177,1080,36)),0,3,40⟩
/-- Rotation entry 3604 in the panel certificates modulo 73. -/
noncomputable def e73x3604 : Entry := ⟨((-432,825,576),(-876,0,-657),(-495,-720,660)),0,3,44⟩
/-- Rotation entry 3605 in the panel certificates modulo 73. -/
noncomputable def e73x3605 : Entry := ⟨((-1030,-205,-310),(163,-1070,166),(-334,110,1037)),1,3,20⟩
/-- Rotation entry 3606 in the panel certificates modulo 73. -/
noncomputable def e73x3606 : Entry := ⟨((365,-730,-730),(730,-365,730),(-730,-730,365)),1,0,0⟩
/-- Rotation entry 3607 in the panel certificates modulo 73. -/
noncomputable def e73x3607 : Entry := ⟨((876,0,-657),(0,1095,0),(657,0,876)),0,2,0⟩
/-- Rotation entry 3608 in the panel certificates modulo 73. -/
noncomputable def e73x3608 : Entry := ⟨((0,-876,657),(-1095,0,0),(0,-657,-876)),0,5,0⟩
/-- Rotation entry 3609 in the panel certificates modulo 73. -/
noncomputable def e73x3609 : Entry := ⟨((1080,15,-180),(-180,180,-1065),(15,1080,180)),0,0,12⟩
/-- Rotation entry 3610 in the panel certificates modulo 73. -/
noncomputable def e73x3610 : Entry := ⟨((-180,15,1080),(-1065,180,-180),(-180,-1080,-15)),0,0,14⟩
/-- Rotation entry 3611 in the panel certificates modulo 73. -/
noncomputable def e73x3611 : Entry := ⟨((120,-945,540),(540,-420,-855),(945,360,420)),0,0,28⟩
/-- Rotation entry 3612 in the panel certificates modulo 73. -/
noncomputable def e73x3612 : Entry := ⟨((360,-420,945),(-945,-540,120),(420,-855,-540)),0,0,30⟩
/-- Rotation entry 3613 in the panel certificates modulo 73. -/
noncomputable def e73x3613 : Entry := ⟨((-180,-495,960),(-660,-720,-495),(855,-660,-180)),0,0,57⟩
/-- Rotation entry 3614 in the panel certificates modulo 73. -/
noncomputable def e73x3614 : Entry := ⟨((530,835,470),(890,-230,-595),(-355,670,-790)),3,0,16⟩
/-- Rotation entry 3615 in the panel certificates modulo 73. -/
noncomputable def e73x3615 : Entry := ⟨((-370,205,1010),(-1030,-110,-355),(35,-1070,230)),3,0,38⟩
/-- Rotation entry 3616 in the panel certificates modulo 73. -/
noncomputable def e73x3616 : Entry := ⟨((70,605,910),(-1085,-70,130),(130,-910,595)),3,0,47⟩
/-- Rotation entry 3617 in the panel certificates modulo 73. -/
noncomputable def e73x3617 : Entry := ⟨((685,530,670),(370,590,-845),(-770,755,190)),3,0,49⟩
/-- Rotation entry 3618 in the panel certificates modulo 73. -/
noncomputable def e73x3618 : Entry := ⟨((-35,-370,1030),(1070,205,110),(-230,1010,355)),3,0,55⟩
/-- Rotation entry 3619 in the panel certificates modulo 73. -/
noncomputable def e73x3619 : Entry := ⟨((-685,670,530),(-770,-190,-755),(-370,-845,590)),3,0,65⟩
/-- Rotation entry 3620 in the panel certificates modulo 73. -/
noncomputable def e73x3620 : Entry := ⟨((110,205,1070),(-1030,370,35),(-355,-1010,230)),3,0,66⟩
/-- Rotation entry 3621 in the panel certificates modulo 73. -/
noncomputable def e73x3621 : Entry := ⟨((1065,-180,-180),(36,-660,873),(252,855,636)),0,2,13⟩
/-- Rotation entry 3622 in the panel certificates modulo 73. -/
noncomputable def e73x3622 : Entry := ⟨((-360,945,420),(1008,420,-81),(231,-360,1008)),0,2,26⟩
/-- Rotation entry 3623 in the panel certificates modulo 73. -/
noncomputable def e73x3623 : Entry := ⟨((636,-180,873),(-252,-1065,-36),(855,-180,-660)),0,2,59⟩
/-- Rotation entry 3624 in the panel certificates modulo 73. -/
noncomputable def e73x3624 : Entry := ⟨((471,-540,828),(972,420,-279),(-180,855,660)),0,2,64⟩
/-- Rotation entry 3625 in the panel certificates modulo 73. -/
noncomputable def e73x3625 : Entry := ⟨((-180,1080,15),(-744,-135,792),(783,120,756)),0,3,15⟩
/-- Rotation entry 3626 in the panel certificates modulo 73. -/
noncomputable def e73x3626 : Entry := ⟨((945,120,540),(552,-135,-936),(36,-1080,177)),0,3,26⟩
/-- Rotation entry 3627 in the panel certificates modulo 73. -/
noncomputable def e73x3627 : Entry := ⟨((-420,-540,855),(-972,471,-180),(279,828,660)),0,4,26⟩
/-- Rotation entry 3628 in the panel certificates modulo 73. -/
noncomputable def e73x3628 : Entry := ⟨((660,495,720),(576,432,-825),(-657,876,0)),0,4,59⟩
/-- Rotation entry 3629 in the panel certificates modulo 73. -/
noncomputable def e73x3629 : Entry := ⟨((-441,288,960),(-288,-1041,180),(-960,180,-495)),0,4,64⟩
/-- Rotation entry 3630 in the panel certificates modulo 73. -/
noncomputable def e73x3630 : Entry := ⟨((-495,96,972),(-960,153,-504),(-180,-1080,15)),0,6,13⟩
/-- Rotation entry 3631 in the panel certificates modulo 73. -/
noncomputable def e73x3631 : Entry := ⟨((180,15,1080),(960,-504,-153),(495,972,-96)),0,6,15⟩
/-- Rotation entry 3632 in the panel certificates modulo 73. -/
noncomputable def e73x3632 : Entry := ⟨((945,120,540),(120,999,-432),(-540,432,849)),0,6,26⟩
/-- Rotation entry 3633 in the panel certificates modulo 73. -/
noncomputable def e73x3633 : Entry := ⟨((-855,180,660),(-420,-972,-279),(540,-471,828)),0,6,59⟩
/-- Rotation entry 3634 in the panel certificates modulo 73. -/
noncomputable def e73x3634 : Entry := ⟨((-845,650,250),(-650,-595,-650),(-250,-650,845)),3,0,7⟩
/-- Rotation entry 3635 in the panel certificates modulo 73. -/
noncomputable def e73x3635 : Entry := ⟨((684,855,-12),(-663,540,684),(540,-420,855)),0,3,34⟩
/-- Rotation entry 3636 in the panel certificates modulo 73. -/
noncomputable def e73x3636 : Entry := ⟨((960,-180,495),(-153,-1080,-96),(-504,-15,972)),0,3,64⟩
/-- Rotation entry 3637 in the panel certificates modulo 73. -/
noncomputable def e73x3637 : Entry := ⟨((-15,756,792),(180,783,-744),(-1080,120,-135)),0,6,74⟩
/-- Rotation entry 3638 in the panel certificates modulo 73. -/
noncomputable def e73x3638 : Entry := ⟨((-845,-190,670),(-694,142,-835),(-58,1069,230)),3,4,74⟩
/-- Rotation entry 3639 in the panel certificates modulo 73. -/
noncomputable def e73x3639 : Entry := ⟨((-850,-77,686),(-595,-470,-790),(-350,986,-323)),3,6,34⟩
/-- Rotation entry 3640 in the panel certificates modulo 73. -/
noncomputable def e73x3640 : Entry := ⟨((770,115,770),(490,770,-605),(-605,770,490)),3,0,9⟩
/-- Rotation entry 3641 in the panel certificates modulo 73. -/
noncomputable def e73x3641 : Entry := ⟨((135,1080,-120),(-744,180,783),(792,-15,756)),0,2,74⟩
/-- Rotation entry 3642 in the panel certificates modulo 73. -/
noncomputable def e73x3642 : Entry := ⟨((125,1030,350),(950,-275,470),(530,250,-925)),3,0,25⟩
/-- Rotation entry 3643 in the panel certificates modulo 73. -/
noncomputable def e73x3643 : Entry := ⟨((530,355,890),(470,790,-595),(835,-670,-230)),3,0,32⟩
/-- Rotation entry 3644 in the panel certificates modulo 73. -/
noncomputable def e73x3644 : Entry := ⟨((250,275,1030),(925,470,-350),(-530,950,-125)),3,0,48⟩
/-- Rotation entry 3645 in the panel certificates modulo 73. -/
noncomputable def e73x3645 : Entry := ⟨((950,-125,530),(275,1030,-250),(-470,350,925)),3,0,57⟩
/-- Rotation entry 3646 in the panel certificates modulo 73. -/
noncomputable def e73x3646 : Entry := ⟨((470,925,350),(-950,530,-125),(-275,-250,1030)),3,0,58⟩
/-- Rotation entry 3647 in the panel certificates modulo 73. -/
noncomputable def e73x3647 : Entry := ⟨((15,1080,180),(-972,96,-495),(-504,-153,960)),0,4,12⟩
/-- Rotation entry 3648 in the panel certificates modulo 73. -/
noncomputable def e73x3648 : Entry := ⟨((-540,945,-120),(-936,-552,-135),(-177,36,1080)),0,4,20⟩
/-- Rotation entry 3649 in the panel certificates modulo 73. -/
noncomputable def e73x3649 : Entry := ⟨((-945,504,228),(-420,-360,-945),(360,903,-504)),0,6,20⟩
/-- Rotation entry 3650 in the panel certificates modulo 73. -/
noncomputable def e73x3650 : Entry := ⟨((-420,-81,1008),(-360,-1008,-231),(945,-420,360)),0,6,24⟩
/-- Rotation entry 3651 in the panel certificates modulo 73. -/
noncomputable def e73x3651 : Entry := ⟨((-120,945,540),(1080,36,177),(135,552,-936)),0,6,34⟩
/-- Rotation entry 3652 in the panel certificates modulo 73. -/
noncomputable def e73x3652 : Entry := ⟨((-744,-135,792),(180,-1080,-15),(-783,-120,-756)),0,3,15⟩
/-- Rotation entry 3653 in the panel certificates modulo 73. -/
noncomputable def e73x3653 : Entry := ⟨((-530,470,835),(-499,-950,218),(818,-275,674)),3,2,13⟩
/-- Rotation entry 3654 in the panel certificates modulo 73. -/
noncomputable def e73x3654 : Entry := ⟨((15,-1080,180),(1080,-15,-180),(180,180,1065)),0,0,6⟩
/-- Rotation entry 3655 in the panel certificates modulo 73. -/
noncomputable def e73x3655 : Entry := ⟨((-115,-770,770),(-770,-490,-605),(770,-605,-490)),3,0,15⟩
/-- Rotation entry 3656 in the panel certificates modulo 73. -/
noncomputable def e73x3656 : Entry := ⟨((950,-275,470),(125,1030,350),(-530,-250,925)),3,0,25⟩
/-- Rotation entry 3657 in the panel certificates modulo 73. -/
noncomputable def e73x3657 : Entry := ⟨((-153,960,504),(-96,495,-972),(-1080,-180,15)),0,3,7⟩
/-- Rotation entry 3658 in the panel certificates modulo 73. -/
noncomputable def e73x3658 : Entry := ⟨((-873,-36,660),(180,-1065,180),(636,252,855)),0,4,7⟩
/-- Rotation entry 3659 in the panel certificates modulo 73. -/
noncomputable def e73x3659 : Entry := ⟨((-120,783,756),(-135,744,-792),(1080,180,-15)),0,6,7⟩
/-- Rotation entry 3660 in the panel certificates modulo 73. -/
noncomputable def e73x3660 : Entry := ⟨((-70,130,1085),(605,910,-70),(-910,595,-130)),3,0,59⟩
/-- Rotation entry 3661 in the panel certificates modulo 73. -/
noncomputable def e73x3661 : Entry := ⟨((670,530,685),(845,-590,-370),(-190,-755,770)),3,0,62⟩
/-- Rotation entry 3662 in the panel certificates modulo 73. -/
noncomputable def e73x3662 : Entry := ⟨((590,-530,755),(845,670,-190),(370,-685,-770)),3,0,68⟩
/-- Rotation entry 3663 in the panel certificates modulo 73. -/
noncomputable def e73x3663 : Entry := ⟨((849,540,-432),(-540,945,120),(432,120,999)),0,3,42⟩
/-- Rotation entry 3664 in the panel certificates modulo 73. -/
noncomputable def e73x3664 : Entry := ⟨((495,-432,876),(660,-576,-657),(-720,-825,0)),0,6,4⟩
/-- Rotation entry 3665 in the panel certificates modulo 73. -/
noncomputable def e73x3665 : Entry := ⟨((660,-36,873),(855,252,-636),(-180,1065,180)),0,6,8⟩
/-- Rotation entry 3666 in the panel certificates modulo 73. -/
noncomputable def e73x3666 : Entry := ⟨((855,12,684),(420,855,-540),(-540,684,663)),0,6,37⟩
/-- Rotation entry 3667 in the panel certificates modulo 73. -/
noncomputable def e73x3667 : Entry := ⟨((-660,279,828),(-855,-420,-540),(-180,972,-471)),0,6,42⟩
/-- Rotation entry 3668 in the panel certificates modulo 73. -/
noncomputable def e73x3668 : Entry := ⟨((720,-495,660),(-825,-432,576),(0,876,657)),0,6,43⟩
/-- Rotation entry 3669 in the panel certificates modulo 73. -/
noncomputable def e73x3669 : Entry := ⟨((-180,288,1041),(-960,441,-288),(-495,-960,180)),0,6,54⟩
/-- Rotation entry 3670 in the panel certificates modulo 73. -/
noncomputable def e73x3670 : Entry := ⟨((15,756,792),(-180,783,-744),(-1080,-120,135)),0,6,71⟩
/-- Rotation entry 3671 in the panel certificates modulo 73. -/
noncomputable def e73x3671 : Entry := ⟨((790,-205,730),(-397,-1010,146),(-646,370,803)),3,3,4⟩
/-- Rotation entry 3672 in the panel certificates modulo 73. -/
noncomputable def e73x3672 : Entry := ⟨((989,250,398),(470,-530,-835),(2,925,-586)),3,3,8⟩
/-- Rotation entry 3673 in the panel certificates modulo 73. -/
noncomputable def e73x3673 : Entry := ⟨((-29,590,922),(-1010,-370,205),(-422,845,-554)),3,3,33⟩
/-- Rotation entry 3674 in the panel certificates modulo 73. -/
noncomputable def e73x3674 : Entry := ⟨((778,770,-29),(-755,770,190),(154,-115,1078)),3,3,43⟩
/-- Rotation entry 3675 in the panel certificates modulo 73. -/
noncomputable def e73x3675 : Entry := ⟨((931,350,-458),(370,-1030,-35),(442,125,994)),3,3,54⟩
/-- Rotation entry 3676 in the panel certificates modulo 73. -/
noncomputable def e73x3676 : Entry := ⟨((910,-130,595),(442,-595,-806),(-419,-910,442)),3,3,60⟩
/-- Rotation entry 3677 in the panel certificates modulo 73. -/
noncomputable def e73x3677 : Entry := ⟨((13,-250,1066),(-866,650,163),(-670,-845,-190)),3,3,71⟩
/-- Rotation entry 3678 in the panel certificates modulo 73. -/
noncomputable def e73x3678 : Entry := ⟨((790,194,733),(355,-1030,-110),(670,317,-806)),3,6,33⟩
/-- Rotation entry 3679 in the panel certificates modulo 73. -/
noncomputable def e73x3679 : Entry := ⟨((-1065,180,180),(36,-660,873),(252,855,636)),0,2,13⟩
/-- Rotation entry 3680 in the panel certificates modulo 73. -/
noncomputable def e73x3680 : Entry := ⟨((146,-365,1022),(803,730,146),(-730,730,365)),3,3,0⟩
/-- Rotation entry 3681 in the panel certificates modulo 73. -/
noncomputable def e73x3681 : Entry := ⟨((850,350,595),(-350,-595,850),(-595,850,350)),3,0,72⟩
/-- Rotation entry 3682 in the panel certificates modulo 73. -/
noncomputable def e73x3682 : Entry := ⟨((360,420,945),(-420,-855,540),(945,-540,-120)),0,0,37⟩
/-- Rotation entry 3683 in the panel certificates modulo 73. -/
noncomputable def e73x3683 : Entry := ⟨((850,350,595),(-595,850,350),(-350,-595,850)),3,0,72⟩
/-- Rotation entry 3684 in the panel certificates modulo 73. -/
noncomputable def e73x3684 : Entry := ⟨((279,-972,420),(660,-180,-855),(828,471,540)),0,4,43⟩
/-- Rotation entry 3685 in the panel certificates modulo 73. -/
noncomputable def e73x3685 : Entry := ⟨((190,845,670),(-770,-370,685),(755,-590,530)),3,0,73⟩
/-- Rotation entry 3686 in the panel certificates modulo 73. -/
noncomputable def e73x3686 : Entry := ⟨((-135,-120,1080),(-552,945,36),(936,540,177)),0,3,68⟩
/-- Rotation entry 3687 in the panel certificates modulo 73. -/
noncomputable def e73x3687 : Entry := ⟨((-945,36,552),(-120,-1080,-135),(540,-177,936)),0,6,68⟩
/-- Rotation entry 3688 in the panel certificates modulo 73. -/
noncomputable def e73x3688 : Entry := ⟨((-442,595,806),(419,910,-442),(-910,130,-595)),3,3,60⟩
/-- Rotation entry 3689 in the panel certificates modulo 73. -/
noncomputable def e73x3689 : Entry := ⟨((-925,-250,530),(350,-1030,125),(470,275,950)),1,0,21⟩
/-- Rotation entry 3690 in the panel certificates modulo 73. -/
noncomputable def e73x3690 : Entry := ⟨((230,35,1070),(-355,-1030,110),(1010,-370,-205)),1,0,26⟩
/-- Rotation entry 3691 in the panel certificates modulo 73. -/
noncomputable def e73x3691 : Entry := ⟨((730,-365,730),(310,1030,205),(-755,70,790)),1,0,31⟩
/-- Rotation entry 3692 in the panel certificates modulo 73. -/
noncomputable def e73x3692 : Entry := ⟨((130,595,910),(-70,-910,605),(1085,-130,-70)),1,0,43⟩
/-- Rotation entry 3693 in the panel certificates modulo 73. -/
noncomputable def e73x3693 : Entry := ⟨((-595,-850,350),(350,-595,-850),(850,-350,595)),1,0,69⟩
/-- Rotation entry 3694 in the panel certificates modulo 73. -/
noncomputable def e73x3694 : Entry := ⟨((960,495,180),(504,-972,-15),(-153,-96,1080)),0,4,66⟩
/-- Rotation entry 3695 in the panel certificates modulo 73. -/
noncomputable def e73x3695 : Entry := ⟨((-135,1080,120),(-552,36,-945),(-936,-177,540)),0,4,70⟩
/-- Rotation entry 3696 in the panel certificates modulo 73. -/
noncomputable def e73x3696 : Entry := ⟨((-36,-552,945),(177,-936,-540),(1080,135,120)),0,4,73⟩
/-- Rotation entry 3697 in the panel certificates modulo 73. -/
noncomputable def e73x3697 : Entry := ⟨((-595,-790,470),(718,-749,-350),(574,118,925)),1,4,38⟩
/-- Rotation entry 3698 in the panel certificates modulo 73. -/
noncomputable def e73x3698 : Entry := ⟨((70,-755,790),(365,-730,-730),(-1030,-310,-205)),1,0,40⟩
/-- Rotation entry 3699 in the panel certificates modulo 73. -/
noncomputable def e73x3699 : Entry := ⟨((125,950,530),(1030,-275,250),(-350,-470,925)),1,0,47⟩
/-- Rotation entry 3700 in the panel certificates modulo 73. -/
noncomputable def e73x3700 : Entry := ⟨((420,-540,855),(945,-120,-540),(360,945,420)),0,0,27⟩
/-- Rotation entry 3701 in the panel certificates modulo 73. -/
noncomputable def e73x3701 : Entry := ⟨((-660,180,855),(-828,-471,-540),(-279,972,-420)),0,4,43⟩
/-- Rotation entry 3702 in the panel certificates modulo 73. -/
noncomputable def e73x3702 : Entry := ⟨((370,-770,685),(845,-190,-670),(-590,-755,-530)),1,0,70⟩
/-- Rotation entry 3703 in the panel certificates modulo 73. -/
noncomputable def e73x3703 : Entry := ⟨((755,-190,770),(530,-670,-685),(-590,-845,370)),1,0,46⟩
/-- Rotation entry 3704 in the panel certificates modulo 73. -/
noncomputable def e73x3704 : Entry := ⟨((-890,-530,355),(230,-835,-670),(595,-470,790)),1,0,25⟩
/-- Rotation entry 3705 in the panel certificates modulo 73. -/
noncomputable def e73x3705 : Entry := ⟨((-999,432,120),(-432,-849,-540),(120,540,-945)),0,4,31⟩
/-- Rotation entry 3706 in the panel certificates modulo 73. -/
noncomputable def e73x3706 : Entry := ⟨((-876,-657,0),(495,-660,720),(-432,576,825)),0,4,65⟩
/-- Rotation entry 3707 in the panel certificates modulo 73. -/
noncomputable def e73x3707 : Entry := ⟨((-334,1037,110),(163,166,-1070),(-1030,-310,-205)),1,4,40⟩
/-- Rotation entry 3708 in the panel certificates modulo 73. -/
noncomputable def e73x3708 : Entry := ⟨((36,252,1065),(660,-855,180),(873,636,-180)),0,4,46⟩
/-- Rotation entry 3709 in the panel certificates modulo 73. -/
noncomputable def e73x3709 : Entry := ⟨((790,355,670),(470,530,-835),(-595,890,230)),1,0,10⟩
/-- Rotation entry 3710 in the panel certificates modulo 73. -/
noncomputable def e73x3710 : Entry := ⟨((-670,-685,530),(845,-370,590),(190,-770,-755)),1,0,59⟩
/-- Rotation entry 3711 in the panel certificates modulo 73. -/
noncomputable def e73x3711 : Entry := ⟨((-540,-855,-420),(663,-684,540),(-684,12,855)),0,4,38⟩
/-- Rotation entry 3712 in the panel certificates modulo 73. -/
noncomputable def e73x3712 : Entry := ⟨((-876,-657,0),(0,0,-1095),(657,-876,0)),0,4,0⟩
/-- Rotation entry 3713 in the panel certificates modulo 73. -/
noncomputable def e73x3713 : Entry := ⟨((365,730,730),(146,730,-803),(1022,-365,-146)),4,3,0⟩
/-- Rotation entry 3714 in the panel certificates modulo 73. -/
noncomputable def e73x3714 : Entry := ⟨((146,-803,730),(-365,-730,-730),(-1022,146,365)),4,4,0⟩
/-- Rotation entry 3715 in the panel certificates modulo 73. -/
noncomputable def e73x3715 : Entry := ⟨((-365,-730,-730),(146,730,-803),(1022,-365,-146)),4,3,0⟩
/-- Rotation entry 3716 in the panel certificates modulo 73. -/
noncomputable def e73x3716 : Entry := ⟨((420,-540,-855),(360,945,-420),(945,-120,540)),0,0,33⟩
/-- Rotation entry 3717 in the panel certificates modulo 73. -/
noncomputable def e73x3717 : Entry := ⟨((720,-660,-495),(-495,180,-960),(660,855,-180)),0,0,47⟩
/-- Rotation entry 3718 in the panel certificates modulo 73. -/
noncomputable def e73x3718 : Entry := ⟨((490,-605,-770),(-770,-770,115),(605,-490,770)),1,0,5⟩
/-- Rotation entry 3719 in the panel certificates modulo 73. -/
noncomputable def e73x3719 : Entry := ⟨((490,-770,-605),(-770,115,-770),(605,770,-490)),1,0,7⟩
/-- Rotation entry 3720 in the panel certificates modulo 73. -/
noncomputable def e73x3720 : Entry := ⟨((835,-530,-470),(-230,-890,595),(-670,-355,-790)),1,0,8⟩
/-- Rotation entry 3721 in the panel certificates modulo 73. -/
noncomputable def e73x3721 : Entry := ⟨((835,-470,-530),(-230,595,-890),(-670,-790,-355)),1,0,11⟩
/-- Rotation entry 3722 in the panel certificates modulo 73. -/
noncomputable def e73x3722 : Entry := ⟨((650,845,-250),(-595,650,650),(650,-250,845)),1,0,16⟩
/-- Rotation entry 3723 in the panel certificates modulo 73. -/
noncomputable def e73x3723 : Entry := ⟨((365,-730,-730),(-1030,-205,-310),(-70,-790,755)),1,0,20⟩
/-- Rotation entry 3724 in the panel certificates modulo 73. -/
noncomputable def e73x3724 : Entry := ⟨((470,-790,-595),(-530,355,-890),(835,670,-230)),1,0,23⟩
/-- Rotation entry 3725 in the panel certificates modulo 73. -/
noncomputable def e73x3725 : Entry := ⟨((230,-835,-670),(595,-470,790),(890,530,-355)),1,0,25⟩
/-- Rotation entry 3726 in the panel certificates modulo 73. -/
noncomputable def e73x3726 : Entry := ⟨((730,730,-365),(-790,755,-70),(-205,-310,-1030)),1,0,27⟩
/-- Rotation entry 3727 in the panel certificates modulo 73. -/
noncomputable def e73x3727 : Entry := ⟨((470,-595,-790),(-530,-890,355),(835,-230,670)),1,0,36⟩
/-- Rotation entry 3728 in the panel certificates modulo 73. -/
noncomputable def e73x3728 : Entry := ⟨((730,-365,730),(-790,-70,755),(-205,-1030,-310)),1,0,37⟩
/-- Rotation entry 3729 in the panel certificates modulo 73. -/
noncomputable def e73x3729 : Entry := ⟨((230,-670,-835),(595,790,-470),(890,-355,530)),1,0,38⟩
/-- Rotation entry 3730 in the panel certificates modulo 73. -/
noncomputable def e73x3730 : Entry := ⟨((365,-730,-730),(70,-755,790),(1030,310,205)),1,0,40⟩
/-- Rotation entry 3731 in the panel certificates modulo 73. -/
noncomputable def e73x3731 : Entry := ⟨((205,-110,-1070),(-370,-1030,35),(1010,-355,230)),1,0,50⟩
/-- Rotation entry 3732 in the panel certificates modulo 73. -/
noncomputable def e73x3732 : Entry := ⟨((205,-1070,-110),(-370,35,-1030),(1010,230,-355)),1,0,53⟩
/-- Rotation entry 3733 in the panel certificates modulo 73. -/
noncomputable def e73x3733 : Entry := ⟨((670,190,-845),(-685,770,-370),(-530,-755,-590)),1,0,72⟩
/-- Rotation entry 3734 in the panel certificates modulo 73. -/
noncomputable def e73x3734 : Entry := ⟨((960,-153,-504),(180,1080,15),(-495,96,-972)),0,5,14⟩
/-- Rotation entry 3735 in the panel certificates modulo 73. -/
noncomputable def e73x3735 : Entry := ⟨((960,153,504),(-495,-96,972),(-180,1080,15)),0,5,15⟩
/-- Rotation entry 3736 in the panel certificates modulo 73. -/
noncomputable def e73x3736 : Entry := ⟨((1080,177,36),(-120,540,945),(-135,936,-552)),0,5,24⟩
/-- Rotation entry 3737 in the panel certificates modulo 73. -/
noncomputable def e73x3737 : Entry := ⟨((-135,-552,-936),(-120,945,-540),(1080,36,-177)),0,5,28⟩
/-- Rotation entry 3738 in the panel certificates modulo 73. -/
noncomputable def e73x3738 : Entry := ⟨((420,-1008,81),(-360,-231,-1008),(945,360,-420)),0,5,34⟩
/-- Rotation entry 3739 in the panel certificates modulo 73. -/
noncomputable def e73x3739 : Entry := ⟨((945,504,-228),(-360,903,504),(-420,360,-945)),0,5,39⟩
/-- Rotation entry 3740 in the panel certificates modulo 73. -/
noncomputable def e73x3740 : Entry := ⟨((1065,-36,252),(-180,-873,636),(180,-660,-855)),0,5,49⟩
/-- Rotation entry 3741 in the panel certificates modulo 73. -/
noncomputable def e73x3741 : Entry := ⟨((945,-228,504),(-360,504,903),(-420,-945,360)),0,6,22⟩
/-- Rotation entry 3742 in the panel certificates modulo 73. -/
noncomputable def e73x3742 : Entry := ⟨((1065,252,-36),(-180,636,-873),(180,-855,-660)),0,6,64⟩
/-- Rotation entry 3743 in the panel certificates modulo 73. -/
noncomputable def e73x3743 : Entry := ⟨((790,-686,-323),(-470,-77,-986),(-595,-850,350)),1,5,69⟩
/-- Rotation entry 3744 in the panel certificates modulo 73. -/
noncomputable def e73x3744 : Entry := ⟨((890,-34,-637),(-595,350,-850),(230,1037,266)),1,5,74⟩
/-- Rotation entry 3745 in the panel certificates modulo 73. -/
noncomputable def e73x3745 : Entry := ⟨((1095,0,0),(0,720,825),(0,-825,720)),0,0,18⟩
/-- Rotation entry 3746 in the panel certificates modulo 73. -/
noncomputable def e73x3746 : Entry := ⟨((495,-660,-720),(-960,-180,-495),(180,855,-660)),0,0,48⟩
/-- Rotation entry 3747 in the panel certificates modulo 73. -/
noncomputable def e73x3747 : Entry := ⟨((890,-355,-530),(230,-670,835),(595,790,470)),2,0,24⟩
/-- Rotation entry 3748 in the panel certificates modulo 73. -/
noncomputable def e73x3748 : Entry := ⟨((370,-1010,-205),(-1030,-355,-110),(35,230,-1070)),2,0,25⟩
/-- Rotation entry 3749 in the panel certificates modulo 73. -/
noncomputable def e73x3749 : Entry := ⟨((125,-1030,-350),(-950,-275,470),(530,-250,925)),2,0,28⟩
/-- Rotation entry 3750 in the panel certificates modulo 73. -/
noncomputable def e73x3750 : Entry := ⟨((310,205,-1030),(-755,790,-70),(730,730,365)),2,0,34⟩
/-- Rotation entry 3751 in the panel certificates modulo 73. -/
noncomputable def e73x3751 : Entry := ⟨((1030,250,275),(-350,925,470),(125,530,-950)),2,0,43⟩
/-- Rotation entry 3752 in the panel certificates modulo 73. -/
noncomputable def e73x3752 : Entry := ⟨((1010,230,355),(-370,35,1030),(205,-1070,110)),2,0,47⟩
/-- Rotation entry 3753 in the panel certificates modulo 73. -/
noncomputable def e73x3753 : Entry := ⟨((755,-190,-770),(-590,-845,-370),(-530,670,-685)),2,0,52⟩
/-- Rotation entry 3754 in the panel certificates modulo 73. -/
noncomputable def e73x3754 : Entry := ⟨((1085,-130,70),(70,910,605),(-130,-595,910)),2,0,54⟩
/-- Rotation entry 3755 in the panel certificates modulo 73. -/
noncomputable def e73x3755 : Entry := ⟨((310,-1030,205),(-755,-70,790),(730,365,730)),3,0,24⟩
/-- Rotation entry 3756 in the panel certificates modulo 73. -/
noncomputable def e73x3756 : Entry := ⟨((530,-890,-355),(835,230,670),(-470,-595,790)),3,0,27⟩
/-- Rotation entry 3757 in the panel certificates modulo 73. -/
noncomputable def e73x3757 : Entry := ⟨((205,-1030,310),(-790,70,755),(-730,-365,-730)),3,0,30⟩
/-- Rotation entry 3758 in the panel certificates modulo 73. -/
noncomputable def e73x3758 : Entry := ⟨((125,-350,-1030),(-950,470,-275),(530,925,-250)),3,0,31⟩
/-- Rotation entry 3759 in the panel certificates modulo 73. -/
noncomputable def e73x3759 : Entry := ⟨((890,-530,-355),(230,835,-670),(595,470,790)),3,0,34⟩
/-- Rotation entry 3760 in the panel certificates modulo 73. -/
noncomputable def e73x3760 : Entry := ⟨((370,-205,-1010),(-1030,-110,-355),(35,-1070,230)),3,0,38⟩
/-- Rotation entry 3761 in the panel certificates modulo 73. -/
noncomputable def e73x3761 : Entry := ⟨((755,-770,-190),(-590,-370,-845),(-530,-685,670)),3,0,43⟩
/-- Rotation entry 3762 in the panel certificates modulo 73. -/
noncomputable def e73x3762 : Entry := ⟨((1030,275,250),(-350,470,925),(125,-950,530)),3,0,52⟩
/-- Rotation entry 3763 in the panel certificates modulo 73. -/
noncomputable def e73x3763 : Entry := ⟨((1010,355,230),(-370,1030,35),(205,110,-1070)),3,0,54⟩
/-- Rotation entry 3764 in the panel certificates modulo 73. -/
noncomputable def e73x3764 : Entry := ⟨((1080,-36,177),(120,945,-540),(135,-552,-936)),0,5,25⟩
/-- Rotation entry 3765 in the panel certificates modulo 73. -/
noncomputable def e73x3765 : Entry := ⟨((420,-855,-540),(-855,12,-684),(540,684,-663)),0,5,30⟩
/-- Rotation entry 3766 in the panel certificates modulo 73. -/
noncomputable def e73x3766 : Entry := ⟨((945,-120,540),(540,432,-849),(120,-999,-432)),0,5,33⟩
/-- Rotation entry 3767 in the panel certificates modulo 73. -/
noncomputable def e73x3767 : Entry := ⟨((180,-783,-744),(-1080,-120,-135),(-15,-756,792)),0,5,70⟩
/-- Rotation entry 3768 in the panel certificates modulo 73. -/
noncomputable def e73x3768 : Entry := ⟨((945,36,-552),(540,177,936),(-120,1080,-135)),0,5,73⟩
/-- Rotation entry 3769 in the panel certificates modulo 73. -/
noncomputable def e73x3769 : Entry := ⟨((1080,177,-36),(120,-540,945),(135,-936,-552)),0,6,38⟩
/-- Rotation entry 3770 in the panel certificates modulo 73. -/
noncomputable def e73x3770 : Entry := ⟨((-730,-146,803),(730,365,730),(-365,1022,-146)),3,6,0⟩
/-- Rotation entry 3771 in the panel certificates modulo 73. -/
noncomputable def e73x3771 : Entry := ⟨((-950,470,275),(530,925,250),(125,-350,1030)),4,0,29⟩
/-- Rotation entry 3772 in the panel certificates modulo 73. -/
noncomputable def e73x3772 : Entry := ⟨((-950,275,470),(530,250,925),(125,1030,-350)),4,0,35⟩
/-- Rotation entry 3773 in the panel certificates modulo 73. -/
noncomputable def e73x3773 : Entry := ⟨((230,355,-1010),(-35,-1030,-370),(-1070,110,-205)),4,0,59⟩
/-- Rotation entry 3774 in the panel certificates modulo 73. -/
noncomputable def e73x3774 : Entry := ⟨((0,825,-720),(657,-576,-660),(-876,-432,-495)),0,4,18⟩
/-- Rotation entry 3775 in the panel certificates modulo 73. -/
noncomputable def e73x3775 : Entry := ⟨((-663,684,540),(684,-12,855),(-540,-855,420)),0,4,24⟩
/-- Rotation entry 3776 in the panel certificates modulo 73. -/
noncomputable def e73x3776 : Entry := ⟨((-540,120,-945),(849,-432,-540),(432,999,-120)),0,4,41⟩
/-- Rotation entry 3777 in the panel certificates modulo 73. -/
noncomputable def e73x3777 : Entry := ⟨((-660,-495,720),(576,432,825),(-657,876,0)),0,4,56⟩
/-- Rotation entry 3778 in the panel certificates modulo 73. -/
noncomputable def e73x3778 : Entry := ⟨((-1080,-15,-180),(135,-792,-744),(120,756,-783)),0,6,11⟩
/-- Rotation entry 3779 in the panel certificates modulo 73. -/
noncomputable def e73x3779 : Entry := ⟨((-1095,0,0),(0,228,1071),(0,-1071,228)),0,6,17⟩
/-- Rotation entry 3780 in the panel certificates modulo 73. -/
noncomputable def e73x3780 : Entry := ⟨((-890,-355,530),(-541,-62,-950),(-338,1034,125)),4,4,31⟩
/-- Rotation entry 3781 in the panel certificates modulo 73. -/
noncomputable def e73x3781 : Entry := ⟨((-670,-806,-317),(-355,-110,1030),(-790,733,-194)),4,6,37⟩
/-- Rotation entry 3782 in the panel certificates modulo 73. -/
noncomputable def e73x3782 : Entry := ⟨((-730,803,-146),(730,730,365),(-365,-146,1022)),2,5,0⟩
/-- Rotation entry 3783 in the panel certificates modulo 73. -/
noncomputable def e73x3783 : Entry := ⟨((-205,790,730),(310,755,-730),(-1030,70,-365)),4,0,1⟩
/-- Rotation entry 3784 in the panel certificates modulo 73. -/
noncomputable def e73x3784 : Entry := ⟨((-355,670,790),(530,835,-470),(-890,230,-595)),4,0,15⟩
/-- Rotation entry 3785 in the panel certificates modulo 73. -/
noncomputable def e73x3785 : Entry := ⟨((-530,-925,-250),(125,-350,1030),(-950,470,275)),4,0,29⟩
/-- Rotation entry 3786 in the panel certificates modulo 73. -/
noncomputable def e73x3786 : Entry := ⟨((230,-1010,355),(-35,-370,-1030),(-1070,-205,110)),4,0,57⟩
/-- Rotation entry 3787 in the panel certificates modulo 73. -/
noncomputable def e73x3787 : Entry := ⟨((0,-720,825),(657,-660,-576),(-876,-495,-432)),0,3,17⟩
/-- Rotation entry 3788 in the panel certificates modulo 73. -/
noncomputable def e73x3788 : Entry := ⟨((-540,-945,120),(849,-540,-432),(432,-120,999)),0,3,21⟩
/-- Rotation entry 3789 in the panel certificates modulo 73. -/
noncomputable def e73x3789 : Entry := ⟨((-663,540,684),(684,855,-12),(-540,420,-855)),0,3,34⟩
/-- Rotation entry 3790 in the panel certificates modulo 73. -/
noncomputable def e73x3790 : Entry := ⟨((-660,720,-495),(576,825,432),(-657,0,876)),0,3,62⟩
/-- Rotation entry 3791 in the panel certificates modulo 73. -/
noncomputable def e73x3791 : Entry := ⟨((-1080,-180,-15),(135,-744,-792),(120,-783,756)),0,5,8⟩
/-- Rotation entry 3792 in the panel certificates modulo 73. -/
noncomputable def e73x3792 : Entry := ⟨((-1095,0,0),(0,1071,228),(0,228,-1071)),0,5,18⟩
/-- Rotation entry 3793 in the panel certificates modulo 73. -/
noncomputable def e73x3793 : Entry := ⟨((-890,530,-355),(-541,-950,-62),(-338,125,1034)),4,3,28⟩
/-- Rotation entry 3794 in the panel certificates modulo 73. -/
noncomputable def e73x3794 : Entry := ⟨((-670,-317,-806),(-355,1030,-110),(-790,-194,733)),4,5,27⟩
/-- Rotation entry 3795 in the panel certificates modulo 73. -/
noncomputable def e73x3795 : Entry := ⟨((-230,355,1010),(1070,110,205),(-35,1030,-370)),2,0,61⟩
/-- Rotation entry 3796 in the panel certificates modulo 73. -/
noncomputable def e73x3796 : Entry := ⟨((-825,0,720),(576,-657,660),(432,876,495)),0,1,3⟩
/-- Rotation entry 3797 in the panel certificates modulo 73. -/
noncomputable def e73x3797 : Entry := ⟨((-360,420,-945),(-1008,81,420),(231,1008,360)),0,1,30⟩
/-- Rotation entry 3798 in the panel certificates modulo 73. -/
noncomputable def e73x3798 : Entry := ⟨((660,855,-180),(-873,636,-180),(-36,252,1065)),0,1,47⟩
/-- Rotation entry 3799 in the panel certificates modulo 73. -/
noncomputable def e73x3799 : Entry := ⟨((936,-177,540),(552,36,-945),(135,1080,120)),0,1,67⟩
/-- Rotation entry 3800 in the panel certificates modulo 73. -/
noncomputable def e73x3800 : Entry := ⟨((120,135,1080),(-783,-744,180),(756,-792,15)),0,1,71⟩
/-- Rotation entry 3801 in the panel certificates modulo 73. -/
noncomputable def e73x3801 : Entry := ⟨((153,960,-504),(-1080,180,15),(96,495,972)),0,3,9⟩
/-- Rotation entry 3802 in the panel certificates modulo 73. -/
noncomputable def e73x3802 : Entry := ⟨((-360,420,-945),(903,-360,-504),(504,945,228)),0,3,30⟩
/-- Rotation entry 3803 in the panel certificates modulo 73. -/
noncomputable def e73x3803 : Entry := ⟨((-756,783,120),(-15,-180,1080),(792,744,135)),0,4,9⟩
/-- Rotation entry 3804 in the panel certificates modulo 73. -/
noncomputable def e73x3804 : Entry := ⟨((-720,660,495),(-231,-792,720),(-792,-369,-660)),0,4,47⟩
/-- Rotation entry 3805 in the panel certificates modulo 73. -/
noncomputable def e73x3805 : Entry := ⟨((-783,744,180),(-756,-792,-15),(-120,135,-1080)),0,4,67⟩
/-- Rotation entry 3806 in the panel certificates modulo 73. -/
noncomputable def e73x3806 : Entry := ⟨((120,783,-756),(-135,-744,-792),(-1080,180,15)),0,5,9⟩
/-- Rotation entry 3807 in the panel certificates modulo 73. -/
noncomputable def e73x3807 : Entry := ⟨((-15,756,-792),(1080,-120,-135),(180,783,744)),0,5,67⟩
/-- Rotation entry 3808 in the panel certificates modulo 73. -/
noncomputable def e73x3808 : Entry := ⟨((720,660,-495),(-825,576,-432),(0,657,876)),0,5,52⟩
/-- Rotation entry 3809 in the panel certificates modulo 73. -/
noncomputable def e73x3809 : Entry := ⟨((-972,96,495),(-504,-153,-960),(15,1080,-180)),0,4,11⟩
/-- Rotation entry 3810 in the panel certificates modulo 73. -/
noncomputable def e73x3810 : Entry := ⟨((-540,420,-855),(-828,279,660),(471,972,180)),0,4,34⟩
/-- Rotation entry 3811 in the panel certificates modulo 73. -/
noncomputable def e73x3811 : Entry := ⟨((-231,792,720),(-720,-660,495),(-792,369,-660)),0,1,52⟩
/-- Rotation entry 3812 in the panel certificates modulo 73. -/
noncomputable def e73x3812 : Entry := ⟨((-120,-135,1080),(-783,-744,-180),(-756,792,15)),0,1,70⟩
/-- Rotation entry 3813 in the panel certificates modulo 73. -/
noncomputable def e73x3813 : Entry := ⟨((-1042,194,-275),(-310,-205,1030),(131,1058,250)),2,1,34⟩
/-- Rotation entry 3814 in the panel certificates modulo 73. -/
noncomputable def e73x3814 : Entry := ⟨((-730,365,730),(730,-146,803),(365,1022,-146)),2,6,0⟩
/-- Rotation entry 3815 in the panel certificates modulo 73. -/
noncomputable def e73x3815 : Entry := ⟨((355,1030,110),(1010,-370,205),(230,35,-1070)),2,0,36⟩
/-- Rotation entry 3816 in the panel certificates modulo 73. -/
noncomputable def e73x3816 : Entry := ⟨((-15,1080,180),(972,96,-495),(-504,153,-960)),0,1,5⟩
/-- Rotation entry 3817 in the panel certificates modulo 73. -/
noncomputable def e73x3817 : Entry := ⟨((81,1008,-420),(-1008,231,360),(420,360,945)),0,1,20⟩
/-- Rotation entry 3818 in the panel certificates modulo 73. -/
noncomputable def e73x3818 : Entry := ⟨((828,279,660),(471,-972,-180),(540,420,-855)),0,1,35⟩
/-- Rotation entry 3819 in the panel certificates modulo 73. -/
noncomputable def e73x3819 : Entry := ⟨((849,432,540),(540,120,-945),(432,-999,120)),0,1,40⟩
/-- Rotation entry 3820 in the panel certificates modulo 73. -/
noncomputable def e73x3820 : Entry := ⟨((657,876,0),(660,-495,-720),(-576,432,-825)),0,1,58⟩
/-- Rotation entry 3821 in the panel certificates modulo 73. -/
noncomputable def e73x3821 : Entry := ⟨((792,744,-135),(-15,-180,-1080),(756,-783,120)),0,4,10⟩
/-- Rotation entry 3822 in the panel certificates modulo 73. -/
noncomputable def e73x3822 : Entry := ⟨((504,903,-360),(-945,360,-420),(-228,504,945)),0,4,35⟩
/-- Rotation entry 3823 in the panel certificates modulo 73. -/
noncomputable def e73x3823 : Entry := ⟨((1080,135,-120),(177,-936,540),(36,552,945)),0,4,69⟩
/-- Rotation entry 3824 in the panel certificates modulo 73. -/
noncomputable def e73x3824 : Entry := ⟨((441,960,-288),(960,-495,-180),(-288,-180,-1041)),0,3,63⟩
/-- Rotation entry 3825 in the panel certificates modulo 73. -/
noncomputable def e73x3825 : Entry := ⟨((135,1080,120),(744,-180,783),(792,-15,-756)),0,3,67⟩
/-- Rotation entry 3826 in the panel certificates modulo 73. -/
noncomputable def e73x3826 : Entry := ⟨((177,540,-936),(1080,-120,135),(36,945,552)),0,3,74⟩
/-- Rotation entry 3827 in the panel certificates modulo 73. -/
noncomputable def e73x3827 : Entry := ⟨((-999,432,-120),(-120,-540,-945),(432,849,-540)),0,4,29⟩
/-- Rotation entry 3828 in the panel certificates modulo 73. -/
noncomputable def e73x3828 : Entry := ⟨((-495,660,720),(-876,-657,0),(432,-576,825)),0,4,48⟩
/-- Rotation entry 3829 in the panel certificates modulo 73. -/
noncomputable def e73x3829 : Entry := ⟨((-890,595,-230),(637,850,-266),(-34,350,1037)),1,3,15⟩
/-- Rotation entry 3830 in the panel certificates modulo 73. -/
noncomputable def e73x3830 : Entry := ⟨((230,1070,35),(1010,-205,-370),(-355,110,-1030)),1,0,32⟩
/-- Rotation entry 3831 in the panel certificates modulo 73. -/
noncomputable def e73x3831 : Entry := ⟨((-190,770,755),(-670,-685,530),(845,-370,590)),1,0,59⟩
/-- Rotation entry 3832 in the panel certificates modulo 73. -/
noncomputable def e73x3832 : Entry := ⟨((595,850,-350),(850,-350,595),(-350,595,850)),1,0,69⟩
/-- Rotation entry 3833 in the panel certificates modulo 73. -/
noncomputable def e73x3833 : Entry := ⟨((-876,0,-657),(495,720,-660),(-432,825,576)),0,3,44⟩
/-- Rotation entry 3834 in the panel certificates modulo 73. -/
noncomputable def e73x3834 : Entry := ⟨((-783,744,-180),(-756,-792,15),(120,-135,-1080)),0,4,74⟩
/-- Rotation entry 3835 in the panel certificates modulo 73. -/
noncomputable def e73x3835 : Entry := ⟨((173,1010,386),(890,-355,530),(614,230,-877)),1,3,38⟩
/-- Rotation entry 3836 in the panel certificates modulo 73. -/
noncomputable def e73x3836 : Entry := ⟨((730,-730,365),(-803,-730,146),(146,-365,-1022)),4,2,0⟩
/-- Rotation entry 3837 in the panel certificates modulo 73. -/
noncomputable def e73x3837 : Entry := ⟨((-720,-825,0),(-825,720,0),(0,0,-1095)),0,0,4⟩
/-- Rotation entry 3838 in the panel certificates modulo 73. -/
noncomputable def e73x3838 : Entry := ⟨((15,-1080,-180),(1080,-15,180),(-180,-180,1065)),0,0,5⟩
/-- Rotation entry 3839 in the panel certificates modulo 73. -/
noncomputable def e73x3839 : Entry := ⟨((1080,-180,-15),(15,180,-1080),(-180,-1065,-180)),0,0,9⟩
/-- Rotation entry 3840 in the panel certificates modulo 73. -/
noncomputable def e73x3840 : Entry := ⟨((420,-945,360),(-540,120,945),(-855,-540,-420)),0,0,19⟩
/-- Rotation entry 3841 in the panel certificates modulo 73. -/
noncomputable def e73x3841 : Entry := ⟨((-420,-360,-945),(855,420,-540),(540,-945,120)),0,0,20⟩
/-- Rotation entry 3842 in the panel certificates modulo 73. -/
noncomputable def e73x3842 : Entry := ⟨((-945,-120,-540),(420,540,-855),(360,-945,-420)),0,0,26⟩
/-- Rotation entry 3843 in the panel certificates modulo 73. -/
noncomputable def e73x3843 : Entry := ⟨((945,-120,-540),(420,-540,855),(-360,-945,-420)),0,0,27⟩
/-- Rotation entry 3844 in the panel certificates modulo 73. -/
noncomputable def e73x3844 : Entry := ⟨((495,-720,-660),(-180,660,-855),(960,495,180)),0,0,66⟩
/-- Rotation entry 3845 in the panel certificates modulo 73. -/
noncomputable def e73x3845 : Entry := ⟨((135,-120,-1080),(1080,135,120),(120,-1080,135)),0,0,73⟩
/-- Rotation entry 3846 in the panel certificates modulo 73. -/
noncomputable def e73x3846 : Entry := ⟨((-205,-110,-1070),(-370,1030,-35),(1010,355,-230)),4,0,43⟩
/-- Rotation entry 3847 in the panel certificates modulo 73. -/
noncomputable def e73x3847 : Entry := ⟨((-910,-605,70),(130,-70,1085),(595,-910,-130)),4,0,45⟩
/-- Rotation entry 3848 in the panel certificates modulo 73. -/
noncomputable def e73x3848 : Entry := ⟨((130,-595,-910),(-1085,-130,-70),(-70,910,-605)),4,0,50⟩
/-- Rotation entry 3849 in the panel certificates modulo 73. -/
noncomputable def e73x3849 : Entry := ⟨((-205,-1070,-110),(-370,-35,1030),(1010,-230,355)),4,0,52⟩
/-- Rotation entry 3850 in the panel certificates modulo 73. -/
noncomputable def e73x3850 : Entry := ⟨((230,-1010,355),(-1070,-205,110),(-35,-370,-1030)),4,0,57⟩
/-- Rotation entry 3851 in the panel certificates modulo 73. -/
noncomputable def e73x3851 : Entry := ⟨((-275,-250,-1030),(-470,-925,350),(950,-530,-125)),4,0,61⟩
/-- Rotation entry 3852 in the panel certificates modulo 73. -/
noncomputable def e73x3852 : Entry := ⟨((530,-590,-755),(685,-370,770),(670,845,-190)),4,0,70⟩
/-- Rotation entry 3853 in the panel certificates modulo 73. -/
noncomputable def e73x3853 : Entry := ⟨((-350,-850,-595),(-850,595,-350),(595,350,-850)),4,0,71⟩
/-- Rotation entry 3854 in the panel certificates modulo 73. -/
noncomputable def e73x3854 : Entry := ⟨((-770,-685,-370),(-190,670,-845),(755,-530,-590)),4,0,74⟩
/-- Rotation entry 3855 in the panel certificates modulo 73. -/
noncomputable def e73x3855 : Entry := ⟨((180,-1065,180),(-873,-36,660),(-636,-252,-855)),0,4,7⟩
/-- Rotation entry 3856 in the panel certificates modulo 73. -/
noncomputable def e73x3856 : Entry := ⟨((-783,-756,120),(180,-15,1080),(744,-792,-135)),0,4,13⟩
/-- Rotation entry 3857 in the panel certificates modulo 73. -/
noncomputable def e73x3857 : Entry := ⟨((0,-825,-720),(876,432,-495),(-657,576,-660)),0,4,17⟩
/-- Rotation entry 3858 in the panel certificates modulo 73. -/
noncomputable def e73x3858 : Entry := ⟨((-684,12,-855),(540,855,-420),(663,-684,-540)),0,4,24⟩
/-- Rotation entry 3859 in the panel certificates modulo 73. -/
noncomputable def e73x3859 : Entry := ⟨((663,-684,540),(684,-12,-855),(-540,-855,-420)),0,4,38⟩
/-- Rotation entry 3860 in the panel certificates modulo 73. -/
noncomputable def e73x3860 : Entry := ⟨((-12,-684,-855),(-855,540,-420),(-684,-663,540)),0,4,40⟩
/-- Rotation entry 3861 in the panel certificates modulo 73. -/
noncomputable def e73x3861 : Entry := ⟨((-180,-960,495),(-1041,288,180),(-288,-441,-960)),0,4,58⟩
/-- Rotation entry 3862 in the panel certificates modulo 73. -/
noncomputable def e73x3862 : Entry := ⟨((120,-756,783),(-1080,15,180),(-135,-792,-744)),0,6,6⟩
/-- Rotation entry 3863 in the panel certificates modulo 73. -/
noncomputable def e73x3863 : Entry := ⟨((-420,-1008,-81),(-945,360,420),(360,-231,1008)),0,6,25⟩
/-- Rotation entry 3864 in the panel certificates modulo 73. -/
noncomputable def e73x3864 : Entry := ⟨((15,-972,-504),(-1080,-96,153),(180,-495,960)),0,6,60⟩
/-- Rotation entry 3865 in the panel certificates modulo 73. -/
noncomputable def e73x3865 : Entry := ⟨((180,-873,-636),(1065,36,252),(180,660,-855)),0,6,63⟩
/-- Rotation entry 3866 in the panel certificates modulo 73. -/
noncomputable def e73x3866 : Entry := ⟨((-15,180,1080),(972,-495,96),(-504,-960,153)),0,2,7⟩
/-- Rotation entry 3867 in the panel certificates modulo 73. -/
noncomputable def e73x3867 : Entry := ⟨((849,540,432),(540,-945,120),(432,120,-999)),0,2,20⟩
/-- Rotation entry 3868 in the panel certificates modulo 73. -/
noncomputable def e73x3868 : Entry := ⟨((828,660,279),(471,-180,-972),(540,-855,420)),0,2,29⟩
/-- Rotation entry 3869 in the panel certificates modulo 73. -/
noncomputable def e73x3869 : Entry := ⟨((81,-420,1008),(-1008,360,231),(420,945,360)),0,2,40⟩
/-- Rotation entry 3870 in the panel certificates modulo 73. -/
noncomputable def e73x3870 : Entry := ⟨((657,0,876),(660,-720,-495),(-576,-825,432)),0,2,60⟩
/-- Rotation entry 3871 in the panel certificates modulo 73. -/
noncomputable def e73x3871 : Entry := ⟨((792,-135,744),(-15,-1080,-180),(756,120,-783)),0,3,12⟩
/-- Rotation entry 3872 in the panel certificates modulo 73. -/
noncomputable def e73x3872 : Entry := ⟨((504,-360,903),(-945,-420,360),(-228,945,504)),0,3,29⟩
/-- Rotation entry 3873 in the panel certificates modulo 73. -/
noncomputable def e73x3873 : Entry := ⟨((1080,-120,135),(177,540,-936),(36,945,552)),0,3,74⟩
/-- Rotation entry 3874 in the panel certificates modulo 73. -/
noncomputable def e73x3874 : Entry := ⟨((-252,36,1065),(-855,-660,-180),(636,-873,180)),0,4,60⟩
/-- Rotation entry 3875 in the panel certificates modulo 73. -/
noncomputable def e73x3875 : Entry := ⟨((660,873,36),(-855,636,252),(180,-180,1065)),0,6,12⟩
/-- Rotation entry 3876 in the panel certificates modulo 73. -/
noncomputable def e73x3876 : Entry := ⟨((660,-180,855),(-873,-180,636),(-36,1065,252)),0,2,54⟩
/-- Rotation entry 3877 in the panel certificates modulo 73. -/
noncomputable def e73x3877 : Entry := ⟨((120,1080,135),(-783,180,-744),(756,15,-792)),0,2,68⟩
/-- Rotation entry 3878 in the panel certificates modulo 73. -/
noncomputable def e73x3878 : Entry := ⟨((936,540,-177),(552,-945,36),(135,120,1080)),0,2,72⟩
/-- Rotation entry 3879 in the panel certificates modulo 73. -/
noncomputable def e73x3879 : Entry := ⟨((-756,120,783),(-15,1080,-180),(792,135,744)),0,3,6⟩
/-- Rotation entry 3880 in the panel certificates modulo 73. -/
noncomputable def e73x3880 : Entry := ⟨((-720,495,660),(-231,720,-792),(-792,-660,-369)),0,3,54⟩
/-- Rotation entry 3881 in the panel certificates modulo 73. -/
noncomputable def e73x3881 : Entry := ⟨((-783,180,744),(-756,-15,-792),(-120,-1080,135)),0,3,72⟩
/-- Rotation entry 3882 in the panel certificates modulo 73. -/
noncomputable def e73x3882 : Entry := ⟨((153,-504,960),(-1080,15,180),(96,972,495)),0,4,6⟩
/-- Rotation entry 3883 in the panel certificates modulo 73. -/
noncomputable def e73x3883 : Entry := ⟨((-360,-945,420),(903,-504,-360),(504,228,945)),0,4,33⟩
/-- Rotation entry 3884 in the panel certificates modulo 73. -/
noncomputable def e73x3884 : Entry := ⟨((120,-756,783),(-135,-792,-744),(-1080,15,180)),0,6,6⟩
/-- Rotation entry 3885 in the panel certificates modulo 73. -/
noncomputable def e73x3885 : Entry := ⟨((-231,720,792),(-720,495,-660),(-792,-660,369)),0,2,43⟩
/-- Rotation entry 3886 in the panel certificates modulo 73. -/
noncomputable def e73x3886 : Entry := ⟨((-120,1080,-135),(-783,-180,-744),(-756,15,792)),0,2,73⟩
/-- Rotation entry 3887 in the panel certificates modulo 73. -/
noncomputable def e73x3887 : Entry := ⟨((-1042,-275,194),(-310,1030,-205),(131,250,1058)),3,2,24⟩
/-- Rotation entry 3888 in the panel certificates modulo 73. -/
noncomputable def e73x3888 : Entry := ⟨((-972,495,96),(-504,-960,-153),(15,-180,1080)),0,3,8⟩
/-- Rotation entry 3889 in the panel certificates modulo 73. -/
noncomputable def e73x3889 : Entry := ⟨((96,495,972),(153,960,-504),(1080,-180,-15)),0,3,9⟩
/-- Rotation entry 3890 in the panel certificates modulo 73. -/
noncomputable def e73x3890 : Entry := ⟨((-855,-420,540),(-12,-855,-684),(684,-540,663)),0,3,20⟩
/-- Rotation entry 3891 in the panel certificates modulo 73. -/
noncomputable def e73x3891 : Entry := ⟨((-999,-120,432),(-120,-945,-540),(432,-540,849)),0,3,35⟩
/-- Rotation entry 3892 in the panel certificates modulo 73. -/
noncomputable def e73x3892 : Entry := ⟨((972,420,279),(-180,855,-660),(-471,540,828)),0,3,45⟩
/-- Rotation entry 3893 in the panel certificates modulo 73. -/
noncomputable def e73x3893 : Entry := ⟨((-495,720,660),(-876,0,-657),(432,825,-576)),0,3,66⟩
/-- Rotation entry 3894 in the panel certificates modulo 73. -/
noncomputable def e73x3894 : Entry := ⟨((-783,-180,744),(-756,15,-792),(120,-1080,-135)),0,3,69⟩
/-- Rotation entry 3895 in the panel certificates modulo 73. -/
noncomputable def e73x3895 : Entry := ⟨((602,35,914),(-211,1070,98),(-890,-230,595)),1,3,14⟩
/-- Rotation entry 3896 in the panel certificates modulo 73. -/
noncomputable def e73x3896 : Entry := ⟨((-650,595,-650),(-845,-650,250),(-250,650,845)),1,0,9⟩
/-- Rotation entry 3897 in the panel certificates modulo 73. -/
noncomputable def e73x3897 : Entry := ⟨((595,-350,850),(850,595,-350),(-350,850,595)),1,0,74⟩
/-- Rotation entry 3898 in the panel certificates modulo 73. -/
noncomputable def e73x3898 : Entry := ⟨((-96,1080,153),(-972,-15,-504),(-495,-180,960)),0,3,46⟩
/-- Rotation entry 3899 in the panel certificates modulo 73. -/
noncomputable def e73x3899 : Entry := ⟨((-792,720,231),(369,660,-792),(-660,-495,-720)),0,3,59⟩
/-- Rotation entry 3900 in the panel certificates modulo 73. -/
noncomputable def e73x3900 : Entry := ⟨((-718,350,749),(-595,470,-790),(-574,-925,-118)),1,3,25⟩
/-- Rotation entry 3901 in the panel certificates modulo 73. -/
noncomputable def e73x3901 : Entry := ⟨((1080,-15,-180),(15,-1080,180),(-180,-180,-1065)),0,0,6⟩
/-- Rotation entry 3902 in the panel certificates modulo 73. -/
noncomputable def e73x3902 : Entry := ⟨((180,-660,-855),(-960,-495,180),(-495,720,-660)),0,0,49⟩
/-- Rotation entry 3903 in the panel certificates modulo 73. -/
noncomputable def e73x3903 : Entry := ⟨((720,495,-660),(660,180,855),(495,-960,-180)),0,0,50⟩
/-- Rotation entry 3904 in the panel certificates modulo 73. -/
noncomputable def e73x3904 : Entry := ⟨((-230,-670,-835),(-595,790,-470),(890,355,-530)),4,0,31⟩
/-- Rotation entry 3905 in the panel certificates modulo 73. -/
noncomputable def e73x3905 : Entry := ⟨((130,-910,-595),(-1085,-70,-130),(-70,-605,910)),4,0,53⟩
/-- Rotation entry 3906 in the panel certificates modulo 73. -/
noncomputable def e73x3906 : Entry := ⟨((-275,-1030,-250),(-470,350,-925),(950,-125,-530)),4,0,55⟩
/-- Rotation entry 3907 in the panel certificates modulo 73. -/
noncomputable def e73x3907 : Entry := ⟨((230,355,-1010),(-1070,110,-205),(-35,-1030,-370)),4,0,59⟩
/-- Rotation entry 3908 in the panel certificates modulo 73. -/
noncomputable def e73x3908 : Entry := ⟨((-910,70,-605),(130,1085,-70),(595,-130,-910)),4,0,63⟩
/-- Rotation entry 3909 in the panel certificates modulo 73. -/
noncomputable def e73x3909 : Entry := ⟨((-770,-370,-685),(-190,-845,670),(755,-590,-530)),4,0,69⟩
/-- Rotation entry 3910 in the panel certificates modulo 73. -/
noncomputable def e73x3910 : Entry := ⟨((530,-755,-590),(685,770,-370),(670,-190,845)),4,0,73⟩
/-- Rotation entry 3911 in the panel certificates modulo 73. -/
noncomputable def e73x3911 : Entry := ⟨((-783,120,-756),(180,1080,-15),(744,-135,-792)),0,3,13⟩
/-- Rotation entry 3912 in the panel certificates modulo 73. -/
noncomputable def e73x3912 : Entry := ⟨((0,-720,-825),(876,-495,432),(-657,-660,576)),0,3,18⟩
/-- Rotation entry 3913 in the panel certificates modulo 73. -/
noncomputable def e73x3913 : Entry := ⟨((-12,-855,-684),(-855,-420,540),(-684,540,-663)),0,3,20⟩
/-- Rotation entry 3914 in the panel certificates modulo 73. -/
noncomputable def e73x3914 : Entry := ⟨((663,540,-684),(684,-855,-12),(-540,-420,-855)),0,3,25⟩
/-- Rotation entry 3915 in the panel certificates modulo 73. -/
noncomputable def e73x3915 : Entry := ⟨((-684,-855,12),(540,-420,855),(663,-540,-684)),0,3,34⟩
/-- Rotation entry 3916 in the panel certificates modulo 73. -/
noncomputable def e73x3916 : Entry := ⟨((-180,495,-960),(-1041,180,288),(-288,-960,-441)),0,3,60⟩
/-- Rotation entry 3917 in the panel certificates modulo 73. -/
noncomputable def e73x3917 : Entry := ⟨((120,783,-756),(-1080,180,15),(-135,-744,-792)),0,5,9⟩
/-- Rotation entry 3918 in the panel certificates modulo 73. -/
noncomputable def e73x3918 : Entry := ⟨((-420,-81,-1008),(-945,420,360),(360,1008,-231)),0,5,38⟩
/-- Rotation entry 3919 in the panel certificates modulo 73. -/
noncomputable def e73x3919 : Entry := ⟨((-180,855,-660),(-1065,-252,-36),(180,-636,-873)),0,5,45⟩
/-- Rotation entry 3920 in the panel certificates modulo 73. -/
noncomputable def e73x3920 : Entry := ⟨((15,-504,-972),(-1080,153,-96),(180,960,-495)),0,5,58⟩
/-- Rotation entry 3921 in the panel certificates modulo 73. -/
noncomputable def e73x3921 : Entry := ⟨((1095,0,0),(0,0,1095),(0,1095,0)),0,0,0⟩
/-- Rotation entry 3922 in the panel certificates modulo 73. -/
noncomputable def e73x3922 : Entry := ⟨((730,365,730),(-730,730,365),(-365,-730,730)),3,0,0⟩
/-- Rotation entry 3923 in the panel certificates modulo 73. -/
noncomputable def e73x3923 : Entry := ⟨((657,876,0),(-876,657,0),(0,0,-1095)),0,1,0⟩
/-- Rotation entry 3924 in the panel certificates modulo 73. -/
noncomputable def e73x3924 : Entry := ⟨((876,657,0),(0,0,-1095),(657,-876,0)),0,4,0⟩
/-- Rotation entry 3925 in the panel certificates modulo 73. -/
noncomputable def e73x3925 : Entry := ⟨((0,-657,876),(-1095,0,0),(0,876,657)),0,6,0⟩
/-- Rotation entry 3926 in the panel certificates modulo 73. -/
noncomputable def e73x3926 : Entry := ⟨((-146,365,1022),(-730,730,-365),(803,730,-146)),4,2,0⟩
/-- Rotation entry 3927 in the panel certificates modulo 73. -/
noncomputable def e73x3927 : Entry := ⟨((0,0,1095),(-825,-720,0),(720,-825,0)),0,0,1⟩
/-- Rotation entry 3928 in the panel certificates modulo 73. -/
noncomputable def e73x3928 : Entry := ⟨((1080,-15,180),(180,180,-1065),(15,-1080,-180)),0,0,5⟩
/-- Rotation entry 3929 in the panel certificates modulo 73. -/
noncomputable def e73x3929 : Entry := ⟨((1080,-15,-180),(-180,-180,-1065),(-15,1080,-180)),0,0,6⟩
/-- Rotation entry 3930 in the panel certificates modulo 73. -/
noncomputable def e73x3930 : Entry := ⟨((-15,180,1080),(180,-1065,180),(1080,180,-15)),0,0,7⟩
/-- Rotation entry 3931 in the panel certificates modulo 73. -/
noncomputable def e73x3931 : Entry := ⟨((-15,-180,1080),(-180,-1065,-180),(-1080,180,15)),0,0,9⟩
/-- Rotation entry 3932 in the panel certificates modulo 73. -/
noncomputable def e73x3932 : Entry := ⟨((1080,15,-180),(-15,-1080,-180),(180,-180,1065)),0,0,12⟩
/-- Rotation entry 3933 in the panel certificates modulo 73. -/
noncomputable def e73x3933 : Entry := ⟨((180,1080,15),(-180,15,1080),(1065,-180,180)),0,0,14⟩
/-- Rotation entry 3934 in the panel certificates modulo 73. -/
noncomputable def e73x3934 : Entry := ⟨((180,15,1080),(-1065,-180,180),(-180,1080,15)),0,0,15⟩
/-- Rotation entry 3935 in the panel certificates modulo 73. -/
noncomputable def e73x3935 : Entry := ⟨((1095,0,0),(0,-825,-720),(0,-720,825)),0,0,17⟩
/-- Rotation entry 3936 in the panel certificates modulo 73. -/
noncomputable def e73x3936 : Entry := ⟨((1095,0,0),(0,825,-720),(0,-720,-825)),0,0,18⟩
/-- Rotation entry 3937 in the panel certificates modulo 73. -/
noncomputable def e73x3937 : Entry := ⟨((855,540,420),(540,-120,-945),(420,-945,360)),0,0,19⟩
/-- Rotation entry 3938 in the panel certificates modulo 73. -/
noncomputable def e73x3938 : Entry := ⟨((855,-540,-420),(-420,-945,360),(540,120,945)),0,0,22⟩
/-- Rotation entry 3939 in the panel certificates modulo 73. -/
noncomputable def e73x3939 : Entry := ⟨((420,855,540),(360,420,-945),(945,-540,120)),0,0,23⟩
/-- Rotation entry 3940 in the panel certificates modulo 73. -/
noncomputable def e73x3940 : Entry := ⟨((945,360,420),(-120,945,-540),(540,-420,-855)),0,0,28⟩
/-- Rotation entry 3941 in the panel certificates modulo 73. -/
noncomputable def e73x3941 : Entry := ⟨((540,-855,420),(-945,-420,360),(120,540,945)),0,0,29⟩
/-- Rotation entry 3942 in the panel certificates modulo 73. -/
noncomputable def e73x3942 : Entry := ⟨((945,540,-120),(420,-855,-540),(360,-420,945)),0,0,30⟩
/-- Rotation entry 3943 in the panel certificates modulo 73. -/
noncomputable def e73x3943 : Entry := ⟨((-420,540,855),(360,945,-420),(945,-120,540)),0,0,33⟩
/-- Rotation entry 3944 in the panel certificates modulo 73. -/
noncomputable def e73x3944 : Entry := ⟨((540,-420,855),(-945,-360,420),(-120,945,540)),0,0,34⟩
/-- Rotation entry 3945 in the panel certificates modulo 73. -/
noncomputable def e73x3945 : Entry := ⟨((-420,945,360),(855,540,-420),(540,-120,945)),0,0,41⟩
/-- Rotation entry 3946 in the panel certificates modulo 73. -/
noncomputable def e73x3946 : Entry := ⟨((180,660,855),(-495,-720,660),(-960,495,-180)),0,0,44⟩
/-- Rotation entry 3947 in the panel certificates modulo 73. -/
noncomputable def e73x3947 : Entry := ⟨((495,660,720),(-180,855,-660),(960,-180,-495)),0,0,45⟩
/-- Rotation entry 3948 in the panel certificates modulo 73. -/
noncomputable def e73x3948 : Entry := ⟨((660,180,855),(-495,960,180),(720,495,-660)),0,0,50⟩
/-- Rotation entry 3949 in the panel certificates modulo 73. -/
noncomputable def e73x3949 : Entry := ⟨((720,495,660),(-495,960,-180),(660,180,-855)),0,0,51⟩
/-- Rotation entry 3950 in the panel certificates modulo 73. -/
noncomputable def e73x3950 : Entry := ⟨((720,-660,495),(-660,-855,-180),(-495,180,960)),0,0,53⟩
/-- Rotation entry 3951 in the panel certificates modulo 73. -/
noncomputable def e73x3951 : Entry := ⟨((495,960,-180),(720,-495,-660),(660,-180,855)),0,0,54⟩
/-- Rotation entry 3952 in the panel certificates modulo 73. -/
noncomputable def e73x3952 : Entry := ⟨((660,720,-495),(855,-660,180),(180,495,960)),0,0,55⟩
/-- Rotation entry 3953 in the panel certificates modulo 73. -/
noncomputable def e73x3953 : Entry := ⟨((855,-180,-660),(180,-960,495),(660,495,720)),0,0,59⟩
/-- Rotation entry 3954 in the panel certificates modulo 73. -/
noncomputable def e73x3954 : Entry := ⟨((855,660,180),(-660,720,495),(-180,495,-960)),0,0,60⟩
/-- Rotation entry 3955 in the panel certificates modulo 73. -/
noncomputable def e73x3955 : Entry := ⟨((660,-495,720),(-180,-960,-495),(-855,-180,660)),0,0,61⟩
/-- Rotation entry 3956 in the panel certificates modulo 73. -/
noncomputable def e73x3956 : Entry := ⟨((660,-720,495),(180,-495,-960),(-855,-660,180)),0,0,62⟩
/-- Rotation entry 3957 in the panel certificates modulo 73. -/
noncomputable def e73x3957 : Entry := ⟨((495,720,660),(-960,495,180),(180,660,-855)),0,0,63⟩
/-- Rotation entry 3958 in the panel certificates modulo 73. -/
noncomputable def e73x3958 : Entry := ⟨((135,1080,120),(1080,-120,-135),(120,-135,1080)),0,0,67⟩
/-- Rotation entry 3959 in the panel certificates modulo 73. -/
noncomputable def e73x3959 : Entry := ⟨((120,1080,135),(-1080,135,-120),(135,120,-1080)),0,0,68⟩
/-- Rotation entry 3960 in the panel certificates modulo 73. -/
noncomputable def e73x3960 : Entry := ⟨((135,120,1080),(120,1080,-135),(1080,-135,-120)),0,0,72⟩
/-- Rotation entry 3961 in the panel certificates modulo 73. -/
noncomputable def e73x3961 : Entry := ⟨((-230,835,670),(-595,470,-790),(890,530,-355)),1,0,25⟩
/-- Rotation entry 3962 in the panel certificates modulo 73. -/
noncomputable def e73x3962 : Entry := ⟨((1030,-275,250),(-350,-470,925),(-125,-950,-530)),1,0,47⟩
/-- Rotation entry 3963 in the panel certificates modulo 73. -/
noncomputable def e73x3963 : Entry := ⟨((910,-605,70),(130,70,-1085),(595,910,130)),1,0,48⟩
/-- Rotation entry 3964 in the panel certificates modulo 73. -/
noncomputable def e73x3964 : Entry := ⟨((670,-530,685),(-845,-590,370),(190,-755,-770)),1,0,57⟩
/-- Rotation entry 3965 in the panel certificates modulo 73. -/
noncomputable def e73x3965 : Entry := ⟨((0,1095,0),(81,0,-1092),(1092,0,81)),0,2,2⟩
/-- Rotation entry 3966 in the panel certificates modulo 73. -/
noncomputable def e73x3966 : Entry := ⟨((231,-360,1008),(-1008,-420,81),(360,-945,-420)),0,2,26⟩
/-- Rotation entry 3967 in the panel certificates modulo 73. -/
noncomputable def e73x3967 : Entry := ⟨((540,420,-855),(-684,855,-12),(663,540,684)),0,2,35⟩
/-- Rotation entry 3968 in the panel certificates modulo 73. -/
noncomputable def e73x3968 : Entry := ⟨((-36,945,552),(-177,540,-936),(-1080,-120,135)),0,2,71⟩
/-- Rotation entry 3969 in the panel certificates modulo 73. -/
noncomputable def e73x3969 : Entry := ⟨((835,-530,-470),(-586,-925,2),(398,-250,989)),1,2,8⟩
/-- Rotation entry 3970 in the panel certificates modulo 73. -/
noncomputable def e73x3970 : Entry := ⟨((134,1085,62),(62,-70,1091),(1085,-130,-70)),1,2,43⟩
/-- Rotation entry 3971 in the panel certificates modulo 73. -/
noncomputable def e73x3971 : Entry := ⟨((-530,670,685),(-958,-355,-394),(-19,-790,758)),1,2,46⟩
/-- Rotation entry 3972 in the panel certificates modulo 73. -/
noncomputable def e73x3972 : Entry := ⟨((1080,15,180),(180,-180,-1065),(-15,-1080,180)),0,0,11⟩
/-- Rotation entry 3973 in the panel certificates modulo 73. -/
noncomputable def e73x3973 : Entry := ⟨((650,-595,650),(-845,-650,250),(-250,650,845)),1,0,9⟩
/-- Rotation entry 3974 in the panel certificates modulo 73. -/
noncomputable def e73x3974 : Entry := ⟨((-125,-350,1030),(-950,-470,-275),(530,-925,-250)),1,0,24⟩
/-- Rotation entry 3975 in the panel certificates modulo 73. -/
noncomputable def e73x3975 : Entry := ⟨((1030,355,-110),(370,-1010,205),(-35,-230,-1070)),1,0,35⟩
/-- Rotation entry 3976 in the panel certificates modulo 73. -/
noncomputable def e73x3976 : Entry := ⟨((1085,-130,-70),(-70,-910,605),(-130,-595,-910)),1,0,43⟩
/-- Rotation entry 3977 in the panel certificates modulo 73. -/
noncomputable def e73x3977 : Entry := ⟨((250,-275,1030),(925,-470,-350),(530,950,125)),1,0,64⟩
/-- Rotation entry 3978 in the panel certificates modulo 73. -/
noncomputable def e73x3978 : Entry := ⟨((770,-685,-370),(-755,-530,-590),(-190,-670,845)),1,0,71⟩
/-- Rotation entry 3979 in the panel certificates modulo 73. -/
noncomputable def e73x3979 : Entry := ⟨((441,960,288),(-960,495,-180),(-288,-180,1041)),0,2,44⟩
/-- Rotation entry 3980 in the panel certificates modulo 73. -/
noncomputable def e73x3980 : Entry := ⟨((828,540,-471),(-660,855,-180),(-279,-420,-972)),0,2,46⟩
/-- Rotation entry 3981 in the panel certificates modulo 73. -/
noncomputable def e73x3981 : Entry := ⟨((783,-180,744),(-756,-15,792),(120,1080,135)),0,2,68⟩
/-- Rotation entry 3982 in the panel certificates modulo 73. -/
noncomputable def e73x3982 : Entry := ⟨((135,-120,1080),(-552,-945,-36),(936,-540,-177)),0,2,69⟩
/-- Rotation entry 3983 in the panel certificates modulo 73. -/
noncomputable def e73x3983 : Entry := ⟨((925,-530,250),(-166,-685,-838),(562,670,-659)),1,2,41⟩
/-- Rotation entry 3984 in the panel certificates modulo 73. -/
noncomputable def e73x3984 : Entry := ⟨((660,-855,180),(495,180,-960),(-720,-660,-495)),0,0,46⟩
/-- Rotation entry 3985 in the panel certificates modulo 73. -/
noncomputable def e73x3985 : Entry := ⟨((855,-660,180),(660,720,-495),(-180,-495,-960)),0,0,55⟩
/-- Rotation entry 3986 in the panel certificates modulo 73. -/
noncomputable def e73x3986 : Entry := ⟨((-495,-660,720),(-180,855,660),(960,-180,495)),0,0,64⟩
/-- Rotation entry 3987 in the panel certificates modulo 73. -/
noncomputable def e73x3987 : Entry := ⟨((370,-1010,205),(1030,355,-110),(35,230,1070)),1,0,35⟩
/-- Rotation entry 3988 in the panel certificates modulo 73. -/
noncomputable def e73x3988 : Entry := ⟨((-350,595,850),(-850,350,-595),(595,850,-350)),1,0,69⟩
/-- Rotation entry 3989 in the panel certificates modulo 73. -/
noncomputable def e73x3989 : Entry := ⟨((960,495,180),(-288,180,1041),(-441,960,-288)),0,2,66⟩
/-- Rotation entry 3990 in the panel certificates modulo 73. -/
noncomputable def e73x3990 : Entry := ⟨((-770,370,685),(-190,845,-670),(755,590,530)),1,0,68⟩
/-- Rotation entry 3991 in the panel certificates modulo 73. -/
noncomputable def e73x3991 : Entry := ⟨((657,0,-876),(0,-1095,0),(876,0,657)),0,3,0⟩
/-- Rotation entry 3992 in the panel certificates modulo 73. -/
noncomputable def e73x3992 : Entry := ⟨((146,-1022,-365),(-730,-365,730),(803,-146,730)),4,1,0⟩
/-- Rotation entry 3993 in the panel certificates modulo 73. -/
noncomputable def e73x3993 : Entry := ⟨((-180,-1065,-180),(-15,-180,1080),(1080,-180,-15)),0,0,9⟩
/-- Rotation entry 3994 in the panel certificates modulo 73. -/
noncomputable def e73x3994 : Entry := ⟨((-180,-1080,-15),(-1065,180,-180),(-180,15,1080)),0,0,14⟩
/-- Rotation entry 3995 in the panel certificates modulo 73. -/
noncomputable def e73x3995 : Entry := ⟨((420,-360,-945),(-540,-945,120),(855,-420,540)),0,0,21⟩
/-- Rotation entry 3996 in the panel certificates modulo 73. -/
noncomputable def e73x3996 : Entry := ⟨((945,-360,420),(120,945,540),(540,420,-855)),0,0,35⟩
/-- Rotation entry 3997 in the panel certificates modulo 73. -/
noncomputable def e73x3997 : Entry := ⟨((120,-540,945),(540,855,420),(945,-420,-360)),0,0,38⟩
/-- Rotation entry 3998 in the panel certificates modulo 73. -/
noncomputable def e73x3998 : Entry := ⟨((-495,-720,660),(180,660,855),(960,-495,180)),0,0,44⟩
/-- Rotation entry 3999 in the panel certificates modulo 73. -/
noncomputable def e73x3999 : Entry := ⟨((660,-855,-180),(720,660,-495),(-495,-180,-960)),0,0,52⟩
/-- Rotation entry 4000 in the panel certificates modulo 73. -/
noncomputable def e73x4000 : Entry := ⟨((-180,-960,495),(-660,495,720),(855,180,660)),0,0,58⟩
/-- Rotation entry 4001 in the panel certificates modulo 73. -/
noncomputable def e73x4001 : Entry := ⟨((495,-720,-660),(180,-660,855),(960,495,180)),0,0,66⟩
/-- Rotation entry 4002 in the panel certificates modulo 73. -/
noncomputable def e73x4002 : Entry := ⟨((135,-1080,120),(-120,-135,-1080),(-1080,-120,135)),0,0,71⟩
/-- Rotation entry 4003 in the panel certificates modulo 73. -/
noncomputable def e73x4003 : Entry := ⟨((310,-755,730),(-1030,-70,365),(205,790,730)),1,0,4⟩
/-- Rotation entry 4004 in the panel certificates modulo 73. -/
noncomputable def e73x4004 : Entry := ⟨((1010,-205,-370),(-355,110,-1030),(230,1070,35)),1,0,32⟩
/-- Rotation entry 4005 in the panel certificates modulo 73. -/
noncomputable def e73x4005 : Entry := ⟨((250,-530,925),(-275,-950,-470),(-1030,125,350)),1,0,33⟩
/-- Rotation entry 4006 in the panel certificates modulo 73. -/
noncomputable def e73x4006 : Entry := ⟨((350,-925,470),(-125,-530,-950),(1030,250,-275)),1,0,54⟩
/-- Rotation entry 4007 in the panel certificates modulo 73. -/
noncomputable def e73x4007 : Entry := ⟨((845,-190,-670),(-590,-755,-530),(370,-770,685)),1,0,70⟩
/-- Rotation entry 4008 in the panel certificates modulo 73. -/
noncomputable def e73x4008 : Entry := ⟨((1030,365,-70),(205,-730,-790),(310,-730,755)),4,0,2⟩
/-- Rotation entry 4009 in the panel certificates modulo 73. -/
noncomputable def e73x4009 : Entry := ⟨((70,-1030,365),(-790,205,730),(755,310,730)),4,0,4⟩
/-- Rotation entry 4010 in the panel certificates modulo 73. -/
noncomputable def e73x4010 : Entry := ⟨((790,-70,755),(730,365,-730),(-205,1030,310)),4,0,32⟩
/-- Rotation entry 4011 in the panel certificates modulo 73. -/
noncomputable def e73x4011 : Entry := ⟨((470,595,790),(-530,890,-355),(835,230,-670)),4,0,33⟩
/-- Rotation entry 4012 in the panel certificates modulo 73. -/
noncomputable def e73x4012 : Entry := ⟨((365,730,730),(70,755,-790),(1030,-310,-205)),4,0,41⟩
/-- Rotation entry 4013 in the panel certificates modulo 73. -/
noncomputable def e73x4013 : Entry := ⟨((205,110,1070),(-370,1030,-35),(1010,355,-230)),4,0,43⟩
/-- Rotation entry 4014 in the panel certificates modulo 73. -/
noncomputable def e73x4014 : Entry := ⟨((590,-845,370),(755,190,-770),(530,670,685)),4,0,47⟩
/-- Rotation entry 4015 in the panel certificates modulo 73. -/
noncomputable def e73x4015 : Entry := ⟨((685,-670,530),(-770,-190,755),(370,845,590)),4,0,48⟩
/-- Rotation entry 4016 in the panel certificates modulo 73. -/
noncomputable def e73x4016 : Entry := ⟨((755,-770,190),(-530,-685,-670),(590,370,-845)),4,0,54⟩
/-- Rotation entry 4017 in the panel certificates modulo 73. -/
noncomputable def e73x4017 : Entry := ⟨((35,370,1030),(1070,205,-110),(230,-1010,355)),4,0,57⟩
/-- Rotation entry 4018 in the panel certificates modulo 73. -/
noncomputable def e73x4018 : Entry := ⟨((595,-850,350),(850,350,-595),(-350,-595,-850)),4,0,68⟩
/-- Rotation entry 4019 in the panel certificates modulo 73. -/
noncomputable def e73x4019 : Entry := ⟨((755,-590,-530),(-190,-845,670),(770,370,685)),4,0,69⟩
/-- Rotation entry 4020 in the panel certificates modulo 73. -/
noncomputable def e73x4020 : Entry := ⟨((825,0,720),(-576,657,660),(432,876,-495)),0,1,2⟩
/-- Rotation entry 4021 in the panel certificates modulo 73. -/
noncomputable def e73x4021 : Entry := ⟨((855,540,-420),(-684,663,-540),(-12,684,855)),0,1,41⟩
/-- Rotation entry 4022 in the panel certificates modulo 73. -/
noncomputable def e73x4022 : Entry := ⟨((660,855,-180),(36,-252,-1065),(873,-636,180)),0,1,47⟩
/-- Rotation entry 4023 in the panel certificates modulo 73. -/
noncomputable def e73x4023 : Entry := ⟨((1080,-135,120),(177,936,-540),(36,-552,-945)),0,1,68⟩
/-- Rotation entry 4024 in the panel certificates modulo 73. -/
noncomputable def e73x4024 : Entry := ⟨((135,-120,1080),(792,756,-15),(744,-783,-180)),0,1,69⟩
/-- Rotation entry 4025 in the panel certificates modulo 73. -/
noncomputable def e73x4025 : Entry := ⟨((1092,0,81),(81,0,-1092),(0,1095,0)),0,2,2⟩
/-- Rotation entry 4026 in the panel certificates modulo 73. -/
noncomputable def e73x4026 : Entry := ⟨((-177,-1080,-36),(936,-135,-552),(540,-120,945)),0,2,41⟩
/-- Rotation entry 4027 in the panel certificates modulo 73. -/
noncomputable def e73x4027 : Entry := ⟨((495,-180,960),(-972,15,504),(-96,-1080,-153)),0,2,47⟩
/-- Rotation entry 4028 in the panel certificates modulo 73. -/
noncomputable def e73x4028 : Entry := ⟨((720,0,-825),(660,657,576),(495,-876,432)),0,5,2⟩
/-- Rotation entry 4029 in the panel certificates modulo 73. -/
noncomputable def e73x4029 : Entry := ⟨((420,-945,-360),(360,504,-903),(945,228,504)),0,5,41⟩
/-- Rotation entry 4030 in the panel certificates modulo 73. -/
noncomputable def e73x4030 : Entry := ⟨((495,-180,960),(-960,-288,441),(-180,1041,288)),0,5,47⟩
/-- Rotation entry 4031 in the panel certificates modulo 73. -/
noncomputable def e73x4031 : Entry := ⟨((1080,-135,120),(180,744,-783),(15,792,756)),0,5,68⟩
/-- Rotation entry 4032 in the panel certificates modulo 73. -/
noncomputable def e73x4032 : Entry := ⟨((1080,135,-120),(-15,792,756),(180,-744,783)),0,5,69⟩
/-- Rotation entry 4033 in the panel certificates modulo 73. -/
noncomputable def e73x4033 : Entry := ⟨((-365,730,730),(146,803,-730),(1022,146,365)),1,1,0⟩
/-- Rotation entry 4034 in the panel certificates modulo 73. -/
noncomputable def e73x4034 : Entry := ⟨((-730,-365,730),(146,-1022,-365),(803,-146,730)),4,1,0⟩
/-- Rotation entry 4035 in the panel certificates modulo 73. -/
noncomputable def e73x4035 : Entry := ⟨((0,0,1095),(-720,-825,0),(-825,720,0)),0,0,4⟩
/-- Rotation entry 4036 in the panel certificates modulo 73. -/
noncomputable def e73x4036 : Entry := ⟨((-230,-890,595),(-670,-355,-790),(835,-530,-470)),1,0,8⟩
/-- Rotation entry 4037 in the panel certificates modulo 73. -/
noncomputable def e73x4037 : Entry := ⟨((-650,-595,650),(-250,-650,-845),(845,-650,250)),4,0,8⟩
/-- Rotation entry 4038 in the panel certificates modulo 73. -/
noncomputable def e73x4038 : Entry := ⟨((495,960,180),(180,-288,1041),(960,-441,-288)),0,5,43⟩
/-- Rotation entry 4039 in the panel certificates modulo 73. -/
noncomputable def e73x4039 : Entry := ⟨((365,-730,-730),(146,-730,803),(1022,365,146)),1,2,0⟩
/-- Rotation entry 4040 in the panel certificates modulo 73. -/
noncomputable def e73x4040 : Entry := ⟨((230,-835,-670),(890,530,-355),(595,-470,790)),1,0,25⟩
/-- Rotation entry 4041 in the panel certificates modulo 73. -/
noncomputable def e73x4041 : Entry := ⟨((-310,205,1030),(-755,-790,-70),(730,-730,365)),4,0,25⟩
/-- Rotation entry 4042 in the panel certificates modulo 73. -/
noncomputable def e73x4042 : Entry := ⟨((-252,-636,855),(36,873,660),(1065,-180,180)),0,1,14⟩
/-- Rotation entry 4043 in the panel certificates modulo 73. -/
noncomputable def e73x4043 : Entry := ⟨((960,-153,-504),(-495,96,-972),(-180,-1080,-15)),0,5,14⟩
/-- Rotation entry 4044 in the panel certificates modulo 73. -/
noncomputable def e73x4044 : Entry := ⟨((120,-783,756),(-1080,-180,-15),(-135,744,792)),0,5,8⟩
/-- Rotation entry 4045 in the panel certificates modulo 73. -/
noncomputable def e73x4045 : Entry := ⟨((-120,-945,540),(-432,540,849),(999,120,432)),0,2,25⟩
/-- Rotation entry 4046 in the panel certificates modulo 73. -/
noncomputable def e73x4046 : Entry := ⟨((950,-275,-470),(125,1030,-350),(530,250,925)),4,0,35⟩
/-- Rotation entry 4047 in the panel certificates modulo 73. -/
noncomputable def e73x4047 : Entry := ⟨((230,-1010,355),(1070,205,-110),(35,370,1030)),4,0,57⟩
/-- Rotation entry 4048 in the panel certificates modulo 73. -/
noncomputable def e73x4048 : Entry := ⟨((660,657,576),(720,0,-825),(-495,876,-432)),0,5,2⟩
/-- Rotation entry 4049 in the panel certificates modulo 73. -/
noncomputable def e73x4049 : Entry := ⟨((1080,-36,177),(-135,552,936),(120,945,-540)),0,5,25⟩
/-- Rotation entry 4050 in the panel certificates modulo 73. -/
noncomputable def e73x4050 : Entry := ⟨((180,-873,636),(-1065,-36,252),(-180,-660,-855)),0,5,44⟩
/-- Rotation entry 4051 in the panel certificates modulo 73. -/
noncomputable def e73x4051 : Entry := ⟨((945,-552,-36),(-120,-135,-1080),(540,936,-177)),0,5,71⟩
/-- Rotation entry 4052 in the panel certificates modulo 73. -/
noncomputable def e73x4052 : Entry := ⟨((1030,110,-355),(-35,1070,230),(-370,205,-1010)),4,0,24⟩
/-- Rotation entry 4053 in the panel certificates modulo 73. -/
noncomputable def e73x4053 : Entry := ⟨((720,0,-825),(-660,-657,-576),(495,-876,432)),0,5,2⟩
/-- Rotation entry 4054 in the panel certificates modulo 73. -/
noncomputable def e73x4054 : Entry := ⟨((-420,-1008,81),(-360,231,1008),(945,-360,420)),0,5,35⟩
/-- Rotation entry 4055 in the panel certificates modulo 73. -/
noncomputable def e73x4055 : Entry := ⟨((855,-660,-180),(540,828,-471),(420,279,972)),0,5,57⟩
/-- Rotation entry 4056 in the panel certificates modulo 73. -/
noncomputable def e73x4056 : Entry := ⟨((317,-670,806),(-1030,-355,110),(194,-790,-733)),1,2,35⟩
/-- Rotation entry 4057 in the panel certificates modulo 73. -/
noncomputable def e73x4057 : Entry := ⟨((850,350,-595),(595,-850,350),(350,595,850)),4,0,68⟩
/-- Rotation entry 4058 in the panel certificates modulo 73. -/
noncomputable def e73x4058 : Entry := ⟨((250,-422,979),(-275,946,478),(-1030,-355,110)),1,5,35⟩
/-- Rotation entry 4059 in the panel certificates modulo 73. -/
noncomputable def e73x4059 : Entry := ⟨((135,-936,552),(120,-540,-945),(1080,177,36)),0,5,24⟩
/-- Rotation entry 4060 in the panel certificates modulo 73. -/
noncomputable def e73x4060 : Entry := ⟨((355,670,790),(394,685,-758),(-958,530,-19)),1,2,14⟩
/-- Rotation entry 4061 in the panel certificates modulo 73. -/
noncomputable def e73x4061 : Entry := ⟨((205,-922,554),(-370,-590,-845),(1010,-29,-422)),4,5,66⟩
/-- Rotation entry 4062 in the panel certificates modulo 73. -/
noncomputable def e73x4062 : Entry := ⟨((0,0,1095),(1095,0,0),(0,-1095,0)),0,0,0⟩
/-- Rotation entry 4063 in the panel certificates modulo 73. -/
noncomputable def e73x4063 : Entry := ⟨((-180,-15,1080),(-180,1080,-15),(1065,180,180)),0,0,16⟩
/-- Rotation entry 4064 in the panel certificates modulo 73. -/
noncomputable def e73x4064 : Entry := ⟨((120,-540,-945),(-540,-855,420),(945,-420,360)),0,0,24⟩
/-- Rotation entry 4065 in the panel certificates modulo 73. -/
noncomputable def e73x4065 : Entry := ⟨((360,-945,420),(-945,-120,540),(420,540,855)),0,0,36⟩
/-- Rotation entry 4066 in the panel certificates modulo 73. -/
noncomputable def e73x4066 : Entry := ⟨((855,540,-420),(-420,945,360),(-540,120,-945)),0,0,41⟩
/-- Rotation entry 4067 in the panel certificates modulo 73. -/
noncomputable def e73x4067 : Entry := ⟨((250,-530,925),(-1030,125,350),(-275,-950,-470)),1,0,33⟩
/-- Rotation entry 4068 in the panel certificates modulo 73. -/
noncomputable def e73x4068 : Entry := ⟨((1030,355,-110),(35,230,1070),(-370,1010,-205)),1,0,35⟩
/-- Rotation entry 4069 in the panel certificates modulo 73. -/
noncomputable def e73x4069 : Entry := ⟨((730,-730,365),(310,-205,-1030),(-755,-790,-70)),4,0,25⟩
/-- Rotation entry 4070 in the panel certificates modulo 73. -/
noncomputable def e73x4070 : Entry := ⟨((835,230,-670),(-470,-595,-790),(-530,890,-355)),4,0,33⟩
/-- Rotation entry 4071 in the panel certificates modulo 73. -/
noncomputable def e73x4071 : Entry := ⟨((1070,205,-110),(35,370,1030),(-230,1010,-355)),4,0,57⟩
/-- Rotation entry 4072 in the panel certificates modulo 73. -/
noncomputable def e73x4072 : Entry := ⟨((744,180,-783),(-792,-15,-756),(-135,1080,120)),0,2,70⟩
/-- Rotation entry 4073 in the panel certificates modulo 73. -/
noncomputable def e73x4073 : Entry := ⟨((1080,-36,177),(-135,552,936),(-120,-945,540)),0,5,25⟩
/-- Rotation entry 4074 in the panel certificates modulo 73. -/
noncomputable def e73x4074 : Entry := ⟨((540,-849,-432),(-120,432,-999),(-945,-540,-120)),0,5,32⟩
/-- Rotation entry 4075 in the panel certificates modulo 73. -/
noncomputable def e73x4075 : Entry := ⟨((194,-275,1042),(-1058,-250,131),(-205,1030,310)),4,2,32⟩
/-- Rotation entry 4076 in the panel certificates modulo 73. -/
noncomputable def e73x4076 : Entry := ⟨((250,-1030,275),(-422,-355,-946),(979,110,-478)),4,2,44⟩
/-- Rotation entry 4077 in the panel certificates modulo 73. -/
noncomputable def e73x4077 : Entry := ⟨((637,890,-34),(-850,595,-350),(-266,230,1037)),4,2,71⟩
/-- Rotation entry 4078 in the panel certificates modulo 73. -/
noncomputable def e73x4078 : Entry := ⟨((1080,-180,-15),(135,744,792),(120,783,-756)),0,5,9⟩
/-- Rotation entry 4079 in the panel certificates modulo 73. -/
noncomputable def e73x4079 : Entry := ⟨((637,-850,266),(-890,-595,230),(34,350,1037)),4,2,14⟩
/-- Rotation entry 4080 in the panel certificates modulo 73. -/
noncomputable def e73x4080 : Entry := ⟨((-470,-950,-275),(-350,-125,1030),(925,-530,250)),1,0,41⟩
/-- Rotation entry 4081 in the panel certificates modulo 73. -/
noncomputable def e73x4081 : Entry := ⟨((-495,-960,-180),(96,153,-1080),(972,-504,15)),0,1,43⟩
/-- Rotation entry 4082 in the panel certificates modulo 73. -/
noncomputable def e73x4082 : Entry := ⟨((135,-1080,-120),(120,135,-1080),(-1080,-120,-135)),0,0,70⟩
/-- Rotation entry 4083 in the panel certificates modulo 73. -/
noncomputable def e73x4083 : Entry := ⟨((-730,-365,-730),(365,730,-730),(-730,730,365)),3,0,0⟩
/-- Rotation entry 4084 in the panel certificates modulo 73. -/
noncomputable def e73x4084 : Entry := ⟨((365,730,730),(730,-730,365),(-730,-365,730)),4,0,0⟩
/-- Rotation entry 4085 in the panel certificates modulo 73. -/
noncomputable def e73x4085 : Entry := ⟨((-1095,0,0),(0,-657,876),(0,-876,-657)),0,6,0⟩
/-- Rotation entry 4086 in the panel certificates modulo 73. -/
noncomputable def e73x4086 : Entry := ⟨((-803,-146,730),(730,-365,730),(-146,-1022,-365)),1,4,0⟩
/-- Rotation entry 4087 in the panel certificates modulo 73. -/
noncomputable def e73x4087 : Entry := ⟨((365,1022,146),(-730,146,803),(-730,365,-730)),1,5,0⟩
/-- Rotation entry 4088 in the panel certificates modulo 73. -/
noncomputable def e73x4088 : Entry := ⟨((0,1095,0),(825,0,-720),(-720,0,-825)),0,0,3⟩
/-- Rotation entry 4089 in the panel certificates modulo 73. -/
noncomputable def e73x4089 : Entry := ⟨((-15,1080,-180),(-180,-180,-1065),(1080,-15,-180)),0,0,6⟩
/-- Rotation entry 4090 in the panel certificates modulo 73. -/
noncomputable def e73x4090 : Entry := ⟨((-180,1065,-180),(1080,180,-15),(-15,180,1080)),0,0,7⟩
/-- Rotation entry 4091 in the panel certificates modulo 73. -/
noncomputable def e73x4091 : Entry := ⟨((-1080,-180,-15),(180,-1065,-180),(15,-180,1080)),0,0,8⟩
/-- Rotation entry 4092 in the panel certificates modulo 73. -/
noncomputable def e73x4092 : Entry := ⟨((15,1080,180),(-180,180,-1065),(-1080,-15,180)),0,0,12⟩
/-- Rotation entry 4093 in the panel certificates modulo 73. -/
noncomputable def e73x4093 : Entry := ⟨((-1065,180,180),(180,-15,1080),(-180,-1080,15)),0,0,13⟩
/-- Rotation entry 4094 in the panel certificates modulo 73. -/
noncomputable def e73x4094 : Entry := ⟨((-1065,180,-180),(-180,-1080,-15),(180,-15,-1080)),0,0,14⟩
/-- Rotation entry 4095 in the panel certificates modulo 73. -/
noncomputable def e73x4095 : Entry := ⟨((0,825,-720),(1095,0,0),(0,720,825)),0,0,18⟩
/-- Rotation entry 4096 in the panel certificates modulo 73. -/
noncomputable def e73x4096 : Entry := ⟨((-945,120,540),(420,-540,855),(-360,-945,-420)),0,0,27⟩
/-- Rotation entry 4097 in the panel certificates modulo 73. -/
noncomputable def e73x4097 : Entry := ⟨((-120,945,-540),(945,360,420),(-540,420,855)),0,0,28⟩
/-- Rotation entry 4098 in the panel certificates modulo 73. -/
noncomputable def e73x4098 : Entry := ⟨((-945,-420,360),(540,-855,420),(-120,-540,-945)),0,0,29⟩
/-- Rotation entry 4099 in the panel certificates modulo 73. -/
noncomputable def e73x4099 : Entry := ⟨((-540,855,420),(-120,-540,945),(-945,-420,-360)),0,0,31⟩
/-- Rotation entry 4100 in the panel certificates modulo 73. -/
noncomputable def e73x4100 : Entry := ⟨((-945,-360,420),(540,-420,855),(120,-945,-540)),0,0,34⟩
/-- Rotation entry 4101 in the panel certificates modulo 73. -/
noncomputable def e73x4101 : Entry := ⟨((-945,-120,540),(360,-945,420),(-420,-540,-855)),0,0,36⟩
/-- Rotation entry 4102 in the panel certificates modulo 73. -/
noncomputable def e73x4102 : Entry := ⟨((540,855,420),(120,-540,945),(-945,420,360)),0,0,38⟩
/-- Rotation entry 4103 in the panel certificates modulo 73. -/
noncomputable def e73x4103 : Entry := ⟨((495,960,180),(-660,180,855),(-720,495,-660)),0,0,43⟩
/-- Rotation entry 4104 in the panel certificates modulo 73. -/
noncomputable def e73x4104 : Entry := ⟨((-180,855,-660),(495,660,720),(-960,180,495)),0,0,45⟩
/-- Rotation entry 4105 in the panel certificates modulo 73. -/
noncomputable def e73x4105 : Entry := ⟨((-660,-855,180),(-495,180,-960),(-720,660,495)),0,0,47⟩
/-- Rotation entry 4106 in the panel certificates modulo 73. -/
noncomputable def e73x4106 : Entry := ⟨((-960,-180,-495),(180,855,-660),(-495,660,720)),0,0,48⟩
/-- Rotation entry 4107 in the panel certificates modulo 73. -/
noncomputable def e73x4107 : Entry := ⟨((-495,960,180),(660,180,855),(-720,-495,660)),0,0,50⟩
/-- Rotation entry 4108 in the panel certificates modulo 73. -/
noncomputable def e73x4108 : Entry := ⟨((-495,960,-180),(720,495,660),(-660,-180,855)),0,0,51⟩
/-- Rotation entry 4109 in the panel certificates modulo 73. -/
noncomputable def e73x4109 : Entry := ⟨((-660,495,720),(-180,-960,495),(-855,-180,-660)),0,0,58⟩
/-- Rotation entry 4110 in the panel certificates modulo 73. -/
noncomputable def e73x4110 : Entry := ⟨((-660,720,495),(855,660,180),(180,-495,960)),0,0,60⟩
/-- Rotation entry 4111 in the panel certificates modulo 73. -/
noncomputable def e73x4111 : Entry := ⟨((-180,855,660),(-495,-660,720),(-960,180,-495)),0,0,64⟩
/-- Rotation entry 4112 in the panel certificates modulo 73. -/
noncomputable def e73x4112 : Entry := ⟨((180,855,660),(-960,-180,495),(-495,660,-720)),0,0,65⟩
/-- Rotation entry 4113 in the panel certificates modulo 73. -/
noncomputable def e73x4113 : Entry := ⟨((-135,120,1080),(120,-1080,135),(-1080,-135,-120)),0,0,73⟩
/-- Rotation entry 4114 in the panel certificates modulo 73. -/
noncomputable def e73x4114 : Entry := ⟨((-790,-355,-670),(470,530,-835),(-595,890,230)),1,0,10⟩
/-- Rotation entry 4115 in the panel certificates modulo 73. -/
noncomputable def e73x4115 : Entry := ⟨((-835,470,530),(230,-595,890),(-670,-790,-355)),1,0,11⟩
/-- Rotation entry 4116 in the panel certificates modulo 73. -/
noncomputable def e73x4116 : Entry := ⟨((-950,-470,-275),(-125,-350,1030),(-530,925,250)),1,0,24⟩
/-- Rotation entry 4117 in the panel certificates modulo 73. -/
noncomputable def e73x4117 : Entry := ⟨((-730,365,-730),(205,1030,310),(-790,-70,755)),1,0,37⟩
/-- Rotation entry 4118 in the panel certificates modulo 73. -/
noncomputable def e73x4118 : Entry := ⟨((-205,1010,-370),(110,-355,-1030),(1070,230,35)),1,0,39⟩
/-- Rotation entry 4119 in the panel certificates modulo 73. -/
noncomputable def e73x4119 : Entry := ⟨((-755,190,-770),(530,-670,-685),(-590,-845,370)),1,0,46⟩
/-- Rotation entry 4120 in the panel certificates modulo 73. -/
noncomputable def e73x4120 : Entry := ⟨((-205,1070,110),(-370,35,-1030),(1010,230,-355)),1,0,53⟩
/-- Rotation entry 4121 in the panel certificates modulo 73. -/
noncomputable def e73x4121 : Entry := ⟨((125,530,950),(-1030,-250,275),(-350,925,-470)),1,0,54⟩
/-- Rotation entry 4122 in the panel certificates modulo 73. -/
noncomputable def e73x4122 : Entry := ⟨((-605,910,70),(70,130,-1085),(910,595,130)),1,0,61⟩
/-- Rotation entry 4123 in the panel certificates modulo 73. -/
noncomputable def e73x4123 : Entry := ⟨((-275,1030,250),(-470,-350,925),(-950,-125,-530)),1,0,62⟩
/-- Rotation entry 4124 in the panel certificates modulo 73. -/
noncomputable def e73x4124 : Entry := ⟨((-770,-755,190),(370,-590,-845),(-685,530,-670)),1,0,63⟩
/-- Rotation entry 4125 in the panel certificates modulo 73. -/
noncomputable def e73x4125 : Entry := ⟨((0,720,-825),(657,660,576),(-876,495,432)),0,2,17⟩
/-- Rotation entry 4126 in the panel certificates modulo 73. -/
noncomputable def e73x4126 : Entry := ⟨((-540,945,-120),(432,120,-999),(-849,-540,-432)),0,2,20⟩
/-- Rotation entry 4127 in the panel certificates modulo 73. -/
noncomputable def e73x4127 : Entry := ⟨((-855,180,660),(-252,-1065,-36),(-636,180,-873)),0,2,59⟩
/-- Rotation entry 4128 in the panel certificates modulo 73. -/
noncomputable def e73x4128 : Entry := ⟨((-135,1080,120),(744,180,-783),(792,15,756)),0,2,70⟩
/-- Rotation entry 4129 in the panel certificates modulo 73. -/
noncomputable def e73x4129 : Entry := ⟨((135,1080,-120),(792,-15,756),(-744,180,783)),0,2,74⟩
/-- Rotation entry 4130 in the panel certificates modulo 73. -/
noncomputable def e73x4130 : Entry := ⟨((-1037,-230,-266),(350,-595,-850),(-34,890,-637)),1,2,69⟩
/-- Rotation entry 4131 in the panel certificates modulo 73. -/
noncomputable def e73x4131 : Entry := ⟨((0,0,-1095),(876,657,0),(-657,876,0)),0,4,0⟩
/-- Rotation entry 4132 in the panel certificates modulo 73. -/
noncomputable def e73x4132 : Entry := ⟨((-365,1022,146),(730,365,-730),(730,146,803)),4,5,0⟩
/-- Rotation entry 4133 in the panel certificates modulo 73. -/
noncomputable def e73x4133 : Entry := ⟨((-1065,-180,180),(180,15,1080),(180,-1080,-15)),0,0,15⟩
/-- Rotation entry 4134 in the panel certificates modulo 73. -/
noncomputable def e73x4134 : Entry := ⟨((-540,-855,420),(120,-540,-945),(-945,420,-360)),0,0,24⟩
/-- Rotation entry 4135 in the panel certificates modulo 73. -/
noncomputable def e73x4135 : Entry := ⟨((120,945,540),(945,-360,420),(-540,-420,855)),0,0,35⟩
/-- Rotation entry 4136 in the panel certificates modulo 73. -/
noncomputable def e73x4136 : Entry := ⟨((-945,540,120),(420,855,-540),(360,420,945)),0,0,37⟩
/-- Rotation entry 4137 in the panel certificates modulo 73. -/
noncomputable def e73x4137 : Entry := ⟨((-960,495,180),(495,720,660),(-180,-660,855)),0,0,63⟩
/-- Rotation entry 4138 in the panel certificates modulo 73. -/
noncomputable def e73x4138 : Entry := ⟨((-845,250,-650),(650,650,-595),(-250,845,650)),1,0,6⟩
/-- Rotation entry 4139 in the panel certificates modulo 73. -/
noncomputable def e73x4139 : Entry := ⟨((-730,-790,-205),(730,-755,310),(-365,70,1030)),1,0,17⟩
/-- Rotation entry 4140 in the panel certificates modulo 73. -/
noncomputable def e73x4140 : Entry := ⟨((-670,-835,230),(-355,530,890),(-790,470,-595)),1,0,42⟩
/-- Rotation entry 4141 in the panel certificates modulo 73. -/
noncomputable def e73x4141 : Entry := ⟨((-370,35,-1030),(-205,1070,110),(-1010,-230,355)),1,0,53⟩
/-- Rotation entry 4142 in the panel certificates modulo 73. -/
noncomputable def e73x4142 : Entry := ⟨((-1030,-250,275),(125,530,950),(350,-925,470)),1,0,54⟩
/-- Rotation entry 4143 in the panel certificates modulo 73. -/
noncomputable def e73x4143 : Entry := ⟨((-595,-130,-910),(-910,-70,605),(-130,1085,-70)),1,0,66⟩
/-- Rotation entry 4144 in the panel certificates modulo 73. -/
noncomputable def e73x4144 : Entry := ⟨((-755,-530,-590),(770,-685,-370),(190,670,-845)),1,0,71⟩
/-- Rotation entry 4145 in the panel certificates modulo 73. -/
noncomputable def e73x4145 : Entry := ⟨((-770,-115,770),(605,-770,490),(490,770,605)),4,0,10⟩
/-- Rotation entry 4146 in the panel certificates modulo 73. -/
noncomputable def e73x4146 : Entry := ⟨((-730,790,205),(365,70,1030),(-730,-755,310)),4,0,17⟩
/-- Rotation entry 4147 in the panel certificates modulo 73. -/
noncomputable def e73x4147 : Entry := ⟨((-925,250,-530),(470,-275,-950),(350,1030,-125)),4,0,20⟩
/-- Rotation entry 4148 in the panel certificates modulo 73. -/
noncomputable def e73x4148 : Entry := ⟨((205,1010,-370),(1070,-230,-35),(110,355,1030)),4,0,42⟩
/-- Rotation entry 4149 in the panel certificates modulo 73. -/
noncomputable def e73x4149 : Entry := ⟨((-370,1030,-35),(205,110,1070),(-1010,-355,230)),4,0,43⟩
/-- Rotation entry 4150 in the panel certificates modulo 73. -/
noncomputable def e73x4150 : Entry := ⟨((-350,470,-925),(125,-950,-530),(-1030,-275,250)),4,0,46⟩
/-- Rotation entry 4151 in the panel certificates modulo 73. -/
noncomputable def e73x4151 : Entry := ⟨((-1085,-70,-130),(70,605,-910),(130,-910,-595)),4,0,53⟩
/-- Rotation entry 4152 in the panel certificates modulo 73. -/
noncomputable def e73x4152 : Entry := ⟨((-590,-370,845),(-530,-685,-670),(-755,770,-190)),4,0,54⟩
/-- Rotation entry 4153 in the panel certificates modulo 73. -/
noncomputable def e73x4153 : Entry := ⟨((-1070,110,-205),(-35,-1030,-370),(-230,-355,1010)),4,0,59⟩
/-- Rotation entry 4154 in the panel certificates modulo 73. -/
noncomputable def e73x4154 : Entry := ⟨((-605,-70,-910),(-70,-1085,130),(-910,130,595)),4,0,62⟩
/-- Rotation entry 4155 in the panel certificates modulo 73. -/
noncomputable def e73x4155 : Entry := ⟨((-770,755,-190),(685,530,-670),(370,590,845)),4,0,66⟩
/-- Rotation entry 4156 in the panel certificates modulo 73. -/
noncomputable def e73x4156 : Entry := ⟨((-530,590,755),(670,845,-190),(685,-370,770)),4,0,70⟩
/-- Rotation entry 4157 in the panel certificates modulo 73. -/
noncomputable def e73x4157 : Entry := ⟨((350,850,595),(-595,-350,850),(-850,595,-350)),4,0,71⟩
/-- Rotation entry 4158 in the panel certificates modulo 73. -/
noncomputable def e73x4158 : Entry := ⟨((-873,660,36),(636,855,-252),(-180,-180,-1065)),0,2,6⟩
/-- Rotation entry 4159 in the panel certificates modulo 73. -/
noncomputable def e73x4159 : Entry := ⟨((-756,-120,-783),(-15,-1080,180),(-792,135,744)),0,2,11⟩
/-- Rotation entry 4160 in the panel certificates modulo 73. -/
noncomputable def e73x4160 : Entry := ⟨((-720,495,-660),(-792,-660,369),(231,-720,-792)),0,2,43⟩
/-- Rotation entry 4161 in the panel certificates modulo 73. -/
noncomputable def e73x4161 : Entry := ⟨((-855,-180,660),(252,-1065,36),(636,180,873)),0,2,61⟩
/-- Rotation entry 4162 in the panel certificates modulo 73. -/
noncomputable def e73x4162 : Entry := ⟨((-552,-945,-36),(135,-120,1080),(-936,540,177)),0,2,69⟩
/-- Rotation entry 4163 in the panel certificates modulo 73. -/
noncomputable def e73x4163 : Entry := ⟨((-180,972,471),(855,420,-540),(660,-279,828)),0,5,20⟩
/-- Rotation entry 4164 in the panel certificates modulo 73. -/
noncomputable def e73x4164 : Entry := ⟨((-180,960,-495),(-15,-504,-972),(-1080,-153,96)),0,5,59⟩
/-- Rotation entry 4165 in the panel certificates modulo 73. -/
noncomputable def e73x4165 : Entry := ⟨((-120,135,1080),(-945,-552,-36),(-540,936,-177)),0,5,74⟩
/-- Rotation entry 4166 in the panel certificates modulo 73. -/
noncomputable def e73x4166 : Entry := ⟨((-730,365,-730),(-730,-730,365),(365,-730,-730)),1,0,0⟩
/-- Rotation entry 4167 in the panel certificates modulo 73. -/
noncomputable def e73x4167 : Entry := ⟨((-146,803,-730),(1022,-146,-365),(365,730,730)),4,4,0⟩
/-- Rotation entry 4168 in the panel certificates modulo 73. -/
noncomputable def e73x4168 : Entry := ⟨((-876,657,0),(657,876,0),(0,0,1095)),0,1,0⟩
/-- Rotation entry 4169 in the panel certificates modulo 73. -/
noncomputable def e73x4169 : Entry := ⟨((-720,0,-825),(825,0,-720),(0,1095,0)),0,0,3⟩
/-- Rotation entry 4170 in the panel certificates modulo 73. -/
noncomputable def e73x4170 : Entry := ⟨((-720,-825,0),(0,0,1095),(825,-720,0)),0,0,4⟩
/-- Rotation entry 4171 in the panel certificates modulo 73. -/
noncomputable def e73x4171 : Entry := ⟨((-180,-180,-1065),(-15,1080,-180),(-1080,15,180)),0,0,6⟩
/-- Rotation entry 4172 in the panel certificates modulo 73. -/
noncomputable def e73x4172 : Entry := ⟨((-15,-1080,-180),(1080,15,-180),(-180,180,-1065)),0,0,12⟩
/-- Rotation entry 4173 in the panel certificates modulo 73. -/
noncomputable def e73x4173 : Entry := ⟨((0,-825,-720),(1095,0,0),(0,720,-825)),0,0,17⟩
/-- Rotation entry 4174 in the panel certificates modulo 73. -/
noncomputable def e73x4174 : Entry := ⟨((-420,-540,855),(360,-945,-420),(-945,-120,-540)),0,0,26⟩
/-- Rotation entry 4175 in the panel certificates modulo 73. -/
noncomputable def e73x4175 : Entry := ⟨((-660,-855,-180),(720,-660,495),(495,-180,-960)),0,0,53⟩
/-- Rotation entry 4176 in the panel certificates modulo 73. -/
noncomputable def e73x4176 : Entry := ⟨((180,-960,495),(855,-180,-660),(-660,-495,-720)),0,0,59⟩
/-- Rotation entry 4177 in the panel certificates modulo 73. -/
noncomputable def e73x4177 : Entry := ⟨((-135,-1080,120),(1080,-120,135),(120,-135,-1080)),0,0,74⟩
/-- Rotation entry 4178 in the panel certificates modulo 73. -/
noncomputable def e73x4178 : Entry := ⟨((-605,490,-770),(770,770,-115),(490,-605,-770)),1,0,5⟩
/-- Rotation entry 4179 in the panel certificates modulo 73. -/
noncomputable def e73x4179 : Entry := ⟨((-355,-670,-790),(890,230,-595),(530,-835,470)),1,0,14⟩
/-- Rotation entry 4180 in the panel certificates modulo 73. -/
noncomputable def e73x4180 : Entry := ⟨((-730,-205,-790),(730,310,-755),(365,-1030,-70)),1,0,18⟩
/-- Rotation entry 4181 in the panel certificates modulo 73. -/
noncomputable def e73x4181 : Entry := ⟨((-835,-670,230),(530,-355,890),(470,-790,-595)),1,0,23⟩
/-- Rotation entry 4182 in the panel certificates modulo 73. -/
noncomputable def e73x4182 : Entry := ⟨((-1030,350,125),(275,470,950),(-250,-925,530)),1,0,30⟩
/-- Rotation entry 4183 in the panel certificates modulo 73. -/
noncomputable def e73x4183 : Entry := ⟨((230,-670,-835),(-595,-790,470),(-890,355,-530)),1,0,38⟩
/-- Rotation entry 4184 in the panel certificates modulo 73. -/
noncomputable def e73x4184 : Entry := ⟨((-70,755,-790),(365,-730,-730),(-1030,-310,-205)),1,0,40⟩
/-- Rotation entry 4185 in the panel certificates modulo 73. -/
noncomputable def e73x4185 : Entry := ⟨((35,-370,-1030),(1070,-205,110),(-230,-1010,355)),1,0,60⟩
/-- Rotation entry 4186 in the panel certificates modulo 73. -/
noncomputable def e73x4186 : Entry := ⟨((-530,-755,-590),(685,-770,370),(670,190,-845)),1,0,72⟩
/-- Rotation entry 4187 in the panel certificates modulo 73. -/
noncomputable def e73x4187 : Entry := ⟨((-845,250,650),(250,-845,650),(-650,-650,-595)),2,0,5⟩
/-- Rotation entry 4188 in the panel certificates modulo 73. -/
noncomputable def e73x4188 : Entry := ⟨((-730,-790,205),(-730,755,310),(365,-70,1030)),2,0,18⟩
/-- Rotation entry 4189 in the panel certificates modulo 73. -/
noncomputable def e73x4189 : Entry := ⟨((-355,530,-890),(-790,470,595),(-670,-835,-230)),2,0,20⟩
/-- Rotation entry 4190 in the panel certificates modulo 73. -/
noncomputable def e73x4190 : Entry := ⟨((-125,-350,-1030),(-530,925,-250),(-950,-470,275)),2,0,38⟩
/-- Rotation entry 4191 in the panel certificates modulo 73. -/
noncomputable def e73x4191 : Entry := ⟨((-1030,-205,310),(365,-730,730),(-70,-790,-755)),2,0,42⟩
/-- Rotation entry 4192 in the panel certificates modulo 73. -/
noncomputable def e73x4192 : Entry := ⟨((350,-925,-470),(125,530,-950),(-1030,-250,-275)),2,0,43⟩
/-- Rotation entry 4193 in the panel certificates modulo 73. -/
noncomputable def e73x4193 : Entry := ⟨((-370,-1030,-35),(1010,-355,-230),(-205,110,-1070)),2,0,51⟩
/-- Rotation entry 4194 in the panel certificates modulo 73. -/
noncomputable def e73x4194 : Entry := ⟨((-925,350,-470),(530,125,-950),(-250,-1030,-275)),2,0,66⟩
/-- Rotation entry 4195 in the panel certificates modulo 73. -/
noncomputable def e73x4195 : Entry := ⟨((190,-845,-670),(-770,370,-685),(-755,-590,530)),2,0,72⟩
/-- Rotation entry 4196 in the panel certificates modulo 73. -/
noncomputable def e73x4196 : Entry := ⟨((-744,135,-792),(180,1080,15),(-783,120,756)),0,2,14⟩
/-- Rotation entry 4197 in the panel certificates modulo 73. -/
noncomputable def e73x4197 : Entry := ⟨((-420,945,-360),(81,420,1008),(-1008,-360,231)),0,2,19⟩
/-- Rotation entry 4198 in the panel certificates modulo 73. -/
noncomputable def e73x4198 : Entry := ⟨((-849,-540,-432),(-432,-120,999),(540,-945,120)),0,2,20⟩
/-- Rotation entry 4199 in the panel certificates modulo 73. -/
noncomputable def e73x4199 : Entry := ⟨((-279,-660,828),(-420,855,540),(-972,-180,-471)),0,2,30⟩
/-- Rotation entry 4200 in the panel certificates modulo 73. -/
noncomputable def e73x4200 : Entry := ⟨((-231,-720,792),(-792,660,369),(-720,-495,-660)),0,2,51⟩
/-- Rotation entry 4201 in the panel certificates modulo 73. -/
noncomputable def e73x4201 : Entry := ⟨((120,-1080,135),(783,180,744),(-756,15,792)),0,2,73⟩
/-- Rotation entry 4202 in the panel certificates modulo 73. -/
noncomputable def e73x4202 : Entry := ⟨((-855,-540,-420),(180,471,-972),(-660,828,279)),0,5,19⟩
/-- Rotation entry 4203 in the panel certificates modulo 73. -/
noncomputable def e73x4203 : Entry := ⟨((180,-1041,-288),(-960,-288,441),(-495,180,-960)),0,5,47⟩
/-- Rotation entry 4204 in the panel certificates modulo 73. -/
noncomputable def e73x4204 : Entry := ⟨((-825,432,576),(0,-876,657),(-720,-495,-660)),0,5,51⟩
/-- Rotation entry 4205 in the panel certificates modulo 73. -/
noncomputable def e73x4205 : Entry := ⟨((-605,-602,-686),(70,790,-755),(910,-461,-398)),1,5,20⟩
/-- Rotation entry 4206 in the panel certificates modulo 73. -/
noncomputable def e73x4206 : Entry := ⟨((-595,806,-442),(-910,-442,419),(-130,-595,-910)),1,5,43⟩
/-- Rotation entry 4207 in the panel certificates modulo 73. -/
noncomputable def e73x4207 : Entry := ⟨((-945,360,420),(120,945,-540),(540,420,855)),0,0,25⟩
/-- Rotation entry 4208 in the panel certificates modulo 73. -/
noncomputable def e73x4208 : Entry := ⟨((-845,-650,250),(650,-595,650),(250,-650,-845)),1,0,9⟩
/-- Rotation entry 4209 in the panel certificates modulo 73. -/
noncomputable def e73x4209 : Entry := ⟨((355,-1010,-230),(-110,205,-1070),(-1030,-370,35)),1,0,44⟩
/-- Rotation entry 4210 in the panel certificates modulo 73. -/
noncomputable def e73x4210 : Entry := ⟨((-120,1080,-135),(-756,15,792),(-783,-180,-744)),0,2,73⟩
/-- Rotation entry 4211 in the panel certificates modulo 73. -/
noncomputable def e73x4211 : Entry := ⟨((-180,15,1080),(180,1080,15),(-1065,180,-180)),0,0,14⟩
/-- Rotation entry 4212 in the panel certificates modulo 73. -/
noncomputable def e73x4212 : Entry := ⟨((-1080,135,-120),(120,1080,135),(-135,-120,1080)),0,0,68⟩
/-- Rotation entry 4213 in the panel certificates modulo 73. -/
noncomputable def e73x4213 : Entry := ⟨((-605,-770,490),(770,-115,770),(-490,770,605)),1,0,7⟩
/-- Rotation entry 4214 in the panel certificates modulo 73. -/
noncomputable def e73x4214 : Entry := ⟨((-350,-125,1030),(-470,-950,-275),(-925,530,-250)),1,0,41⟩
/-- Rotation entry 4215 in the panel certificates modulo 73. -/
noncomputable def e73x4215 : Entry := ⟨((70,130,-1085),(-605,910,70),(-910,-595,-130)),1,0,61⟩
/-- Rotation entry 4216 in the panel certificates modulo 73. -/
noncomputable def e73x4216 : Entry := ⟨((-873,-660,36),(180,-180,1065),(636,-855,-252)),0,2,12⟩
/-- Rotation entry 4217 in the panel certificates modulo 73. -/
noncomputable def e73x4217 : Entry := ⟨((-792,15,-756),(744,-180,-783),(-135,-1080,120)),0,2,74⟩
/-- Rotation entry 4218 in the panel certificates modulo 73. -/
noncomputable def e73x4218 : Entry := ⟨((-1080,-15,180),(-120,-756,-783),(135,-792,744)),0,5,12⟩
/-- Rotation entry 4219 in the panel certificates modulo 73. -/
noncomputable def e73x4219 : Entry := ⟨((-1065,-36,252),(180,-873,636),(180,660,855)),0,5,44⟩
/-- Rotation entry 4220 in the panel certificates modulo 73. -/
noncomputable def e73x4220 : Entry := ⟨((-945,-552,-36),(-120,135,1080),(540,-936,177)),0,5,74⟩
/-- Rotation entry 4221 in the panel certificates modulo 73. -/
noncomputable def e73x4221 : Entry := ⟨((-730,-730,365),(755,-790,-70),(-310,-205,-1030)),1,0,28⟩
/-- Rotation entry 4222 in the panel certificates modulo 73. -/
noncomputable def e73x4222 : Entry := ⟨((-845,670,190),(370,685,-770),(590,530,755)),1,0,73⟩
/-- Rotation entry 4223 in the panel certificates modulo 73. -/
noncomputable def e73x4223 : Entry := ⟨((-166,-685,-838),(925,-530,250),(-562,-670,659)),1,2,41⟩
/-- Rotation entry 4224 in the panel certificates modulo 73. -/
noncomputable def e73x4224 : Entry := ⟨((360,420,-945),(420,855,540),(-945,540,-120)),0,0,23⟩
/-- Rotation entry 4225 in the panel certificates modulo 73. -/
noncomputable def e73x4225 : Entry := ⟨((360,945,-420),(-420,540,855),(-945,120,-540)),0,0,33⟩
/-- Rotation entry 4226 in the panel certificates modulo 73. -/
noncomputable def e73x4226 : Entry := ⟨((120,1080,-135),(135,120,1080),(-1080,135,120)),0,0,72⟩
/-- Rotation entry 4227 in the panel certificates modulo 73. -/
noncomputable def e73x4227 : Entry := ⟨((-125,-530,-950),(350,-925,470),(-1030,-250,275)),1,0,54⟩
/-- Rotation entry 4228 in the panel certificates modulo 73. -/
noncomputable def e73x4228 : Entry := ⟨((360,504,-903),(420,-945,-360),(-945,-228,-504)),0,5,41⟩
/-- Rotation entry 4229 in the panel certificates modulo 73. -/
noncomputable def e73x4229 : Entry := ⟨((-130,1085,-70),(-910,-70,605),(-595,-130,-910)),1,0,66⟩
/-- Rotation entry 4230 in the panel certificates modulo 73. -/
noncomputable def e73x4230 : Entry := ⟨((-595,470,-790),(-230,835,670),(-890,-530,355)),1,0,25⟩
/-- Rotation entry 4231 in the panel certificates modulo 73. -/
noncomputable def e73x4231 : Entry := ⟨((-470,925,-350),(-275,250,1030),(-950,-530,-125)),1,0,56⟩
/-- Rotation entry 4232 in the panel certificates modulo 73. -/
noncomputable def e73x4232 : Entry := ⟨((0,-657,-876),(0,-876,657),(1095,0,0)),0,5,0⟩
/-- Rotation entry 4233 in the panel certificates modulo 73. -/
noncomputable def e73x4233 : Entry := ⟨((0,-876,657),(0,-657,-876),(-1095,0,0)),0,5,0⟩
/-- Rotation entry 4234 in the panel certificates modulo 73. -/
noncomputable def e73x4234 : Entry := ⟨((-1022,365,-146),(146,730,803),(-365,-730,730)),3,2,0⟩
/-- Rotation entry 4235 in the panel certificates modulo 73. -/
noncomputable def e73x4235 : Entry := ⟨((-730,-803,146),(730,-730,-365),(-365,146,-1022)),3,5,0⟩
/-- Rotation entry 4236 in the panel certificates modulo 73. -/
noncomputable def e73x4236 : Entry := ⟨((-180,-960,-495),(660,-495,720),(855,180,-660)),0,0,61⟩
/-- Rotation entry 4237 in the panel certificates modulo 73. -/
noncomputable def e73x4237 : Entry := ⟨((-790,-355,670),(595,-890,230),(-470,-530,-835)),2,0,9⟩
/-- Rotation entry 4238 in the panel certificates modulo 73. -/
noncomputable def e73x4238 : Entry := ⟨((-115,770,-770),(770,605,490),(-770,490,605)),2,0,14⟩
/-- Rotation entry 4239 in the panel certificates modulo 73. -/
noncomputable def e73x4239 : Entry := ⟨((-355,890,-530),(790,595,470),(-670,230,835)),2,0,41⟩
/-- Rotation entry 4240 in the panel certificates modulo 73. -/
noncomputable def e73x4240 : Entry := ⟨((-685,530,670),(370,-590,845),(-770,-755,-190)),2,0,44⟩
/-- Rotation entry 4241 in the panel certificates modulo 73. -/
noncomputable def e73x4241 : Entry := ⟨((-770,370,-685),(190,-845,-670),(755,590,-530)),2,0,72⟩
/-- Rotation entry 4242 in the panel certificates modulo 73. -/
noncomputable def e73x4242 : Entry := ⟨((-420,-945,-360),(-81,420,-1008),(-1008,360,231)),0,2,40⟩
/-- Rotation entry 4243 in the panel certificates modulo 73. -/
noncomputable def e73x4243 : Entry := ⟨((-873,180,636),(-36,-1065,252),(-660,-180,-855)),0,2,50⟩
/-- Rotation entry 4244 in the panel certificates modulo 73. -/
noncomputable def e73x4244 : Entry := ⟨((-792,-15,-756),(744,180,-783),(135,-1080,-120)),0,2,70⟩
/-- Rotation entry 4245 in the panel certificates modulo 73. -/
noncomputable def e73x4245 : Entry := ⟨((-1021,230,322),(322,-35,1046),(230,1070,-35)),2,2,30⟩
/-- Rotation entry 4246 in the panel certificates modulo 73. -/
noncomputable def e73x4246 : Entry := ⟨((-803,730,146),(590,755,-530),(-454,-310,-947)),2,2,71⟩
/-- Rotation entry 4247 in the panel certificates modulo 73. -/
noncomputable def e73x4247 : Entry := ⟨((180,180,-1065),(1080,-15,180),(-15,1080,180)),0,0,5⟩
/-- Rotation entry 4248 in the panel certificates modulo 73. -/
noncomputable def e73x4248 : Entry := ⟨((120,945,-540),(-945,360,420),(-540,-420,-855)),0,0,25⟩
/-- Rotation entry 4249 in the panel certificates modulo 73. -/
noncomputable def e73x4249 : Entry := ⟨((420,-855,-540),(945,540,-120),(-360,420,-945)),0,0,30⟩
/-- Rotation entry 4250 in the panel certificates modulo 73. -/
noncomputable def e73x4250 : Entry := ⟨((540,120,-945),(420,945,360),(-855,540,-420)),0,0,40⟩
/-- Rotation entry 4251 in the panel certificates modulo 73. -/
noncomputable def e73x4251 : Entry := ⟨((720,-495,-660),(495,960,-180),(-660,180,-855)),0,0,54⟩
/-- Rotation entry 4252 in the panel certificates modulo 73. -/
noncomputable def e73x4252 : Entry := ⟨((-120,-135,-1080),(135,-1080,120),(1080,120,-135)),0,0,71⟩
/-- Rotation entry 4253 in the panel certificates modulo 73. -/
noncomputable def e73x4253 : Entry := ⟨((-530,-890,-355),(470,-595,790),(835,-230,-670)),2,0,26⟩
/-- Rotation entry 4254 in the panel certificates modulo 73. -/
noncomputable def e73x4254 : Entry := ⟨((-250,-1030,-275),(925,-350,470),(530,125,-950)),2,0,66⟩
/-- Rotation entry 4255 in the panel certificates modulo 73. -/
noncomputable def e73x4255 : Entry := ⟨((-177,540,-936),(-36,945,552),(1080,120,-135)),0,2,71⟩
/-- Rotation entry 4256 in the panel certificates modulo 73. -/
noncomputable def e73x4256 : Entry := ⟨((-135,-120,-1080),(-552,945,-36),(-936,-540,177)),0,2,72⟩
/-- Rotation entry 4257 in the panel certificates modulo 73. -/
noncomputable def e73x4257 : Entry := ⟨((180,-960,-495),(855,-180,660),(660,495,-720)),0,0,56⟩
/-- Rotation entry 4258 in the panel certificates modulo 73. -/
noncomputable def e73x4258 : Entry := ⟨((180,-495,-960),(660,-720,495),(855,660,-180)),0,0,62⟩
/-- Rotation entry 4259 in the panel certificates modulo 73. -/
noncomputable def e73x4259 : Entry := ⟨((36,-1065,-252),(660,-180,855),(873,180,-636)),0,2,54⟩
/-- Rotation entry 4260 in the panel certificates modulo 73. -/
noncomputable def e73x4260 : Entry := ⟨((-876,0,657),(0,1095,0),(657,0,876)),0,2,0⟩
/-- Rotation entry 4261 in the panel certificates modulo 73. -/
noncomputable def e73x4261 : Entry := ⟨((-960,-495,180),(-495,720,-660),(-180,660,855)),0,0,49⟩
/-- Rotation entry 4262 in the panel certificates modulo 73. -/
noncomputable def e73x4262 : Entry := ⟨((180,-660,855),(495,-720,-660),(-960,-495,-180)),0,0,66⟩
/-- Rotation entry 4263 in the panel certificates modulo 73. -/
noncomputable def e73x4263 : Entry := ⟨((-792,744,135),(-15,180,-1080),(-756,-783,-120)),0,1,8⟩
/-- Rotation entry 4264 in the panel certificates modulo 73. -/
noncomputable def e73x4264 : Entry := ⟨((-231,-1008,-360),(1008,-81,-420),(360,-420,945)),0,1,30⟩
/-- Rotation entry 4265 in the panel certificates modulo 73. -/
noncomputable def e73x4265 : Entry := ⟨((-855,-540,420),(-12,684,855),(684,-663,540)),0,1,41⟩
/-- Rotation entry 4266 in the panel certificates modulo 73. -/
noncomputable def e73x4266 : Entry := ⟨((180,-1065,-180),(636,252,-855),(-873,-36,-660)),0,4,8⟩
/-- Rotation entry 4267 in the panel certificates modulo 73. -/
noncomputable def e73x4267 : Entry := ⟨((-36,-177,-1080),(-552,936,-135),(-945,-540,120)),0,4,30⟩
/-- Rotation entry 4268 in the panel certificates modulo 73. -/
noncomputable def e73x4268 : Entry := ⟨((-432,-999,120),(540,-120,945),(-849,432,540)),0,4,41⟩
/-- Rotation entry 4269 in the panel certificates modulo 73. -/
noncomputable def e73x4269 : Entry := ⟨((-154,-778,-755),(1078,-29,-190),(-115,770,-770)),2,4,14⟩
/-- Rotation entry 4270 in the panel certificates modulo 73. -/
noncomputable def e73x4270 : Entry := ⟨((-540,-945,-120),(420,-360,945),(855,-420,-540)),0,0,39⟩
/-- Rotation entry 4271 in the panel certificates modulo 73. -/
noncomputable def e73x4271 : Entry := ⟨((-1030,110,355),(370,205,1010),(-35,-1070,230)),2,0,31⟩
/-- Rotation entry 4272 in the panel certificates modulo 73. -/
noncomputable def e73x4272 : Entry := ⟨((-590,-845,-370),(-755,190,770),(530,-670,685)),2,0,52⟩
/-- Rotation entry 4273 in the panel certificates modulo 73. -/
noncomputable def e73x4273 : Entry := ⟨((-230,-1010,-355),(1070,-205,-110),(-35,370,-1030)),2,0,62⟩
/-- Rotation entry 4274 in the panel certificates modulo 73. -/
noncomputable def e73x4274 : Entry := ⟨((-999,-432,120),(-120,540,945),(432,-849,540)),0,1,24⟩
/-- Rotation entry 4275 in the panel certificates modulo 73. -/
noncomputable def e73x4275 : Entry := ⟨((744,-792,135),(180,-15,-1080),(-783,-756,-120)),0,4,14⟩
/-- Rotation entry 4276 in the panel certificates modulo 73. -/
noncomputable def e73x4276 : Entry := ⟨((-540,-855,420),(684,-12,855),(-663,684,540)),0,4,24⟩
/-- Rotation entry 4277 in the panel certificates modulo 73. -/
noncomputable def e73x4277 : Entry := ⟨((-365,730,-730),(146,803,730),(-1022,-146,365)),2,1,0⟩
/-- Rotation entry 4278 in the panel certificates modulo 73. -/
noncomputable def e73x4278 : Entry := ⟨((-890,-530,-355),(595,-470,-790),(-230,835,-670)),2,0,35⟩
/-- Rotation entry 4279 in the panel certificates modulo 73. -/
noncomputable def e73x4279 : Entry := ⟨((-890,355,530),(595,790,470),(230,-670,835)),2,0,24⟩
/-- Rotation entry 4280 in the panel certificates modulo 73. -/
noncomputable def e73x4280 : Entry := ⟨((-792,369,-660),(231,-792,-720),(-720,-660,495)),0,1,52⟩
/-- Rotation entry 4281 in the panel certificates modulo 73. -/
noncomputable def e73x4281 : Entry := ⟨((-154,-1078,115),(755,-190,-770),(-778,29,-770)),2,4,52⟩
/-- Rotation entry 4282 in the panel certificates modulo 73. -/
noncomputable def e73x4282 : Entry := ⟨((365,730,730),(146,730,-803),(-1022,365,146)),4,3,0⟩
/-- Rotation entry 4283 in the panel certificates modulo 73. -/
noncomputable def e73x4283 : Entry := ⟨((0,1095,0),(-876,0,657),(-657,0,-876)),0,2,0⟩
/-- Rotation entry 4284 in the panel certificates modulo 73. -/
noncomputable def e73x4284 : Entry := ⟨((-825,0,-720),(-720,0,825),(0,-1095,0)),0,0,2⟩
/-- Rotation entry 4285 in the panel certificates modulo 73. -/
noncomputable def e73x4285 : Entry := ⟨((420,360,-945),(855,420,540),(-540,945,120)),0,0,42⟩
/-- Rotation entry 4286 in the panel certificates modulo 73. -/
noncomputable def e73x4286 : Entry := ⟨((-495,180,-960),(-660,-855,180),(720,-660,-495)),0,0,47⟩
/-- Rotation entry 4287 in the panel certificates modulo 73. -/
noncomputable def e73x4287 : Entry := ⟨((-660,-720,-495),(180,495,-960),(-855,660,180)),0,0,57⟩
/-- Rotation entry 4288 in the panel certificates modulo 73. -/
noncomputable def e73x4288 : Entry := ⟨((-790,205,730),(70,-1030,365),(-755,-310,-730)),4,0,4⟩
/-- Rotation entry 4289 in the panel certificates modulo 73. -/
noncomputable def e73x4289 : Entry := ⟨((-230,890,-595),(670,-355,-790),(835,530,470)),4,0,9⟩
/-- Rotation entry 4290 in the panel certificates modulo 73. -/
noncomputable def e73x4290 : Entry := ⟨((-755,-70,-790),(310,-1030,-205),(730,365,-730)),4,0,38⟩
/-- Rotation entry 4291 in the panel certificates modulo 73. -/
noncomputable def e73x4291 : Entry := ⟨((-250,1030,-275),(530,-125,-950),(925,350,470)),4,0,44⟩
/-- Rotation entry 4292 in the panel certificates modulo 73. -/
noncomputable def e73x4292 : Entry := ⟨((-15,-180,-1080),(972,495,-96),(-504,960,-153)),0,3,10⟩
/-- Rotation entry 4293 in the panel certificates modulo 73. -/
noncomputable def e73x4293 : Entry := ⟨((-873,-660,-36),(636,-855,252),(180,-180,-1065)),0,3,11⟩
/-- Rotation entry 4294 in the panel certificates modulo 73. -/
noncomputable def e73x4294 : Entry := ⟨((-972,15,-504),(-495,180,960),(-96,-1080,153)),0,3,53⟩
/-- Rotation entry 4295 in the panel certificates modulo 73. -/
noncomputable def e73x4295 : Entry := ⟨((-660,495,-720),(369,-660,-792),(792,720,-231)),0,3,61⟩
/-- Rotation entry 4296 in the panel certificates modulo 73. -/
noncomputable def e73x4296 : Entry := ⟨((-783,-180,744),(120,-1080,-135),(-756,15,-792)),0,3,69⟩
/-- Rotation entry 4297 in the panel certificates modulo 73. -/
noncomputable def e73x4297 : Entry := ⟨((-1080,-120,-135),(36,-945,552),(-177,540,936)),0,3,70⟩
/-- Rotation entry 4298 in the panel certificates modulo 73. -/
noncomputable def e73x4298 : Entry := ⟨((-1080,120,-135),(-36,-945,-552),(177,540,-936)),0,3,74⟩
/-- Rotation entry 4299 in the panel certificates modulo 73. -/
noncomputable def e73x4299 : Entry := ⟨((307,650,-826),(910,-595,-130),(-526,-650,-707)),4,3,56⟩
/-- Rotation entry 4300 in the panel certificates modulo 73. -/
noncomputable def e73x4300 : Entry := ⟨((125,1030,-350),(950,-275,-470),(-530,-250,-925)),4,0,35⟩
/-- Rotation entry 4301 in the panel certificates modulo 73. -/
noncomputable def e73x4301 : Entry := ⟨((-925,-530,250),(350,-125,1030),(470,-950,-275)),4,0,40⟩
/-- Rotation entry 4302 in the panel certificates modulo 73. -/
noncomputable def e73x4302 : Entry := ⟨((-365,-730,-730),(1022,-365,-146),(146,730,-803)),4,3,0⟩
/-- Rotation entry 4303 in the panel certificates modulo 73. -/
noncomputable def e73x4303 : Entry := ⟨((180,-180,-1065),(1080,15,180),(15,1080,-180)),0,0,11⟩
/-- Rotation entry 4304 in the panel certificates modulo 73. -/
noncomputable def e73x4304 : Entry := ⟨((-770,770,-115),(605,490,-770),(-490,-605,-770)),4,0,12⟩
/-- Rotation entry 4305 in the panel certificates modulo 73. -/
noncomputable def e73x4305 : Entry := ⟨((-1070,35,230),(205,-370,1010),(-110,-1030,-355)),4,0,19⟩
/-- Rotation entry 4306 in the panel certificates modulo 73. -/
noncomputable def e73x4306 : Entry := ⟨((70,755,-790),(365,730,730),(-1030,310,205)),4,0,41⟩
/-- Rotation entry 4307 in the panel certificates modulo 73. -/
noncomputable def e73x4307 : Entry := ⟨((-685,670,-530),(-770,-190,755),(370,845,590)),4,0,48⟩
/-- Rotation entry 4308 in the panel certificates modulo 73. -/
noncomputable def e73x4308 : Entry := ⟨((-530,-685,-670),(755,-770,190),(-590,-370,845)),4,0,54⟩
/-- Rotation entry 4309 in the panel certificates modulo 73. -/
noncomputable def e73x4309 : Entry := ⟨((-275,-250,-1030),(950,-530,-125),(-470,-925,350)),4,0,61⟩
/-- Rotation entry 4310 in the panel certificates modulo 73. -/
noncomputable def e73x4310 : Entry := ⟨((180,1065,-180),(-855,252,636),(-660,-36,-873)),0,5,10⟩
/-- Rotation entry 4311 in the panel certificates modulo 73. -/
noncomputable def e73x4311 : Entry := ⟨((-855,540,420),(-660,-828,-279),(-180,471,-972)),0,5,22⟩
/-- Rotation entry 4312 in the panel certificates modulo 73. -/
noncomputable def e73x4312 : Entry := ⟨((540,684,-663),(420,-855,-540),(-855,12,-684)),0,5,30⟩
/-- Rotation entry 4313 in the panel certificates modulo 73. -/
noncomputable def e73x4313 : Entry := ⟨((0,-657,-876),(825,576,-432),(-720,660,-495)),0,5,53⟩
/-- Rotation entry 4314 in the panel certificates modulo 73. -/
noncomputable def e73x4314 : Entry := ⟨((-855,180,-660),(540,-471,-828),(420,972,-279)),0,5,56⟩
/-- Rotation entry 4315 in the panel certificates modulo 73. -/
noncomputable def e73x4315 : Entry := ⟨((540,-120,-945),(855,540,420),(-420,945,-360)),0,0,19⟩
/-- Rotation entry 4316 in the panel certificates modulo 73. -/
noncomputable def e73x4316 : Entry := ⟨((120,135,-1080),(135,-1080,-120),(1080,120,135)),0,0,70⟩
/-- Rotation entry 4317 in the panel certificates modulo 73. -/
noncomputable def e73x4317 : Entry := ⟨((-790,-755,70),(730,-730,365),(205,-310,-1030)),4,0,26⟩
/-- Rotation entry 4318 in the panel certificates modulo 73. -/
noncomputable def e73x4318 : Entry := ⟨((-365,-730,-730),(-1030,310,205),(70,755,-790)),4,0,41⟩
/-- Rotation entry 4319 in the panel certificates modulo 73. -/
noncomputable def e73x4319 : Entry := ⟨((-530,950,125),(-250,-275,1030),(-925,-470,-350)),4,0,65⟩
/-- Rotation entry 4320 in the panel certificates modulo 73. -/
noncomputable def e73x4320 : Entry := ⟨((120,-540,-945),(135,-936,552),(-1080,-177,-36)),0,5,24⟩
/-- Rotation entry 4321 in the panel certificates modulo 73. -/
noncomputable def e73x4321 : Entry := ⟨((-146,-365,-1022),(803,-730,146),(730,730,-365)),1,3,0⟩
/-- Rotation entry 4322 in the panel certificates modulo 73. -/
noncomputable def e73x4322 : Entry := ⟨((-420,-945,360),(855,-540,-420),(-540,-120,-945)),0,0,22⟩
/-- Rotation entry 4323 in the panel certificates modulo 73. -/
noncomputable def e73x4323 : Entry := ⟨((-790,355,670),(-595,-890,-230),(-470,530,-835)),4,0,7⟩
/-- Rotation entry 4324 in the panel certificates modulo 73. -/
noncomputable def e73x4324 : Entry := ⟨((-495,96,-972),(960,-153,-504),(180,1080,15)),0,5,14⟩
/-- Rotation entry 4325 in the panel certificates modulo 73. -/
noncomputable def e73x4325 : Entry := ⟨((-360,-903,-504),(945,-504,228),(420,360,-945)),0,5,42⟩
/-- Rotation entry 4326 in the panel certificates modulo 73. -/
noncomputable def e73x4326 : Entry := ⟨((-960,-288,441),(495,-180,960),(180,-1041,-288)),0,5,47⟩
/-- Rotation entry 4327 in the panel certificates modulo 73. -/
noncomputable def e73x4327 : Entry := ⟨((-540,177,936),(120,1080,-135),(-945,36,-552)),0,5,72⟩
/-- Rotation entry 4328 in the panel certificates modulo 73. -/
noncomputable def e73x4328 : Entry := ⟨((-605,770,-490),(-70,547,946),(-910,-554,253)),4,5,10⟩
/-- Rotation entry 4329 in the panel certificates modulo 73. -/
noncomputable def e73x4329 : Entry := ⟨((-230,-58,-1069),(670,845,-190),(835,-694,-142)),4,5,70⟩
/-- Rotation entry 4330 in the panel certificates modulo 73. -/
noncomputable def e73x4330 : Entry := ⟨((-730,-755,310),(730,-790,-205),(365,70,1030)),4,0,17⟩
/-- Rotation entry 4331 in the panel certificates modulo 73. -/
noncomputable def e73x4331 : Entry := ⟨((-540,945,120),(-432,-120,-999),(-849,-540,432)),0,3,42⟩
/-- Rotation entry 4332 in the panel certificates modulo 73. -/
noncomputable def e73x4332 : Entry := ⟨((-792,-15,756),(135,-1080,120),(744,180,783)),0,3,71⟩
/-- Rotation entry 4333 in the panel certificates modulo 73. -/
noncomputable def e73x4333 : Entry := ⟨((-1080,-135,120),(-120,1080,135),(135,-120,1080)),0,0,69⟩
/-- Rotation entry 4334 in the panel certificates modulo 73. -/
noncomputable def e73x4334 : Entry := ⟨((-310,755,-730),(-205,-790,-730),(-1030,-70,365)),1,0,4⟩
/-- Rotation entry 4335 in the panel certificates modulo 73. -/
noncomputable def e73x4335 : Entry := ⟨((-590,-755,-530),(845,-190,-670),(-370,770,-685)),1,0,70⟩
/-- Rotation entry 4336 in the panel certificates modulo 73. -/
noncomputable def e73x4336 : Entry := ⟨((-855,-420,540),(-12,-855,-684),(-684,540,-663)),0,3,20⟩
/-- Rotation entry 4337 in the panel certificates modulo 73. -/
noncomputable def e73x4337 : Entry := ⟨((-432,540,-849),(999,120,-432),(120,945,540)),0,3,35⟩
/-- Rotation entry 4338 in the panel certificates modulo 73. -/
noncomputable def e73x4338 : Entry := ⟨((-660,-495,-720),(369,660,-792),(-792,720,231)),0,3,59⟩
/-- Rotation entry 4339 in the panel certificates modulo 73. -/
noncomputable def e73x4339 : Entry := ⟨((-177,-540,936),(36,945,552),(-1080,120,-135)),0,3,74⟩
/-- Rotation entry 4340 in the panel certificates modulo 73. -/
noncomputable def e73x4340 : Entry := ⟨((-360,231,1008),(-420,-1008,81),(-945,360,-420)),0,5,35⟩
/-- Rotation entry 4341 in the panel certificates modulo 73. -/
noncomputable def e73x4341 : Entry := ⟨((-945,420,360),(-360,-1008,231),(-420,-81,-1008)),0,5,38⟩
/-- Rotation entry 4342 in the panel certificates modulo 73. -/
noncomputable def e73x4342 : Entry := ⟨((-614,-230,877),(-173,-1010,-386),(-890,355,-530)),1,3,38⟩
/-- Rotation entry 4343 in the panel certificates modulo 73. -/
noncomputable def e73x4343 : Entry := ⟨((70,790,-755),(605,602,686),(-910,461,398)),1,5,20⟩
/-- Rotation entry 4344 in the panel certificates modulo 73. -/
noncomputable def e73x4344 : Entry := ⟨((-230,670,835),(890,-355,530),(-595,-790,470)),1,0,38⟩
/-- Rotation entry 4345 in the panel certificates modulo 73. -/
noncomputable def e73x4345 : Entry := ⟨((-432,-120,-999),(540,-945,-120),(849,540,-432)),0,3,42⟩
/-- Rotation entry 4346 in the panel certificates modulo 73. -/
noncomputable def e73x4346 : Entry := ⟨((-910,605,-70),(130,70,-1085),(595,910,130)),1,0,48⟩
/-- Rotation entry 4347 in the panel certificates modulo 73. -/
noncomputable def e73x4347 : Entry := ⟨((-250,-845,-650),(650,-650,595),(-845,-250,650)),4,0,11⟩
/-- Rotation entry 4348 in the panel certificates modulo 73. -/
noncomputable def e73x4348 : Entry := ⟨((-770,-190,755),(685,-670,530),(-370,-845,-590)),4,0,48⟩
/-- Rotation entry 4349 in the panel certificates modulo 73. -/
noncomputable def e73x4349 : Entry := ⟨((-420,-360,945),(360,903,504),(-945,504,-228)),0,5,42⟩
/-- Rotation entry 4350 in the panel certificates modulo 73. -/
noncomputable def e73x4350 : Entry := ⟨((-110,205,-1070),(1037,-310,-166),(-334,-1030,-163)),1,3,44⟩
/-- Rotation entry 4351 in the panel certificates modulo 73. -/
noncomputable def e73x4351 : Entry := ⟨((-925,118,574),(350,-749,718),(470,790,595)),4,5,30⟩
/-- Rotation entry 4352 in the panel certificates modulo 73. -/
noncomputable def e73x4352 : Entry := ⟨((-850,266,-637),(-350,-1037,34),(595,-230,-890)),1,5,12⟩
/-- Rotation entry 4353 in the panel certificates modulo 73. -/
noncomputable def e73x4353 : Entry := ⟨((-110,205,-1070),(355,-1010,-230),(1030,370,-35)),1,0,44⟩
/-- Rotation entry 4354 in the panel certificates modulo 73. -/
noncomputable def e73x4354 : Entry := ⟨((0,-1095,0),(657,0,-876),(-876,0,-657)),0,3,0⟩
/-- Rotation entry 4355 in the panel certificates modulo 73. -/
noncomputable def e73x4355 : Entry := ⟨((-595,-130,-910),(-442,-910,419),(806,-595,-442)),1,2,66⟩
/-- Rotation entry 4356 in the panel certificates modulo 73. -/
noncomputable def e73x4356 : Entry := ⟨((-130,-595,-910),(-910,-442,419),(-595,806,-442)),1,5,43⟩
/-- Rotation entry 4357 in the panel certificates modulo 73. -/
noncomputable def e73x4357 : Entry := ⟨((205,1010,-370),(1070,-230,-35),(-110,-355,-1030)),4,0,42⟩
/-- Rotation entry 4358 in the panel certificates modulo 73. -/
noncomputable def e73x4358 : Entry := ⟨((-1030,275,-250),(-125,-950,-530),(350,470,-925)),1,0,47⟩
/-- Rotation entry 4359 in the panel certificates modulo 73. -/
noncomputable def e73x4359 : Entry := ⟨((70,130,-1085),(605,-910,-70),(-910,-595,-130)),1,0,61⟩
/-- Rotation entry 4360 in the panel certificates modulo 73. -/
noncomputable def e73x4360 : Entry := ⟨((-850,350,-595),(-350,595,850),(595,850,-350)),1,0,69⟩
/-- Rotation entry 4361 in the panel certificates modulo 73. -/
noncomputable def e73x4361 : Entry := ⟨((-730,730,-365),(-146,365,1022),(-803,-730,146)),4,2,0⟩
/-- Rotation entry 4362 in the panel certificates modulo 73. -/
noncomputable def e73x4362 : Entry := ⟨((-684,855,-12),(540,420,-855),(663,540,684)),0,2,35⟩
/-- Rotation entry 4363 in the panel certificates modulo 73. -/
noncomputable def e73x4363 : Entry := ⟨((730,730,365),(365,-730,730),(-730,365,730)),2,0,0⟩
/-- Rotation entry 4364 in the panel certificates modulo 73. -/
noncomputable def e73x4364 : Entry := ⟨((1080,180,15),(15,-180,1080),(-180,1065,180)),0,0,8⟩
/-- Rotation entry 4365 in the panel certificates modulo 73. -/
noncomputable def e73x4365 : Entry := ⟨((180,-15,1080),(-1065,180,180),(180,1080,-15)),0,0,13⟩
/-- Rotation entry 4366 in the panel certificates modulo 73. -/
noncomputable def e73x4366 : Entry := ⟨((420,360,945),(540,-945,120),(-855,-420,540)),0,0,20⟩
/-- Rotation entry 4367 in the panel certificates modulo 73. -/
noncomputable def e73x4367 : Entry := ⟨((945,540,120),(420,-855,540),(-360,420,945)),0,0,32⟩
/-- Rotation entry 4368 in the panel certificates modulo 73. -/
noncomputable def e73x4368 : Entry := ⟨((420,-360,945),(-540,-945,-120),(-855,420,540)),0,0,39⟩
/-- Rotation entry 4369 in the panel certificates modulo 73. -/
noncomputable def e73x4369 : Entry := ⟨((420,945,360),(540,120,-945),(855,-540,420)),0,0,40⟩
/-- Rotation entry 4370 in the panel certificates modulo 73. -/
noncomputable def e73x4370 : Entry := ⟨((855,-180,660),(180,-960,-495),(-660,-495,720)),0,0,56⟩
/-- Rotation entry 4371 in the panel certificates modulo 73. -/
noncomputable def e73x4371 : Entry := ⟨((-120,1080,135),(-1080,-135,120),(-135,120,-1080)),0,0,69⟩
/-- Rotation entry 4372 in the panel certificates modulo 73. -/
noncomputable def e73x4372 : Entry := ⟨((1080,-120,135),(-135,-1080,120),(-120,135,1080)),0,0,74⟩
/-- Rotation entry 4373 in the panel certificates modulo 73. -/
noncomputable def e73x4373 : Entry := ⟨((835,-230,670),(470,-595,-790),(530,890,-355)),1,0,36⟩
/-- Rotation entry 4374 in the panel certificates modulo 73. -/
noncomputable def e73x4374 : Entry := ⟨((-530,670,685),(-590,-845,370),(-755,190,-770)),1,0,46⟩
/-- Rotation entry 4375 in the panel certificates modulo 73. -/
noncomputable def e73x4375 : Entry := ⟨((420,540,-855),(855,-684,-12),(540,663,684)),0,5,26⟩
/-- Rotation entry 4376 in the panel certificates modulo 73. -/
noncomputable def e73x4376 : Entry := ⟨((945,-36,552),(540,-177,-936),(-120,-1080,135)),0,5,72⟩
/-- Rotation entry 4377 in the panel certificates modulo 73. -/
noncomputable def e73x4377 : Entry := ⟨((-530,835,-470),(-925,-586,2),(-250,398,989)),1,5,14⟩
/-- Rotation entry 4378 in the panel certificates modulo 73. -/
noncomputable def e73x4378 : Entry := ⟨((670,-530,685),(-355,-958,-394),(-790,-19,758)),1,5,57⟩
/-- Rotation entry 4379 in the panel certificates modulo 73. -/
noncomputable def e73x4379 : Entry := ⟨((1085,134,62),(-70,62,1091),(-130,1085,-70)),1,5,66⟩
/-- Rotation entry 4380 in the panel certificates modulo 73. -/
noncomputable def e73x4380 : Entry := ⟨((720,660,-495),(660,-855,-180),(495,180,960)),0,0,52⟩
/-- Rotation entry 4381 in the panel certificates modulo 73. -/
noncomputable def e73x4381 : Entry := ⟨((-595,650,650),(-650,-845,250),(650,-250,845)),1,0,16⟩
/-- Rotation entry 4382 in the panel certificates modulo 73. -/
noncomputable def e73x4382 : Entry := ⟨((355,1030,-110),(-1010,370,205),(-230,-35,-1070)),1,0,26⟩
/-- Rotation entry 4383 in the panel certificates modulo 73. -/
noncomputable def e73x4383 : Entry := ⟨((-275,250,1030),(-470,925,-350),(950,530,125)),1,0,56⟩
/-- Rotation entry 4384 in the panel certificates modulo 73. -/
noncomputable def e73x4384 : Entry := ⟨((-685,770,-370),(-530,-755,-590),(-670,-190,845)),1,0,72⟩
/-- Rotation entry 4385 in the panel certificates modulo 73. -/
noncomputable def e73x4385 : Entry := ⟨((960,441,288),(495,-960,-180),(-180,-288,1041)),0,5,50⟩
/-- Rotation entry 4386 in the panel certificates modulo 73. -/
noncomputable def e73x4386 : Entry := ⟨((540,828,-471),(855,-660,-180),(-420,-279,-972)),0,5,57⟩
/-- Rotation entry 4387 in the panel certificates modulo 73. -/
noncomputable def e73x4387 : Entry := ⟨((-530,925,250),(-685,-166,-838),(670,562,-659)),1,5,24⟩
/-- Rotation entry 4388 in the panel certificates modulo 73. -/
noncomputable def e73x4388 : Entry := ⟨((-1010,370,205),(355,1030,-110),(230,35,1070)),1,0,26⟩
/-- Rotation entry 4389 in the panel certificates modulo 73. -/
noncomputable def e73x4389 : Entry := ⟨((595,-350,850),(350,-850,-595),(850,595,-350)),1,0,74⟩
/-- Rotation entry 4390 in the panel certificates modulo 73. -/
noncomputable def e73x4390 : Entry := ⟨((-890,-230,595),(-355,-670,-790),(-530,835,-470)),1,0,14⟩
/-- Rotation entry 4391 in the panel certificates modulo 73. -/
noncomputable def e73x4391 : Entry := ⟨((-945,-120,540),(540,-432,849),(120,999,432)),0,5,36⟩
/-- Rotation entry 4392 in the panel certificates modulo 73. -/
noncomputable def e73x4392 : Entry := ⟨((730,365,730),(755,70,-790),(-310,1030,-205)),3,0,24⟩
/-- Rotation entry 4393 in the panel certificates modulo 73. -/
noncomputable def e73x4393 : Entry := ⟨((-275,950,-470),(1030,125,-350),(250,530,925)),3,0,26⟩
/-- Rotation entry 4394 in the panel certificates modulo 73. -/
noncomputable def e73x4394 : Entry := ⟨((205,-310,1030),(-790,-755,-70),(-730,730,365)),3,0,36⟩
/-- Rotation entry 4395 in the panel certificates modulo 73. -/
noncomputable def e73x4395 : Entry := ⟨((-1010,230,355),(205,1070,-110),(370,35,1030)),3,0,46⟩
/-- Rotation entry 4396 in the panel certificates modulo 73. -/
noncomputable def e73x4396 : Entry := ⟨((-845,590,370),(190,755,-770),(670,530,685)),3,0,62⟩
/-- Rotation entry 4397 in the panel certificates modulo 73. -/
noncomputable def e73x4397 : Entry := ⟨((110,205,1070),(1030,-370,-35),(355,1010,-230)),3,0,66⟩
/-- Rotation entry 4398 in the panel certificates modulo 73. -/
noncomputable def e73x4398 : Entry := ⟨((657,660,576),(0,720,-825),(876,-495,-432)),0,2,17⟩
/-- Rotation entry 4399 in the panel certificates modulo 73. -/
noncomputable def e73x4399 : Entry := ⟨((-945,420,-360),(504,360,-903),(228,945,504)),0,2,24⟩
/-- Rotation entry 4400 in the panel certificates modulo 73. -/
noncomputable def e73x4400 : Entry := ⟨((-36,1080,177),(552,-135,936),(945,120,-540)),0,2,36⟩
/-- Rotation entry 4401 in the panel certificates modulo 73. -/
noncomputable def e73x4401 : Entry := ⟨((135,120,1080),(-936,-540,177),(552,-945,36)),0,2,72⟩
/-- Rotation entry 4402 in the panel certificates modulo 73. -/
noncomputable def e73x4402 : Entry := ⟨((0,1092,81),(0,81,-1092),(1095,0,0)),0,5,17⟩
/-- Rotation entry 4403 in the panel certificates modulo 73. -/
noncomputable def e73x4403 : Entry := ⟨((-925,530,-250),(-470,-950,-275),(-350,-125,1030)),1,0,41⟩
/-- Rotation entry 4404 in the panel certificates modulo 73. -/
noncomputable def e73x4404 : Entry := ⟨((350,850,-595),(-850,595,350),(595,350,850)),3,0,70⟩
/-- Rotation entry 4405 in the panel certificates modulo 73. -/
noncomputable def e73x4405 : Entry := ⟨((-660,855,-180),(828,540,-471),(279,420,972)),0,2,46⟩
/-- Rotation entry 4406 in the panel certificates modulo 73. -/
noncomputable def e73x4406 : Entry := ⟨((-422,250,979),(-355,-1030,110),(946,-275,478)),1,2,26⟩
/-- Rotation entry 4407 in the panel certificates modulo 73. -/
noncomputable def e73x4407 : Entry := ⟨((0,720,-825),(-657,-660,-576),(-876,495,432)),0,2,17⟩
/-- Rotation entry 4408 in the panel certificates modulo 73. -/
noncomputable def e73x4408 : Entry := ⟨((-1008,-420,81),(231,-360,1008),(-360,945,420)),0,2,26⟩
/-- Rotation entry 4409 in the panel certificates modulo 73. -/
noncomputable def e73x4409 : Entry := ⟨((-552,945,-36),(-135,-120,-1080),(936,540,-177)),0,2,72⟩
/-- Rotation entry 4410 in the panel certificates modulo 73. -/
noncomputable def e73x4410 : Entry := ⟨((-365,-730,730),(-1022,146,-365),(-146,803,730)),3,4,0⟩
/-- Rotation entry 4411 in the panel certificates modulo 73. -/
noncomputable def e73x4411 : Entry := ⟨((-153,960,-504),(96,-495,-972),(-1080,-180,-15)),0,2,8⟩
/-- Rotation entry 4412 in the panel certificates modulo 73. -/
noncomputable def e73x4412 : Entry := ⟨((-936,135,552),(-540,120,-945),(177,1080,36)),0,2,41⟩
/-- Rotation entry 4413 in the panel certificates modulo 73. -/
noncomputable def e73x4413 : Entry := ⟨((670,355,790),(685,394,-758),(530,-958,-19)),1,5,8⟩
/-- Rotation entry 4414 in the panel certificates modulo 73. -/
noncomputable def e73x4414 : Entry := ⟨((-922,205,554),(-590,-370,-845),(-29,1010,-422)),3,2,43⟩
/-- Rotation entry 4415 in the panel certificates modulo 73. -/
noncomputable def e73x4415 : Entry := ⟨((-595,-650,650),(-650,-250,-845),(-650,845,250)),3,0,14⟩
/-- Rotation entry 4416 in the panel certificates modulo 73. -/
noncomputable def e73x4416 : Entry := ⟨((-1080,-177,-36),(-135,936,-552),(-120,540,945)),0,5,24⟩
/-- Rotation entry 4417 in the panel certificates modulo 73. -/
noncomputable def e73x4417 : Entry := ⟨((-835,230,-670),(530,890,-355),(-470,595,790)),1,0,36⟩
/-- Rotation entry 4418 in the panel certificates modulo 73. -/
noncomputable def e73x4418 : Entry := ⟨((0,825,720),(657,-576,660),(876,432,-495)),0,4,17⟩
/-- Rotation entry 4419 in the panel certificates modulo 73. -/
noncomputable def e73x4419 : Entry := ⟨((540,855,-420),(663,-684,-540),(684,-12,855)),0,4,24⟩
/-- Rotation entry 4420 in the panel certificates modulo 73. -/
noncomputable def e73x4420 : Entry := ⟨((-135,1080,120),(936,177,-540),(-552,36,-945)),0,4,70⟩
/-- Rotation entry 4421 in the panel certificates modulo 73. -/
noncomputable def e73x4421 : Entry := ⟨((-120,135,1080),(756,792,-15),(-783,744,-180)),0,4,74⟩
/-- Rotation entry 4422 in the panel certificates modulo 73. -/
noncomputable def e73x4422 : Entry := ⟨((-755,310,730),(-70,-1030,365),(790,205,730)),1,0,1⟩
/-- Rotation entry 4423 in the panel certificates modulo 73. -/
noncomputable def e73x4423 : Entry := ⟨((-1030,70,365),(205,-790,730),(310,755,730)),3,0,1⟩
/-- Rotation entry 4424 in the panel certificates modulo 73. -/
noncomputable def e73x4424 : Entry := ⟨((-636,-252,855),(873,36,660),(-180,1065,180)),0,4,8⟩
/-- Rotation entry 4425 in the panel certificates modulo 73. -/
noncomputable def e73x4425 : Entry := ⟨((-530,250,925),(125,-1030,350),(-950,-275,-470)),1,0,34⟩
/-- Rotation entry 4426 in the panel certificates modulo 73. -/
noncomputable def e73x4426 : Entry := ⟨((-925,350,470),(-530,-125,-950),(250,1030,-275)),1,0,49⟩
/-- Rotation entry 4427 in the panel certificates modulo 73. -/
noncomputable def e73x4427 : Entry := ⟨((-70,790,755),(365,730,-730),(1030,-205,310)),3,0,39⟩
/-- Rotation entry 4428 in the panel certificates modulo 73. -/
noncomputable def e73x4428 : Entry := ⟨((370,35,1030),(205,1070,-110),(-1010,230,355)),3,0,46⟩
/-- Rotation entry 4429 in the panel certificates modulo 73. -/
noncomputable def e73x4429 : Entry := ⟨((-770,755,190),(-685,-530,-670),(370,590,-845)),3,0,49⟩
/-- Rotation entry 4430 in the panel certificates modulo 73. -/
noncomputable def e73x4430 : Entry := ⟨((-180,495,960),(-288,-960,441),(1041,-180,288)),0,2,62⟩
/-- Rotation entry 4431 in the panel certificates modulo 73. -/
noncomputable def e73x4431 : Entry := ⟨((855,660,-180),(-252,36,-1065),(-636,873,180)),0,4,62⟩
/-- Rotation entry 4432 in the panel certificates modulo 73. -/
noncomputable def e73x4432 : Entry := ⟨((-180,495,960),(15,-972,504),(-1080,-96,-153)),0,5,62⟩
/-- Rotation entry 4433 in the panel certificates modulo 73. -/
noncomputable def e73x4433 : Entry := ⟨((-720,825,0),(0,0,1095),(-825,-720,0)),0,0,1⟩
/-- Rotation entry 4434 in the panel certificates modulo 73. -/
noncomputable def e73x4434 : Entry := ⟨((355,1030,-110),(230,35,1070),(1010,-370,-205)),1,0,26⟩
/-- Rotation entry 4435 in the panel certificates modulo 73. -/
noncomputable def e73x4435 : Entry := ⟨((-730,730,365),(-205,310,-1030),(-790,-755,-70)),3,0,36⟩
/-- Rotation entry 4436 in the panel certificates modulo 73. -/
noncomputable def e73x4436 : Entry := ⟨((-36,1080,177),(552,-135,936),(-945,-120,540)),0,2,36⟩
/-- Rotation entry 4437 in the panel certificates modulo 73. -/
noncomputable def e73x4437 : Entry := ⟨((180,744,-783),(-15,-792,-756),(1080,-135,120)),0,5,68⟩
/-- Rotation entry 4438 in the panel certificates modulo 73. -/
noncomputable def e73x4438 : Entry := ⟨((-275,194,1042),(-250,-1058,131),(1030,-205,310)),3,5,39⟩
/-- Rotation entry 4439 in the panel certificates modulo 73. -/
noncomputable def e73x4439 : Entry := ⟨((-1030,250,275),(-355,-422,-946),(110,979,-478)),3,5,50⟩
/-- Rotation entry 4440 in the panel certificates modulo 73. -/
noncomputable def e73x4440 : Entry := ⟨((890,637,-34),(595,-850,-350),(230,-266,1037)),3,5,72⟩
/-- Rotation entry 4441 in the panel certificates modulo 73. -/
noncomputable def e73x4441 : Entry := ⟨((-180,1080,-15),(744,135,792),(783,120,-756)),0,2,16⟩
/-- Rotation entry 4442 in the panel certificates modulo 73. -/
noncomputable def e73x4442 : Entry := ⟨((-850,637,266),(-595,-890,230),(350,34,1037)),3,5,8⟩
/-- Rotation entry 4443 in the panel certificates modulo 73. -/
noncomputable def e73x4443 : Entry := ⟨((-1041,180,-288),(-288,-960,441),(180,-495,-960)),0,2,62⟩
/-- Rotation entry 4444 in the panel certificates modulo 73. -/
noncomputable def e73x4444 : Entry := ⟨((-960,-495,-180),(153,96,-1080),(-504,972,15)),0,4,66⟩
/-- Rotation entry 4445 in the panel certificates modulo 73. -/
noncomputable def e73x4445 : Entry := ⟨((365,-730,730),(730,730,365),(730,-365,-730)),2,0,0⟩
/-- Rotation entry 4446 in the panel certificates modulo 73. -/
noncomputable def e73x4446 : Entry := ⟨((1022,365,146),(146,-730,803),(365,-730,-730)),1,2,0⟩
/-- Rotation entry 4447 in the panel certificates modulo 73. -/
noncomputable def e73x4447 : Entry := ⟨((15,-180,1080),(1080,180,15),(180,-1065,-180)),0,0,8⟩
/-- Rotation entry 4448 in the panel certificates modulo 73. -/
noncomputable def e73x4448 : Entry := ⟨((1080,-180,15),(15,180,1080),(180,1065,-180)),0,0,10⟩
/-- Rotation entry 4449 in the panel certificates modulo 73. -/
noncomputable def e73x4449 : Entry := ⟨((-120,-540,945),(-540,855,420),(945,420,360)),0,0,31⟩
/-- Rotation entry 4450 in the panel certificates modulo 73. -/
noncomputable def e73x4450 : Entry := ⟨((855,420,540),(420,360,-945),(540,-945,-120)),0,0,42⟩
/-- Rotation entry 4451 in the panel certificates modulo 73. -/
noncomputable def e73x4451 : Entry := ⟨((470,-835,530),(-595,230,890),(-790,-670,-355)),1,0,12⟩
/-- Rotation entry 4452 in the panel certificates modulo 73. -/
noncomputable def e73x4452 : Entry := ⟨((-355,-790,-670),(530,470,-835),(890,-595,230)),1,0,15⟩
/-- Rotation entry 4453 in the panel certificates modulo 73. -/
noncomputable def e73x4453 : Entry := ⟨((365,-730,-730),(1030,205,310),(-70,-790,755)),1,0,20⟩
/-- Rotation entry 4454 in the panel certificates modulo 73. -/
noncomputable def e73x4454 : Entry := ⟨((530,-355,890),(-835,-670,230),(-470,790,595)),1,0,23⟩
/-- Rotation entry 4455 in the panel certificates modulo 73. -/
noncomputable def e73x4455 : Entry := ⟨((355,-110,1030),(1010,-205,-370),(-230,-1070,-35)),1,0,32⟩
/-- Rotation entry 4456 in the panel certificates modulo 73. -/
noncomputable def e73x4456 : Entry := ⟨((-125,-950,-530),(-1030,275,-250),(-350,-470,925)),1,0,47⟩
/-- Rotation entry 4457 in the panel certificates modulo 73. -/
noncomputable def e73x4457 : Entry := ⟨((530,125,950),(-250,-1030,275),(925,-350,-470)),1,0,49⟩
/-- Rotation entry 4458 in the panel certificates modulo 73. -/
noncomputable def e73x4458 : Entry := ⟨((-755,-770,190),(-590,370,-845),(530,-685,-670)),1,0,51⟩
/-- Rotation entry 4459 in the panel certificates modulo 73. -/
noncomputable def e73x4459 : Entry := ⟨((190,-755,-770),(-670,530,-685),(-845,-590,370)),1,0,57⟩
/-- Rotation entry 4460 in the panel certificates modulo 73. -/
noncomputable def e73x4460 : Entry := ⟨((1070,-205,110),(35,-370,-1030),(230,1010,-355)),1,0,60⟩
/-- Rotation entry 4461 in the panel certificates modulo 73. -/
noncomputable def e73x4461 : Entry := ⟨((945,-540,-120),(120,432,-999),(-540,-849,-432)),0,5,37⟩
/-- Rotation entry 4462 in the panel certificates modulo 73. -/
noncomputable def e73x4462 : Entry := ⟨((1065,252,36),(180,-636,-873),(180,-855,660)),0,5,45⟩
/-- Rotation entry 4463 in the panel certificates modulo 73. -/
noncomputable def e73x4463 : Entry := ⟨((-230,-1037,-266),(-595,350,-850),(890,-34,-637)),1,5,74⟩
/-- Rotation entry 4464 in the panel certificates modulo 73. -/
noncomputable def e73x4464 : Entry := ⟨((420,-855,540),(945,540,120),(360,-420,-945)),0,0,32⟩
/-- Rotation entry 4465 in the panel certificates modulo 73. -/
noncomputable def e73x4465 : Entry := ⟨((-790,-730,-205),(-755,730,310),(70,-365,1030)),1,0,2⟩
/-- Rotation entry 4466 in the panel certificates modulo 73. -/
noncomputable def e73x4466 : Entry := ⟨((250,-845,-650),(650,650,-595),(845,-250,650)),1,0,6⟩
/-- Rotation entry 4467 in the panel certificates modulo 73. -/
noncomputable def e73x4467 : Entry := ⟨((-130,-595,-910),(-70,-910,605),(1085,-130,-70)),1,0,43⟩
/-- Rotation entry 4468 in the panel certificates modulo 73. -/
noncomputable def e73x4468 : Entry := ⟨((-250,-1030,275),(530,125,950),(-925,350,470)),1,0,49⟩
/-- Rotation entry 4469 in the panel certificates modulo 73. -/
noncomputable def e73x4469 : Entry := ⟨((-530,-755,-590),(-685,770,-370),(670,190,-845)),1,0,72⟩
/-- Rotation entry 4470 in the panel certificates modulo 73. -/
noncomputable def e73x4470 : Entry := ⟨((-115,-770,770),(-770,605,490),(770,490,605)),3,0,15⟩
/-- Rotation entry 4471 in the panel certificates modulo 73. -/
noncomputable def e73x4471 : Entry := ⟨((250,-925,-530),(-275,470,-950),(1030,350,-125)),3,0,37⟩
/-- Rotation entry 4472 in the panel certificates modulo 73. -/
noncomputable def e73x4472 : Entry := ⟨((110,-1070,-205),(-1030,-35,-370),(-355,-230,1010)),3,0,45⟩
/-- Rotation entry 4473 in the panel certificates modulo 73. -/
noncomputable def e73x4473 : Entry := ⟨((-70,-605,-910),(-1085,-70,130),(130,-910,595)),3,0,47⟩
/-- Rotation entry 4474 in the panel certificates modulo 73. -/
noncomputable def e73x4474 : Entry := ⟨((470,-350,-925),(-950,125,-530),(-275,-1030,250)),3,0,57⟩
/-- Rotation entry 4475 in the panel certificates modulo 73. -/
noncomputable def e73x4475 : Entry := ⟨((-70,-1085,-130),(605,70,-910),(-910,130,-595)),3,0,60⟩
/-- Rotation entry 4476 in the panel certificates modulo 73. -/
noncomputable def e73x4476 : Entry := ⟨((1030,-370,-35),(110,205,1070),(-355,-1010,230)),3,0,66⟩
/-- Rotation entry 4477 in the panel certificates modulo 73. -/
noncomputable def e73x4477 : Entry := ⟨((972,-180,471),(-279,660,828),(420,855,-540)),0,2,37⟩
/-- Rotation entry 4478 in the panel certificates modulo 73. -/
noncomputable def e73x4478 : Entry := ⟨((960,-180,-495),(153,1080,-96),(504,15,972)),0,2,45⟩
/-- Rotation entry 4479 in the panel certificates modulo 73. -/
noncomputable def e73x4479 : Entry := ⟨((792,-15,756),(135,1080,-120),(744,-180,-783)),0,2,74⟩
/-- Rotation entry 4480 in the panel certificates modulo 73. -/
noncomputable def e73x4480 : Entry := ⟨((855,636,-252),(180,180,1065),(660,-873,36)),0,5,6⟩
/-- Rotation entry 4481 in the panel certificates modulo 73. -/
noncomputable def e73x4481 : Entry := ⟨((-120,-756,-783),(-1080,-15,180),(135,-792,744)),0,5,12⟩
/-- Rotation entry 4482 in the panel certificates modulo 73. -/
noncomputable def e73x4482 : Entry := ⟨((-180,-855,660),(-1065,252,36),(180,636,873)),0,5,48⟩
/-- Rotation entry 4483 in the panel certificates modulo 73. -/
noncomputable def e73x4483 : Entry := ⟨((495,-720,-660),(-660,-792,369),(-720,231,-792)),0,5,66⟩
/-- Rotation entry 4484 in the panel certificates modulo 73. -/
noncomputable def e73x4484 : Entry := ⟨((-15,-792,-756),(180,744,-783),(-1080,135,-120)),0,5,68⟩
/-- Rotation entry 4485 in the panel certificates modulo 73. -/
noncomputable def e73x4485 : Entry := ⟨((15,-792,-756),(-180,744,-783),(-1080,-135,120)),0,5,69⟩
/-- Rotation entry 4486 in the panel certificates modulo 73. -/
noncomputable def e73x4486 : Entry := ⟨((730,365,730),(730,146,-803),(365,-1022,146)),3,6,0⟩
/-- Rotation entry 4487 in the panel certificates modulo 73. -/
noncomputable def e73x4487 : Entry := ⟨((360,-945,-420),(-420,-540,855),(945,120,540)),0,0,26⟩
/-- Rotation entry 4488 in the panel certificates modulo 73. -/
noncomputable def e73x4488 : Entry := ⟨((1080,-120,-135),(135,1080,120),(-120,135,-1080)),0,0,67⟩
/-- Rotation entry 4489 in the panel certificates modulo 73. -/
noncomputable def e73x4489 : Entry := ⟨((120,-1080,135),(-135,120,1080),(1080,135,120)),0,0,73⟩
/-- Rotation entry 4490 in the panel certificates modulo 73. -/
noncomputable def e73x4490 : Entry := ⟨((1030,-250,-275),(-125,530,-950),(350,925,470)),3,0,50⟩
/-- Rotation entry 4491 in the panel certificates modulo 73. -/
noncomputable def e73x4491 : Entry := ⟨((-180,-15,-1080),(495,972,-96),(960,-504,-153)),0,6,15⟩
/-- Rotation entry 4492 in the panel certificates modulo 73. -/
noncomputable def e73x4492 : Entry := ⟨((15,-972,-504),(180,-495,960),(-1080,-96,153)),0,6,60⟩
/-- Rotation entry 4493 in the panel certificates modulo 73. -/
noncomputable def e73x4493 : Entry := ⟨((-120,-1080,-135),(-945,36,552),(540,-177,936)),0,6,68⟩
/-- Rotation entry 4494 in the panel certificates modulo 73. -/
noncomputable def e73x4494 : Entry := ⟨((15,-756,-792),(180,783,-744),(-1080,120,-135)),0,6,74⟩
/-- Rotation entry 4495 in the panel certificates modulo 73. -/
noncomputable def e73x4495 : Entry := ⟨((650,307,-826),(-595,910,-130),(-650,-526,-707)),3,6,64⟩
/-- Rotation entry 4496 in the panel certificates modulo 73. -/
noncomputable def e73x4496 : Entry := ⟨((1010,205,-370),(-230,1070,-35),(-355,-110,-1030)),3,0,23⟩
/-- Rotation entry 4497 in the panel certificates modulo 73. -/
noncomputable def e73x4497 : Entry := ⟨((1030,125,-350),(-275,950,-470),(-250,-530,-925)),3,0,26⟩
/-- Rotation entry 4498 in the panel certificates modulo 73. -/
noncomputable def e73x4498 : Entry := ⟨((0,-228,-1071),(-1095,0,0),(0,-1071,228)),0,6,17⟩
/-- Rotation entry 4499 in the panel certificates modulo 73. -/
noncomputable def e73x4499 : Entry := ⟨((755,70,-790),(730,365,730),(310,-1030,205)),3,0,24⟩
/-- Rotation entry 4500 in the panel certificates modulo 73. -/
noncomputable def e73x4500 : Entry := ⟨((-250,-275,-1030),(-530,950,-125),(-925,-470,350)),3,0,48⟩
/-- Rotation entry 4501 in the panel certificates modulo 73. -/
noncomputable def e73x4501 : Entry := ⟨((-685,-530,-670),(-770,755,190),(-370,-590,845)),3,0,49⟩
/-- Rotation entry 4502 in the panel certificates modulo 73. -/
noncomputable def e73x4502 : Entry := ⟨((670,-685,-530),(-190,-770,755),(845,370,590)),3,0,61⟩
/-- Rotation entry 4503 in the panel certificates modulo 73. -/
noncomputable def e73x4503 : Entry := ⟨((1065,180,-180),(252,-855,636),(-36,-660,-873)),0,2,15⟩
/-- Rotation entry 4504 in the panel certificates modulo 73. -/
noncomputable def e73x4504 : Entry := ⟨((684,540,-663),(-855,420,-540),(12,-855,-684)),0,2,21⟩
/-- Rotation entry 4505 in the panel certificates modulo 73. -/
noncomputable def e73x4505 : Entry := ⟨((-36,-1065,252),(-873,180,636),(660,180,855)),0,2,50⟩
/-- Rotation entry 4506 in the panel certificates modulo 73. -/
noncomputable def e73x4506 : Entry := ⟨((471,-540,828),(972,420,-279),(180,-855,-660)),0,2,64⟩
/-- Rotation entry 4507 in the panel certificates modulo 73. -/
noncomputable def e73x4507 : Entry := ⟨((-135,120,-1080),(-552,-945,-36),(936,-540,-177)),0,2,69⟩
/-- Rotation entry 4508 in the panel certificates modulo 73. -/
noncomputable def e73x4508 : Entry := ⟨((730,-730,365),(365,730,730),(730,365,-730)),4,0,0⟩
/-- Rotation entry 4509 in the panel certificates modulo 73. -/
noncomputable def e73x4509 : Entry := ⟨((540,-945,120),(420,360,945),(855,420,-540)),0,0,20⟩
/-- Rotation entry 4510 in the panel certificates modulo 73. -/
noncomputable def e73x4510 : Entry := ⟨((180,495,-960),(-660,-720,-495),(855,-660,-180)),0,0,57⟩
/-- Rotation entry 4511 in the panel certificates modulo 73. -/
noncomputable def e73x4511 : Entry := ⟨((-755,-790,70),(-730,730,365),(-310,205,-1030)),3,0,35⟩
/-- Rotation entry 4512 in the panel certificates modulo 73. -/
noncomputable def e73x4512 : Entry := ⟨((950,-530,125),(-275,-250,1030),(-470,-925,-350)),3,0,58⟩
/-- Rotation entry 4513 in the panel certificates modulo 73. -/
noncomputable def e73x4513 : Entry := ⟨((-360,-945,420),(231,360,1008),(1008,-420,-81)),0,2,33⟩
/-- Rotation entry 4514 in the panel certificates modulo 73. -/
noncomputable def e73x4514 : Entry := ⟨((-540,120,-945),(-936,135,552),(-177,-1080,-36)),0,2,41⟩
/-- Rotation entry 4515 in the panel certificates modulo 73. -/
noncomputable def e73x4515 : Entry := ⟨((825,0,-720),(-720,0,-825),(0,-1095,0)),0,0,3⟩
/-- Rotation entry 4516 in the panel certificates modulo 73. -/
noncomputable def e73x4516 : Entry := ⟨((355,-790,670),(-890,-595,-230),(530,-470,-835)),3,0,13⟩
/-- Rotation entry 4517 in the panel certificates modulo 73. -/
noncomputable def e73x4517 : Entry := ⟨((96,-495,-972),(-153,960,-504),(1080,180,15)),0,2,8⟩
/-- Rotation entry 4518 in the panel certificates modulo 73. -/
noncomputable def e73x4518 : Entry := ⟨((-288,-960,441),(-180,495,960),(-1041,180,-288)),0,2,62⟩
/-- Rotation entry 4519 in the panel certificates modulo 73. -/
noncomputable def e73x4519 : Entry := ⟨((177,-540,936),(1080,120,-135),(36,-945,-552)),0,2,71⟩
/-- Rotation entry 4520 in the panel certificates modulo 73. -/
noncomputable def e73x4520 : Entry := ⟨((770,-605,-490),(547,-70,946),(-554,-910,253)),3,2,15⟩
/-- Rotation entry 4521 in the panel certificates modulo 73. -/
noncomputable def e73x4521 : Entry := ⟨((-58,-230,-1069),(845,670,-190),(-694,835,-142)),3,2,68⟩
/-- Rotation entry 4522 in the panel certificates modulo 73. -/
noncomputable def e73x4522 : Entry := ⟨((-120,-432,-999),(-945,540,-120),(540,849,-432)),0,6,23⟩
/-- Rotation entry 4523 in the panel certificates modulo 73. -/
noncomputable def e73x4523 : Entry := ⟨((-755,-730,310),(-790,730,-205),(70,365,1030)),3,0,2⟩
/-- Rotation entry 4524 in the panel certificates modulo 73. -/
noncomputable def e73x4524 : Entry := ⟨((945,-540,120),(-120,-432,-999),(-540,-849,432)),0,6,23⟩
/-- Rotation entry 4525 in the panel certificates modulo 73. -/
noncomputable def e73x4525 : Entry := ⟨((-540,-177,936),(945,36,552),(120,-1080,-135)),0,6,69⟩
/-- Rotation entry 4526 in the panel certificates modulo 73. -/
noncomputable def e73x4526 : Entry := ⟨((-15,-792,756),(-1080,135,120),(180,744,783)),0,6,72⟩
/-- Rotation entry 4527 in the panel certificates modulo 73. -/
noncomputable def e73x4527 : Entry := ⟨((755,-310,-730),(-790,-205,-730),(-70,-1030,365)),1,0,1⟩
/-- Rotation entry 4528 in the panel certificates modulo 73. -/
noncomputable def e73x4528 : Entry := ⟨((595,-650,-650),(-650,250,-845),(-650,-845,250)),1,0,16⟩
/-- Rotation entry 4529 in the panel certificates modulo 73. -/
noncomputable def e73x4529 : Entry := ⟨((350,-1030,125),(470,275,950),(-925,-250,530)),1,0,21⟩
/-- Rotation entry 4530 in the panel certificates modulo 73. -/
noncomputable def e73x4530 : Entry := ⟨((755,-70,-790),(-730,365,-730),(-310,-1030,-205)),1,0,31⟩
/-- Rotation entry 4531 in the panel certificates modulo 73. -/
noncomputable def e73x4531 : Entry := ⟨((-530,-125,-950),(-925,350,470),(-250,-1030,275)),1,0,49⟩
/-- Rotation entry 4532 in the panel certificates modulo 73. -/
noncomputable def e73x4532 : Entry := ⟨((-755,-590,-530),(-190,845,-670),(770,-370,-685)),1,0,68⟩
/-- Rotation entry 4533 in the panel certificates modulo 73. -/
noncomputable def e73x4533 : Entry := ⟨((420,-945,360),(-1008,-360,231),(-81,-420,-1008)),0,2,19⟩
/-- Rotation entry 4534 in the panel certificates modulo 73. -/
noncomputable def e73x4534 : Entry := ⟨((540,-432,-849),(120,999,-432),(945,120,540)),0,6,26⟩
/-- Rotation entry 4535 in the panel certificates modulo 73. -/
noncomputable def e73x4535 : Entry := ⟨((-420,-855,540),(-855,-12,-684),(540,-684,-663)),0,6,37⟩
/-- Rotation entry 4536 in the panel certificates modulo 73. -/
noncomputable def e73x4536 : Entry := ⟨((-495,-660,-720),(660,369,-792),(720,-792,231)),0,6,45⟩
/-- Rotation entry 4537 in the panel certificates modulo 73. -/
noncomputable def e73x4537 : Entry := ⟨((790,70,-755),(602,605,686),(461,-910,398)),1,2,37⟩
/-- Rotation entry 4538 in the panel certificates modulo 73. -/
noncomputable def e73x4538 : Entry := ⟨((-230,-614,877),(-1010,-173,-386),(355,-890,-530)),1,6,19⟩
/-- Rotation entry 4539 in the panel certificates modulo 73. -/
noncomputable def e73x4539 : Entry := ⟨((670,-230,835),(-355,890,530),(-790,-595,470)),1,0,19⟩
/-- Rotation entry 4540 in the panel certificates modulo 73. -/
noncomputable def e73x4540 : Entry := ⟨((1065,-36,-252),(180,873,636),(-180,660,-855)),0,6,66⟩
/-- Rotation entry 4541 in the panel certificates modulo 73. -/
noncomputable def e73x4541 : Entry := ⟨((-845,-250,-650),(-650,650,595),(-250,-845,650)),3,0,12⟩
/-- Rotation entry 4542 in the panel certificates modulo 73. -/
noncomputable def e73x4542 : Entry := ⟨((130,70,-1085),(-910,605,-70),(-595,-910,-130)),1,0,48⟩
/-- Rotation entry 4543 in the panel certificates modulo 73. -/
noncomputable def e73x4543 : Entry := ⟨((205,-110,-1070),(-1010,355,-230),(370,1030,-35)),1,0,50⟩
/-- Rotation entry 4544 in the panel certificates modulo 73. -/
noncomputable def e73x4544 : Entry := ⟨((605,-910,-70),(70,130,-1085),(910,595,130)),1,0,61⟩
/-- Rotation entry 4545 in the panel certificates modulo 73. -/
noncomputable def e73x4545 : Entry := ⟨((275,-1030,-250),(-950,-125,-530),(470,350,-925)),1,0,62⟩
/-- Rotation entry 4546 in the panel certificates modulo 73. -/
noncomputable def e73x4546 : Entry := ⟨((350,-850,-595),(595,-350,850),(850,595,-350)),1,0,74⟩
/-- Rotation entry 4547 in the panel certificates modulo 73. -/
noncomputable def e73x4547 : Entry := ⟨((130,70,-1085),(910,-605,70),(-595,-910,-130)),1,0,48⟩
/-- Rotation entry 4548 in the panel certificates modulo 73. -/
noncomputable def e73x4548 : Entry := ⟨((-190,-770,755),(-670,685,530),(-845,-370,-590)),3,0,61⟩
/-- Rotation entry 4549 in the panel certificates modulo 73. -/
noncomputable def e73x4549 : Entry := ⟨((-360,-420,945),(903,360,504),(504,-945,-228)),0,2,23⟩
/-- Rotation entry 4550 in the panel certificates modulo 73. -/
noncomputable def e73x4550 : Entry := ⟨((205,-110,-1070),(-310,1037,-166),(-1030,-334,-163)),1,6,50⟩
/-- Rotation entry 4551 in the panel certificates modulo 73. -/
noncomputable def e73x4551 : Entry := ⟨((118,-925,574),(-749,350,718),(790,470,595)),3,2,21⟩
/-- Rotation entry 4552 in the panel certificates modulo 73. -/
noncomputable def e73x4552 : Entry := ⟨((925,-470,-350),(250,-275,1030),(-530,-950,-125)),1,0,64⟩
/-- Rotation entry 4553 in the panel certificates modulo 73. -/
noncomputable def e73x4553 : Entry := ⟨((-15,-1080,180),(-756,-120,-783),(-792,135,744)),0,2,11⟩
/-- Rotation entry 4554 in the panel certificates modulo 73. -/
noncomputable def e73x4554 : Entry := ⟨((504,360,-903),(-945,420,-360),(-228,-945,-504)),0,2,24⟩
/-- Rotation entry 4555 in the panel certificates modulo 73. -/
noncomputable def e73x4555 : Entry := ⟨((-670,-355,-790),(230,890,-595),(-835,530,470)),1,0,8⟩
/-- Rotation entry 4556 in the panel certificates modulo 73. -/
noncomputable def e73x4556 : Entry := ⟨((-770,-605,490),(-115,770,770),(770,-490,605)),1,0,13⟩
/-- Rotation entry 4557 in the panel certificates modulo 73. -/
noncomputable def e73x4557 : Entry := ⟨((670,-845,190),(685,370,-770),(530,590,755)),1,0,67⟩
/-- Rotation entry 4558 in the panel certificates modulo 73. -/
noncomputable def e73x4558 : Entry := ⟨((-540,-855,-420),(471,180,-972),(828,-660,279)),0,2,38⟩
/-- Rotation entry 4559 in the panel certificates modulo 73. -/
noncomputable def e73x4559 : Entry := ⟨((-288,-960,441),(-1041,180,-288),(-180,495,960)),0,2,62⟩
/-- Rotation entry 4560 in the panel certificates modulo 73. -/
noncomputable def e73x4560 : Entry := ⟨((855,-636,252),(-180,180,1065),(660,873,-36)),0,5,11⟩
/-- Rotation entry 4561 in the panel certificates modulo 73. -/
noncomputable def e73x4561 : Entry := ⟨((945,-420,-360),(420,81,1008),(-360,-1008,231)),0,5,38⟩
/-- Rotation entry 4562 in the panel certificates modulo 73. -/
noncomputable def e73x4562 : Entry := ⟨((180,-855,660),(-1065,-252,-36),(180,-636,-873)),0,5,45⟩
/-- Rotation entry 4563 in the panel certificates modulo 73. -/
noncomputable def e73x4563 : Entry := ⟨((495,-960,-180),(960,441,288),(180,288,-1041)),0,5,50⟩
/-- Rotation entry 4564 in the panel certificates modulo 73. -/
noncomputable def e73x4564 : Entry := ⟨((15,-972,504),(-180,495,960),(1080,96,153)),0,5,62⟩
/-- Rotation entry 4565 in the panel certificates modulo 73. -/
noncomputable def e73x4565 : Entry := ⟨((266,-850,-637),(-1037,-350,34),(-230,595,-890)),1,2,11⟩
/-- Rotation entry 4566 in the panel certificates modulo 73. -/
noncomputable def e73x4566 : Entry := ⟨((-670,230,-835),(-790,-595,470),(355,-890,-530)),1,0,19⟩
/-- Rotation entry 4567 in the panel certificates modulo 73. -/
noncomputable def e73x4567 : Entry := ⟨((960,-180,-495),(-504,-15,-972),(-153,-1080,96)),0,2,45⟩
/-- Rotation entry 4568 in the panel certificates modulo 73. -/
noncomputable def e73x4568 : Entry := ⟨((-685,-166,-838),(-530,925,250),(-670,-562,659)),1,5,24⟩
/-- Rotation entry 4569 in the panel certificates modulo 73. -/
noncomputable def e73x4569 : Entry := ⟨((855,-684,-12),(420,540,-855),(540,663,684)),0,5,26⟩
/-- Rotation entry 4570 in the panel certificates modulo 73. -/
noncomputable def e73x4570 : Entry := ⟨((-730,-730,365),(-730,365,-730),(-365,730,730)),1,0,0⟩
/-- Rotation entry 4571 in the panel certificates modulo 73. -/
noncomputable def e73x4571 : Entry := ⟨((-755,-530,-590),(-770,685,370),(190,670,-845)),1,0,71⟩
/-- Rotation entry 4572 in the panel certificates modulo 73. -/
noncomputable def e73x4572 : Entry := ⟨((-602,-605,-686),(790,70,-755),(-461,910,-398)),1,2,37⟩
/-- Rotation entry 4573 in the panel certificates modulo 73. -/
noncomputable def e73x4573 : Entry := ⟨((-730,-730,365),(205,310,1030),(790,-755,70)),1,0,27⟩
/-- Rotation entry 4574 in the panel certificates modulo 73. -/
noncomputable def e73x4574 : Entry := ⟨((490,-605,-770),(770,770,-115),(-605,490,-770)),1,0,5⟩
/-- Rotation entry 4575 in the panel certificates modulo 73. -/
noncomputable def e73x4575 : Entry := ⟨((470,-595,-790),(835,-230,670),(-530,-890,355)),1,0,36⟩
/-- Rotation entry 4576 in the panel certificates modulo 73. -/
noncomputable def e73x4576 : Entry := ⟨((-660,-873,36),(-180,180,1065),(-855,636,-252)),0,5,11⟩
/-- Rotation entry 4577 in the panel certificates modulo 73. -/
noncomputable def e73x4577 : Entry := ⟨((1080,-120,-135),(15,-756,792),(-180,-783,-744)),0,5,67⟩
/-- Rotation entry 4578 in the panel certificates modulo 73. -/
noncomputable def e73x4578 : Entry := ⟨((-1010,355,-230),(205,-110,-1070),(-370,-1030,35)),1,0,50⟩
/-- Rotation entry 4579 in the panel certificates modulo 73. -/
noncomputable def e73x4579 : Entry := ⟨((803,-730,-146),(146,365,-1022),(-730,-730,-365)),2,2,0⟩
/-- Rotation entry 4580 in the panel certificates modulo 73. -/
noncomputable def e73x4580 : Entry := ⟨((-205,-730,-790),(310,730,-755),(-1030,365,-70)),1,0,3⟩
/-- Rotation entry 4581 in the panel certificates modulo 73. -/
noncomputable def e73x4581 : Entry := ⟨((925,-530,-250),(470,950,-275),(-350,-125,-1030)),2,0,19⟩
/-- Rotation entry 4582 in the panel certificates modulo 73. -/
noncomputable def e73x4582 : Entry := ⟨((-1030,-370,-35),(-355,1010,-230),(110,-205,-1070)),2,0,63⟩
/-- Rotation entry 4583 in the panel certificates modulo 73. -/
noncomputable def e73x4583 : Entry := ⟨((-850,-595,-350),(-595,350,850),(350,-850,595)),2,0,67⟩
/-- Rotation entry 4584 in the panel certificates modulo 73. -/
noncomputable def e73x4584 : Entry := ⟨((432,-825,576),(-876,0,657),(-495,-720,-660)),0,2,63⟩
/-- Rotation entry 4585 in the panel certificates modulo 73. -/
noncomputable def e73x4585 : Entry := ⟨((-36,-945,552),(177,540,936),(1080,-120,-135)),0,2,67⟩
/-- Rotation entry 4586 in the panel certificates modulo 73. -/
noncomputable def e73x4586 : Entry := ⟨((135,-744,-792),(1080,180,15),(120,-783,756)),0,5,8⟩
/-- Rotation entry 4587 in the panel certificates modulo 73. -/
noncomputable def e73x4587 : Entry := ⟨((-660,-279,828),(855,-420,540),(-180,-972,-471)),0,5,21⟩
/-- Rotation entry 4588 in the panel certificates modulo 73. -/
noncomputable def e73x4588 : Entry := ⟨((-720,-231,792),(660,-792,369),(-495,-720,-660)),0,5,63⟩
/-- Rotation entry 4589 in the panel certificates modulo 73. -/
noncomputable def e73x4589 : Entry := ⟨((-720,231,-792),(-660,-792,369),(495,-720,-660)),0,5,66⟩
/-- Rotation entry 4590 in the panel certificates modulo 73. -/
noncomputable def e73x4590 : Entry := ⟨((-1080,120,135),(180,783,744),(15,-756,792)),0,5,67⟩
/-- Rotation entry 4591 in the panel certificates modulo 73. -/
noncomputable def e73x4591 : Entry := ⟨((806,-595,-442),(-442,-910,419),(-595,-130,-910)),1,2,66⟩
/-- Rotation entry 4592 in the panel certificates modulo 73. -/
noncomputable def e73x4592 : Entry := ⟨((-803,-730,146),(-730,730,-365),(146,-365,-1022)),4,2,0⟩
/-- Rotation entry 4593 in the panel certificates modulo 73. -/
noncomputable def e73x4593 : Entry := ⟨((770,-115,-770),(605,770,490),(490,-770,605)),2,0,8⟩
/-- Rotation entry 4594 in the panel certificates modulo 73. -/
noncomputable def e73x4594 : Entry := ⟨((890,-355,-530),(595,790,470),(230,-670,835)),2,0,24⟩
/-- Rotation entry 4595 in the panel certificates modulo 73. -/
noncomputable def e73x4595 : Entry := ⟨((-275,-950,470),(-250,530,925),(1030,-125,350)),2,0,27⟩
/-- Rotation entry 4596 in the panel certificates modulo 73. -/
noncomputable def e73x4596 : Entry := ⟨((-355,-1030,-110),(-230,-35,1070),(1010,-370,205)),2,0,36⟩
/-- Rotation entry 4597 in the panel certificates modulo 73. -/
noncomputable def e73x4597 : Entry := ⟨((-530,-950,125),(925,-470,350),(250,-275,-1030)),2,0,45⟩
/-- Rotation entry 4598 in the panel certificates modulo 73. -/
noncomputable def e73x4598 : Entry := ⟨((770,-190,-755),(-370,845,-590),(-685,-670,-530)),2,0,64⟩
/-- Rotation entry 4599 in the panel certificates modulo 73. -/
noncomputable def e73x4599 : Entry := ⟨((845,-670,190),(590,530,-755),(-370,-685,-770)),2,0,69⟩
/-- Rotation entry 4600 in the panel certificates modulo 73. -/
noncomputable def e73x4600 : Entry := ⟨((370,-770,-685),(-845,190,-670),(590,755,-530)),2,0,71⟩
/-- Rotation entry 4601 in the panel certificates modulo 73. -/
noncomputable def e73x4601 : Entry := ⟨((-180,15,-1080),(-960,-504,153),(495,-972,-96)),0,5,13⟩
/-- Rotation entry 4602 in the panel certificates modulo 73. -/
noncomputable def e73x4602 : Entry := ⟨((-945,-420,-360),(420,-81,-1008),(360,-1008,231)),0,5,31⟩
/-- Rotation entry 4603 in the panel certificates modulo 73. -/
noncomputable def e73x4603 : Entry := ⟨((230,-1021,322),(-35,322,1046),(1070,230,-35)),2,5,21⟩
/-- Rotation entry 4604 in the panel certificates modulo 73. -/
noncomputable def e73x4604 : Entry := ⟨((730,-803,146),(755,590,-530),(-310,-454,-947)),2,5,72⟩
/-- Rotation entry 4605 in the panel certificates modulo 73. -/
noncomputable def e73x4605 : Entry := ⟨((-890,-530,-355),(-595,470,790),(-230,835,-670)),2,0,35⟩
/-- Rotation entry 4606 in the panel certificates modulo 73. -/
noncomputable def e73x4606 : Entry := ⟨((605,-910,70),(70,130,1085),(-910,-595,130)),2,0,58⟩
/-- Rotation entry 4607 in the panel certificates modulo 73. -/
noncomputable def e73x4607 : Entry := ⟨((540,-177,-936),(945,-36,552),(120,1080,-135)),0,5,72⟩
/-- Rotation entry 4608 in the panel certificates modulo 73. -/
noncomputable def e73x4608 : Entry := ⟨((-1065,36,-252),(-180,660,855),(180,873,-636)),0,5,49⟩
/-- Rotation entry 4609 in the panel certificates modulo 73. -/
noncomputable def e73x4609 : Entry := ⟨((-177,-36,-1080),(936,-552,-135),(-540,-945,120)),0,1,21⟩
/-- Rotation entry 4610 in the panel certificates modulo 73. -/
noncomputable def e73x4610 : Entry := ⟨((-1008,-231,-360),(-81,1008,-420),(-420,360,945)),0,4,21⟩
/-- Rotation entry 4611 in the panel certificates modulo 73. -/
noncomputable def e73x4611 : Entry := ⟨((-778,-154,-755),(-29,1078,-190),(770,-115,-770)),2,1,8⟩
/-- Rotation entry 4612 in the panel certificates modulo 73. -/
noncomputable def e73x4612 : Entry := ⟨((-960,-180,495),(180,855,660),(495,-660,720)),0,0,65⟩
/-- Rotation entry 4613 in the panel certificates modulo 73. -/
noncomputable def e73x4613 : Entry := ⟨((-845,-590,-370),(190,-755,770),(-670,530,685)),2,0,55⟩
/-- Rotation entry 4614 in the panel certificates modulo 73. -/
noncomputable def e73x4614 : Entry := ⟨((663,-684,-540),(540,855,-420),(-684,12,-855)),0,4,24⟩
/-- Rotation entry 4615 in the panel certificates modulo 73. -/
noncomputable def e73x4615 : Entry := ⟨((369,-792,-660),(-792,231,-720),(-660,-720,495)),0,4,55⟩
/-- Rotation entry 4616 in the panel certificates modulo 73. -/
noncomputable def e73x4616 : Entry := ⟨((-1078,-154,115),(-190,755,-770),(29,-778,-770)),2,1,55⟩
/-- Rotation entry 4617 in the panel certificates modulo 73. -/
noncomputable def e73x4617 : Entry := ⟨((-70,365,1030),(755,-730,310),(-790,-730,205)),2,0,3⟩
/-- Rotation entry 4618 in the panel certificates modulo 73. -/
noncomputable def e73x4618 : Entry := ⟨((605,770,490),(770,-115,-770),(-490,770,-605)),2,0,8⟩
/-- Rotation entry 4619 in the panel certificates modulo 73. -/
noncomputable def e73x4619 : Entry := ⟨((770,605,490),(-115,770,-770),(770,-490,-605)),2,0,14⟩
/-- Rotation entry 4620 in the panel certificates modulo 73. -/
noncomputable def e73x4620 : Entry := ⟨((365,-70,1030),(-730,755,310),(-730,-790,205)),2,0,18⟩
/-- Rotation entry 4621 in the panel certificates modulo 73. -/
noncomputable def e73x4621 : Entry := ⟨((470,-595,790),(-530,-890,-355),(-835,230,670)),2,0,26⟩
/-- Rotation entry 4622 in the panel certificates modulo 73. -/
noncomputable def e73x4622 : Entry := ⟨((-595,470,790),(-890,-530,-355),(230,-835,670)),2,0,35⟩
/-- Rotation entry 4623 in the panel certificates modulo 73. -/
noncomputable def e73x4623 : Entry := ⟨((1085,-70,130),(70,-605,-910),(-130,-910,595)),2,0,46⟩
/-- Rotation entry 4624 in the panel certificates modulo 73. -/
noncomputable def e73x4624 : Entry := ⟨((605,-70,910),(-910,-130,595),(-70,1085,130)),2,0,57⟩
/-- Rotation entry 4625 in the panel certificates modulo 73. -/
noncomputable def e73x4625 : Entry := ⟨((1070,-205,-110),(-230,-1010,-355),(35,-370,1030)),2,0,62⟩
/-- Rotation entry 4626 in the panel certificates modulo 73. -/
noncomputable def e73x4626 : Entry := ⟨((-370,770,685),(590,755,-530),(845,-190,670)),2,0,71⟩
/-- Rotation entry 4627 in the panel certificates modulo 73. -/
noncomputable def e73x4627 : Entry := ⟨((365,730,-730),(-730,-365,-730),(730,-730,-365)),3,0,0⟩
/-- Rotation entry 4628 in the panel certificates modulo 73. -/
noncomputable def e73x4628 : Entry := ⟨((1080,180,-15),(-180,1065,-180),(15,-180,-1080)),0,0,7⟩
/-- Rotation entry 4629 in the panel certificates modulo 73. -/
noncomputable def e73x4629 : Entry := ⟨((420,855,-540),(-945,540,120),(-360,-420,-945)),0,0,37⟩
/-- Rotation entry 4630 in the panel certificates modulo 73. -/
noncomputable def e73x4630 : Entry := ⟨((495,180,-960),(660,-855,180),(720,660,495)),0,0,46⟩
/-- Rotation entry 4631 in the panel certificates modulo 73. -/
noncomputable def e73x4631 : Entry := ⟨((180,855,-660),(-960,-180,-495),(495,-660,-720)),0,0,48⟩
/-- Rotation entry 4632 in the panel certificates modulo 73. -/
noncomputable def e73x4632 : Entry := ⟨((-755,310,-730),(790,205,-730),(-70,-1030,-365)),2,0,1⟩
/-- Rotation entry 4633 in the panel certificates modulo 73. -/
noncomputable def e73x4633 : Entry := ⟨((650,-250,-845),(650,845,250),(-595,650,-650)),2,0,15⟩
/-- Rotation entry 4634 in the panel certificates modulo 73. -/
noncomputable def e73x4634 : Entry := ⟨((-755,70,-790),(-730,365,730),(310,1030,-205)),2,0,29⟩
/-- Rotation entry 4635 in the panel certificates modulo 73. -/
noncomputable def e73x4635 : Entry := ⟨((925,-470,350),(-530,-950,125),(250,-275,-1030)),2,0,45⟩
/-- Rotation entry 4636 in the panel certificates modulo 73. -/
noncomputable def e73x4636 : Entry := ⟨((180,-1080,15),(-495,-96,-972),(960,153,-504)),0,6,16⟩
/-- Rotation entry 4637 in the panel certificates modulo 73. -/
noncomputable def e73x4637 : Entry := ⟨((-720,-231,-792),(-660,792,369),(-495,-720,660)),0,6,44⟩
/-- Rotation entry 4638 in the panel certificates modulo 73. -/
noncomputable def e73x4638 : Entry := ⟨((720,495,-660),(825,-432,576),(0,-876,-657)),0,6,50⟩
/-- Rotation entry 4639 in the panel certificates modulo 73. -/
noncomputable def e73x4639 : Entry := ⟨((770,-490,-605),(685,22,854),(-370,-979,322)),2,6,14⟩
/-- Rotation entry 4640 in the panel certificates modulo 73. -/
noncomputable def e73x4640 : Entry := ⟨((205,-1058,194),(-310,131,1042),(-1030,-250,-275)),2,6,43⟩
/-- Rotation entry 4641 in the panel certificates modulo 73. -/
noncomputable def e73x4641 : Entry := ⟨((950,275,-470),(-125,1030,350),(-530,250,-925)),2,0,28⟩
/-- Rotation entry 4642 in the panel certificates modulo 73. -/
noncomputable def e73x4642 : Entry := ⟨((595,-470,-790),(-890,-530,-355),(230,-835,670)),2,0,35⟩
/-- Rotation entry 4643 in the panel certificates modulo 73. -/
noncomputable def e73x4643 : Entry := ⟨((-495,-96,-972),(180,-1080,15),(-960,-153,504)),0,6,16⟩
/-- Rotation entry 4644 in the panel certificates modulo 73. -/
noncomputable def e73x4644 : Entry := ⟨((70,-755,-790),(365,-730,730),(1030,310,-205)),2,0,22⟩
/-- Rotation entry 4645 in the panel certificates modulo 73. -/
noncomputable def e73x4645 : Entry := ⟨((-250,-925,-530),(-1030,350,-125),(-275,-470,950)),2,0,32⟩
/-- Rotation entry 4646 in the panel certificates modulo 73. -/
noncomputable def e73x4646 : Entry := ⟨((-370,-685,-770),(845,-670,190),(-590,-530,755)),2,0,69⟩
/-- Rotation entry 4647 in the panel certificates modulo 73. -/
noncomputable def e73x4647 : Entry := ⟨((590,755,-530),(-370,770,685),(-845,190,-670)),2,0,71⟩
/-- Rotation entry 4648 in the panel certificates modulo 73. -/
noncomputable def e73x4648 : Entry := ⟨((205,-790,-730),(1030,-70,365),(310,755,-730)),4,0,1⟩
/-- Rotation entry 4649 in the panel certificates modulo 73. -/
noncomputable def e73x4649 : Entry := ⟨((650,250,-845),(595,650,650),(650,-845,250)),4,0,13⟩
/-- Rotation entry 4650 in the panel certificates modulo 73. -/
noncomputable def e73x4650 : Entry := ⟨((355,-790,-670),(-890,-595,230),(-530,470,-835)),4,0,14⟩
/-- Rotation entry 4651 in the panel certificates modulo 73. -/
noncomputable def e73x4651 : Entry := ⟨((355,-670,-790),(-530,-835,470),(-890,230,-595)),4,0,15⟩
/-- Rotation entry 4652 in the panel certificates modulo 73. -/
noncomputable def e73x4652 : Entry := ⟨((-115,-770,-770),(770,-605,490),(770,490,-605)),4,0,16⟩
/-- Rotation entry 4653 in the panel certificates modulo 73. -/
noncomputable def e73x4653 : Entry := ⟨((-355,-890,-530),(790,-595,470),(670,230,-835)),4,0,22⟩
/-- Rotation entry 4654 in the panel certificates modulo 73. -/
noncomputable def e73x4654 : Entry := ⟨((595,470,-790),(230,835,670),(-890,530,-355)),4,0,28⟩
/-- Rotation entry 4655 in the panel certificates modulo 73. -/
noncomputable def e73x4655 : Entry := ⟨((-530,-925,-250),(125,-350,1030),(950,-470,-275)),4,0,29⟩
/-- Rotation entry 4656 in the panel certificates modulo 73. -/
noncomputable def e73x4656 : Entry := ⟨((730,365,-730),(790,-70,755),(205,-1030,-310)),4,0,32⟩
/-- Rotation entry 4657 in the panel certificates modulo 73. -/
noncomputable def e73x4657 : Entry := ⟨((-530,-250,-925),(-950,275,470),(-125,-1030,350)),4,0,35⟩
/-- Rotation entry 4658 in the panel certificates modulo 73. -/
noncomputable def e73x4658 : Entry := ⟨((-925,-350,-470),(-250,1030,-275),(530,-125,-950)),4,0,44⟩
/-- Rotation entry 4659 in the panel certificates modulo 73. -/
noncomputable def e73x4659 : Entry := ⟨((130,-595,-910),(-1085,-130,-70),(70,-910,605)),4,0,50⟩
/-- Rotation entry 4660 in the panel certificates modulo 73. -/
noncomputable def e73x4660 : Entry := ⟨((-1030,250,-275),(350,925,-470),(125,-530,-950)),4,0,51⟩
/-- Rotation entry 4661 in the panel certificates modulo 73. -/
noncomputable def e73x4661 : Entry := ⟨((845,370,-590),(-670,685,-530),(-190,-770,-755)),4,0,58⟩
/-- Rotation entry 4662 in the panel certificates modulo 73. -/
noncomputable def e73x4662 : Entry := ⟨((-130,-1085,70),(-910,70,-605),(595,-130,-910)),4,0,63⟩
/-- Rotation entry 4663 in the panel certificates modulo 73. -/
noncomputable def e73x4663 : Entry := ⟨((250,275,-1030),(-530,950,125),(925,470,350)),4,0,65⟩
/-- Rotation entry 4664 in the panel certificates modulo 73. -/
noncomputable def e73x4664 : Entry := ⟨((530,-590,-755),(685,-370,770),(-670,-845,190)),4,0,70⟩
/-- Rotation entry 4665 in the panel certificates modulo 73. -/
noncomputable def e73x4665 : Entry := ⟨((-495,432,-876),(-660,576,657),(-720,-825,0)),0,6,4⟩
/-- Rotation entry 4666 in the panel certificates modulo 73. -/
noncomputable def e73x4666 : Entry := ⟨((-120,-783,-756),(-135,-744,792),(1080,-180,15)),0,6,10⟩
/-- Rotation entry 4667 in the panel certificates modulo 73. -/
noncomputable def e73x4667 : Entry := ⟨((180,-1080,15),(495,96,972),(960,153,-504)),0,6,16⟩
/-- Rotation entry 4668 in the panel certificates modulo 73. -/
noncomputable def e73x4668 : Entry := ⟨((-540,663,-684),(-855,-684,12),(420,-540,-855)),0,6,33⟩
/-- Rotation entry 4669 in the panel certificates modulo 73. -/
noncomputable def e73x4669 : Entry := ⟨((-495,-660,-720),(-720,792,-231),(-660,-369,792)),0,6,45⟩
/-- Rotation entry 4670 in the panel certificates modulo 73. -/
noncomputable def e73x4670 : Entry := ⟨((-855,-180,-660),(-540,-471,828),(-420,972,279)),0,6,58⟩
/-- Rotation entry 4671 in the panel certificates modulo 73. -/
noncomputable def e73x4671 : Entry := ⟨((-540,-936,-177),(-120,-135,1080),(945,-552,36)),0,6,70⟩
/-- Rotation entry 4672 in the panel certificates modulo 73. -/
noncomputable def e73x4672 : Entry := ⟨((-180,783,-744),(-1080,-120,135),(-15,-756,-792)),0,6,71⟩
/-- Rotation entry 4673 in the panel certificates modulo 73. -/
noncomputable def e73x4673 : Entry := ⟨((180,-744,-783),(-1080,-135,-120),(15,-792,756)),0,6,73⟩
/-- Rotation entry 4674 in the panel certificates modulo 73. -/
noncomputable def e73x4674 : Entry := ⟨((370,-1010,-205),(-35,-230,1070),(1030,355,110)),2,0,25⟩
/-- Rotation entry 4675 in the panel certificates modulo 73. -/
noncomputable def e73x4675 : Entry := ⟨((0,657,-876),(720,660,495),(825,-576,-432)),0,6,46⟩
/-- Rotation entry 4676 in the panel certificates modulo 73. -/
noncomputable def e73x4676 : Entry := ⟨((1065,-252,36),(180,855,660),(-180,-636,873)),0,6,65⟩
/-- Rotation entry 4677 in the panel certificates modulo 73. -/
noncomputable def e73x4677 : Entry := ⟨((-730,-803,-146),(-365,146,1022),(730,-730,365)),4,6,0⟩
/-- Rotation entry 4678 in the panel certificates modulo 73. -/
noncomputable def e73x4678 : Entry := ⟨((-365,-1022,146),(-730,365,730),(730,-146,803)),2,6,0⟩
/-- Rotation entry 4679 in the panel certificates modulo 73. -/
noncomputable def e73x4679 : Entry := ⟨((205,790,-730),(310,-755,-730),(1030,70,365)),2,0,4⟩
/-- Rotation entry 4680 in the panel certificates modulo 73. -/
noncomputable def e73x4680 : Entry := ⟨((670,355,-790),(230,890,595),(-835,530,-470)),2,0,7⟩
/-- Rotation entry 4681 in the panel certificates modulo 73. -/
noncomputable def e73x4681 : Entry := ⟨((-470,595,-790),(-530,-890,-355),(-835,230,670)),2,0,26⟩
/-- Rotation entry 4682 in the panel certificates modulo 73. -/
noncomputable def e73x4682 : Entry := ⟨((310,205,-1030),(730,730,365),(-755,790,-70)),2,0,34⟩
/-- Rotation entry 4683 in the panel certificates modulo 73. -/
noncomputable def e73x4683 : Entry := ⟨((-470,925,350),(-950,-530,125),(-275,250,-1030)),2,0,59⟩
/-- Rotation entry 4684 in the panel certificates modulo 73. -/
noncomputable def e73x4684 : Entry := ⟨((-355,1010,-230),(-110,205,1070),(-1030,-370,-35)),2,0,63⟩
/-- Rotation entry 4685 in the panel certificates modulo 73. -/
noncomputable def e73x4685 : Entry := ⟨((-910,605,70),(130,70,1085),(-595,-910,130)),2,0,65⟩
/-- Rotation entry 4686 in the panel certificates modulo 73. -/
noncomputable def e73x4686 : Entry := ⟨((-685,-370,-770),(-670,845,190),(-530,-590,755)),2,0,74⟩
/-- Rotation entry 4687 in the panel certificates modulo 73. -/
noncomputable def e73x4687 : Entry := ⟨((-96,-495,-972),(-1080,180,15),(-153,-960,504)),0,3,9⟩
/-- Rotation entry 4688 in the panel certificates modulo 73. -/
noncomputable def e73x4688 : Entry := ⟨((-231,-720,-792),(792,-660,369),(-720,-495,660)),0,3,50⟩
/-- Rotation entry 4689 in the panel certificates modulo 73. -/
noncomputable def e73x4689 : Entry := ⟨((-490,770,-605),(22,685,854),(-979,-370,322)),2,3,8⟩
/-- Rotation entry 4690 in the panel certificates modulo 73. -/
noncomputable def e73x4690 : Entry := ⟨((-1080,180,15),(96,495,972),(153,960,-504)),0,3,9⟩
/-- Rotation entry 4691 in the panel certificates modulo 73. -/
noncomputable def e73x4691 : Entry := ⟨((910,595,-130),(-307,650,826),(-526,650,-707)),2,3,58⟩
/-- Rotation entry 4692 in the panel certificates modulo 73. -/
noncomputable def e73x4692 : Entry := ⟨((310,-755,-730),(205,790,-730),(-1030,-70,-365)),2,0,4⟩
/-- Rotation entry 4693 in the panel certificates modulo 73. -/
noncomputable def e73x4693 : Entry := ⟨((-1058,205,194),(131,-310,1042),(-250,-1030,-275)),2,3,66⟩
/-- Rotation entry 4694 in the panel certificates modulo 73. -/
noncomputable def e73x4694 : Entry := ⟨((-925,-250,-530),(350,-1030,-125),(-470,-275,950)),2,0,39⟩
/-- Rotation entry 4695 in the panel certificates modulo 73. -/
noncomputable def e73x4695 : Entry := ⟨((755,310,-730),(-70,1030,365),(-790,205,-730)),3,0,4⟩
/-- Rotation entry 4696 in the panel certificates modulo 73. -/
noncomputable def e73x4696 : Entry := ⟨((250,650,-845),(650,595,650),(-845,650,250)),3,0,7⟩
/-- Rotation entry 4697 in the panel certificates modulo 73. -/
noncomputable def e73x4697 : Entry := ⟨((-790,355,-670),(-595,-890,230),(470,-530,-835)),3,0,8⟩
/-- Rotation entry 4698 in the panel certificates modulo 73. -/
noncomputable def e73x4698 : Entry := ⟨((-670,355,-790),(-835,-530,470),(230,-890,-595)),3,0,10⟩
/-- Rotation entry 4699 in the panel certificates modulo 73. -/
noncomputable def e73x4699 : Entry := ⟨((-925,-530,-250),(-350,125,1030),(-470,950,-275)),3,0,22⟩
/-- Rotation entry 4700 in the panel certificates modulo 73. -/
noncomputable def e73x4700 : Entry := ⟨((-250,-530,-925),(275,-950,470),(-1030,-125,350)),3,0,26⟩
/-- Rotation entry 4701 in the panel certificates modulo 73. -/
noncomputable def e73x4701 : Entry := ⟨((-890,-355,-530),(-595,790,470),(230,670,-835)),3,0,29⟩
/-- Rotation entry 4702 in the panel certificates modulo 73. -/
noncomputable def e73x4702 : Entry := ⟨((365,730,-730),(-70,790,755),(-1030,205,-310)),3,0,39⟩
/-- Rotation entry 4703 in the panel certificates modulo 73. -/
noncomputable def e73x4703 : Entry := ⟨((-595,130,-910),(-130,-1085,-70),(-910,70,605)),3,0,44⟩
/-- Rotation entry 4704 in the panel certificates modulo 73. -/
noncomputable def e73x4704 : Entry := ⟨((-1085,-130,70),(70,-910,-605),(-130,595,-910)),3,0,51⟩
/-- Rotation entry 4705 in the panel certificates modulo 73. -/
noncomputable def e73x4705 : Entry := ⟨((275,250,-1030),(950,-530,125),(470,925,350)),3,0,58⟩
/-- Rotation entry 4706 in the panel certificates modulo 73. -/
noncomputable def e73x4706 : Entry := ⟨((250,-1030,-275),(925,350,-470),(-530,125,-950)),3,0,63⟩
/-- Rotation entry 4707 in the panel certificates modulo 73. -/
noncomputable def e73x4707 : Entry := ⟨((685,-670,-530),(370,845,-590),(-770,-190,-755)),3,0,65⟩
/-- Rotation entry 4708 in the panel certificates modulo 73. -/
noncomputable def e73x4708 : Entry := ⟨((-590,530,-755),(-370,685,770),(-845,-670,190)),3,0,68⟩
/-- Rotation entry 4709 in the panel certificates modulo 73. -/
noncomputable def e73x4709 : Entry := ⟨((432,-495,-876),(576,-660,657),(-825,-720,0)),0,3,1⟩
/-- Rotation entry 4710 in the panel certificates modulo 73. -/
noncomputable def e73x4710 : Entry := ⟨((-180,-855,-660),(-471,-540,828),(972,-420,279)),0,3,65⟩
/-- Rotation entry 4711 in the panel certificates modulo 73. -/
noncomputable def e73x4711 : Entry := ⟨((-744,180,-783),(-135,-1080,-120),(-792,15,756)),0,3,67⟩
/-- Rotation entry 4712 in the panel certificates modulo 73. -/
noncomputable def e73x4712 : Entry := ⟨((783,-180,-744),(-120,-1080,135),(-756,-15,-792)),0,3,72⟩
/-- Rotation entry 4713 in the panel certificates modulo 73. -/
noncomputable def e73x4713 : Entry := ⟨((125,950,-530),(350,470,925),(-1030,275,250)),2,0,53⟩
/-- Rotation entry 4714 in the panel certificates modulo 73. -/
noncomputable def e73x4714 : Entry := ⟨((420,945,-360),(1008,-360,231),(-81,420,1008)),0,3,22⟩
/-- Rotation entry 4715 in the panel certificates modulo 73. -/
noncomputable def e73x4715 : Entry := ⟨((657,0,-876),(660,720,495),(-576,825,-432)),0,3,57⟩
/-- Rotation entry 4716 in the panel certificates modulo 73. -/
noncomputable def e73x4716 : Entry := ⟨((-252,1065,36),(855,180,660),(-636,-180,873)),0,3,58⟩
/-- Rotation entry 4717 in the panel certificates modulo 73. -/
noncomputable def e73x4717 : Entry := ⟨((-495,720,660),(-432,-825,576),(-876,0,-657)),0,3,66⟩
/-- Rotation entry 4718 in the panel certificates modulo 73. -/
noncomputable def e73x4718 : Entry := ⟨((530,-470,-835),(890,595,230),(-355,790,-670)),3,0,13⟩
/-- Rotation entry 4719 in the panel certificates modulo 73. -/
noncomputable def e73x4719 : Entry := ⟨((365,70,-1030),(730,755,310),(-730,790,-205)),3,0,18⟩
/-- Rotation entry 4720 in the panel certificates modulo 73. -/
noncomputable def e73x4720 : Entry := ⟨((70,365,-1030),(755,730,310),(790,-730,-205)),4,0,3⟩
/-- Rotation entry 4721 in the panel certificates modulo 73. -/
noncomputable def e73x4721 : Entry := ⟨((-470,530,-835),(595,890,230),(790,-355,-670)),4,0,7⟩
/-- Rotation entry 4722 in the panel certificates modulo 73. -/
noncomputable def e73x4722 : Entry := ⟨((730,-205,-790),(365,1030,70),(-730,310,-755)),4,0,18⟩
/-- Rotation entry 4723 in the panel certificates modulo 73. -/
noncomputable def e73x4723 : Entry := ⟨((230,-35,-1070),(1010,370,205),(-355,1030,-110)),4,0,27⟩
/-- Rotation entry 4724 in the panel certificates modulo 73. -/
noncomputable def e73x4724 : Entry := ⟨((350,925,-470),(-125,530,950),(-1030,250,-275)),4,0,51⟩
/-- Rotation entry 4725 in the panel certificates modulo 73. -/
noncomputable def e73x4725 : Entry := ⟨((-825,-720,0),(576,-660,657),(432,-495,-876)),0,3,1⟩
/-- Rotation entry 4726 in the panel certificates modulo 73. -/
noncomputable def e73x4726 : Entry := ⟨((-1092,0,81),(0,-1095,0),(-81,0,-1092)),0,3,3⟩
/-- Rotation entry 4727 in the panel certificates modulo 73. -/
noncomputable def e73x4727 : Entry := ⟨((432,495,-876),(576,660,657),(825,-720,0)),0,3,4⟩
/-- Rotation entry 4728 in the panel certificates modulo 73. -/
noncomputable def e73x4728 : Entry := ⟨((36,660,-873),(1065,180,180),(-252,855,636)),0,3,16⟩
/-- Rotation entry 4729 in the panel certificates modulo 73. -/
noncomputable def e73x4729 : Entry := ⟨((-36,945,-552),(-1080,-120,-135),(177,-540,-936)),0,3,70⟩
/-- Rotation entry 4730 in the panel certificates modulo 73. -/
noncomputable def e73x4730 : Entry := ⟨((495,432,-876),(660,576,657),(-720,825,0)),0,6,1⟩
/-- Rotation entry 4731 in the panel certificates modulo 73. -/
noncomputable def e73x4731 : Entry := ⟨((660,36,-873),(180,1065,180),(855,-252,636)),0,6,9⟩
/-- Rotation entry 4732 in the panel certificates modulo 73. -/
noncomputable def e73x4732 : Entry := ⟨((0,-1092,81),(-1095,0,0),(0,-81,-1092)),0,6,18⟩
/-- Rotation entry 4733 in the panel certificates modulo 73. -/
noncomputable def e73x4733 : Entry := ⟨((945,-36,-552),(-120,-1080,-135),(-540,177,-936)),0,6,68⟩
/-- Rotation entry 4734 in the panel certificates modulo 73. -/
noncomputable def e73x4734 : Entry := ⟨((307,-650,-826),(910,595,-130),(526,-650,707)),2,3,58⟩
/-- Rotation entry 4735 in the panel certificates modulo 73. -/
noncomputable def e73x4735 : Entry := ⟨((530,755,-590),(947,-310,454),(146,-730,-803)),2,3,68⟩
/-- Rotation entry 4736 in the panel certificates modulo 73. -/
noncomputable def e73x4736 : Entry := ⟨((-650,307,-826),(595,910,-130),(-650,526,707)),2,6,65⟩
/-- Rotation entry 4737 in the panel certificates modulo 73. -/
noncomputable def e73x4737 : Entry := ⟨((755,530,-590),(-310,947,454),(-730,146,-803)),2,6,70⟩
/-- Rotation entry 4738 in the panel certificates modulo 73. -/
noncomputable def e73x4738 : Entry := ⟨((350,-1030,125),(-470,-275,-950),(-925,-250,530)),1,0,21⟩
/-- Rotation entry 4739 in the panel certificates modulo 73. -/
noncomputable def e73x4739 : Entry := ⟨((972,180,471),(-420,855,540),(279,660,-828)),0,2,30⟩
/-- Rotation entry 4740 in the panel certificates modulo 73. -/
noncomputable def e73x4740 : Entry := ⟨((420,-360,945),(-945,-504,228),(360,-903,-504)),0,5,39⟩
/-- Rotation entry 4741 in the panel certificates modulo 73. -/
noncomputable def e73x4741 : Entry := ⟨((730,730,-365),(-365,-146,-1022),(730,-803,-146)),1,6,0⟩
/-- Rotation entry 4742 in the panel certificates modulo 73. -/
noncomputable def e73x4742 : Entry := ⟨((1030,275,-250),(125,-950,-530),(350,-470,925)),4,0,46⟩
/-- Rotation entry 4743 in the panel certificates modulo 73. -/
noncomputable def e73x4743 : Entry := ⟨((355,230,1010),(-1030,-35,370),(-110,1070,-205)),4,0,64⟩
/-- Rotation entry 4744 in the panel certificates modulo 73. -/
noncomputable def e73x4744 : Entry := ⟨((504,-960,-153),(-972,-495,-96),(15,180,-1080)),0,2,9⟩
/-- Rotation entry 4745 in the panel certificates modulo 73. -/
noncomputable def e73x4745 : Entry := ⟨((120,-432,999),(540,-849,-432),(945,540,120)),0,5,32⟩
/-- Rotation entry 4746 in the panel certificates modulo 73. -/
noncomputable def e73x4746 : Entry := ⟨((540,684,663),(-420,855,-540),(855,-12,-684)),0,6,32⟩
/-- Rotation entry 4747 in the panel certificates modulo 73. -/
noncomputable def e73x4747 : Entry := ⟨((540,936,177),(-120,-135,1080),(945,-552,36)),0,6,70⟩
/-- Rotation entry 4748 in the panel certificates modulo 73. -/
noncomputable def e73x4748 : Entry := ⟨((718,770,-301),(-35,-370,-1030),(826,-685,218)),4,2,57⟩
/-- Rotation entry 4749 in the panel certificates modulo 73. -/
noncomputable def e73x4749 : Entry := ⟨((370,-590,-845),(-770,-755,190),(685,-530,670)),1,0,63⟩
/-- Rotation entry 4750 in the panel certificates modulo 73. -/
noncomputable def e73x4750 : Entry := ⟨((530,670,685),(755,190,-770),(590,-845,370)),4,0,47⟩
/-- Rotation entry 4751 in the panel certificates modulo 73. -/
noncomputable def e73x4751 : Entry := ⟨((1008,-231,-360),(81,1008,-420),(-420,-360,-945)),0,1,20⟩
/-- Rotation entry 4752 in the panel certificates modulo 73. -/
noncomputable def e73x4752 : Entry := ⟨((-504,-945,228),(-360,420,945),(903,-360,504)),0,2,32⟩
/-- Rotation entry 4753 in the panel certificates modulo 73. -/
noncomputable def e73x4753 : Entry := ⟨((660,-279,828),(-180,972,471),(-855,-420,540)),0,5,20⟩
/-- Rotation entry 4754 in the panel certificates modulo 73. -/
noncomputable def e73x4754 : Entry := ⟨((-1030,125,350),(250,-530,925),(275,950,470)),1,0,33⟩
/-- Rotation entry 4755 in the panel certificates modulo 73. -/
noncomputable def e73x4755 : Entry := ⟨((-35,1070,230),(1030,110,-355),(370,-205,1010)),4,0,24⟩
/-- Rotation entry 4756 in the panel certificates modulo 73. -/
noncomputable def e73x4756 : Entry := ⟨((-530,890,-355),(470,595,790),(-835,-230,670)),4,0,33⟩
/-- Rotation entry 4757 in the panel certificates modulo 73. -/
noncomputable def e73x4757 : Entry := ⟨((636,855,-252),(180,180,1065),(-873,660,36)),0,2,6⟩
/-- Rotation entry 4758 in the panel certificates modulo 73. -/
noncomputable def e73x4758 : Entry := ⟨((-1080,180,-15),(-96,-495,972),(-153,-960,-504)),0,2,10⟩
/-- Rotation entry 4759 in the panel certificates modulo 73. -/
noncomputable def e73x4759 : Entry := ⟨((-1008,360,231),(-420,-945,-360),(81,-420,1008)),0,2,40⟩
/-- Rotation entry 4760 in the panel certificates modulo 73. -/
noncomputable def e73x4760 : Entry := ⟨((-972,420,279),(471,540,828),(-180,-855,660)),0,2,48⟩
/-- Rotation entry 4761 in the panel certificates modulo 73. -/
noncomputable def e73x4761 : Entry := ⟨((-972,-15,504),(495,180,960),(-96,1080,-153)),0,2,52⟩
/-- Rotation entry 4762 in the panel certificates modulo 73. -/
noncomputable def e73x4762 : Entry := ⟨((-855,-180,660),(-636,-180,-873),(-252,1065,-36)),0,2,61⟩
/-- Rotation entry 4763 in the panel certificates modulo 73. -/
noncomputable def e73x4763 : Entry := ⟨((-228,945,504),(504,-360,903),(945,420,-360)),0,3,29⟩
/-- Rotation entry 4764 in the panel certificates modulo 73. -/
noncomputable def e73x4764 : Entry := ⟨((-22,1030,-371),(1085,70,130),(146,-365,-1022)),4,2,53⟩
/-- Rotation entry 4765 in the panel certificates modulo 73. -/
noncomputable def e73x4765 : Entry := ⟨((-1030,-70,365),(310,-755,730),(-205,-790,-730)),1,0,4⟩
/-- Rotation entry 4766 in the panel certificates modulo 73. -/
noncomputable def e73x4766 : Entry := ⟨((-605,-770,490),(490,-770,-605),(-770,115,-770)),1,0,7⟩
/-- Rotation entry 4767 in the panel certificates modulo 73. -/
noncomputable def e73x4767 : Entry := ⟨((-790,-355,-670),(470,530,-835),(595,-890,-230)),1,0,10⟩
/-- Rotation entry 4768 in the panel certificates modulo 73. -/
noncomputable def e73x4768 : Entry := ⟨((-1070,-35,-230),(-205,-370,1010),(-110,1030,355)),1,0,22⟩
/-- Rotation entry 4769 in the panel certificates modulo 73. -/
noncomputable def e73x4769 : Entry := ⟨((-925,470,350),(250,-275,1030),(-530,-950,-125)),1,0,64⟩
/-- Rotation entry 4770 in the panel certificates modulo 73. -/
noncomputable def e73x4770 : Entry := ⟨((81,0,-1092),(0,1095,0),(-1092,0,-81)),0,2,2⟩
/-- Rotation entry 4771 in the panel certificates modulo 73. -/
noncomputable def e73x4771 : Entry := ⟨((-972,-495,-96),(504,-960,-153),(-15,-180,1080)),0,2,9⟩
/-- Rotation entry 4772 in the panel certificates modulo 73. -/
noncomputable def e73x4772 : Entry := ⟨((-999,120,-432),(-120,945,540),(-432,-540,849)),0,2,34⟩
/-- Rotation entry 4773 in the panel certificates modulo 73. -/
noncomputable def e73x4773 : Entry := ⟨((-660,-855,-180),(279,-420,972),(-828,540,471)),0,2,53⟩
/-- Rotation entry 4774 in the panel certificates modulo 73. -/
noncomputable def e73x4774 : Entry := ⟨((-504,15,-972),(153,-1080,-96),(-960,-180,495)),0,2,65⟩
/-- Rotation entry 4775 in the panel certificates modulo 73. -/
noncomputable def e73x4775 : Entry := ⟨((-1080,-15,180),(-120,-756,-783),(-135,792,-744)),0,5,12⟩
/-- Rotation entry 4776 in the panel certificates modulo 73. -/
noncomputable def e73x4776 : Entry := ⟨((-770,770,-115),(490,605,770),(-605,-490,770)),4,0,12⟩
/-- Rotation entry 4777 in the panel certificates modulo 73. -/
noncomputable def e73x4777 : Entry := ⟨((-950,125,530),(-275,-1030,-250),(-470,350,-925)),4,0,55⟩
/-- Rotation entry 4778 in the panel certificates modulo 73. -/
noncomputable def e73x4778 : Entry := ⟨((-432,120,-999),(-540,-945,120),(-849,540,432)),0,3,21⟩
/-- Rotation entry 4779 in the panel certificates modulo 73. -/
noncomputable def e73x4779 : Entry := ⟨((-828,660,279),(471,180,972),(540,855,-420)),0,3,24⟩
/-- Rotation entry 4780 in the panel certificates modulo 73. -/
noncomputable def e73x4780 : Entry := ⟨((-540,420,-855),(-684,-855,12),(663,-540,-684)),0,3,34⟩
/-- Rotation entry 4781 in the panel certificates modulo 73. -/
noncomputable def e73x4781 : Entry := ⟨((-120,-540,-945),(1080,-177,-36),(135,936,-552)),0,5,29⟩
/-- Rotation entry 4782 in the panel certificates modulo 73. -/
noncomputable def e73x4782 : Entry := ⟨((-504,-945,-228),(360,-420,945),(-903,360,504)),0,3,30⟩
/-- Rotation entry 4783 in the panel certificates modulo 73. -/
noncomputable def e73x4783 : Entry := ⟨((-1065,252,36),(-180,-855,660),(-180,-636,-873)),0,5,48⟩
/-- Rotation entry 4784 in the panel certificates modulo 73. -/
noncomputable def e73x4784 : Entry := ⟨((-1030,350,125),(-275,-470,-950),(-250,-925,530)),1,0,30⟩
/-- Rotation entry 4785 in the panel certificates modulo 73. -/
noncomputable def e73x4785 : Entry := ⟨((-180,-495,960),(-1041,-180,-288),(-288,960,441)),0,2,57⟩
/-- Rotation entry 4786 in the panel certificates modulo 73. -/
noncomputable def e73x4786 : Entry := ⟨((730,730,-365),(-146,-365,-1022),(-803,730,-146)),1,3,0⟩
/-- Rotation entry 4787 in the panel certificates modulo 73. -/
noncomputable def e73x4787 : Entry := ⟨((-432,120,999),(-849,540,-432),(540,945,120)),0,2,39⟩
/-- Rotation entry 4788 in the panel certificates modulo 73. -/
noncomputable def e73x4788 : Entry := ⟨((684,540,663),(855,-420,-540),(-12,855,-684)),0,3,39⟩
/-- Rotation entry 4789 in the panel certificates modulo 73. -/
noncomputable def e73x4789 : Entry := ⟨((936,540,177),(-135,-120,1080),(-552,945,36)),0,3,68⟩
/-- Rotation entry 4790 in the panel certificates modulo 73. -/
noncomputable def e73x4790 : Entry := ⟨((-960,504,-153),(-495,-972,-96),(180,15,-1080)),0,5,16⟩
/-- Rotation entry 4791 in the panel certificates modulo 73. -/
noncomputable def e73x4791 : Entry := ⟨((-58,835,-706),(1010,-230,-355),(419,670,758)),3,3,46⟩
/-- Rotation entry 4792 in the panel certificates modulo 73. -/
noncomputable def e73x4792 : Entry := ⟨((-590,370,-845),(-755,-770,190),(-530,685,670)),1,0,51⟩
/-- Rotation entry 4793 in the panel certificates modulo 73. -/
noncomputable def e73x4793 : Entry := ⟨((-279,660,828),(972,-180,471),(-420,-855,540)),0,2,37⟩
/-- Rotation entry 4794 in the panel certificates modulo 73. -/
noncomputable def e73x4794 : Entry := ⟨((-792,660,369),(-231,-720,792),(720,495,660)),0,2,51⟩
/-- Rotation entry 4795 in the panel certificates modulo 73. -/
noncomputable def e73x4795 : Entry := ⟨((-177,936,-540),(1080,135,-120),(36,552,945)),0,4,69⟩
/-- Rotation entry 4796 in the panel certificates modulo 73. -/
noncomputable def e73x4796 : Entry := ⟨((-950,-125,-530),(275,-1030,-250),(-470,-350,925)),1,0,62⟩
/-- Rotation entry 4797 in the panel certificates modulo 73. -/
noncomputable def e73x4797 : Entry := ⟨((-855,420,-540),(684,540,-663),(-12,855,684)),0,2,21⟩
/-- Rotation entry 4798 in the panel certificates modulo 73. -/
noncomputable def e73x4798 : Entry := ⟨((-360,420,945),(-504,-945,228),(-903,360,-504)),0,2,32⟩
/-- Rotation entry 4799 in the panel certificates modulo 73. -/
noncomputable def e73x4799 : Entry := ⟨((125,-1030,350),(-530,250,925),(950,275,470)),1,0,34⟩
/-- Rotation entry 4800 in the panel certificates modulo 73. -/
noncomputable def e73x4800 : Entry := ⟨((355,-1030,-110),(-230,35,-1070),(-1010,-370,205)),3,0,33⟩
/-- Rotation entry 4801 in the panel certificates modulo 73. -/
noncomputable def e73x4801 : Entry := ⟨((890,-530,-355),(595,470,790),(-230,-835,670)),3,0,34⟩
/-- Rotation entry 4802 in the panel certificates modulo 73. -/
noncomputable def e73x4802 : Entry := ⟨((180,-1080,-15),(-495,-96,972),(-960,-153,-504)),0,5,15⟩
/-- Rotation entry 4803 in the panel certificates modulo 73. -/
noncomputable def e73x4803 : Entry := ⟨((360,-1008,231),(-945,-420,-360),(-420,81,1008)),0,5,31⟩
/-- Rotation entry 4804 in the panel certificates modulo 73. -/
noncomputable def e73x4804 : Entry := ⟨((-180,-855,660),(-180,-636,-873),(1065,-252,-36)),0,5,48⟩
/-- Rotation entry 4805 in the panel certificates modulo 73. -/
noncomputable def e73x4805 : Entry := ⟨((-15,-972,504),(180,495,960),(1080,-96,-153)),0,5,55⟩
/-- Rotation entry 4806 in the panel certificates modulo 73. -/
noncomputable def e73x4806 : Entry := ⟨((420,-972,279),(540,471,828),(-855,-180,660)),0,5,61⟩
/-- Rotation entry 4807 in the panel certificates modulo 73. -/
noncomputable def e73x4807 : Entry := ⟨((945,-228,504),(-360,504,903),(420,945,-360)),0,6,22⟩
/-- Rotation entry 4808 in the panel certificates modulo 73. -/
noncomputable def e73x4808 : Entry := ⟨((1030,-22,-371),(70,1085,130),(-365,146,-1022)),3,5,60⟩
/-- Rotation entry 4809 in the panel certificates modulo 73. -/
noncomputable def e73x4809 : Entry := ⟨((590,-845,-370),(-530,-670,685),(755,190,770)),3,0,53⟩
/-- Rotation entry 4810 in the panel certificates modulo 73. -/
noncomputable def e73x4810 : Entry := ⟨((-540,-120,-945),(-177,1080,-36),(936,135,-552)),0,2,22⟩
/-- Rotation entry 4811 in the panel certificates modulo 73. -/
noncomputable def e73x4811 : Entry := ⟨((744,180,-783),(-135,1080,120),(-792,-15,-756)),0,2,70⟩
/-- Rotation entry 4812 in the panel certificates modulo 73. -/
noncomputable def e73x4812 : Entry := ⟨((120,-432,-999),(-945,-540,120),(540,-849,432)),0,6,30⟩
/-- Rotation entry 4813 in the panel certificates modulo 73. -/
noncomputable def e73x4813 : Entry := ⟨((660,-828,279),(180,471,972),(855,540,-420)),0,6,41⟩
/-- Rotation entry 4814 in the panel certificates modulo 73. -/
noncomputable def e73x4814 : Entry := ⟨((-70,-1030,365),(-755,310,730),(-790,-205,-730)),1,0,1⟩
/-- Rotation entry 4815 in the panel certificates modulo 73. -/
noncomputable def e73x4815 : Entry := ⟨((-770,-605,490),(-770,490,-605),(115,-770,-770)),1,0,13⟩
/-- Rotation entry 4816 in the panel certificates modulo 73. -/
noncomputable def e73x4816 : Entry := ⟨((-355,-790,-670),(530,470,-835),(-890,595,-230)),1,0,15⟩
/-- Rotation entry 4817 in the panel certificates modulo 73. -/
noncomputable def e73x4817 : Entry := ⟨((-35,-1070,-230),(-370,-205,1010),(1030,-110,355)),1,0,29⟩
/-- Rotation entry 4818 in the panel certificates modulo 73. -/
noncomputable def e73x4818 : Entry := ⟨((-470,-950,-275),(-925,530,-250),(350,125,-1030)),1,0,41⟩
/-- Rotation entry 4819 in the panel certificates modulo 73. -/
noncomputable def e73x4819 : Entry := ⟨((470,-925,350),(-275,250,1030),(-950,-530,-125)),1,0,56⟩
/-- Rotation entry 4820 in the panel certificates modulo 73. -/
noncomputable def e73x4820 : Entry := ⟨((540,420,-855),(-684,855,-12),(-663,-540,-684)),0,2,35⟩
/-- Rotation entry 4821 in the panel certificates modulo 73. -/
noncomputable def e73x4821 : Entry := ⟨((828,-660,279),(471,180,-972),(-540,-855,-420)),0,2,38⟩
/-- Rotation entry 4822 in the panel certificates modulo 73. -/
noncomputable def e73x4822 : Entry := ⟨((-441,-960,-288),(-960,495,-180),(-288,-180,1041)),0,2,44⟩
/-- Rotation entry 4823 in the panel certificates modulo 73. -/
noncomputable def e73x4823 : Entry := ⟨((-495,-972,-96),(-960,504,-153),(-180,-15,1080)),0,5,16⟩
/-- Rotation entry 4824 in the panel certificates modulo 73. -/
noncomputable def e73x4824 : Entry := ⟨((15,-504,-972),(-1080,153,-96),(-180,-960,495)),0,5,58⟩
/-- Rotation entry 4825 in the panel certificates modulo 73. -/
noncomputable def e73x4825 : Entry := ⟨((252,-1065,36),(-855,-180,660),(-636,-180,-873)),0,2,61⟩
/-- Rotation entry 4826 in the panel certificates modulo 73. -/
noncomputable def e73x4826 : Entry := ⟨((-945,-504,-228),(-420,360,945),(360,-903,504)),0,6,21⟩
/-- Rotation entry 4827 in the panel certificates modulo 73. -/
noncomputable def e73x4827 : Entry := ⟨((-470,-350,925),(-275,1030,250),(950,125,530)),1,0,62⟩
/-- Rotation entry 4828 in the panel certificates modulo 73. -/
noncomputable def e73x4828 : Entry := ⟨((0,1095,0),(1071,0,228),(-228,0,1071)),0,2,3⟩
/-- Rotation entry 4829 in the panel certificates modulo 73. -/
noncomputable def e73x4829 : Entry := ⟨((0,720,825),(-657,660,-576),(-876,-495,432)),0,2,18⟩
/-- Rotation entry 4830 in the panel certificates modulo 73. -/
noncomputable def e73x4830 : Entry := ⟨((146,803,730),(-365,730,-730),(1022,146,-365)),2,1,0⟩
end Sun273568.Panels
